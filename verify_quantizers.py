"""Standalone CPU Exact Schnorr-Euchner Lattice Quantizer Verifier (NumPy + stdlib only).

Verifies:
  1. Exact consistency between .npy, .csv, and .txt generator matrices in data/matrices/.
  2. Structural invariants: strictly lower-triangular, positive diagonal, unit covolume (1 +/- 1e-13),
     size-reduced off-diagonals, and Gram condition numbers matching canonical_records_n17_23.json.
  3. Exact algebraic reconstruction from Leech Lambda_24:
       - Conway-Sloane SPLAG Table 6.1 primal Gram determinants (256, 256, 192, 128, 64, 32, 12, 4).
       - Exact 196,560-vector Leech minimal-shell Steiner S(5,8,24) / Schur dichotomy:
         (n-16) (+) 16 exact integer eigensplits for n=17,18,19 and scalar 2-designs for n=20..23,
         plus 256 Golay sign-flip separation proving Aut(Lambda_20*) irreducibility.
       - Exact algebraic octad-projector reconstruction for parametric Lambda_17*(s*), Lambda_18*(s*),
         and Lambda_19*(s*), and exact primal Gram determinant & Smith Normal Form invariants for
         rigid Lambda_20*..Lambda_23*.
  4. Independent CPU exact Schnorr-Euchner CVP verification on E8 and all 7 canonical lattices
     n = 17..23 (plus optional SHA256SUMS.txt verification via --check-sha256).

Usage:
  python verify_quantizers.py --samples 64 --check-sha256
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from pathlib import Path

import numpy as np

REPO_ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(REPO_ROOT / "python"))

from lattice_core import (
    build_octad_deformation,
    cpu_cvp_babai_exact,
    gen_E8,
    gen_laminated_from_leech,
    gen_laminated_with_octad_projector,
    prepare_dual_lll_lower,
    verify_minimal_shell_dichotomy,
)


def verify_sha256sums(repo_root: Path) -> None:
    sums_path = repo_root / "SHA256SUMS.txt"
    if not sums_path.exists():
        raise FileNotFoundError(f"Missing {sums_path}")
    raw = sums_path.read_bytes()
    if b"\r\n" in raw:
        raise ValueError("SHA256SUMS.txt contains CRLF line endings; expected LF.")
    checked = 0
    for line in raw.decode("utf-8").splitlines():
        if not line.strip():
            continue
        digest_hex, rel_path = line.split("  ", 1)
        target = repo_root / rel_path
        if not target.exists():
            raise FileNotFoundError(f"Missing checksummed file: {rel_path}")
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        if actual != digest_hex:
            raise ValueError(f"SHA-256 mismatch for {rel_path}: expected {digest_hex}, got {actual}")
        checked += 1
    print(f"[SHA256] Verified {checked} files against SHA256SUMS.txt (all exact matches).")


def load_csv_matrix(path: Path) -> np.ndarray:
    rows = []
    for line in path.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        rows.append([float(x) for x in s.split(",")])
    return np.array(rows, dtype=np.float64)


def load_txt_matrix(path: Path) -> np.ndarray:
    rows = []
    for line in path.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        rows.append([float(x) for x in s.split()])
    return np.array(rows, dtype=np.float64)


def smith_normal_form_diag(M_int: np.ndarray) -> list[int]:
    """Exact Smith Normal Form invariant factors of a square integer matrix (basis- & rotation-invariant)."""
    A = [[int(x) for x in row] for row in M_int]
    n = len(A)
    diag: list[int] = []
    for k in range(n):
        while True:
            best: tuple[int, int, int] | None = None
            for i in range(k, n):
                for j in range(k, n):
                    v = abs(A[i][j])
                    if v != 0 and (best is None or v < best[0]):
                        best = (v, i, j)
            if best is None:
                diag.append(0)
                break
            _, pi, pj = best
            if pi != k:
                A[k], A[pi] = A[pi], A[k]
            if pj != k:
                for row in A:
                    row[k], row[pj] = row[pj], row[k]
            if A[k][k] < 0:
                A[k] = [-x for x in A[k]]
            piv = A[k][k]
            changed = False
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    q = A[i][k] // piv
                    for j in range(k, n):
                        A[i][j] -= q * A[k][j]
                    if A[i][k] != 0:
                        changed = True
            if changed:
                continue
            for j in range(k + 1, n):
                if A[k][j] != 0:
                    q = A[k][j] // piv
                    for i in range(k, n):
                        A[i][j] -= q * A[i][k]
                    if A[k][j] != 0:
                        changed = True
            if changed:
                continue
            bad: tuple[int, int] | None = None
            for i in range(k + 1, n):
                for j in range(k + 1, n):
                    if A[i][j] % piv != 0:
                        bad = (i, j)
                        break
                if bad is not None:
                    break
            if bad is not None:
                bi, _ = bad
                for j in range(k, n):
                    A[k][j] += A[bi][j]
                continue
            diag.append(piv)
            break
    return diag


def verify_rigid_dual_gram_invariants(L: np.ndarray, n: int, expected_det: int, expected_snf: list[int]) -> None:
    """Verify basis- and rotation-invariant algebraic identity of unit-covolume dual Lambda_n*."""
    G_dual_unnorm = (expected_det ** (-1.0 / n)) * (L @ L.T)
    G_primal = np.linalg.inv(G_dual_unnorm)
    err = float(np.max(np.abs(G_primal - np.round(G_primal))))
    assert err < 1e-8, f"n={n} inverse dual Gram not integral (max err={err:.2e})"
    G_int = np.round(G_primal).astype(np.int64)
    assert np.array_equal(G_int, G_int.T), f"n={n} inverse dual Gram not symmetric"
    assert round(float(np.linalg.det(G_int))) == expected_det, f"n={n} primal Gram det != {expected_det}"
    assert bool(np.all(np.diag(G_int) % 2 == 0)), f"n={n} primal lattice not even"
    assert int(np.min(np.diag(G_int))) >= 4, f"n={n} primal min norm^2 < 4"
    snf_actual = smith_normal_form_diag(G_int)
    assert snf_actual == expected_snf, f"n={n} discriminant SNF mismatch: {snf_actual} != {expected_snf}"


def verify_parametric_algebraic_reconstruction(
    L_disk: np.ndarray,
    n: int,
    s_star: float,
    octad_subspace_basis: list[list[float]],
    expected_det: int,
    expected_snf: list[int],
) -> None:
    """Verify basis- and rotation-invariantly that un-stretching L_disk by 1/s* along its
    exact rank-(n-16) octad subspace recovers rigid Lambda_n* (exact integral primal Gram,
    SPLAG Table 6.1 determinant, evenness, min norm^2 >= 4, and Smith Normal Form).
    """
    Q_oct = np.array(octad_subspace_basis, dtype=np.float64)
    assert Q_oct.shape == (n - 16, n), f"n={n} bad octad_subspace_basis shape {Q_oct.shape}"
    orth_err = float(np.max(np.abs(Q_oct @ Q_oct.T - np.eye(n - 16))))
    assert orth_err < 1e-12, f"n={n} octad_subspace_basis not orthonormal (err={orth_err:.2e})"
    P_disk = Q_oct.T @ Q_oct
    T_inv = build_octad_deformation(P_disk, 1.0 / s_star)
    assert abs(float(np.linalg.det(T_inv)) - 1.0) < 1e-13, f"n={n} det(T_inv) != 1"
    verify_rigid_dual_gram_invariants(L_disk @ T_inv, n, expected_det, expected_snf)
    # Also verify algebraic octad projector construction from Leech Lambda_24 directly
    L0, P_alg = gen_laminated_with_octad_projector(n, dual=True)
    verify_rigid_dual_gram_invariants(L0, n, expected_det, expected_snf)
    assert abs(float(np.linalg.det(build_octad_deformation(P_alg, s_star))) - 1.0) < 1e-13


def verify_cvp_voronoi_optimality(L: np.ndarray, e: np.ndarray) -> None:
    """Sanity-check that e in Voronoi cell satisfies ||e||^2 <= ||e +/- b_i||^2 for all basis rows."""
    e2 = float(np.dot(e, e))
    for i in range(L.shape[0]):
        bi = L[i]
        for sgn in (-1.0, 1.0):
            cand = e + sgn * bi
            assert float(np.dot(cand, cand)) + 1e-12 >= e2, "Voronoi optimality violated!"


def main() -> None:
    parser = argparse.ArgumentParser(description="Standalone CPU verifier for lattice-quantizer-records.")
    parser.add_argument("--samples", type=int, default=64, help="Exact CPU CVP samples per dimension (default: 64)")
    parser.add_argument("--seed", type=int, default=20261210, help="PRNG seed for CPU CVP spot check")
    parser.add_argument("--check-sha256", action="store_true", help="Verify SHA256SUMS.txt integrity")
    parser.add_argument("--skip-algebraic", action="store_true", help="Skip Leech Lambda_24 regeneration check")
    args = parser.parse_args()

    if args.check_sha256:
        verify_sha256sums(REPO_ROOT)

    canon_path = REPO_ROOT / "data" / "canonical_records_n17_23.json"
    data = json.loads(canon_path.read_text(encoding="utf-8"))
    records = data["records"]
    assert len(records) == 7, f"Expected 7 records (n=17..23), got {len(records)}"

    # 1. Exact SPLAG Table 6.1 Gram determinants + 196,560-vector Steiner/Schur minimal-shell dichotomy
    expected_dets = {16: 256, 17: 256, 18: 192, 19: 128, 20: 64, 21: 32, 22: 12, 23: 4}
    if not args.skip_algebraic:
        for d, exp_det in expected_dets.items():
            Bp = gen_laminated_from_leech(d, dual=False)
            gdet = round(float(np.linalg.det(Bp @ Bp.T)))
            assert gdet == exp_det, f"SPLAG Table 6.1 Gram det mismatch at n={d}: {gdet} != {exp_det}"
        print("[Algebraic] Verified Leech Lambda_24 and primal Lambda_16..23 SPLAG Table 6.1 Gram dets.")
        shell = verify_minimal_shell_dichotomy()
        print(
            f"[Steiner/Schur] Verified {shell['leech_minimal_vectors_verified']:,} Leech minimal vectors: "
            f"(n-16)+16 eigensplits at n=17,18,19 and scalar 2-designs at n=20..23 "
            f"({shell['n20_tetrad_golay_sign_flips']} D_4-tetrad sign flips separating "
            f"{shell['n20_separated_coordinates']}/20 coords)."
        )

    # 2. CPU exact CVP calibration on E8 (analytical G(E8) = 929/12960)
    rng = np.random.default_rng(args.seed)
    L_e8 = prepare_dual_lll_lower(gen_E8())
    n_e8 = max(256, args.samples * 4)
    e8_d2 = []
    for _ in range(n_e8):
        z = rng.random(8)
        d2, babai_d2, e, _ = cpu_cvp_babai_exact(L_e8, z)
        assert d2 <= babai_d2 + 1e-12
        verify_cvp_voronoi_optimality(L_e8, e)
        e8_d2.append(d2)
    e8_arr = np.array(e8_d2, dtype=np.float64)
    e8_G = float(np.mean(e8_arr)) / 8.0
    e8_sig = float(np.std(e8_arr, ddof=1) / math.sqrt(n_e8)) / 8.0
    e8_exact = 929.0 / 12960.0
    e8_z = (e8_G - e8_exact) / e8_sig
    assert abs(e8_z) < 4.5, f"E8 CPU calibration failed: G={e8_G:.6f} vs {e8_exact:.6f} (z={e8_z:+.2f})"
    print(f"[CPU E8] N={n_e8} | G_cpu={e8_G:.6f} +/- {e8_sig:.2e} vs exact {e8_exact:.6f} (z={e8_z:+.2f})")

    # 3. Verify all 7 canonical n=17..23 matrices + independent CPU exact CVP
    for rec in records:
        n = int(rec["n"])
        npy_p = REPO_ROOT / rec["files"]["npy"]
        csv_p = REPO_ROOT / rec["files"]["csv"]
        txt_p = REPO_ROOT / rec["files"]["txt"]

        L_npy = np.load(npy_p)
        L_csv = load_csv_matrix(csv_p)
        L_txt = load_txt_matrix(txt_p)
        assert L_npy.shape == (n, n)
        assert np.max(np.abs(L_npy - L_csv)) <= 1e-15, f"n={n} .npy vs .csv mismatch"
        assert np.max(np.abs(L_npy - L_txt)) <= 1e-15, f"n={n} .npy vs .txt mismatch"

        max_triu = float(np.max(np.abs(np.triu(L_npy, k=1))))
        assert max_triu == 0.0, f"n={n} non-zero upper triangle: {max_triu}"
        assert float(np.min(np.diag(L_npy))) > 0.0, f"n={n} non-positive diagonal"
        vol = float(np.prod(np.diag(L_npy)))
        assert abs(vol - 1.0) < 1e-13, f"n={n} non-unit covolume: {vol}"
        for i in range(1, n):
            for j in range(i):
                assert abs(L_npy[i, j]) <= 0.5001 * L_npy[j, j], f"n={n} not size-reduced at ({i},{j})"
        cond = float(np.linalg.cond(L_npy @ L_npy.T))
        assert abs(cond - float(rec["gram_cond"])) / cond < 1e-9, f"n={n} gram_cond drift"

        # Algebraic reconstruction / SNF invariant verification for ALL 7 dimensions
        if not args.skip_algebraic:
            exp_det = expected_dets[n]
            Bp = gen_laminated_from_leech(n, dual=False)
            exp_snf = smith_normal_form_diag(np.round(Bp @ Bp.T).astype(np.int64))
            if rec.get("s_star") is not None:
                verify_parametric_algebraic_reconstruction(
                    L_npy, n, float(rec["s_star"]), rec["octad_subspace_basis"], exp_det, exp_snf
                )
            else:
                verify_rigid_dual_gram_invariants(L_npy, n, exp_det, exp_snf)

        # Independent CPU exact Schnorr-Euchner CVP samples
        d2s = []
        for _ in range(args.samples):
            z = rng.random(n)
            d2, babai_d2, e, _ = cpu_cvp_babai_exact(L_npy, z)
            assert d2 <= babai_d2 + 1e-12
            verify_cvp_voronoi_optimality(L_npy, e)
            d2s.append(d2)
        arr = np.array(d2s, dtype=np.float64)
        g_cpu = float(np.mean(arr)) / n
        sig_cpu = float(np.std(arr, ddof=1) / math.sqrt(args.samples)) / n
        g_ref = float(rec["G_hat"])
        z_cpu = (g_cpu - g_ref) / math.hypot(sig_cpu, float(rec["sigma_1"]))
        assert abs(z_cpu) < 4.5, f"n={n} CPU CVP mismatch: G_cpu={g_cpu:.6f} vs {g_ref:.6f} (z={z_cpu:+.2f})"
        print(
            f"[n={n}] {rec['canonical_name']:38s} | covol=1{vol - 1:+.1e} | cond={cond:7.1f} | "
            f"CPU({args.samples}) G={g_cpu:.5f}+/-{sig_cpu:.1e} vs GPU G={g_ref:.6f} (z={z_cpu:+.2f}) | PASS"
        )

    print("\nALL CHECKS PASSED: 7/7 canonical n=17..23 lattice quantizers verified.")


if __name__ == "__main__":
    main()
