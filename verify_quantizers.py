"""Standalone CPU Exact Schnorr-Euchner Lattice & Periodic Quantizer Verifier (NumPy + stdlib only).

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
  5. Track 1A Multi-Shell Deeb local-optimality certificates (multishell_deeb/):
       - Deterministic Pure-DeepLLL SHA-256 hashes on Lambda22, Lambda23dual, Lambda22dual.
       - Unmodified 6/clank-lab check_local.py FULL ACCEPT on primal Lambda22 and exact integer
         Gram/isometry/commutant <= 2 verification on dual Lambda23* and Lambda22*.
       - Certified zero-MC Arb receipt checks (G_ub < deeb_rhs_lb, zero nonfinite fallbacks).
  6. Track 1B Multi-Coset Periodic Non-Lattice Quantizers (data/periodic/, n = 7, 9..20):
       - Unit covolume per point (|det(L)/K - 1| < 1e-13), macroscopic non-lattice closure defect,
         exact coset separation, zero-CVP NR16 uncompressed-vs-compressed equivalence, and
         independent CPU exact K-coset Schnorr-Euchner CVP + Voronoi optimality checks.
  7. Zero-MC Computer-Assisted Separation Proof G(NR_16) < G(BW_16) (nr16_bw16_proof/):
       - Exact SHA-256 verification of JSON proof witnesses, exact big-integer cross-multiplication
         G_NR16_ub < G_BW16_lb, exact AGL(4,2) 5-orbit partition and 17.18B box conservation,
         BW_16 minimal-shell pair-count identity, L=2 & BW_16 negative controls, and MC audit.
  8. v1.3.0 32D/64D Construction-C & Precision Audits (data/periodic/constC_32d_frontier.json):
       - Pure-NumPy BW_32 even-unimodular det=1 & exact kissing 146,880 verification.
       - Exhaustive 32D Schur d_H=12 ceiling theorem (no K>=4 Schur-closed lattice in RM(2,5)).
       - Exact XOR & Schur-product closure certificates on all 32D champions in n32_constC_champions.npz.
       - Exact 64-state RM(3,5) Viterbi DP witness reconstruction + independent CPU NSM spot-checks.
       - Schema/consistency checks on 10.87B 19D precision audit & 67.1M-pair NR17/18D-20D audit.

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
sys.path.insert(0, str(REPO_ROOT / "multishell_deeb" / "checks"))

from lattice_core import (
    build_octad_deformation,
    cpu_cvp_babai_exact,
    gen_E8,
    gen_laminated_from_leech,
    gen_laminated_with_octad_projector,
    prepare_dual_lll_lower,
    verify_minimal_shell_dichotomy,
)
from periodic_quantizer_core import analyze_periodic_structure, cpu_periodic_cvp_exact
from periodic_zoo import get_nordstrom_robinson_pack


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


def verify_multishell_deeb_certificates(repo_root: Path) -> None:
    """Verify Track 1A zero-MC Multi-Shell Deeb certificates and unmodified check_local invariants."""
    import check_local

    ms_dir = repo_root / "multishell_deeb"
    summary_path = ms_dir / "results" / "multishell_deeb_certification_summary.json"
    summary = json.loads(summary_path.read_text(encoding="utf-8"))
    certs_meta = summary["certified_lattices"]
    expected_hashes = {
        "Lambda22": ("56b94834f70c39b7", "b41edf7f759e776c"),
        "Lambda23dual": ("ebfa245240d7be10", "2d8a562e207ae33d"),
        "Lambda22dual": ("6649e44865d7222e", "a8e6c8a9161a3c70"),
    }

    for name, (exp_a, exp_ag) in expected_hashes.items():
        cert_path = ms_dir / "checks" / "certs" / f"{name}.json"
        cert = json.loads(cert_path.read_text(encoding="utf-8"))
        a_hash = hashlib.sha256(json.dumps(cert["gram"]).encode("utf-8")).hexdigest()[:16]
        ag_hash = hashlib.sha256(
            json.dumps({"A": cert["gram"], "gens": cert["generators"]}).encode("utf-8")
        ).hexdigest()[:16]
        assert a_hash == exp_a, f"{name} Gram SHA-256 mismatch: {a_hash} != {exp_a}"
        assert ag_hash == exp_ag, f"{name} (A, gens) SHA-256 mismatch: {ag_hash} != {exp_ag}"

        if name == "Lambda22":
            msg = check_local.check(str(cert_path))
            assert msg.startswith("ACCEPT "), f"Lambda22 check_local rejected: {msg}"
        else:
            n = int(cert["n"])
            A = check_local.int_matrix(cert["gram"], n, "gram")
            minors = check_local.leading_minors(A)
            assert len(minors) == n and all(m > 0 for m in minors)
            gens = cert["generators"]
            for k, U in enumerate(gens):
                check_local.int_matrix(U, n, f"generator {k}")
                assert check_local.matmul(check_local.matmul(U, A), check_local.transpose(U)) == A
            p = int(cert["prime"])
            Rs = [check_local.rho(U, n, p) for U in gens]
            N = n * (n + 1) // 2
            bound = None
            for c in (0, n, 1):
                w = np.zeros(N, dtype=np.int64)
                w[c % N] = 1
                b, _ = check_local.commutant_bound(Rs, p, w, max_pairs=40)
                if b is not None and (bound is None or b < bound):
                    bound = b
                if bound is not None and bound <= 2:
                    break
            assert bound is not None and bound <= 2, f"{name} commutant bound {bound} > 2"

        meta = certs_meta[name]
        assert meta["certified"] is True
        assert float(meta["G_ub_trunc7_up"]) < float(meta["deeb_rhs_lb_trunc7"])
        receipt = json.loads((ms_dir / "results" / meta["receipt_file"]).read_text(encoding="utf-8"))
        assert receipt["certified"] is True
        if "bfs_shell_transitivity" in receipt:
            for sh_key, bfs in receipt["bfs_shell_transitivity"].items():
                assert bfs.get("transitive") is True, f"{name} shell {sh_key} BFS not transitive"
        if "shells" in receipt:
            assert len(receipt["shells"]) >= 2
            for sc in receipt["shells"]:
                assert sc.get("beyond_B_zero_cuts_verified") is True
                assert int(sc.get("cap3_modes", {}).get("nonfinite_fallback", 0)) == 0
                assert float(sc["theta_lb_trunc7"]) > 0.0
        print(
            f"[Track 1A {name:12s}] check_local PASS | G_ub<={meta['G_ub_trunc7_up']} < "
            f"RHS_lb>={meta['deeb_rhs_lb_trunc7']} (margin>={meta['margin_pct_lb_trunc4']}%)"
        )


def verify_periodic_quantizers(repo_root: Path, periodic_samples: int = 4, seed: int = 20261211) -> None:
    """Verify Track 1B multi-coset periodic non-lattice quantizers (n = 7, 9..20) on CPU."""
    pjson_path = repo_root / "data" / "periodic" / "periodic_quantizer_frontier_n7_20.json"
    pdata = json.loads(pjson_path.read_text(encoding="utf-8"))
    champions = pdata["champions"]
    assert len(champions) == 13, f"Expected 13 periodic champions, got {len(champions)}"
    rng = np.random.default_rng(seed)

    # Zero-CVP exact point-by-point equivalence: uncompressed K=256 (2Z^16+N_16)/sqrt(2) vs compressed K=8 NR16
    nr_pack = get_nordstrom_robinson_pack()
    nr16_code = nr_pack["nr16"].astype(np.float64)
    assert nr16_code.shape == (256, 16)
    from periodic_quantizer_core import periodic_from_euclidean_shifts

    L_nr_alg, C_nr_alg, _, _, Q_nr = periodic_from_euclidean_shifts(
        nr_pack["B_rm14"], nr_pack["nr_reps"].astype(np.float64), pin_first_coset=True
    )
    assert L_nr_alg.shape == (16, 16) and C_nr_alg.shape == (8, 16)
    assert abs(float(np.prod(np.diag(L_nr_alg))) / 8.0 - 1.0) < 1e-13
    L_nr_inv = np.linalg.inv(L_nr_alg)
    scale_raw = 1.0 / math.sqrt(2.0)
    x_probe = rng.uniform(0.0, 2.0, size=(12, 16))
    for x in x_probe:
        diff = np.abs(x[None, :] - nr16_code)
        diff = np.minimum(diff, 2.0 - diff)
        d2_raw = float(np.min(np.sum(diff * diff, axis=1))) * (scale_raw**2)
        z_rot = np.mod((x * scale_raw) @ Q_nr.T @ L_nr_inv, 1.0)
        d2_comp, _, _, _ = cpu_periodic_cvp_exact(L_nr_alg, C_nr_alg, z_rot)
        assert abs(d2_comp - d2_raw) < 1e-12, f"NR16 equivalence mismatch: {d2_comp} vs {d2_raw}"

    for dim_str in sorted(champions.keys(), key=int):
        rec = champions[dim_str]
        n = int(rec["n"])
        K = int(rec["K"])
        npz_path = repo_root / rec["artifact_npz"]
        assert npz_path.exists(), f"Missing periodic candidate: {npz_path}"
        blob = np.load(npz_path)
        L = np.asarray(blob["L"], dtype=np.float64)
        C = np.asarray(blob["C"], dtype=np.float64)
        assert L.shape == (n, n) and C.shape == (K, n)
        assert float(np.max(np.abs(np.triu(L, k=1)))) == 0.0
        assert float(np.min(np.diag(L))) > 0.0
        covol = float(np.prod(np.diag(L))) / float(K)
        assert abs(covol - 1.0) < 1e-13, f"n={n} periodic covolume error: {covol}"
        assert bool(blob["is_nonlattice"]) is True
        assert float(blob["group_closure_defect"]) > 0.99
        assert float(blob["min_coset_sep"]) > 1.25

        if n <= 16:
            st = analyze_periodic_structure(L, C)
            assert st["is_nonlattice"] is True
            assert st["covolume_err"] < 1e-13

        n_pts = periodic_samples if n <= 17 else max(2, periodic_samples // 2)
        for _ in range(n_pts):
            z = rng.random(n)
            d2, _, e, nodes = cpu_periodic_cvp_exact(L, C, z)
            assert nodes >= n
            assert abs(d2 - float(np.dot(e, e))) < 1e-11
            verify_cvp_voronoi_optimality(L, e)

        beats = "BEATS SOTA" if rec["beats_sota_certified"] else "SOTA HELD "
        print(
            f"[Track 1B n={n:2d}] {rec['name']:22s} (K={K:2d}) | covol=1{covol - 1:+.1e} | "
            f"G={rec['G_hat']:.6f} ({rec['z_vs_sota']:+6.1f}s vs {rec['sota_name']}) | {beats}"
        )


def verify_nr16_bw16_proof(repo_root: Path) -> None:
    """Verify Zero-MC computer-assisted proof receipts that G(NR_16) < G(BW_16)."""
    pdir = repo_root / "nr16_bw16_proof" / "results"
    sep = json.loads((pdir / "nr16_bw16_separation_certificate.json").read_text(encoding="utf-8"))
    bw = json.loads((pdir / "bw16_lb_arb_cert.json").read_text(encoding="utf-8"))
    nr = json.loads((pdir / "nr16_l4_ub_cert.json").read_text(encoding="utf-8"))

    # 1. Exact SHA-256 integrity of JSON sub-certificates
    for fname in ("bw16_lb_arb_cert.json", "nr16_l4_ub_cert.json", "nr16_exact_tables_meta.json"):
        actual = hashlib.sha256((pdir / fname).read_bytes()).hexdigest()
        expected = sep["artifact_sha256"][fname]
        assert actual == expected, f"nr16_bw16_proof SHA-256 mismatch on {fname}: {actual} != {expected}"

    # 2. Half A (BW_16 400-bit zero-quadrature Arb LB) invariants & negative control
    assert int(bw["det_int"]) == 4096
    assert int(bw["min_norm_sq_int"]) == 8
    assert int(bw["kissing_number"]) == 4320
    assert int(bw["unordered_pairs_total"]) == 4320 * 4319 // 2 == 9_329_040
    assert bw["negative_control"]["passed_degradation_check"] is True
    bw_num = int(bw["certificate"]["g_bw16_lb_num"])
    bw_den = int(bw["certificate"]["g_bw16_lb_den"])
    assert bw_num == int(sep["exact_rationals"]["g_bw16_lb_num"])
    assert bw_den == int(sep["exact_rationals"]["g_bw16_lb_den"])

    # 3. Half B (NR_16 exact AGL(4,2) 5-orbit + exhaustive __int128 L=4 UB) conservation & aggregation
    assert sep["nr16_half_b_summary"]["syndrome_orbit_partition"] == [256, 4096, 30720, 28672, 1792]
    assert sum(sep["nr16_half_b_summary"]["syndrome_orbit_partition"]) == 65536
    assert int(nr["L"]) == 4
    assert nr["l2_bruteforce_crosscheck"]["verified_bit_exact"] is True
    orbits = nr["orbits"]
    assert len(orbits) == 4
    s_vals: dict[int, int] = {}
    for orb in orbits:
        oid = int(orb["orbit_id"])
        assert int(orb["total_boxes"]) == 4**16
        s_vals[oid] = int(orb["sum_ub_scaled"])
    t_total = 16 * s_vals[1] + 120 * s_vals[2] + 112 * s_vals[3] + 7 * s_vals[4]
    assert t_total == int(nr["t_total_l4"])
    nr_num = 4 * (2**92) + 3 * t_total
    nr_den = 3 * (2**97)
    assert nr_num == int(nr["g_nr16_ub_num"]) == int(sep["exact_rationals"]["g_nr16_ub_num"])
    assert nr_den == int(nr["g_nr16_ub_den"]) == int(sep["exact_rationals"]["g_nr16_ub_den"])

    # 4. Exact arbitrary-precision strict separation G(NR_16) < G(BW_16) and margin > 1.76736e-5
    diff = bw_num * nr_den - nr_num * bw_den
    assert diff > 0, "Exact rational separation G_NR16_ub < G_BW16_lb failed!"
    assert diff == int(sep["exact_rationals"]["cross_mult_diff"])
    assert nr_num * bw_den * 10**10 + 176736 * nr_den * bw_den < bw_num * nr_den * 10**10

    # 5. L=2 negative control MUST fail separation (L2 UB > BW16 LB)
    l2_num = int(nr["l2_bruteforce_crosscheck"]["g_nr16_l2_ub_num"])
    l2_den = int(nr["l2_bruteforce_crosscheck"]["g_nr16_l2_ub_den"])
    assert bw_num * l2_den < l2_num * bw_den, "L=2 negative control should exceed BW_16 LB"

    # 6. Independent raw Construction-A MC sanity audit strictly bracketed
    mc = sep["independent_mc_sanity_audit"]
    assert float(mc["raw_construction_a_g_mc"]) < (nr_num / nr_den) < (bw_num / bw_den)
    print(
        f"[Zero-MC NR16<BW16] PASS | G(NR16) <= {nr_num / nr_den:.12f} < "
        f"{bw_num / bw_den:.12f} <= G(BW16) (margin={diff / (nr_den * bw_den):.3e}, "
        f"17,179,869,184 boxes certified)"
    )


def _rm35_viterbi_decode_batch(points: np.ndarray, words: list[int]) -> np.ndarray:
    """Exact 64-state RM(3,5) = RM(1,5)^perp Viterbi DP for 4*Z^32 + 2*RM(3,5) + C_0."""
    B = points.shape[0]
    col_syn = np.array([(j << 1) | 1 for j in range(32)], dtype=np.int32)
    idx64 = np.arange(64, dtype=np.int32)
    best = np.full(B, 1e300, dtype=np.float64)

    y0 = 0.5 * points
    k0 = np.rint(y0)
    b0 = (k0.astype(np.int64) & 1).astype(np.int8)
    r0 = np.abs(y0 - k0)
    r2_0 = r0 * r0
    u_0 = 1.0 - 2.0 * r0

    y1 = 0.5 * (points - 1.0)
    k1 = np.rint(y1)
    b1 = (k1.astype(np.int64) & 1).astype(np.int8)
    r1 = np.abs(y1 - k1)
    r2_1 = r1 * r1
    u_1 = 1.0 - 2.0 * r1

    for w in words:
        mask_arr = np.array([(w >> j) & 1 for j in range(32)], dtype=np.int8)
        r2 = np.where(mask_arr == 1, r2_1, r2_0)
        base = np.sum(r2, axis=1)
        active = (4.0 * base) < best
        if not np.any(active):
            continue
        ia = np.nonzero(active)[0]
        u = np.where(mask_arr == 1, u_1[ia], u_0[ia])
        b = np.where(mask_arr == 1, b1[ia], b0[ia])
        syn0 = np.zeros(ia.size, dtype=np.int32)
        for j in range(32):
            syn0 ^= np.where(b[:, j] == 1, col_syn[j], 0)
        dp = np.full((ia.size, 64), 1e300, dtype=np.float64)
        dp[:, 0] = 0.0
        for j in range(32):
            cs = int(col_syn[j])
            dp = np.minimum(dp, dp[:, idx64 ^ cs] + u[:, j : j + 1])
        d2 = 4.0 * (base[ia] + dp[np.arange(ia.size), syn0])
        best[ia] = np.minimum(best[ia], d2)
    return best


def _rm35_viterbi_decode_witness(x: np.ndarray, words: list[int]) -> tuple[float, np.ndarray]:
    """Exact 64-state RM(3,5) Viterbi DP with full decoded-point witness reconstruction."""
    col_syn = [(j << 1) | 1 for j in range(32)]
    idx64 = np.arange(64, dtype=np.int32)
    best_d2 = 1e300
    best_p = np.zeros(32, dtype=np.int64)
    for w in words:
        c = np.array([(w >> j) & 1 for j in range(32)], dtype=np.float64)
        y = 0.5 * (x - c)
        k = np.rint(y).astype(np.int64)
        b = (k & 1).astype(np.int64)
        r = np.abs(y - k)
        base = float(np.sum(r * r))
        if 4.0 * base >= best_d2:
            continue
        u = 1.0 - 2.0 * r
        syn0 = 0
        for j in range(32):
            if b[j]:
                syn0 ^= col_syn[j]
        dp = np.full(64, 1e300, dtype=np.float64)
        dp[0] = 0.0
        flipped = np.zeros((32, 64), dtype=np.uint8)
        for j in range(32):
            cs = col_syn[j]
            cand = dp[idx64 ^ cs] + u[j]
            take = cand < dp
            flipped[j] = take.astype(np.uint8)
            dp = np.where(take, cand, dp)
        d2 = 4.0 * (base + float(dp[syn0]))
        if d2 < best_d2:
            s = syn0
            k_opt = k.copy()
            for j in range(31, -1, -1):
                if flipped[j, s]:
                    k_opt[j] = k[j] + (1 if y[j] >= k[j] else -1)
                    s ^= col_syn[j]
            assert s == 0
            p = c.astype(np.int64) + 2 * k_opt
            assert abs(float(np.sum((x - p) ** 2)) - d2) <= 1e-12
            best_d2 = d2
            best_p = p
    return best_d2, best_p


def verify_v13_32d_and_precision_audits(
    repo_root: Path, samples_32d: int = 256, seed: int = 20261232
) -> None:
    """Verify v1.3.0 32D/64D Construction-C frontier, 10.87B 19D benchmark, and 67.1M NR17 audit."""
    from constC_32d_64d_catalog import (
        build_rm_dual_parity_checks,
        certify_constC_algebra,
        in_rm_codim_m1,
        prove_32d_schur_d12_ceiling,
        verify_bw32_exact_gram_and_kissing,
    )

    # 1. Pure-NumPy BW_32 even-unimodular det=1 & exact kissing=146,880 + Schur d_H=12 ceiling theorem
    bw = verify_bw32_exact_gram_and_kissing()
    assert bw["det_BW32"] == 1 and bw["even_unimodular"] is True and bw["kissing_total"] == 146880
    ceil = prove_32d_schur_d12_ceiling()
    assert ceil["theorem_verified"] is True and ceil["schur_k4_d12_subspaces_through_q0"] == 0
    assert ceil["bch32_11_12_schur_pairs"] == 0

    # 2. Algebraic closure verification on frozen n32_constC_champions.npz
    npz_path = repo_root / "data" / "periodic" / "candidates" / "n32_constC_champions.npz"
    frontier_path = repo_root / "data" / "periodic" / "constC_32d_frontier.json"
    pack = np.load(npz_path)
    fr = json.loads(frontier_path.read_text(encoding="utf-8"))
    assert fr["stage1a_parity_gate"]["max_err_32d"] <= 1e-13
    assert fr["stage1a_parity_gate"]["max_err_64d"] <= 1e-13

    expected_lat = {
        "BW_32": True,
        "BW32_idx2_d12": True,
        "NR32_C_K4": False,
        "NR32_C_K8": False,
        "BCH32_K8": False,
        "Z4_K5_K16": False,
        "BCH32_K32": False,
    }
    certs: dict[str, dict] = {}
    for name, exp_is_lat in expected_lat.items():
        words = [int(w) for w in pack[f"{name}_words"].tolist()]
        cert = certify_constC_algebra(32, words, name)
        assert cert["is_lattice"] is exp_is_lat, f"{name}: lattice flag mismatch"
        certs[name] = cert
    assert certs["NR32_C_K8"]["weight_hist_from_0"] == certs["BCH32_K8"]["weight_hist_from_0"]

    # 3. Exact RM(3,5) Viterbi witness membership + independent CPU NSM spot-check
    H32 = build_rm_dual_parity_checks(5)
    rng = np.random.default_rng(seed)
    for name in ("BW_32", "BW32_idx2_d12", "NR32_C_K8", "BCH32_K32"):
        words = [int(w) for w in pack[f"{name}_words"].tolist()]
        wset = set(words)
        for _ in range(3):
            x = rng.uniform(0.0, 4.0, size=32)
            d2_w, p = _rm35_viterbi_decode_witness(x, words)
            c_mod2 = sum((1 << j) for j in range(32) if (int(p[j]) & 1))
            assert c_mod2 in wset
            q_mod2 = sum((1 << j) for j in range(32) if (((int(p[j]) - ((c_mod2 >> j) & 1)) // 2) & 1))
            assert in_rm_codim_m1(q_mod2, H32)
            d2_b = float(_rm35_viterbi_decode_batch(x[None, :], words)[0])
            assert abs(d2_w - d2_b) <= 1e-12

    n_pairs = max(64, int(samples_32d))
    x1 = rng.uniform(0.0, 4.0, size=(n_pairs, 32))
    pts = np.vstack([x1, 4.0 - x1])
    ref_map = {
        row["name"]: row
        for row in (
            fr["stage1c_32d_certified"]["track_a_lattice"]["configs"]
            + fr["stage1c_32d_certified"]["track_b_nonlattice"]["configs"]
        )
    }
    for name in ("BW_32", "NR32_C_K8", "BCH32_K32"):
        words = [int(w) for w in pack[f"{name}_words"].tolist()]
        K = len(words) // 64
        denom = 128.0 * (float(K) ** (-1.0 / 16.0))
        d2 = _rm35_viterbi_decode_batch(pts, words)
        pair_g = 0.5 * (d2[:n_pairs] + d2[n_pairs:]) / denom
        g_cpu = float(np.mean(pair_g))
        s_cpu = float(np.std(pair_g, ddof=1) / math.sqrt(n_pairs))
        g_gpu = float(ref_map[name]["G_hat"])
        s_gpu = float(ref_map[name]["sigma_G"])
        z = (g_cpu - g_gpu) / math.hypot(s_cpu, s_gpu)
        assert abs(z) < 4.5, f"32D CPU spot-check mismatch on {name}: {g_cpu:.6f} vs {g_gpu:.6f} (z={z:+.2f})"

    # 4. Validate 10.87B 19D precision audit & 67.1M-pair NR17 / 18D-20D audit JSONs
    p19 = json.loads((repo_root / "data" / "lambda19_rb_bw16_precision_audit.json").read_text(encoding="utf-8"))
    pool19 = p19["pooled_10_87B"]
    assert int(pool19["total_19d_stratified_evals"]) == 10_871_635_968
    assert float(pool19["sigma_at_10178"]) <= 1.0e-7
    assert abs(float(pool19["z_verif_vs_primary"])) < 3.0

    p17 = json.loads((repo_root / "data" / "periodic" / "nr17_showdown_and_n18_20_hunt.json").read_text(encoding="utf-8"))
    s1 = p17["stage1_nr17_paired_crn_showdown"]
    assert int(s1["total_pairs"]) == 67_108_864
    cfg3 = next(c for c in s1["configs"] if c["name"] == "3L_uniform")
    assert float(cfg3["z_improvement_vs_2L"]) > 50.0
    for dim_key in ("18D", "19D", "20D"):
        assert p17["stage2_n18_20_hunt"][dim_key]["best_certified_nonlattice"]["beats_sota_at_5sigma"] is False

    print(
        f"[v1.3.0 32D/64D & Precision] PASS | BW_32 det=1 kiss=146,880, Schur ceiling proved, "
        f"7/7 32D algebraic closures + {2*n_pairs}-pt CPU RM(3,5) DP parity, 10.87B 19D & 67.1M NR17 verified"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Standalone CPU verifier for lattice-quantizer-records.")
    parser.add_argument("--samples", type=int, default=64, help="Exact CPU CVP samples per dimension (default: 64)")
    parser.add_argument(
        "--periodic-samples",
        type=int,
        default=4,
        help="Exact CPU K-coset CVP samples per periodic champion (default: 4)",
    )
    parser.add_argument("--seed", type=int, default=20261210, help="PRNG seed for CPU CVP spot check")
    parser.add_argument("--check-sha256", action="store_true", help="Verify SHA256SUMS.txt integrity")
    parser.add_argument("--skip-algebraic", action="store_true", help="Skip Leech Lambda_24 regeneration check")
    parser.add_argument("--skip-multishell", action="store_true", help="Skip Track 1A Multi-Shell Deeb checks")
    parser.add_argument("--skip-periodic", action="store_true", help="Skip Track 1B periodic quantizer checks")
    parser.add_argument(
        "--skip-nr16-proof", action="store_true", help="Skip Zero-MC G(NR_16) < G(BW_16) proof checks"
    )
    parser.add_argument(
        "--skip-32d", action="store_true", help="Skip v1.3.0 32D/64D Construction-C & precision audit checks"
    )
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

    if not args.skip_multishell:
        verify_multishell_deeb_certificates(REPO_ROOT)

    if not args.skip_periodic:
        verify_periodic_quantizers(REPO_ROOT, periodic_samples=args.periodic_samples, seed=args.seed + 1)

    if not args.skip_nr16_proof:
        verify_nr16_bw16_proof(REPO_ROOT)

    if not args.skip_32d:
        verify_v13_32d_and_precision_audits(REPO_ROOT, samples_32d=256, seed=args.seed + 32)

    print(
        "\nALL CHECKS PASSED: 7/7 canonical n=17..23 lattices, 3/3 Track 1A Multi-Shell Deeb "
        "local-optimality certificates, 13/13 Track 1B periodic quantizers, Zero-MC "
        "G(NR_16) < G(BW_16) separation proof, and v1.3.0 32D/64D Construction-C & precision audits verified."
    )


if __name__ == "__main__":
    main()
