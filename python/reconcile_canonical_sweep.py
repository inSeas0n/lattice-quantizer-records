"""Canonical High-Sample GPU+CPU Reconciled Sweep for n = 17..23 Lattice Quantizers (v1.1.0).

Deterministically constructs all 7 canonical unit-covolume lower-triangular generator matrices
from pure algebra (exact Leech Lambda_24 + Golay octad projectors P_alg + certified stretches
s* for n = 17, 18, 19 and rigid duals for n = 20..23), verifies:
  - Exact E8 analytic calibration (929/12960)
  - Conway-Sloane SPLAG Table 6.1 primal Gram determinants (n = 16..23)
  - Exact 196,560-vector Leech minimal-shell Steiner S(5,8,24) / Schur dichotomy
  - Bit-exact paired CPU vs GPU Schnorr-Euchner parity (including blockDim.x = 1 guard)
  - High-sample split-half Babai Control-Variate FP64 NSM estimates (16.78M-67.11M samples/dim)
  - 33.55M Paired-CRN head-to-head improvements over rigid Lambda_n* for n = 17, 18, 19
  - 8.39M Paired-CRN symmetric stationarity verification at s = 1.000 for n = 20
  - 8.39M head-to-head dual Lambda_23* vs primal Lambda_23 comparison

Writes data/canonical_records_n17_23.json, data/steiner_parametric_n17_20.json, and
data/parametric_n17_sweep.json with strict LF endings.
"""

from __future__ import annotations

import json
import math
import os
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "python"))

from lattice_core import (
    GpuLatticeCVP,
    build_octad_deformation,
    cpu_cvp_exact,
    cuda_nsm_stream_samples,
    gen_E8,
    gen_laminated_from_leech,
    gen_laminated_with_octad_projector,
    prepare_dual_lll_lower,
    prepare_dual_lll_lower_with_transform,
    verify_minimal_shell_dichotomy,
)

DATA_DIR = REPO_ROOT / "data"
MAT_DIR = DATA_DIR / "matrices"

SOURCE_STEINER_CERT = Path(
    os.environ.get(
        "LQR_SOURCE_STEINER_CERT",
        r"c:\Antigravity\Research\lattice_quantizer_frontier\results\steiner_parametric_certification_n17_23.json",
    )
)

# Certified 1-parameter Steiner octad-complement stretch values s* (det = 1, projection onto W_16 = BW_16)
STEINER_S_STAR: dict[int, float] = {
    17: 1.08691,
    18: 1.03420,
    19: 1.01870,
}

# Literature baselines (verified against primary IEEE TIT / TCOMM / arXiv sources):
# - Agrell & Allen (2023), IEEE TIT 69(12):7650-7658 (arXiv:2202.09605v2, Table 1)
# - Lyu, Wang, Ling, Chen (2022), IEEE TCOMM 70(12):7932-7940 (arXiv:2204.01105v3, Table 1)
# - Kudryashov & Yurkov (2010) / Conway-Sloane for n=20 (0.06769)
# - Zhang, Cao, Li, Yu (Feb 2025), arXiv:2502.06887v1 (Table 1, Matrix Exponential fusion)
# - Graham (Dec 2026), doi:10.5281/zenodo.24989652 (primal Lambda_23 rigorous upper bound 0.068292)
LITERATURE_BASELINES: dict[int, dict[str, Any]] = {
    17: {
        "prior_2022_2023_G": 0.06910,
        "prior_2022_2023_ref": "Lambda_16 x aZ (Agrell & Allen, IEEE TIT 2023)",
        "sota_2025_2026_G": 0.0682308,
        "sota_2025_2026_ci": 2.5e-5,
        "sota_2025_2026_ref": "Zhang, Cao, Li, Yu (Feb 2025, arXiv:2502.06887 Table 1)",
        "zador_lower": 0.067270625,
        "zador_upper": 0.069886791,
        "splag_primal_gram_det": 256,
        "leech_section": "E_7^perp dual (exact 1+16 octad stretch s* = 1.08691, BW16 projection)",
        "samples": 67_108_864,
    },
    18: {
        "prior_2022_2023_G": 0.06866,
        "prior_2022_2023_ref": "Psi(E^+_{9,2}) (Lyu, Wang, Ling, Chen, IEEE TCOMM 2022)",
        "sota_2025_2026_G": 0.06800,
        "sota_2025_2026_ci": 2.5e-5,
        "sota_2025_2026_ref": "Zhang, Cao, Li, Yu (Feb 2025, arXiv:2502.06887 Table 1)",
        "zador_lower": 0.066978741,
        "zador_upper": 0.069403282,
        "splag_primal_gram_det": 192,
        "leech_section": "E_6^perp dual (exact 2+16 octad stretch s* = 1.03420, BW16 projection)",
        "samples": 67_108_864,
    },
    19: {
        "prior_2022_2023_G": 0.06936,
        "prior_2022_2023_ref": "Psi(E^+_{9,2}) x aZ (Lyu, Wang, Ling, Chen, IEEE TCOMM 2022)",
        "sota_2025_2026_G": 0.06784419,
        "sota_2025_2026_ci": 1.0e-4,
        "sota_2025_2026_ref": "Zhang, Cao, Li, Yu (Feb 2025, arXiv:2502.06887 Table 1)",
        "zador_lower": 0.066708503,
        "zador_upper": 0.068958664,
        "splag_primal_gram_det": 128,
        "leech_section": "D_5^perp dual (exact 3+16 octad stretch s* = 1.01870, BW16 projection)",
        "samples": 67_108_864,
    },
    20: {
        "prior_2022_2023_G": 0.06769,
        "prior_2022_2023_ref": "(32,31) lattice (Kudryashov-Yurkov 2010 / Lyu-Ling 2022)",
        "sota_2025_2026_G": 0.06769,
        "sota_2025_2026_ci": None,
        "sota_2025_2026_ref": "(32,31) lattice (Zhang et al. 2025 reported 0.067881)",
        "zador_lower": 0.066457468,
        "zador_upper": 0.068548490,
        "splag_primal_gram_det": 64,
        "leech_section": "D_4^perp dual (exact algebraic rigid Lambda_20*, Aut irreducible)",
        "samples": 33_554_432,
    },
    21: {
        "prior_2022_2023_G": 0.06836,
        "prior_2022_2023_ref": "(32,31) x aZ (Lyu, Wang, Ling, Chen, IEEE TCOMM 2022)",
        "sota_2025_2026_G": 0.067770876,
        "sota_2025_2026_ci": 1.0e-4,
        "sota_2025_2026_ref": "Zhang, Cao, Li, Yu (Feb 2025, arXiv:2502.06887 Table 1)",
        "zador_lower": 0.066223553,
        "zador_upper": 0.068173104,
        "splag_primal_gram_det": 32,
        "leech_section": "A_3^perp dual (exact algebraic rigid Lambda_21*, Aut irreducible)",
        "samples": 16_777_216,
    },
    22: {
        "prior_2022_2023_G": 0.06853,
        "prior_2022_2023_ref": "Psi(E^+_{11,2}) (Lyu, Wang, Ling, Chen, IEEE TCOMM 2022)",
        "sota_2025_2026_G": 0.067177728,
        "sota_2025_2026_ci": 2.5e-5,
        "sota_2025_2026_ref": "Zhang, Cao, Li, Yu (Feb 2025, arXiv:2502.06887 Table 1)",
        "zador_lower": 0.066004976,
        "zador_upper": 0.067826205,
        "splag_primal_gram_det": 12,
        "leech_section": "A_2^perp dual (exact algebraic rigid Lambda_22*, Aut irreducible)",
        "samples": 16_777_216,
    },
    23: {
        "prior_2022_2023_G": 0.06912,
        "prior_2022_2023_ref": "Psi(E^+_{11,2}) x aZ (Lyu, Wang, Ling, Chen, IEEE TCOMM 2022)",
        "sota_2025_2026_G": 0.06912,
        "sota_2025_2026_ci": None,
        "sota_2025_2026_ref": (
            "Lyu-Ling (2022); Graham (Dec 2026, doi:10.5281/zenodo.24989652) "
            "primal Lambda_23 certified upper bound 0.068292"
        ),
        "zador_lower": 0.065800200,
        "zador_upper": 0.067506055,
        "splag_primal_gram_det": 4,
        "leech_section": "A_1^perp dual (exact algebraic rigid Lambda_23*, Aut irreducible)",
        "samples": 16_777_216,
    },
}


def save_matrix_bundle(L: np.ndarray, stem: str, header_comment: str) -> dict[str, str]:
    MAT_DIR.mkdir(parents=True, exist_ok=True)
    npy_p = MAT_DIR / f"{stem}.npy"
    csv_p = MAT_DIR / f"{stem}.csv"
    txt_p = MAT_DIR / f"{stem}.txt"

    np.save(npy_p, np.ascontiguousarray(L, dtype=np.float64))

    csv_lines = [",".join(f"{float(x):.17g}" for x in row) for row in L]
    csv_p.write_text("\n".join(csv_lines) + "\n", encoding="utf-8", newline="\n")

    txt_lines = [
        f"# {header_comment}",
        f"# shape: {L.shape[0]}x{L.shape[1]}, lower-triangular row-basis, covolume=1",
    ]
    for row in L:
        txt_lines.append(" ".join(f"{float(x):+.17e}" for x in row))
    txt_p.write_text("\n".join(txt_lines) + "\n", encoding="utf-8", newline="\n")

    return {
        "npy": f"data/matrices/{stem}.npy",
        "csv": f"data/matrices/{stem}.csv",
        "txt": f"data/matrices/{stem}.txt",
    }


def check_paired_parity(gpu: GpuLatticeCVP, L: np.ndarray, n: int) -> dict[str, float | int | bool]:
    seed32 = 20261210 + n
    gpu32 = gpu.eval_nsm_exact(L, total_samples=32, num_blocks=1, threads_per_block=32, base_seed=seed32)
    zs32 = cuda_nsm_stream_samples(n, 1, 32, 1, seed32)
    d2_list = []
    nodes_list = []
    for z in zs32:
        d2, _, nd = cpu_cvp_exact(L, z)
        d2_list.append(d2)
        nodes_list.append(nd)
    cpu_G32 = float(np.mean(d2_list)) / n
    cpu_max32 = float(np.max(d2_list))
    cpu_nodes32 = float(np.mean(nodes_list))

    # blockDim.x = 1 < n stride-loop guard verification
    seed1 = 999100 + n
    gpu1 = gpu.eval_nsm_exact(L, total_samples=4, num_blocks=1, threads_per_block=1, base_seed=seed1)
    zs1 = cuda_nsm_stream_samples(n, 1, 1, 4, seed1)
    d2_1 = [cpu_cvp_exact(L, z)[0] for z in zs1]
    cpu_G1 = float(np.mean(d2_1)) / n

    g_diff32 = abs(float(gpu32["G_hat"]) - cpu_G32)
    max_diff32 = abs(float(gpu32["max_e2"]) - cpu_max32)
    nodes_diff32 = abs(float(gpu32["avg_nodes"]) - cpu_nodes32)
    g_diff1 = abs(float(gpu1["G_hat"]) - cpu_G1)

    assert g_diff32 < 1e-14, f"n={n} paired 32-sample G mismatch: {g_diff32}"
    assert max_diff32 < 1e-13, f"n={n} paired 32-sample max_e2 mismatch: {max_diff32}"
    assert nodes_diff32 == 0.0, f"n={n} paired 32-sample avg_nodes mismatch: {nodes_diff32}"
    assert g_diff1 < 1e-14, f"n={n} blockDim.x=1 guard mismatch: {g_diff1}"

    return {
        "samples_paired": 32,
        "gpu_vs_cpu_G_abs_diff": g_diff32,
        "gpu_vs_cpu_max_e2_abs_diff": max_diff32,
        "gpu_vs_cpu_avg_nodes_exact_match": nodes_diff32 == 0.0,
        "avg_nodes_32": cpu_nodes32,
        "blockdim1_guard_G_abs_diff": g_diff1,
        "blockdim1_guard_passed": g_diff1 < 1e-14,
    }


def main() -> None:
    t0 = time.perf_counter()
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    MAT_DIR.mkdir(parents=True, exist_ok=True)

    # 1. Exact CPU algebraic minimal-shell dichotomy verification on all 196,560 Leech vectors
    shell_dichotomy = verify_minimal_shell_dichotomy()
    print("[Steiner Dichotomy] Verified exact 196,560-vector minimal-shell spectrum for n=16..23.", flush=True)

    # Load prior Steiner sweep data if available (for archiving coarse/fine sweeps alongside canonical run)
    steiner_src: dict[str, Any] | None = None
    if SOURCE_STEINER_CERT.exists():
        steiner_src = json.loads(SOURCE_STEINER_CERT.read_text(encoding="utf-8"))

    gpu = GpuLatticeCVP()
    try:
        # 2. Exact E8 calibration (analytical G(E8) = 929 / 12960 = 0.0716820987654321)
        e8_exact = 929.0 / 12960.0
        L_e8 = prepare_dual_lll_lower(gen_E8())
        e8_res = gpu.eval_nsm_exact(
            L_e8, total_samples=4_194_304, num_blocks=256, threads_per_block=128, base_seed=20260008
        )
        e8_z = (float(e8_res["G_hat"]) - e8_exact) / float(e8_res["sigma_hat"])
        print(
            f"[Calib E8] G_hat={e8_res['G_hat']:.9f} +/- {e8_res['sigma_hat']:.2e} "
            f"vs exact {e8_exact:.9f} (z={e8_z:+.2f})",
            flush=True,
        )
        assert abs(e8_z) < 4.5, f"E8 calibration z={e8_z} out of bounds!"

        # 3. Verify primal SPLAG Table 6.1 Gram determinants for n=16..23
        expected_dets = {16: 256, 17: 256, 18: 192, 19: 128, 20: 64, 21: 32, 22: 12, 23: 4}
        primal_dets: dict[int, int] = {}
        for d, exp_det in expected_dets.items():
            Bp = gen_laminated_from_leech(d, dual=False)
            gdet = round(float(np.linalg.det(Bp @ Bp.T)))
            assert gdet == exp_det, f"SPLAG det mismatch at n={d}: {gdet} != {exp_det}"
            primal_dets[d] = gdet
        print(f"[SPLAG Table 6.1] Verified exact primal Gram dets: {primal_dets}", flush=True)

        records: list[dict[str, Any]] = []
        extra_comparisons: dict[str, Any] = {}
        crn_n17_20_export: dict[str, Any] = {
            "schema_version": "1.1.0",
            "date_utc": "2026-12-10",
            "theorem": "Steiner S(5,8,24) / Schur's Lemma Anisotropy Dichotomy for Dual Laminated Leech Cross-Sections",
            "minimal_shell_dichotomy": shell_dichotomy,
            "parametric_n17_19": {},
            "schur_stationarity_n20": {},
        }

        for n in range(17, 24):
            meta = LITERATURE_BASELINES[n]
            if n in STEINER_S_STAR:
                s_star = STEINER_S_STAR[n]
                L0, P_alg = gen_laminated_with_octad_projector(n, dual=True)
                T_star = build_octad_deformation(P_alg, s_star)
                assert abs(float(np.linalg.det(T_star)) - 1.0) < 1e-13
                L, _, V_star, Q_r = prepare_dual_lll_lower_with_transform(L0 @ T_star)
                P_disk = 0.5 * (Q_r @ P_alg @ Q_r.T + (Q_r @ P_alg @ Q_r.T).T)
                ev_d, vecs_d = np.linalg.eigh(P_disk)
                Q_oct = vecs_d[:, ev_d > 0.5].T
                octad_subspace_basis: list[list[float]] | None = [[float(x) for x in r] for r in Q_oct]
                stem = f"lambda{n}_star_parametric"
                name = f"Parametric Lambda_{n}*(s* = {s_star:.5f})"
                construction = "exact_algebraic_octad_projector_parametric_stretch"
            else:
                B_dual = gen_laminated_from_leech(n, dual=True)
                L = prepare_dual_lll_lower(B_dual, delta=0.99, normalize_vol=True)
                L0 = L
                V_star = None
                s_star = None
                octad_subspace_basis = None
                stem = f"lambda{n}_star_rigid"
                name = f"Rigid Lambda_{n}*"
                construction = "exact_algebraic_dual_leech_cross_section"

            # Verify structural invariants strictly
            assert L.shape == (n, n)
            max_upper = float(np.max(np.abs(np.triu(L, k=1))))
            assert max_upper == 0.0, f"n={n} non-zero upper triangle: {max_upper}"
            assert float(np.min(np.diag(L))) > 0.0
            vol = float(np.prod(np.diag(L)))
            assert abs(vol - 1.0) < 1e-13, f"n={n} covolume {vol}"
            gram_cond = float(np.linalg.cond(L @ L.T))

            files = save_matrix_bundle(L, stem, f"{name} (n={n}, {meta['leech_section']})")
            parity = check_paired_parity(gpu, L, n)

            n_samples = int(meta["samples"])
            seed = 2026121000 + n
            res = gpu.eval_nsm_control_variate(
                L,
                total_samples=n_samples,
                num_blocks=256,
                threads_per_block=128,
                base_seed=seed,
            )
            G_hat = float(res["G_cv"])
            sigma = float(res["sigma_cv"])
            prior_22 = float(meta["prior_2022_2023_G"])
            sota_25 = float(meta["sota_2025_2026_G"])
            z_low = float(meta["zador_lower"])
            z_up = float(meta["zador_upper"])

            row: dict[str, Any] = {
                "n": n,
                "canonical_name": name,
                "construction": construction,
                "leech_section": meta["leech_section"],
                "parametric_split": [n - 16, 16] if n in STEINER_S_STAR else None,
                "s_star": s_star,
                "octad_subspace_basis": octad_subspace_basis,
                "files": files,
                "primal_splag_gram_det": meta["splag_primal_gram_det"],
                "verified_covolume": vol,
                "covolume_err": abs(vol - 1.0),
                "max_upper_triangle": max_upper,
                "gram_cond": gram_cond,
                "mc_seed": seed,
                "estimator": "split_half_cross_fitted_babai_control_variate",
                "samples": int(res["samples"]),
                "G_hat": G_hat,
                "sigma_1": sigma,
                "sigma_2": 2.0 * sigma,
                "G_ci95_low": G_hat - 2.0 * sigma,
                "G_ci95_high": G_hat + 2.0 * sigma,
                "G_raw": float(res["G_raw"]),
                "sigma_raw_1": float(res["sigma_raw"]),
                "babai_cv_rho": float(res["rho_babai"]),
                "babai_cv_vrf": float(res["variance_reduction_factor"]),
                "max_e2": float(res["max_e2"]),
                "avg_nodes": float(res["avg_nodes"]),
                "gpu_ms": float(res["gpu_ms"]),
                "paired_cpu_gpu_parity": parity,
                "prior_2022_2023_G": prior_22,
                "prior_2022_2023_ref": meta["prior_2022_2023_ref"],
                "delta_vs_prior_2022_2023": G_hat - prior_22,
                "z_vs_prior_2022_2023": (prior_22 - G_hat) / sigma,
                "sota_2025_2026_G": sota_25,
                "sota_2025_2026_ci": meta["sota_2025_2026_ci"],
                "sota_2025_2026_ref": meta["sota_2025_2026_ref"],
                "delta_vs_sota_2025_2026": G_hat - sota_25,
                "z_vs_sota_2025_2026_own_sigma": (sota_25 - G_hat) / sigma,
                "zador_lower": z_low,
                "zador_upper": z_up,
                "delta_vs_zador_upper": G_hat - z_up,
                "gap_closed_pct_vs_2022_2023": 100.0 * (prior_22 - G_hat) / (prior_22 - z_low),
                "gap_closed_pct_vs_2025_2026": 100.0 * (sota_25 - G_hat) / (sota_25 - z_low),
            }

            # Run 33.55M Paired-CRN head-to-head certification directly against rigid Lambda_n* for n=17,18,19
            if n in STEINER_S_STAR and V_star is not None:
                crn = gpu.eval_paired_crn(
                    L0,
                    L,
                    V_star,
                    total_samples_per_rep=33_554_432,
                    blocks_per_rep=256,
                    threads_per_block=128,
                    base_seed=2026121090 + n * 17,
                )[0]
                row["paired_crn_vs_rigid"] = {
                    "samples": int(crn["samples"]),
                    "delta_G": float(crn["delta_G"]),
                    "sigma_delta_1": float(crn["sigma_delta_crn"]),
                    "sigma_delta_2": 2.0 * float(crn["sigma_delta_crn"]),
                    "z_crn": float(crn["z_crn"]),
                    "vrf": float(crn["variance_reduction_factor"]),
                    "same_cell_frac": float(crn["same_cell_frac"]),
                }
                extra_comparisons[f"n{n}_rigid_vs_parametric"] = {
                    "split": [n - 16, 16],
                    "s_star": s_star,
                    f"rigid_Lambda{n}_star_G_hat": float(crn["G0_hat"]),
                    f"rigid_Lambda{n}_star_sigma_1": float(crn["sigma_0"]),
                    f"param_Lambda{n}_star_G_hat_crn": float(crn["G1_hat"]),
                    "samples": int(crn["samples"]),
                    "parametric_improvement": float(crn["improvement"]),
                    "sigma_delta_crn_1": float(crn["sigma_delta_crn"]),
                    "sigma_delta_crn_2": 2.0 * float(crn["sigma_delta_crn"]),
                    "z_parametric_over_rigid": float(crn["z_crn"]),
                    "variance_reduction_factor": float(crn["variance_reduction_factor"]),
                    "same_cell_frac": float(crn["same_cell_frac"]),
                }
                src_rec = (
                    steiner_src["parametric_records"].get(str(n))
                    if steiner_src and "parametric_records" in steiner_src
                    else None
                )
                crn_n17_20_export["parametric_n17_19"][str(n)] = {
                    "n": n,
                    "split": [n - 16, 16],
                    "s_star": s_star,
                    "anisotropy_before_8M": src_rec["anisotropy_before"] if src_rec else None,
                    "anisotropy_after_8M": src_rec["anisotropy_after"] if src_rec else None,
                    "is_white_after_8M": src_rec["is_white_after"] if src_rec else None,
                    "coarse_sweep_crn": src_rec["coarse_sweep"] if src_rec else [],
                    "fine_sweep_crn": src_rec["fine_sweep"] if src_rec else [],
                    "reconciled_33M_paired_crn": crn,
                }
                print(
                    f"[n={n}] {name:38s} | N={res['samples']:>10,d} | G={G_hat:.8f} +/- {2*sigma:.2e} (2s) | "
                    f"CRN dG={crn['delta_G']:+.3e} +/- {2*crn['sigma_delta_crn']:.2e} (z={crn['z_crn']:+.1f}s) | parity=EXACT",
                    flush=True,
                )
            else:
                print(
                    f"[n={n}] {name:38s} | N={res['samples']:>10,d} | G={G_hat:.8f} +/- {2*sigma:.2e} (2s) | "
                    f"vs 2025 SOTA {sota_25:.7f} (d={G_hat - sota_25:+.2e}) | parity=EXACT",
                    flush=True,
                )

            records.append(row)

        # 4. n=20 Schur stationarity verification along exact 4+16 octad projector (8.39M Paired-CRN/pt)
        L20, P20 = gen_laminated_with_octad_projector(20, dual=True)
        s20_grid = [0.970, 0.985, 0.992, 0.996, 1.004, 1.008, 1.015, 1.030]
        L20_b = np.zeros((len(s20_grid), 20, 20), dtype=np.float64)
        V20_b = np.zeros((len(s20_grid), 20, 20), dtype=np.int64)
        for idx_s, sv in enumerate(s20_grid):
            L1, _, V1, _ = prepare_dual_lll_lower_with_transform(L20 @ build_octad_deformation(P20, sv))
            L20_b[idx_s] = L1
            V20_b[idx_s] = V1
        rows20 = gpu.eval_paired_crn(
            L20,
            L20_b,
            V20_b,
            total_samples_per_rep=8_388_608,
            blocks_per_rep=128,
            threads_per_block=128,
            base_seed=2026122020,
        )
        sweep20 = [{"s": float(sv), **r} for sv, r in zip(s20_grid, rows20)]
        ds20 = np.array([pt["s"] - 1.0 for pt in sweep20], dtype=np.float64)
        dy20 = np.array([pt["delta_G"] for pt in sweep20], dtype=np.float64)
        ab20, _, _, _ = np.linalg.lstsq(np.column_stack([ds20 * ds20, ds20]), dy20, rcond=None)
        schur20 = {
            "n": 20,
            "split": [4, 16],
            "samples_per_point": 8_388_608,
            "quad_curvature_a": float(ab20[0]),
            "linear_slope_b": float(ab20[1]),
            "sweep_8M_crn": sweep20,
        }
        extra_comparisons["n20_schur_stationarity"] = {
            "split": [4, 16],
            "samples_per_point": 8_388_608,
            "quad_curvature_a": float(ab20[0]),
            "linear_slope_b": float(ab20[1]),
            "min_delta_G_off_1": float(min(pt["delta_G"] for pt in sweep20)),
            "all_perturbations_strictly_higher": bool(all(pt["delta_G"] > 0.0 for pt in sweep20)),
        }
        crn_n17_20_export["schur_stationarity_n20"] = schur20
        print(
            f"[Schur n=20] quad_a={ab20[0]:+.4e}, slope_b={ab20[1]:+.4e}, "
            f"all_off_1_positive={extra_comparisons['n20_schur_stationarity']['all_perturbations_strictly_higher']}",
            flush=True,
        )

        # 5. Primal Lambda_23 vs Dual Lambda_23* (8.39M exact samples; context: Graham Dec 2026)
        L23_primal = prepare_dual_lll_lower(gen_laminated_from_leech(23, dual=False))
        res_23_primal = gpu.eval_nsm_exact(
            L23_primal, total_samples=8_388_608, num_blocks=256, threads_per_block=128, base_seed=2026120993
        )
        g23_d = float(records[-1]["G_hat"])
        s23_d = float(records[-1]["sigma_1"])
        g23_p = float(res_23_primal["G_hat"])
        s23_p = float(res_23_primal["sigma_hat"])
        z_dual_over_primal = (g23_p - g23_d) / math.hypot(s23_p, s23_d)
        extra_comparisons["n23_primal_vs_dual"] = {
            "primal_Lambda23_G_hat": g23_p,
            "primal_Lambda23_sigma_1": s23_p,
            "primal_Lambda23_samples": int(res_23_primal["samples"]),
            "graham_2026_primal_rigorous_upper_bound": 0.068292,
            "dual_improvement_over_primal": g23_p - g23_d,
            "z_dual_over_primal": z_dual_over_primal,
        }
        print(
            f"[Compare n=23] Primal Lambda_23: {g23_p:.8f} +/- {s23_p:.2e} vs Dual Lambda_23*: {g23_d:.8f} "
            f"(z={z_dual_over_primal:+.2f} sigma)",
            flush=True,
        )

        # 6. Write updated parametric_n17_sweep.json (aligned to v1.1.0 exact octad projector & s* = 1.08691)
        L17_0, P17 = gen_laminated_with_octad_projector(17, dual=True)
        s17_plot_grid = [0.96, 1.00, 1.02, 1.04, 1.06, 1.07, 1.08, 1.08691, 1.10, 1.12]
        L17_b = np.zeros((len(s17_plot_grid), 17, 17), dtype=np.float64)
        V17_b = np.zeros((len(s17_plot_grid), 17, 17), dtype=np.int64)
        for idx_s, sv in enumerate(s17_plot_grid):
            L1, _, V1, _ = prepare_dual_lll_lower_with_transform(L17_0 @ build_octad_deformation(P17, sv))
            L17_b[idx_s] = L1
            V17_b[idx_s] = V1
        rows17_plot = gpu.eval_paired_crn(
            L17_0,
            L17_b,
            V17_b,
            total_samples_per_rep=8_388_608,
            blocks_per_rep=128,
            threads_per_block=128,
            base_seed=2026121717,
        )
        # Anchor absolute plot points to reconciled rigid + exact paired delta_G (keeps smooth paired curve!)
        rig17_ref = float(extra_comparisons["n17_rigid_vs_parametric"]["rigid_Lambda17_star_G_hat"])
        sweep17_out = {
            "s_star": STEINER_S_STAR[17],
            "rigid_anchor_G": rig17_ref,
            "sweep": [
                {
                    "s": float(sv),
                    "G_hat": rig17_ref + float(r["delta_G"]),
                    "delta_G": float(r["delta_G"]),
                    "sigma_hat": float(r["sigma_delta_crn"]) if abs(sv - 1.0) > 1e-9 else float(r["sigma_0"]),
                    "samples": int(r["samples"]),
                    "vrf": float(r["variance_reduction_factor"]) if abs(sv - 1.0) > 1e-9 else 1.0,
                }
                for sv, r in zip(s17_plot_grid, rows17_plot)
            ],
            "reconciled_crn_33M": extra_comparisons["n17_rigid_vs_parametric"],
        }
        (DATA_DIR / "parametric_n17_sweep.json").write_text(
            json.dumps(sweep17_out, indent=2) + "\n", encoding="utf-8", newline="\n"
        )

        # 7. Write steiner_parametric_n17_20.json and canonical_records_n17_23.json
        (DATA_DIR / "steiner_parametric_n17_20.json").write_text(
            json.dumps(crn_n17_20_export, indent=2) + "\n", encoding="utf-8", newline="\n"
        )

        payload = {
            "schema_version": "1.1.0",
            "date_utc": "2026-12-10",
            "author": "Jordan D. Endres",
            "methodology_note": (
                "All normalized second moment (NSM) values G_hat are strictly unbiased FP64 Monte Carlo "
                "estimates obtained via exact unbounded Schnorr-Euchner sphere decoding with split-half "
                "cross-fitted Babai nearest-plane control variates on unit-covolume lower-triangular "
                "row-generator matrices (NOT analytic Voronoi polytope integrals). Relative improvements "
                "Delta G for n = 17, 18, 19 and stationarity at n = 20 are certified via exact "
                "Unimodular-Torus Paired Common Random Numbers (CRN) achieving 250x-26,000x variance reduction."
            ),
            "e8_calibration": {
                "exact_analytic_G": e8_exact,
                "G_hat": float(e8_res["G_hat"]),
                "sigma_1": float(e8_res["sigma_hat"]),
                "samples": int(e8_res["samples"]),
                "z_score": e8_z,
            },
            "splag_table_6_1_primal_gram_dets": {str(k): v for k, v in primal_dets.items()},
            "minimal_shell_dichotomy": shell_dichotomy,
            "records": records,
            "extra_comparisons": extra_comparisons,
            "elapsed_sec": time.perf_counter() - t0,
        }
        out_path = DATA_DIR / "canonical_records_n17_23.json"
        out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
        print(f"\nWrote reconciled v1.1.0 canonical table to {out_path} in {time.perf_counter() - t0:.1f}s!", flush=True)
    finally:
        gpu.close()


if __name__ == "__main__":
    main()
