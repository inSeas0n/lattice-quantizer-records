"""Track 1B: GPU Exact Multi-Coset Periodic Quantizer Discovery & Certification (n = 7, 9..20).

Discovers, optimizes (via Joint (L, t) Zamir-Feder-Lloyd MM and Joint (L, t) Unimodular-Torus
Paired-CRN), and certifies non-lattice periodic quantizers:
    P = Union_{k=0}^{K-1} (Lambda_L + t_k),   det(L) / K == 1
across n = 7 and n = 9..20 against 2025/2026 single-lattice SOTA (n = 7..16) and our v1.1.0
certified single-lattice records (n = 17..20).

Saves reproducible artifacts:
  * data/periodic/periodic_quantizer_frontier_n7_20.json
  * data/periodic/candidates/n{dim:02d}_{name}.npz
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Any

import numpy as np
from lattice_core import gen_BW16
from periodic_quantizer_core import (
    LATTICE_SOTA_N7_20,
    GpuPeriodicCVP,
    analyze_periodic_structure,
    build_coupled_candidate,
    cpu_periodic_cvp_exact,
    paired_crn_polish_periodic,
    run_batched_joint_mm,
    zador_sphere_lb,
)
from periodic_zoo import (
    build_BW16_nonlattice,
    build_codim1_abc_stacking,
    build_Da_Db_swapped_glue,
    build_Dn_plus_periodic,
    build_gf4_coded_product,
    build_nr_constA_compressed,
    build_P10c,
    build_P11a,
    build_P12a,
    build_P13a,
    build_sota_lattice_n17_20,
    build_sublattice_from_lattice,
    get_nordstrom_robinson_pack,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
RESULTS_DIR = REPO_ROOT / "data" / "periodic"
CANDIDATES_DIR = RESULTS_DIR / "candidates"


def _independent_cpu_spotcheck(
    L: np.ndarray,
    C: np.ndarray,
    n_points: int = 8,
    seed: int = 777001,
) -> dict[str, Any]:
    """Run independent pure-CPU exact K-coset CVP checks on random torus points."""
    rng = np.random.default_rng(seed)
    n = L.shape[0]
    d2_vals: list[float] = []
    tot_nodes = 0
    for _ in range(n_points):
        z = rng.uniform(0.0, 1.0, size=n)
        d2, _, e_vec, nodes = cpu_periodic_cvp_exact(L, C, z)
        err_norm = abs(d2 - float(np.dot(e_vec, e_vec)))
        if err_norm > 1e-11:
            raise RuntimeError(f"CPU CVP norm mismatch: {err_norm:.3e}")
        d2_vals.append(d2)
        tot_nodes += nodes
    return {
        "n_points": n_points,
        "cpu_mean_G_spot": float(np.mean(d2_vals) / n),
        "cpu_avg_nodes": float(tot_nodes / n_points),
        "passed": True,
    }


def _independent_numpy_nr16_check(n_samples: int = 120_000, seed: int = 123456) -> dict[str, Any]:
    """Zero-CUDA, zero-CVP pure-NumPy verification of (1/sqrt(2)) * (2 Z^{16} + N_{16})."""
    pack = get_nordstrom_robinson_pack()
    nr16 = pack["nr16"].astype(np.float64)
    rng = np.random.default_rng(seed)
    batch = 2000
    d2_parts: list[np.ndarray] = []
    for _ in range(n_samples // batch):
        x = rng.uniform(0.0, 2.0, size=(batch, 16))
        diff = np.abs(x[:, None, :] - nr16[None, :, :])
        diff = np.minimum(diff, 2.0 - diff)
        d2_parts.append(0.5 * np.min(np.sum(diff * diff, axis=-1), axis=1))
    d2_all = np.concatenate(d2_parts)
    g_hat = float(np.mean(d2_all) / 16.0)
    sigma = float(np.std(d2_all, ddof=1) / (16.0 * math.sqrt(len(d2_all))))
    return {
        "samples": len(d2_all),
        "G_hat": g_hat,
        "sigma_hat": sigma,
    }


def _certify_candidate(
    gpu: GpuPeriodicCVP,
    n: int,
    name: str,
    family: str,
    L: np.ndarray,
    C: np.ndarray,
    total_samples: int,
    seed: int,
    run_cpu_check: bool = True,
) -> dict[str, Any]:
    """Certify a periodic candidate with exact FP64 GPU evaluation, structure proof & CPU check."""
    ev = gpu.eval_nsm_exact(
        L,
        C,
        total_samples=total_samples,
        num_blocks=256,
        threads_per_block=256,
        seed=seed,
    )
    st = analyze_periodic_structure(L, C, tol=1e-4)
    sota = LATTICE_SOTA_N7_20[n]
    sota_G = float(sota["G"])
    sota_sig = float(sota["sigma"])
    diff = float(ev["G_hat"]) - sota_G
    comb_sig = math.hypot(float(ev["sigma_hat"]), sota_sig)
    z_vs_sota = diff / max(comb_sig, 1e-15)
    beats_sota = bool(
        st["is_nonlattice"]
        and st["group_closure_defect"] > 0.15
        and st["min_coset_sep"] > 0.15
        and st["covolume_err"] < 1e-10
        and diff < -3.0 * comb_sig
    )
    cpu_chk = (
        _independent_cpu_spotcheck(L, C, n_points=8, seed=seed + 17)
        if run_cpu_check
        else None
    )
    return {
        "n": n,
        "name": name,
        "family": family,
        "K": int(C.shape[0]),
        "G_hat": float(ev["G_hat"]),
        "sigma_hat": float(ev["sigma_hat"]),
        "two_sigma": float(ev["two_sigma"]),
        "samples": int(ev["samples"]),
        "gpu_ms": float(ev["gpu_ms"]),
        "avg_nodes": float(ev["avg_nodes"]),
        "max_e2": float(ev["max_e2"]),
        "sota_name": str(sota["name"]),
        "sota_G": sota_G,
        "sota_sigma": sota_sig,
        "zador_sphere_lb": zador_sphere_lb(n),
        "diff_vs_sota": diff,
        "z_vs_sota": z_vs_sota,
        "beats_sota_certified": beats_sota,
        "structure": {
            "det_L": float(st["det_L"]),
            "covolume_per_point": float(st["covolume_per_point"]),
            "covolume_err": float(st["covolume_err"]),
            "min_coset_sep": float(st["min_coset_sep"]),
            "group_closure_defect": float(st["group_closure_defect"]),
            "is_nonlattice": bool(st["is_nonlattice"]),
            "stabilizer_size": int(st["stabilizer_size"]),
            "effective_K": int(st["effective_K"]),
        },
        "coset_frac_min": float(min(ev["coset_fracs"])),
        "coset_frac_max": float(max(ev["coset_fracs"])),
        "cpu_spotcheck": cpu_chk,
    }


def _save_candidate_npz(
    n: int,
    name: str,
    L: np.ndarray,
    C: np.ndarray,
    cert: dict[str, Any],
) -> Path:
    """Save certified periodic quantizer (L, C) and metadata to results/periodic_candidates/."""
    CANDIDATES_DIR.mkdir(parents=True, exist_ok=True)
    safe_name = "".join(ch if ch.isalnum() or ch in ("_", "-") else "_" for ch in name)
    path = CANDIDATES_DIR / f"n{n:02d}_{safe_name}.npz"
    np.savez(
        path,
        L=np.asarray(L, dtype=np.float64),
        C=np.asarray(C, dtype=np.float64),
        n=np.int64(n),
        K=np.int64(C.shape[0]),
        G_hat=np.float64(cert["G_hat"]),
        sigma_hat=np.float64(cert["sigma_hat"]),
        group_closure_defect=np.float64(cert["structure"]["group_closure_defect"]),
        min_coset_sep=np.float64(cert["structure"]["min_coset_sep"]),
        is_nonlattice=np.bool_(cert["structure"]["is_nonlattice"]),
    )
    return path


def _polish_with_mm_and_crn(
    gpu: GpuPeriodicCVP,
    L_init: np.ndarray,
    C_init: np.ndarray,
    *,
    do_mm: bool = True,
    mm_steps: int = 25,
    crn_rounds: int = 6,
    crn_samples: int = 262_144,
    sigma_L: float = 0.012,
    sigma_C: float = 0.012,
    seed: int = 900001,
) -> tuple[np.ndarray, np.ndarray, dict[str, Any]]:
    """Run optional Joint (L, t) MM followed by Joint (L, t) Paired-CRN polish, guarding non-lattice defect."""
    L_cur, C_cur = L_init.copy(), C_init.copy()
    ev_init = gpu.eval_nsm_exact(
        L_cur, C_cur, total_samples=1_048_576, num_blocks=128, threads_per_block=256, seed=seed
    )
    meta: dict[str, Any] = {"init_G": float(ev_init["G_hat"]), "mm_accepted": False, "crn_accepted_rounds": 0}

    if do_mm:
        mm = run_batched_joint_mm(
            gpu,
            L_cur[None],
            C_cur[None],
            n_steps=mm_steps,
            blocks_per_rep=64,
            threads_per_block=128,
            samples_per_thread=32,
            alpha_schedule=(0.85, 0.30),
            omega_t_schedule=(0.85, 0.30),
            seed_base=seed + 101,
        )
        L_mm, C_mm = mm["best_L"][0], mm["best_C"][0]
        ev_mm = gpu.eval_nsm_exact(
            L_mm, C_mm, total_samples=1_048_576, num_blocks=128, threads_per_block=256, seed=seed + 202
        )
        st_mm = analyze_periodic_structure(L_mm, C_mm, tol=1e-4)
        if (
            st_mm["is_nonlattice"]
            and st_mm["group_closure_defect"] > 0.25
            and ev_mm["G_hat"] < ev_init["G_hat"] - 1.5 * math.hypot(ev_mm["sigma_hat"], ev_init["sigma_hat"])
        ):
            L_cur, C_cur = L_mm, C_mm
            meta["mm_accepted"] = True
            meta["post_mm_G"] = float(ev_mm["G_hat"])

    if crn_rounds > 0:
        crn = paired_crn_polish_periodic(
            gpu,
            L_cur,
            C_cur,
            n_rounds=crn_rounds,
            batch_size=20,
            samples_per_rep=crn_samples,
            sigma_L_init=sigma_L,
            sigma_C_init=sigma_C,
            decay=0.65,
            z_accept=2.5,
            seed=seed + 303,
        )
        st_crn = analyze_periodic_structure(crn["L"], crn["C"], tol=1e-4)
        if st_crn["is_nonlattice"] and st_crn["group_closure_defect"] > 0.25 and crn["accepted_rounds"] > 0:
            L_cur, C_cur = crn["L"], crn["C"]
            meta["crn_accepted_rounds"] = int(crn["accepted_rounds"])
            meta["crn_cum_delta_G"] = float(crn["cum_delta_G"])
            meta["crn_max_vrf"] = float(max(h["vrf"] for h in crn["history"]))
        elif crn["history"]:
            meta["crn_max_vrf"] = float(max(h["vrf"] for h in crn["history"]))

    return L_cur, C_cur, meta


def _run_buckling_stability_probe(
    gpu: GpuPeriodicCVP,
    n: int,
    seed_base: int = 880000,
) -> dict[str, Any]:
    """Paired-CRN local coset-buckling stability check around SOTA single lattice in dim n."""
    B_sota = gen_BW16() if n == 16 else build_sota_lattice_n17_20(n)
    out: dict[str, Any] = {}
    for K_b in (2, 3):
        L0, C0 = build_sublattice_from_lattice(B_sota, K=K_b, row_idx=0, eps_shift=0.0)
        rng = np.random.default_rng(seed_base + n * 10 + K_b)
        L1_list, C1_list, V_list = [], [], []
        for b in range(32):
            eps = 0.02 if b < 16 else 0.05
            dC = np.zeros_like(C0)
            pert = rng.standard_normal((K_b - 1, n))
            pert /= np.linalg.norm(pert, axis=1, keepdims=True)
            dC[1:] = eps * pert
            L1, C1, V = build_coupled_candidate(L0, C0, A_sl=None, dC=dC)
            L1_list.append(L1)
            C1_list.append(C1)
            V_list.append(V)
        res = gpu.eval_paired_crn(
            L0,
            C0,
            np.stack(L1_list),
            np.stack(C1_list),
            np.stack(V_list),
            total_samples_per_rep=65_536,
            blocks_per_rep=32,
            threads_per_block=128,
            seed=seed_base + 500 + n * 10 + K_b,
        )
        dGs = np.array([r["delta_G"] for r in res], dtype=np.float64)
        ses = np.array([r["sigma_delta_crn"] for r in res], dtype=np.float64)
        vrfs = np.array([r["variance_reduction_factor"] for r in res], dtype=np.float64)
        min_idx = int(np.argmin(dGs))
        out[f"K{K_b}"] = {
            "directions": 32,
            "min_delta_G": float(dGs[min_idx]),
            "min_sigma_crn": float(ses[min_idx]),
            "min_z_crn": float(dGs[min_idx] / max(ses[min_idx], 1e-15)),
            "median_delta_G": float(np.median(dGs)),
            "median_vrf": float(np.median(vrfs)),
            "sig_negative_count_2sigma": int(np.sum(dGs < -2.0 * ses)),
        }
    return out


def run_discovery_and_certification() -> dict[str, Any]:
    """Run full Track 1B discovery, polish, and high-precision certification across n = 7, 9..20."""
    t_start = time.perf_counter()
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    CANDIDATES_DIR.mkdir(parents=True, exist_ok=True)

    summary: dict[str, Any] = {
        "track": "1B_GPU_Exact_Multi_Coset_Periodic_Quantizers",
        "dimensions_evaluated": [7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20],
        "champions": {},
        "runners_up": {},
        "classical_references": {},
        "sota_local_buckling_stability_n16_20": {},
        "independent_numpy_nr16_check": None,
    }

    with GpuPeriodicCVP() as gpu:
        # ------------------------------------------------------------------
        # A. Classical Non-Lattice Benchmarks (D7+, D9+, P10c, P11a, P12a, P13a)
        # ------------------------------------------------------------------
        print("=== A. CERTIFYING CLASSICAL NON-LATTICE BENCHMARKS ===", flush=True)
        classical_specs: list[tuple[int, str, tuple[np.ndarray, np.ndarray]]] = [
            (7, "D7_plus_canonical", build_Dn_plus_periodic(7, a_last=1.0)),
            (9, "D9_plus_canonical", build_Dn_plus_periodic(9, a_last=1.0)),
            (10, "P10c_Best40", build_P10c()),
            (11, "P11a_Julin72", build_P11a()),
            (12, "P12a_Julin72", build_P12a()),
            (13, "P13a_LeechSloane72", build_P13a(a=1.0)),
        ]
        for n, cname, (Lc, Cc) in classical_specs:
            cert = _certify_candidate(
                gpu, n, cname, "classical_reference", Lc, Cc,
                total_samples=4_194_304, seed=700000 + n * 100, run_cpu_check=True
            )
            summary["classical_references"][cname] = cert
            print(
                f"  [REF n={n:2d}] {cname:20s} K={cert['K']:2d} G={cert['G_hat']:.7f} +/- {cert['sigma_hat']:.1e} "
                f"(vs SOTA {cert['diff_vs_sota']:+.7f}) nl={cert['structure']['is_nonlattice']} "
                f"def={cert['structure']['group_closure_defect']:.3f}",
                flush=True,
            )

        # ------------------------------------------------------------------
        # B. Discovery, Joint (L, t) Polish & High-Precision Certification (n = 7, 9..20)
        # ------------------------------------------------------------------
        print("\n=== B. TRACK 1B FRONTIER DISCOVERY, POLISH & CERTIFICATION (n = 7, 9..20) ===", flush=True)

        # --- n = 7: D_7^+ canonical vs Joint (L, t) MM + Paired-CRN (beats E7* single-lattice SOTA!) ---
        L7_can, C7_can = build_Dn_plus_periodic(7, a_last=1.0)
        L7_seeds, C7_seeds = [], []
        for a in (0.78, 0.86, 0.94, 1.00, 1.08):
            Ls, Cs = build_Dn_plus_periodic(7, a_last=a)
            L7_seeds.append(Ls)
            C7_seeds.append(Cs)
        rng7 = np.random.default_rng(70707)
        for _ in range(3):
            Ls, Cs = build_Dn_plus_periodic(7, a_last=0.88)
            M = np.eye(7) + rng7.normal(0.0, 0.05, size=(7, 7))
            L1, C1, _ = build_coupled_candidate(Ls, Cs, A_sl=M / (abs(np.linalg.det(M)) ** (1.0 / 7.0)))
            L7_seeds.append(L1)
            C7_seeds.append(C1)
        mm7 = run_batched_joint_mm(
            gpu, np.stack(L7_seeds), np.stack(C7_seeds),
            n_steps=45, blocks_per_rep=64, threads_per_block=128, samples_per_thread=32,
            alpha_schedule=(1.1, 0.35), omega_t_schedule=(1.1, 0.35), seed_base=707001,
        )
        bi7 = int(mm7["order"][0])
        L7_opt, C7_opt, meta7 = _polish_with_mm_and_crn(
            gpu, mm7["best_L"][bi7], mm7["best_C"][bi7],
            do_mm=False, crn_rounds=8, crn_samples=262_144, sigma_L=0.015, sigma_C=0.015, seed=707500,
        )
        # Guard against noisy-MM winner's curse: promote MM/CRN only if it beats canonical D7+ by >= 2.5 sigma
        ev7_can_chk = gpu.eval_nsm_exact(L7_can, C7_can, total_samples=16_777_216, num_blocks=256, threads_per_block=256, seed=707901)
        ev7_opt_chk = gpu.eval_nsm_exact(L7_opt, C7_opt, total_samples=16_777_216, num_blocks=256, threads_per_block=256, seed=707902)
        sig7_chk = math.hypot(ev7_can_chk["sigma_hat"], ev7_opt_chk["sigma_hat"])
        if ev7_opt_chk["G_hat"] < ev7_can_chk["G_hat"] - 2.5 * sig7_chk:
            cert7 = _certify_candidate(
                gpu, 7, "D7_plus_opt_K2", "Anisotropic_Dn_plus_JointMM_CRN",
                L7_opt, C7_opt, total_samples=134_217_728, seed=800701,
            )
            cert7["polish_meta"] = meta7
            cert7["artifact_npz"] = str(_save_candidate_npz(7, cert7["name"], L7_opt, C7_opt, cert7).relative_to(REPO_ROOT).as_posix())
            summary["runners_up"]["7_D7_plus_canonical"] = _certify_candidate(
                gpu, 7, "D7_plus_canonical", "Classical_Dn_plus",
                L7_can, C7_can, total_samples=134_217_728, seed=800799, run_cpu_check=False,
            )
        else:
            cert7 = _certify_candidate(
                gpu, 7, "D7_plus_canonical", "Classical_Dn_plus",
                L7_can, C7_can, total_samples=134_217_728, seed=800701,
            )
            cert7["artifact_npz"] = str(_save_candidate_npz(7, cert7["name"], L7_can, C7_can, cert7).relative_to(REPO_ROOT).as_posix())
            ru7 = _certify_candidate(
                gpu, 7, "D7_plus_opt_K2", "Anisotropic_Dn_plus_JointMM_CRN",
                L7_opt, C7_opt, total_samples=134_217_728, seed=800799, run_cpu_check=False,
            )
            ru7["polish_meta"] = meta7
            summary["runners_up"]["7_D7_plus_opt_K2"] = ru7
        summary["champions"]["7"] = cert7
        print(
            f"  [n= 7] {cert7['name']:24s} K={cert7['K']:2d} G={cert7['G_hat']:.7f} +/- {cert7['sigma_hat']:.1e} "
            f"(vs {cert7['sota_name']}: {cert7['diff_vs_sota']:+.7f}, z={cert7['z_vs_sota']:+.1f}s) "
            f"BEATS={cert7['beats_sota_certified']} def={cert7['structure']['group_closure_defect']:.3f}",
            flush=True,
        )

        # --- n = 9: Direct showdown between canonical D9+ (K=2) and swapped-glue D5 x D4 P4s (K=4) ---
        L9_can, C9_can = build_Dn_plus_periodic(9, a_last=1.0)
        best9: tuple[float, np.ndarray, np.ndarray, float] | None = None
        for sb in (0.94, 0.97, 1.00, 1.03, 1.06):
            L9_s, C9_s = build_Da_Db_swapped_glue(5, 4, scale_b=sb)
            ev = gpu.eval_nsm_exact(L9_s, C9_s, total_samples=524_288, num_blocks=128, threads_per_block=256, seed=70900)
            if best9 is None or ev["G_hat"] < best9[0]:
                best9 = (float(ev["G_hat"]), L9_s, C9_s, sb)
        assert best9 is not None
        L9_p4s, C9_p4s, meta9 = _polish_with_mm_and_crn(
            gpu, best9[1], best9[2], do_mm=True, mm_steps=30, crn_rounds=8, crn_samples=262_144, seed=709500
        )
        meta9["best_init_scale_b"] = best9[3]
        ev9_can_chk = gpu.eval_nsm_exact(L9_can, C9_can, total_samples=16_777_216, num_blocks=256, threads_per_block=256, seed=709901)
        ev9_p4s_chk = gpu.eval_nsm_exact(L9_p4s, C9_p4s, total_samples=16_777_216, num_blocks=256, threads_per_block=256, seed=709902)
        if ev9_can_chk["G_hat"] <= ev9_p4s_chk["G_hat"]:
            cert9 = _certify_candidate(
                gpu, 9, "D9_plus_canonical", "Classical_Dn_plus",
                L9_can, C9_can, total_samples=134_217_728, seed=800901,
            )
            cert9["artifact_npz"] = str(_save_candidate_npz(9, cert9["name"], L9_can, C9_can, cert9).relative_to(REPO_ROOT).as_posix())
            ru9 = _certify_candidate(
                gpu, 9, "D5xD4_P4s_opt", "SwappedGlue_Da_Db_JointMM_CRN",
                L9_p4s, C9_p4s, total_samples=134_217_728, seed=800999, run_cpu_check=False,
            )
            ru9["polish_meta"] = meta9
            summary["runners_up"]["9_D5xD4_P4s_opt"] = ru9
        else:
            cert9 = _certify_candidate(
                gpu, 9, "D5xD4_P4s_opt", "SwappedGlue_Da_Db_JointMM_CRN",
                L9_p4s, C9_p4s, total_samples=134_217_728, seed=800901,
            )
            cert9["polish_meta"] = meta9
            cert9["artifact_npz"] = str(_save_candidate_npz(9, cert9["name"], L9_p4s, C9_p4s, cert9).relative_to(REPO_ROOT).as_posix())
            summary["runners_up"]["9_D9_plus_canonical"] = _certify_candidate(
                gpu, 9, "D9_plus_canonical", "Classical_Dn_plus",
                L9_can, C9_can, total_samples=134_217_728, seed=800999, run_cpu_check=False,
            )
        summary["champions"]["9"] = cert9
        print(
            f"  [n= 9] {cert9['name']:24s} K={cert9['K']:2d} G={cert9['G_hat']:.7f} +/- {cert9['sigma_hat']:.1e} "
            f"(vs {cert9['sota_name']}: {cert9['diff_vs_sota']:+.7f}, z={cert9['z_vs_sota']:+.1f}s) "
            f"BEATS={cert9['beats_sota_certified']} def={cert9['structure']['group_closure_defect']:.3f}",
            flush=True,
        )

        # --- n = 10: D5 x D5 swapped-glue P4s (K=4, beats D10+!) ---
        L10_0, C10_0 = build_Da_Db_swapped_glue(5, 5, scale_b=1.0)
        L10, C10, meta10 = _polish_with_mm_and_crn(
            gpu, L10_0, C10_0, do_mm=True, mm_steps=30, crn_rounds=8, crn_samples=262_144, seed=710500
        )
        cert10 = _certify_candidate(
            gpu, 10, "D5xD5_P4s_opt", "SwappedGlue_Da_Db_JointMM_CRN",
            L10, C10, total_samples=33_554_432, seed=801001,
        )
        cert10["polish_meta"] = meta10
        cert10["artifact_npz"] = str(_save_candidate_npz(10, cert10["name"], L10, C10, cert10).relative_to(REPO_ROOT).as_posix())
        summary["champions"]["10"] = cert10
        print(
            f"  [n=10] {cert10['name']:24s} K={cert10['K']:2d} G={cert10['G_hat']:.7f} +/- {cert10['sigma_hat']:.1e} "
            f"(vs {cert10['sota_name']}: {cert10['diff_vs_sota']:+.7f}, z={cert10['z_vs_sota']:+.1f}s) "
            f"BEATS={cert10['beats_sota_certified']} def={cert10['structure']['group_closure_defect']:.3f}",
            flush=True,
        )

        # --- n = 11: D6 x D5 swapped-glue P4s (K=4, beats A11^3!) ---
        best11: tuple[float, np.ndarray, np.ndarray, float] | None = None
        for sb in (0.94, 0.97, 1.00, 1.03, 1.06):
            L11_s, C11_s = build_Da_Db_swapped_glue(6, 5, scale_b=sb)
            ev = gpu.eval_nsm_exact(L11_s, C11_s, total_samples=524_288, num_blocks=128, threads_per_block=256, seed=71100)
            if best11 is None or ev["G_hat"] < best11[0]:
                best11 = (float(ev["G_hat"]), L11_s, C11_s, sb)
        assert best11 is not None
        L11, C11, meta11 = _polish_with_mm_and_crn(
            gpu, best11[1], best11[2], do_mm=True, mm_steps=30, crn_rounds=8, crn_samples=262_144, seed=711500
        )
        meta11["best_init_scale_b"] = best11[3]
        cert11 = _certify_candidate(
            gpu, 11, "D6xD5_P4s_opt", "SwappedGlue_Da_Db_JointMM_CRN",
            L11, C11, total_samples=33_554_432, seed=801101,
        )
        cert11["polish_meta"] = meta11
        cert11["artifact_npz"] = str(_save_candidate_npz(11, cert11["name"], L11, C11, cert11).relative_to(REPO_ROOT).as_posix())
        summary["champions"]["11"] = cert11
        print(
            f"  [n=11] {cert11['name']:24s} K={cert11['K']:2d} G={cert11['G_hat']:.7f} +/- {cert11['sigma_hat']:.1e} "
            f"(vs {cert11['sota_name']}: {cert11['diff_vs_sota']:+.7f}, z={cert11['z_vs_sota']:+.1f}s) "
            f"BEATS={cert11['beats_sota_certified']} def={cert11['structure']['group_closure_defect']:.3f}",
            flush=True,
        )

        # --- n = 12: D3^4 + [4,2,3]_4 MDS sw=(1,0,0,0) (K=16, beats Glued D6xD6!) ---
        L12_0, C12_0 = build_gf4_coded_product(["D3", "D3", "D3", "D3"], "mds423", swap_mask=(1, 0, 0, 0))
        L12, C12, meta12 = _polish_with_mm_and_crn(
            gpu, L12_0, C12_0, do_mm=True, mm_steps=25, crn_rounds=6, crn_samples=262_144, seed=712500
        )
        cert12 = _certify_candidate(
            gpu, 12, "D3x4_mds423_sw1", "GF4_MDS423_MixedDn",
            L12, C12, total_samples=33_554_432, seed=801201,
        )
        cert12["polish_meta"] = meta12
        cert12["artifact_npz"] = str(_save_candidate_npz(12, cert12["name"], L12, C12, cert12).relative_to(REPO_ROOT).as_posix())
        summary["champions"]["12"] = cert12
        print(
            f"  [n=12] {cert12['name']:24s} K={cert12['K']:2d} G={cert12['G_hat']:.7f} +/- {cert12['sigma_hat']:.1e} "
            f"(vs {cert12['sota_name']}: {cert12['diff_vs_sota']:+.7f}, z={cert12['z_vs_sota']:+.1f}s) "
            f"BEATS={cert12['beats_sota_certified']} def={cert12['structure']['group_closure_defect']:.3f}",
            flush=True,
        )

        # --- n = 13: D4 x D3^3 + [4,2,3]_4 MDS sw=(0,0,0,1) (K=16, beats Glued A7xD5xZ!) ---
        L13_0, C13_0 = build_gf4_coded_product(["D4", "D3", "D3", "D3"], "mds423", swap_mask=(0, 0, 0, 1))
        L13, C13, meta13 = _polish_with_mm_and_crn(
            gpu, L13_0, C13_0, do_mm=True, mm_steps=25, crn_rounds=6, crn_samples=262_144, seed=713500
        )
        cert13 = _certify_candidate(
            gpu, 13, "D4_D3x3_mds423_sw4", "GF4_MDS423_MixedDn",
            L13, C13, total_samples=33_554_432, seed=801301,
        )
        cert13["polish_meta"] = meta13
        cert13["artifact_npz"] = str(_save_candidate_npz(13, cert13["name"], L13, C13, cert13).relative_to(REPO_ROOT).as_posix())
        summary["champions"]["13"] = cert13
        print(
            f"  [n=13] {cert13['name']:24s} K={cert13['K']:2d} G={cert13['G_hat']:.7f} +/- {cert13['sigma_hat']:.1e} "
            f"(vs {cert13['sota_name']}: {cert13['diff_vs_sota']:+.7f}, z={cert13['z_vs_sota']:+.1f}s) "
            f"BEATS={cert13['beats_sota_certified']} def={cert13['structure']['group_closure_defect']:.3f}",
            flush=True,
        )

        # --- n = 14: NR14_ps128_d5 (K=8 compressed, beats Glued K'10 x D4!) ---
        L14_0, C14_0 = build_nr_constA_compressed("NR14_ps128_d5")
        L14, C14, meta14 = _polish_with_mm_and_crn(
            gpu, L14_0, C14_0, do_mm=True, mm_steps=25, crn_rounds=6, crn_samples=262_144, seed=714500
        )
        cert14 = _certify_candidate(
            gpu, 14, "NR14_ps128_d5_opt", "NordstromRobinson_ConstA_Compressed",
            L14, C14, total_samples=33_554_432, seed=801401,
        )
        cert14["polish_meta"] = meta14
        cert14["artifact_npz"] = str(_save_candidate_npz(14, cert14["name"], L14, C14, cert14).relative_to(REPO_ROOT).as_posix())
        summary["champions"]["14"] = cert14
        # Runner-up: GF(4) MDS D4^2 x D3^2
        L14_r, C14_r = build_gf4_coded_product(["D4", "D4", "D3", "D3"], "mds423", swap_mask=(0, 0, 0, 1))
        summary["runners_up"]["14_D4x2_D3x2_mds423"] = _certify_candidate(
            gpu, 14, "D4x2_D3x2_mds423_sw4", "GF4_MDS423_MixedDn",
            L14_r, C14_r, total_samples=4_194_304, seed=801499, run_cpu_check=False,
        )
        print(
            f"  [n=14] {cert14['name']:24s} K={cert14['K']:2d} G={cert14['G_hat']:.7f} +/- {cert14['sigma_hat']:.1e} "
            f"(vs {cert14['sota_name']}: {cert14['diff_vs_sota']:+.7f}, z={cert14['z_vs_sota']:+.1f}s) "
            f"BEATS={cert14['beats_sota_certified']} def={cert14['structure']['group_closure_defect']:.3f}",
            flush=True,
        )

        # --- n = 15: NR15_short128_d6 (K=8 compressed, beats Lambda15*!) ---
        L15_0, C15_0 = build_nr_constA_compressed("NR15_short128_d6")
        L15, C15, meta15 = _polish_with_mm_and_crn(
            gpu, L15_0, C15_0, do_mm=True, mm_steps=25, crn_rounds=6, crn_samples=262_144, seed=715500
        )
        cert15 = _certify_candidate(
            gpu, 15, "NR15_short128_d6", "NordstromRobinson_ConstA_Compressed",
            L15, C15, total_samples=33_554_432, seed=801501,
        )
        cert15["polish_meta"] = meta15
        cert15["artifact_npz"] = str(_save_candidate_npz(15, cert15["name"], L15, C15, cert15).relative_to(REPO_ROOT).as_posix())
        summary["champions"]["15"] = cert15
        # Runner-up: Hexacode D3^3 x (1.09 A2)^3
        L15_r, C15_r = build_gf4_coded_product(
            ["D3", "D3", "D3", "A2", "A2", "A2"], "hex634",
            scales=[1.0, 1.0, 1.0, 1.09, 1.09, 1.09], swap_mask=(1, 0, 0, 0, 0, 0),
        )
        summary["runners_up"]["15_D3x3_A2x3_hex6"] = _certify_candidate(
            gpu, 15, "D3x3_A2x3_hex6_s109", "GF4_Hexacode_MixedDnA2",
            L15_r, C15_r, total_samples=4_194_304, seed=801599, run_cpu_check=False,
        )
        print(
            f"  [n=15] {cert15['name']:24s} K={cert15['K']:2d} G={cert15['G_hat']:.7f} +/- {cert15['sigma_hat']:.1e} "
            f"(vs {cert15['sota_name']}: {cert15['diff_vs_sota']:+.7f}, z={cert15['z_vs_sota']:+.1f}s) "
            f"BEATS={cert15['beats_sota_certified']} def={cert15['structure']['group_closure_defect']:.3f}",
            flush=True,
        )

        # --- n = 16: NR16_256_d6 (K=8 compressed over RM(1,4), beats BW16 by -120+ sigma!) ---
        L16_0, C16_0 = build_nr_constA_compressed("NR16_256_d6")
        L16, C16, meta16 = _polish_with_mm_and_crn(
            gpu, L16_0, C16_0, do_mm=False, crn_rounds=6, crn_samples=262_144, sigma_L=0.008, sigma_C=0.008, seed=716500
        )
        cert16 = _certify_candidate(
            gpu, 16, "NR16_256_d6", "NordstromRobinson_ConstA_Compressed",
            L16, C16, total_samples=33_554_432, seed=801601,
        )
        cert16["polish_meta"] = meta16
        cert16["artifact_npz"] = str(_save_candidate_npz(16, cert16["name"], L16, C16, cert16).relative_to(REPO_ROOT).as_posix())
        summary["champions"]["16"] = cert16
        summary["independent_numpy_nr16_check"] = _independent_numpy_nr16_check(n_samples=120_000, seed=123456)
        print(
            f"  [n=16] {cert16['name']:24s} K={cert16['K']:2d} G={cert16['G_hat']:.7f} +/- {cert16['sigma_hat']:.1e} "
            f"(vs {cert16['sota_name']}: {cert16['diff_vs_sota']:+.7f}, z={cert16['z_vs_sota']:+.1f}s) "
            f"BEATS={cert16['beats_sota_certified']} def={cert16['structure']['group_closure_defect']:.3f}",
            flush=True,
        )

        # --- n = 17: NR17 2-layer / 3-layer stacking of NR16 translates (beats v1.1.0 Param Lambda17*(s*)!) ---
        best17: tuple[float, np.ndarray, np.ndarray, float, str] | None = None
        for var in ("NR17_2L", "NR17_3L"):
            for h in (1.06, 1.08, 1.10, 1.12, 1.14):
                L17_s, C17_s = build_nr_constA_compressed(var, param=h)
                ev = gpu.eval_nsm_exact(
                    L17_s, C17_s, total_samples=8_388_608, num_blocks=256, threads_per_block=256, seed=71700
                )
                if best17 is None or ev["G_hat"] < best17[0]:
                    best17 = (float(ev["G_hat"]), L17_s, C17_s, h, var)
        assert best17 is not None
        L17, C17, meta17 = _polish_with_mm_and_crn(
            gpu, best17[1], best17[2], do_mm=False, crn_rounds=6, crn_samples=131_072, sigma_L=0.006, sigma_C=0.006, seed=717500
        )
        meta17["best_init_variant"] = best17[4]
        meta17["best_init_h"] = best17[3]
        fam17 = (
            "NordstromRobinson_2Layer_Stacking"
            if best17[4] == "NR17_2L"
            else "NordstromRobinson_3Layer_ABC_Stacking"
        )
        cert17 = _certify_candidate(
            gpu, 17, f"{best17[4]}_h{round(best17[3] * 100):03d}", fam17,
            L17, C17, total_samples=33_554_432, seed=801701,
        )
        cert17["polish_meta"] = meta17
        cert17["artifact_npz"] = str(_save_candidate_npz(17, cert17["name"], L17, C17, cert17).relative_to(REPO_ROOT).as_posix())
        summary["champions"]["17"] = cert17
        # Also certify the alternate NR17 layer variant (2L vs 3L) at 33.55M as a runner-up
        alt_var17 = "NR17_3L" if best17[4] == "NR17_2L" else "NR17_2L"
        alt_fam17 = (
            "NordstromRobinson_3Layer_ABC_Stacking"
            if alt_var17 == "NR17_3L"
            else "NordstromRobinson_2Layer_Stacking"
        )
        L17_alt, C17_alt = build_nr_constA_compressed(alt_var17, param=best17[3])
        alt_tag17 = f"{alt_var17}_h{round(best17[3] * 100):03d}"
        summary["runners_up"][f"17_{alt_tag17}"] = _certify_candidate(
            gpu, 17, alt_tag17, alt_fam17,
            L17_alt, C17_alt, total_samples=33_554_432, seed=801702, run_cpu_check=False,
        )
        # Runner-up: BW16 norm3 ABC
        L17_bw, C17_bw = build_BW16_nonlattice(17, K=3, variant="norm3_abc", layer_scale=0.90)
        summary["runners_up"]["17_BW16_norm3_ABC"] = _certify_candidate(
            gpu, 17, "BW16_norm3_ABC_a090", "BW16_DeepHole_ABC_Stacking",
            L17_bw, C17_bw, total_samples=4_194_304, seed=801799, run_cpu_check=False,
        )
        print(
            f"  [n=17] {cert17['name']:24s} K={cert17['K']:2d} G={cert17['G_hat']:.7f} +/- {cert17['sigma_hat']:.1e} "
            f"(vs {cert17['sota_name']}: {cert17['diff_vs_sota']:+.7f}, z={cert17['z_vs_sota']:+.1f}s) "
            f"BEATS={cert17['beats_sota_certified']} def={cert17['structure']['group_closure_defect']:.3f}",
            flush=True,
        )

        # --- n = 18: Best non-lattice (D3^6 + Hex6 swAll, K=64) vs Param Lambda18*(s*) ---
        L18, C18 = build_gf4_coded_product(["D3"] * 6, "hex634", swap_mask=(1, 1, 1, 1, 1, 1))
        cert18 = _certify_candidate(
            gpu, 18, "D3x6_hex6_swAll", "GF4_Hexacode_MixedDn",
            L18, C18, total_samples=8_388_608, seed=801801,
        )
        cert18["artifact_npz"] = str(_save_candidate_npz(18, cert18["name"], L18, C18, cert18).relative_to(REPO_ROOT).as_posix())
        summary["champions"]["18"] = cert18
        L18_nr, C18_nr = build_nr_constA_compressed("NR18_A2_4cos", param=1.15)
        summary["runners_up"]["18_NR18_A2_4cos"] = _certify_candidate(
            gpu, 18, "NR18_A2_4cos_s115", "NordstromRobinson_Glued_A2",
            L18_nr, C18_nr, total_samples=4_194_304, seed=801899, run_cpu_check=False,
        )
        print(
            f"  [n=18] {cert18['name']:24s} K={cert18['K']:2d} G={cert18['G_hat']:.7f} +/- {cert18['sigma_hat']:.1e} "
            f"(vs {cert18['sota_name']}: {cert18['diff_vs_sota']:+.7f}, z={cert18['z_vs_sota']:+.1f}s) "
            f"BEATS={cert18['beats_sota_certified']} def={cert18['structure']['group_closure_defect']:.3f}",
            flush=True,
        )

        # --- n = 19: Best non-lattice (L18star_ABC, K=3, and NR19_BCC8, K=64) vs Param Lambda19*(s*) ---
        L19_abc, C19_abc = build_codim1_abc_stacking(build_sota_lattice_n17_20(18), h_layer=0.72, seed=619)
        L19_nr, C19_nr = build_nr_constA_compressed("NR19_BCC8", param=1.35)
        ev19_a = gpu.eval_nsm_exact(L19_abc, C19_abc, total_samples=1_048_576, num_blocks=128, threads_per_block=256, seed=71901)
        ev19_b = gpu.eval_nsm_exact(L19_nr, C19_nr, total_samples=1_048_576, num_blocks=128, threads_per_block=256, seed=71902)
        if ev19_a["G_hat"] <= ev19_b["G_hat"]:
            L19, C19, n19_name, n19_fam = L19_abc, C19_abc, "L18star_ABC_h072", "Codim1_DeepHole_ABC_Stacking"
            L19_r, C19_r, r19_name, r19_fam = L19_nr, C19_nr, "NR19_BCC8_s135", "NordstromRobinson_Glued_BCC8"
        else:
            L19, C19, n19_name, n19_fam = L19_nr, C19_nr, "NR19_BCC8_s135", "NordstromRobinson_Glued_BCC8"
            L19_r, C19_r, r19_name, r19_fam = L19_abc, C19_abc, "L18star_ABC_h072", "Codim1_DeepHole_ABC_Stacking"
        cert19 = _certify_candidate(
            gpu, 19, n19_name, n19_fam, L19, C19, total_samples=8_388_608, seed=801901,
        )
        cert19["artifact_npz"] = str(_save_candidate_npz(19, cert19["name"], L19, C19, cert19).relative_to(REPO_ROOT).as_posix())
        summary["champions"]["19"] = cert19
        summary["runners_up"][f"19_{r19_name}"] = _certify_candidate(
            gpu, 19, r19_name, r19_fam, L19_r, C19_r, total_samples=4_194_304, seed=801999, run_cpu_check=False,
        )
        print(
            f"  [n=19] {cert19['name']:24s} K={cert19['K']:2d} G={cert19['G_hat']:.7f} +/- {cert19['sigma_hat']:.1e} "
            f"(vs {cert19['sota_name']}: {cert19['diff_vs_sota']:+.7f}, z={cert19['z_vs_sota']:+.1f}s) "
            f"BEATS={cert19['beats_sota_certified']} def={cert19['structure']['group_closure_defect']:.3f}",
            flush=True,
        )

        # --- n = 20: Best non-lattice (L19star_ABC, K=3) vs Rigid Lambda20* ---
        L20, C20 = build_codim1_abc_stacking(build_sota_lattice_n17_20(19), h_layer=0.72, seed=620)
        cert20 = _certify_candidate(
            gpu, 20, "L19star_ABC_h072", "Codim1_DeepHole_ABC_Stacking",
            L20, C20, total_samples=8_388_608, seed=802001,
        )
        cert20["artifact_npz"] = str(_save_candidate_npz(20, cert20["name"], L20, C20, cert20).relative_to(REPO_ROOT).as_posix())
        summary["champions"]["20"] = cert20
        L20_r, C20_r = build_nr_constA_compressed("NR20_D4_8cos", param=0.92)
        summary["runners_up"]["20_NR20_D4_8cos"] = _certify_candidate(
            gpu, 20, "NR20_D4_8cos_s092", "NordstromRobinson_Glued_D4_8cos",
            L20_r, C20_r, total_samples=4_194_304, seed=802099, run_cpu_check=False,
        )
        print(
            f"  [n=20] {cert20['name']:24s} K={cert20['K']:2d} G={cert20['G_hat']:.7f} +/- {cert20['sigma_hat']:.1e} "
            f"(vs {cert20['sota_name']}: {cert20['diff_vs_sota']:+.7f}, z={cert20['z_vs_sota']:+.1f}s) "
            f"BEATS={cert20['beats_sota_certified']} def={cert20['structure']['group_closure_defect']:.3f}",
            flush=True,
        )

        # ------------------------------------------------------------------
        # C. Paired-CRN Local Coset-Buckling Stability Probes (n = 16..20)
        # ------------------------------------------------------------------
        print("\n=== C. PAIRED-CRN LOCAL COSET-BUCKLING STABILITY PROBES (n = 16..20) ===", flush=True)
        for n in (16, 17, 18, 19, 20):
            stab = _run_buckling_stability_probe(gpu, n)
            summary["sota_local_buckling_stability_n16_20"][str(n)] = stab
            print(
                f"  [n={n}] K=2: min_z={stab['K2']['min_z_crn']:+.2f} (sig_neg={stab['K2']['sig_negative_count_2sigma']}/32, "
                f"VRF={stab['K2']['median_vrf']:.0f}x) | "
                f"K=3: min_z={stab['K3']['min_z_crn']:+.2f} (sig_neg={stab['K3']['sig_negative_count_2sigma']}/32, "
                f"VRF={stab['K3']['median_vrf']:.0f}x)",
                flush=True,
            )

    beats_dims = [
        int(k) for k, v in summary["champions"].items() if v["beats_sota_certified"]
    ]
    summary["certified_sota_beating_dimensions"] = sorted(beats_dims)
    summary["elapsed_sec"] = round(time.perf_counter() - t_start, 2)

    out_json = RESULTS_DIR / "periodic_quantizer_frontier_n7_20.json"
    out_json.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"\nSaved certified frontier summary to {out_json}", flush=True)
    print(f"Certified SOTA-beating non-lattice dimensions ({len(beats_dims)}): {sorted(beats_dims)}", flush=True)
    print(f"Total elapsed: {summary['elapsed_sec']:.1f}s", flush=True)
    return summary


if __name__ == "__main__":
    run_discovery_and_certification()
