"""Automated test suite for lattice-quantizer-records (CPU-only CI safe)."""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(REPO_ROOT / "python"))

from lattice_core import (
    build_octad_deformation,
    cpu_cvp_babai_exact,
    gen_Dn,
    gen_Dn_plus,
    gen_E8,
    gen_laminated_from_leech,
    gen_laminated_with_octad_projector,
    gen_Leech24,
    prepare_dual_lll_lower_with_transform,
    verify_minimal_shell_dichotomy,
)

from verify_quantizers import (
    load_csv_matrix,
    load_txt_matrix,
    smith_normal_form_diag,
    verify_cvp_voronoi_optimality,
    verify_parametric_algebraic_reconstruction,
    verify_rigid_dual_gram_invariants,
)


def test_dual_lll_and_unimodular_invariants() -> None:
    for name, B in [("D4", gen_Dn(4)), ("E8", gen_E8()), ("D10+", gen_Dn_plus(10))]:
        L, U, V, Q = prepare_dual_lll_lower_with_transform(B, delta=0.99, normalize_vol=True)
        n = L.shape[0]
        assert np.max(np.abs(np.triu(L, k=1))) == 0.0, f"{name} upper triangle non-zero"
        assert float(np.min(np.diag(L))) > 0.0
        assert abs(float(np.prod(np.diag(L))) - 1.0) < 1e-13
        assert np.array_equal(U @ V, np.eye(n, dtype=np.int64))
        assert np.array_equal(V @ U, np.eye(n, dtype=np.int64))
        assert float(np.max(np.abs(Q @ Q.T - np.eye(n)))) < 1e-12
        for i in range(1, n):
            for j in range(i):
                assert abs(L[i, j]) <= 0.5001 * L[j, j]


def test_leech24_and_splag_table_6_1_gram_dets() -> None:
    B24 = gen_Leech24()
    assert abs(abs(float(np.linalg.det(B24))) - 1.0) < 1e-8
    G24 = B24 @ B24.T
    assert float(np.max(np.abs(G24 - np.round(G24)))) < 1e-10
    assert int(np.min(np.round(np.diag(G24)))) >= 4

    expected_dets = {16: 256, 17: 256, 18: 192, 19: 128, 20: 64, 21: 32, 22: 12, 23: 4}
    for n, exp_det in expected_dets.items():
        Bp = gen_laminated_from_leech(n, dual=False)
        assert round(float(np.linalg.det(Bp @ Bp.T))) == exp_det


def test_steiner_minimal_shell_dichotomy_and_octad_projectors() -> None:
    shell = verify_minimal_shell_dichotomy()
    assert shell["leech_minimal_vectors_verified"] == 196_560
    assert shell["n20_tetrad_golay_sign_flips"] == 256
    assert shell["n20_separated_coordinates"] == 20
    assert shell["n20_octads_containing_tetrad"] == 5
    for n in (17, 18, 19):
        assert shell["shells"][str(n)]["is_scalar_2_design"] is False
        assert shell["shells"][str(n)]["eig_octad"] < shell["shells"][str(n)]["eig_bw16"]
    for n in (20, 21, 22, 23):
        assert shell["shells"][str(n)]["is_scalar_2_design"] is True

    for n in (17, 18, 19, 20):
        _, P_alg = gen_laminated_with_octad_projector(n, dual=True)
        assert round(float(np.trace(P_alg))) == n - 16
        assert float(np.max(np.abs(P_alg @ P_alg - P_alg))) < 1e-12
        T = build_octad_deformation(P_alg, 1.05)
        assert abs(float(np.linalg.det(T)) - 1.0) < 1e-13


def test_canonical_matrices_and_json_consistency() -> None:
    canon = json.loads((REPO_ROOT / "data" / "canonical_records_n17_23.json").read_text(encoding="utf-8"))
    records = canon["records"]
    assert [int(r["n"]) for r in records] == [17, 18, 19, 20, 21, 22, 23]
    expected_dets = {17: 256, 18: 192, 19: 128, 20: 64, 21: 32, 22: 12, 23: 4}

    for rec in records:
        n = int(rec["n"])
        L_npy = np.load(REPO_ROOT / rec["files"]["npy"])
        L_csv = load_csv_matrix(REPO_ROOT / rec["files"]["csv"])
        L_txt = load_txt_matrix(REPO_ROOT / rec["files"]["txt"])
        assert L_npy.shape == (n, n)
        assert float(np.max(np.abs(L_npy - L_csv))) <= 1e-15
        assert float(np.max(np.abs(L_npy - L_txt))) <= 1e-15
        assert float(np.max(np.abs(np.triu(L_npy, k=1)))) == 0.0
        assert abs(float(np.prod(np.diag(L_npy))) - 1.0) < 1e-13
        assert float(rec["G_hat"]) + 2.0 * float(rec["sigma_1"]) < float(rec["prior_2022_2023_G"])
        assert float(rec["G_hat"]) + 2.0 * float(rec["sigma_1"]) < float(rec["sota_2025_2026_G"])
        assert rec["paired_cpu_gpu_parity"]["blockdim1_guard_passed"] is True
        assert rec["paired_cpu_gpu_parity"]["gpu_vs_cpu_avg_nodes_exact_match"] is True

        exp_det = expected_dets[n]
        Bp = gen_laminated_from_leech(n, dual=False)
        exp_snf = smith_normal_form_diag(np.round(Bp @ Bp.T).astype(np.int64))
        if n in (17, 18, 19):
            assert rec["parametric_split"] == [n - 16, 16]
            assert rec["paired_crn_vs_rigid"]["delta_G"] < 0.0
            assert rec["paired_crn_vs_rigid"]["z_crn"] >= 20.0
            verify_parametric_algebraic_reconstruction(
                L_npy, n, float(rec["s_star"]), rec["octad_subspace_basis"], exp_det, exp_snf
            )
        else:
            verify_rigid_dual_gram_invariants(L_npy, n, exp_det, exp_snf)

    schur20 = canon["extra_comparisons"]["n20_schur_stationarity"]
    assert schur20["quad_curvature_a"] > 0.0
    assert schur20["all_perturbations_strictly_higher"] is True


def test_cpu_exact_cvp_spot_check() -> None:
    rng = np.random.default_rng(12345)
    canon = json.loads((REPO_ROOT / "data" / "canonical_records_n17_23.json").read_text(encoding="utf-8"))
    for rec in canon["records"]:
        n = int(rec["n"])
        L = np.load(REPO_ROOT / rec["files"]["npy"])
        d2s = []
        for _ in range(16):
            z = rng.random(n)
            d2, babai_d2, e, nodes = cpu_cvp_babai_exact(L, z)
            assert nodes >= n
            assert d2 <= babai_d2 + 1e-12
            assert abs(d2 - float(np.dot(e, e))) < 1e-13
            verify_cvp_voronoi_optimality(L, e)
            d2s.append(d2)
        g_cpu = float(np.mean(d2s)) / n
        sig_cpu = float(np.std(d2s, ddof=1) / math.sqrt(len(d2s))) / n
        assert abs(g_cpu - float(rec["G_hat"])) < 5.0 * max(sig_cpu, 1e-4)
