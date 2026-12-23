"""CPU-only CI tests for v1.3.0: 32D/64D Construction-C frontier, 10.87B 19D benchmark, and 67.1M NR17 audit."""

from __future__ import annotations

import json
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(REPO_ROOT / "python"))

from constC_32d_64d_catalog import (
    build_32d_catalog,
    build_64d_kerdock_catalog,
    prove_32d_schur_d12_ceiling,
    verify_bw32_exact_gram_and_kissing,
)

from verify_quantizers import verify_v13_32d_and_precision_audits


def test_v13_32d_bw32_and_schur_d12_ceiling() -> None:
    bw = verify_bw32_exact_gram_and_kissing()
    assert bw["det_BW32"] == 1
    assert bw["even_unimodular"] is True
    assert bw["kissing_total"] == 146880

    ceil = prove_32d_schur_d12_ceiling()
    assert ceil["theorem_verified"] is True
    assert ceil["wt12_rank4_cosets"] == 868
    assert ceil["schur_k4_d12_subspaces_through_q0"] == 0
    assert ceil["bch32_11_12_schur_pairs"] == 0


def test_v13_32d_64d_catalog_and_frozen_frontier_invariants() -> None:
    cat32 = build_32d_catalog()
    assert cat32["BW_32"]["cert"]["is_lattice"] is True
    assert cat32["BW32_idx2_d12"]["cert"]["is_lattice"] is True
    for nl in ("NR32_C_K4", "NR32_C_K8", "BCH32_K8", "Z4_K5_K16", "BCH32_K32"):
        assert cat32[nl]["cert"]["is_lattice"] is False
    assert cat32["NR32_C_K8"]["cert"]["weight_hist_from_0"] == cat32["BCH32_K8"]["cert"]["weight_hist_from_0"]

    cat64 = build_64d_kerdock_catalog()
    assert cat64["C64_K6_K32"]["cert"]["d_H"] == 28
    assert cat64["C64_K6_K32"]["cert"]["is_lattice"] is False
    assert cat64["L64_Tr3_K64"]["cert"]["is_lattice"] is True
    assert cat64["L64_Tr3_Tr5_K256"]["cert"]["is_lattice"] is True

    fr = json.loads((REPO_ROOT / "data" / "periodic" / "constC_32d_frontier.json").read_text(encoding="utf-8"))
    tA = {r["name"]: r for r in fr["stage1c_32d_certified"]["track_a_lattice"]["configs"]}
    tB = {r["name"]: r for r in fr["stage1c_32d_certified"]["track_b_nonlattice"]["configs"]}
    torq32 = float(fr["literature_anchors"]["32"]["torquato_2010_ub"])
    assert tA["BW32_idx2_d12"]["G_hat"] < tA["BW_32"]["G_hat"]
    assert tA["BW32_idx2_d12"]["z_improvement_vs_0"] > 20.0
    assert tB["BCH32_K32"]["G_hat"] < torq32 and tB["BCH32_K32"]["z_below_torquato_ub"] > 50.0
    assert tB["NR32_C_K8"]["G_hat"] < torq32 and tB["NR32_C_K8"]["z_below_torquato_ub"] > 50.0
    assert tB["NR32_C_K8"]["G_hat"] < tB["BCH32_K8"]["G_hat"]
    for row in list(tA.values()) + list(tB.values()):
        assert float(row["sigma_G"]) <= 2.0e-6
        assert abs(float(row["z_verif"])) < 3.5

    s64 = fr["stage1d_64d_certified"]
    assert s64["ev_gate_passed"] is True
    assert float(s64["best_64d_gap_above_zador64_ub"]) <= 3.0e-4


def test_v13_verify_quantizers_32d_and_precision_entrypoint() -> None:
    verify_v13_32d_and_precision_audits(REPO_ROOT, samples_32d=128, seed=20261232)
