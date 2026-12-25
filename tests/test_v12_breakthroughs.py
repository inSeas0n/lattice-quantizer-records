"""CPU-only CI verification tests for v1.2.x breakthroughs (Track 1A + Track 1B + pure-Lean D7+ < E7* + precision audits)."""

from __future__ import annotations

import hashlib
import json
import math
import os
import re
import sys
from pathlib import Path

import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(REPO_ROOT / "python"))
sys.path.insert(0, str(REPO_ROOT / "multishell_deeb" / "checks"))

from periodic_quantizer_core import (
    analyze_periodic_structure,
    cpu_periodic_cvp_exact,
    periodic_from_euclidean_shifts,
)
from periodic_zoo import (
    build_Dn_plus_periodic,
    build_nr_constA_compressed,
    build_P10c,
    get_nordstrom_robinson_pack,
)

from verify_quantizers import verify_cvp_voronoi_optimality, verify_nr16_bw16_proof


def test_track1a_multishell_certs_and_check_local() -> None:
    import check_local

    ms_dir = REPO_ROOT / "multishell_deeb"
    summary = json.loads(
        (ms_dir / "results" / "multishell_deeb_certification_summary.json").read_text(encoding="utf-8")
    )
    expected = {
        "Lambda22": ("56b94834f70c39b7", "b41edf7f759e776c", "single_shell_deeb"),
        "Lambda23dual": (
            "ebfa245240d7be10",
            "2d8a562e207ae33d",
            "multishell_deeb_reverse_facet_stratification",
        ),
        "Lambda22dual": (
            "6649e44865d7222e",
            "a8e6c8a9161a3c70",
            "multishell_deeb_reverse_facet_stratification",
        ),
    }

    for name, (exp_a, exp_ag, exp_mode) in expected.items():
        cert_path = ms_dir / "checks" / "certs" / f"{name}.json"
        cert = json.loads(cert_path.read_text(encoding="utf-8"))
        a_hash = hashlib.sha256(json.dumps(cert["gram"]).encode("utf-8")).hexdigest()[:16]
        ag_hash = hashlib.sha256(
            json.dumps({"A": cert["gram"], "gens": cert["generators"]}).encode("utf-8")
        ).hexdigest()[:16]
        assert a_hash == exp_a
        assert ag_hash == exp_ag

        meta = summary["certified_lattices"][name]
        assert meta["certified"] is True
        assert meta["mode"] == exp_mode
        assert float(meta["G_ub_trunc7_up"]) < float(meta["deeb_rhs_lb_trunc7"])
        assert float(meta["margin_pct_lb_trunc4"]) > 0.0

        receipt = json.loads((ms_dir / "results" / meta["receipt_file"]).read_text(encoding="utf-8"))
        assert receipt["certified"] is True
        if "bfs_shell_transitivity" in receipt:
            assert all(v["transitive"] is True for v in receipt["bfs_shell_transitivity"].values())
        if "shells" in receipt:
            assert len(receipt["shells"]) >= 2
            for sc in receipt["shells"]:
                assert sc["beyond_B_zero_cuts_verified"] is True
                assert int(sc["cap3_modes"].get("nonfinite_fallback", 0)) == 0
                assert float(sc["theta_lb_trunc7"]) > 0.0

        if name == "Lambda22":
            msg = check_local.check(str(cert_path))
            assert msg.startswith("ACCEPT ")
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
            w = np.zeros(N, dtype=np.int64)
            w[0] = 1
            bound, _ = check_local.commutant_bound(Rs, p, w, max_pairs=40)
            assert bound is not None and bound <= 2


def _strip_lean_comments(src: str) -> str:
    """Strip nested Lean block comments /- ... -/ and line comments -- ... ."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def test_lean_lexical_hygiene_all_modules() -> None:
    forbidden = re.compile(r"\b(sorry|admit|native_decide)\b")
    custom_axiom = re.compile(r"^\s*axiom\b", re.MULTILINE)
    lean_files: list[Path] = []
    for base in (REPO_ROOT / "lean", REPO_ROOT / "multishell_deeb" / "lean"):
        for dirpath, dirnames, filenames in os.walk(base):
            dirnames[:] = [d for d in dirnames if d != ".lake"]
            for fname in filenames:
                if fname.endswith(".lean"):
                    lean_files.append(Path(dirpath) / fname)
    assert len(lean_files) >= 43
    assert (REPO_ROOT / "lean" / "NR16SeparationCert.lean").exists()
    assert (REPO_ROOT / "lean" / "D7PlusSeparationCert.lean").exists()
    assert (REPO_ROOT / "lean" / "D7PlusSeparationCert_Neg.lean").exists()
    assert (REPO_ROOT / "lean" / "Schur32CeilingCert.lean").exists()
    assert (REPO_ROOT / "lean" / "Schur32CeilingCert_Neg.lean").exists()
    assert (REPO_ROOT / "lean" / "SteinerDichotomyCert.lean").exists()
    assert (REPO_ROOT / "lean" / "SteinerDichotomyCert_Neg.lean").exists()
    assert (REPO_ROOT / "multishell_deeb" / "lean" / "LatticeQuantizer" / "NR16VsBW16.lean").exists()
    assert (REPO_ROOT / "multishell_deeb" / "lean" / "LatticeQuantizer" / "D7PlusVsE7Dual.lean").exists()
    assert (REPO_ROOT / "multishell_deeb" / "lean" / "D7PlusVsE7DualAxioms.lean").exists()
    assert (REPO_ROOT / "multishell_deeb" / "lean" / "D7PlusVsE7DualNeg.lean").exists()
    for lf in lean_files:
        if lf.name.endswith("_Neg.lean") or lf.name.endswith("Neg.lean"):
            continue
        text = lf.read_text(encoding="utf-8")
        assert "\r\n" not in text, f"CRLF detected in {lf}"
        code_only = _strip_lean_comments(text)
        assert not forbidden.search(code_only), f"Forbidden Lean token in {lf}"
        assert not custom_axiom.search(code_only), f"Custom axiom in {lf}"


def test_track1b_periodic_champions_and_nr16_equivalence() -> None:
    pdata = json.loads(
        (REPO_ROOT / "data" / "periodic" / "periodic_quantizer_frontier_n7_20.json").read_text(
            encoding="utf-8"
        )
    )
    assert pdata["certified_sota_beating_dimensions"] == [7, 9, 10, 11, 12, 13, 14, 15, 16, 17]
    champions = pdata["champions"]
    assert len(champions) == 13

    rng = np.random.default_rng(20261211)
    for dim_str, rec in champions.items():
        n = int(dim_str)
        K = int(rec["K"])
        npz_path = REPO_ROOT / rec["artifact_npz"]
        assert npz_path.exists()
        blob = np.load(npz_path)
        L = np.asarray(blob["L"], dtype=np.float64)
        C = np.asarray(blob["C"], dtype=np.float64)
        assert L.shape == (n, n) and C.shape == (K, n)
        assert float(np.max(np.abs(np.triu(L, k=1)))) == 0.0
        assert abs(float(np.prod(np.diag(L))) / K - 1.0) < 1e-13
        assert bool(blob["is_nonlattice"]) is True
        assert float(blob["group_closure_defect"]) > 0.99
        assert float(blob["min_coset_sep"]) > 1.25
        if n in pdata["certified_sota_beating_dimensions"]:
            assert rec["beats_sota_certified"] is True
            assert float(rec["z_vs_sota"]) < -15.0
        else:
            assert rec["beats_sota_certified"] is False

        if n <= 16:
            st = analyze_periodic_structure(L, C)
            assert st["is_nonlattice"] is True
            assert st["covolume_err"] < 1e-13

        z = rng.random(n)
        d2, _, e, nodes = cpu_periodic_cvp_exact(L, C, z)
        assert nodes >= n
        assert abs(d2 - float(np.dot(e, e))) < 1e-11
        verify_cvp_voronoi_optimality(L, e)

    # Exact point-by-point identity: uncompressed K=256 (2Z^16 + N_16)/sqrt(2) vs compressed K=8 NR16
    nr_pack = get_nordstrom_robinson_pack()
    nr16 = nr_pack["nr16"].astype(np.float64)
    assert nr16.shape == (256, 16)
    L_nr, C_nr = build_nr_constA_compressed("NR16_256_d6")
    assert L_nr.shape == (16, 16) and C_nr.shape == (8, 16)
    L_nr_q, C_nr_q, _, _, Q_nr = periodic_from_euclidean_shifts(
        nr_pack["B_rm14"], nr_pack["nr_reps"].astype(np.float64), pin_first_coset=True
    )
    L_nr_inv = np.linalg.inv(L_nr_q)
    scale_raw = 1.0 / math.sqrt(2.0)
    for x in rng.uniform(0.0, 2.0, size=(8, 16)):
        diff = np.abs(x[None, :] - nr16)
        diff = np.minimum(diff, 2.0 - diff)
        d2_raw = float(np.min(np.sum(diff * diff, axis=1))) * (scale_raw**2)
        z_rot = np.mod((x * scale_raw) @ Q_nr.T @ L_nr_inv, 1.0)
        d2_comp, _, _, _ = cpu_periodic_cvp_exact(L_nr_q, C_nr_q, z_rot)
        assert abs(d2_comp - d2_raw) < 1e-12
    # Uncompressed pure-NumPy sanity check matches GPU NR16 estimate
    nr_chk = pdata["independent_numpy_nr16_check"]
    z_nr = (float(nr_chk["G_hat"]) - float(champions["16"]["G_hat"])) / math.hypot(
        float(nr_chk["sigma_hat"]), float(champions["16"]["sigma_hat"])
    )
    assert abs(z_nr) < 3.0


def test_track1b_zoo_constructors_and_v12_precision_audits() -> None:
    L7, C7 = build_Dn_plus_periodic(7)
    st7 = analyze_periodic_structure(L7, C7)
    assert st7["is_nonlattice"] is True and st7["effective_K"] == 2

    L10, C10 = build_P10c()
    assert L10.shape == (10, 10) and C10.shape == (40, 10)
    assert abs(float(np.prod(np.diag(L10))) / 40.0 - 1.0) < 1e-13

    n17 = json.loads((REPO_ROOT / "data" / "n17_268m_and_frontier_audit.json").read_text(encoding="utf-8"))
    assert int(n17["n17_268m_certification"]["babai_cv_268m"]["samples"]) == 268_435_456
    assert abs(float(n17["n17_268m_certification"]["erik_agrell_comparison"]["z_score"])) < 2.0

    brk = json.loads((REPO_ROOT / "data" / "s_star_precision_bracket_n17_19.json").read_text(encoding="utf-8"))
    for dim_s in ("17", "18", "19"):
        assert float(brk["dimensions"][dim_s]["wls_quad"]["kappa_hat"]) > 0.0

    curv = json.loads((REPO_ROOT / "data" / "aut_irrep_curvature_n20_23.json").read_text(encoding="utf-8"))
    for dim_s in ("20", "21", "22", "23"):
        assert curv["dimensions"][dim_s]["all_irreps_strictly_pd_5sigma"] is True


def test_nr16_bw16_zero_mc_separation_proof() -> None:
    verify_nr16_bw16_proof(REPO_ROOT)


def test_v13_metadata_doi_parity() -> None:
    """Enforce version (1.3.0) and minted Zenodo DOI parity across README, CFF, CodeMeta, Palomar & paper."""
    expected_doi = "10.5281/zenodo.25552938"
    readme = (REPO_ROOT / "README.md").read_text(encoding="utf-8")
    cff = (REPO_ROOT / "CITATION.cff").read_text(encoding="utf-8")
    codemeta = json.loads((REPO_ROOT / "codemeta.json").read_text(encoding="utf-8"))
    fyaml = (REPO_ROOT / "formalization.yaml").read_text(encoding="utf-8")
    paper_readme = (REPO_ROOT / "paper" / "README.md").read_text(encoding="utf-8")
    comp = json.loads((REPO_ROOT / "comparator.json").read_text(encoding="utf-8"))

    assert expected_doi in readme and "version      = {1.3.0}" in readme
    assert f'doi: "{expected_doi}"' in cff and 'version: "1.3.0"' in cff
    assert codemeta["version"] == "1.3.0" and codemeta["identifier"] == f"https://doi.org/{expected_doi}"
    assert f"https://doi.org/{expected_doi}" in fyaml
    assert "v1.3.0" in paper_readme and expected_doi in paper_readme
    assert set(comp["standalone_pure_init_certs"]) >= {
        "lean/LatticeQuantizerCRN.lean",
        "lean/NR16SeparationCert.lean",
        "lean/D7PlusSeparationCert.lean",
        "lean/Schur32CeilingCert.lean",
        "lean/SteinerDichotomyCert.lean",
    }


def _parse_lean_int_matrix(src: str, def_name: str, style: str) -> list[list[int]]:
    if style == "mathlib":
        m = re.search(rf"def\s+{def_name}\b.*?!!\[(.*?)\]", src, re.DOTALL)
        assert m is not None, f"Missing Mathlib matrix {def_name}"
        rows = [r.strip() for r in m.group(1).split(";") if r.strip()]
        return [[int(x.strip()) for x in row.split(",")] for row in rows]
    m = re.search(rf"def\s+{def_name}\b.*?:=\s*\[\s*(\[.*?\])\s*\]", src, re.DOTALL)
    assert m is not None, f"Missing Init matrix {def_name}"
    rows = re.findall(r"\[([^\[\]]+)\]", m.group(1))
    return [[int(x.strip()) for x in row.split(",")] for row in rows]


def test_d7plus_vs_e7dual_proof_consistency() -> None:
    e7_cert = json.loads(
        (REPO_ROOT / "multishell_deeb" / "checks" / "certs" / "E7dual.json").read_text(encoding="utf-8")
    )
    a_cert = np.asarray(e7_cert["gram"], dtype=np.int64)
    assert a_cert.shape == (7, 7)

    mathlib_src = (
        REPO_ROOT / "multishell_deeb" / "lean" / "LatticeQuantizer" / "D7PlusVsE7Dual.lean"
    ).read_text(encoding="utf-8")
    init_src = (REPO_ROOT / "lean" / "D7PlusSeparationCert.lean").read_text(encoding="utf-8")
    axioms_src = (
        REPO_ROOT / "multishell_deeb" / "lean" / "D7PlusVsE7DualAxioms.lean"
    ).read_text(encoding="utf-8")

    a_mathlib = np.asarray(_parse_lean_int_matrix(mathlib_src, "e7DualGram", "mathlib"), dtype=np.int64)
    r_mathlib = np.asarray(_parse_lean_int_matrix(mathlib_src, "e7RootGram", "mathlib"), dtype=np.int64)
    a_init = np.asarray(_parse_lean_int_matrix(init_src, "e7DualGram", "init"), dtype=np.int64)
    r_init = np.asarray(_parse_lean_int_matrix(init_src, "e7RootGram", "init"), dtype=np.int64)

    assert np.array_equal(a_mathlib, a_cert)
    assert np.array_equal(a_init, a_cert)
    assert np.array_equal(r_mathlib, r_init)
    assert np.array_equal(r_mathlib, r_mathlib.T)
    assert np.array_equal(a_cert @ r_mathlib, 2 * np.eye(7, dtype=np.int64))
    assert list(np.diag(r_mathlib)) == [2] * 7
    assert round(float(np.linalg.det(a_cert))) == 64
    assert round(float(np.linalg.det(r_mathlib))) == 2

    # Ensure Init-only certificate stays BEq-free (avoiding Classical.choice in Lean 4.36 Init)
    assert "==" not in _strip_lean_comments(init_src)

    # Every audited theorem in D7PlusVsE7DualAxioms.lean must be declared in D7PlusVsE7Dual.lean
    audited = re.findall(r"#print axioms LatticeQuantizer\.(\w+)", axioms_src)
    assert len(audited) == 19
    code_only = _strip_lean_comments(mathlib_src)
    for thm in audited:
        assert re.search(rf"\btheorem\s+{thm}\b", code_only), f"Missing audited theorem {thm}"

    # Exact rational bounds match empirical 7D champion in periodic_quantizer_frontier_n7_20.json
    pdata = json.loads(
        (REPO_ROOT / "data" / "periodic" / "periodic_quantizer_frontier_n7_20.json").read_text(
            encoding="utf-8"
        )
    )
    d7_rec = pdata["champions"]["7"]
    g_d7_exact = 178751 / 2457600
    g_e7_lb = 72747945969 / 1_000_000_000_000
    assert g_e7_lb - g_d7_exact > 1.3977e-5
    z_d7 = (float(d7_rec["G_hat"]) - g_d7_exact) / float(d7_rec["sigma_hat"])
    assert abs(z_d7) < 2.0
