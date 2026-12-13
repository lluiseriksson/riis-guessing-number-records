import ast
import copy
from fractions import Fraction
import json
from pathlib import Path
import sys

import pytest

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "src"))
import verify_zero_float as vzf  # noqa: E402

CERT_DIR = REPO / "certificates"


def _write_tmp_json(tmp_path, name, obj):
    p = tmp_path / name
    p.write_text(json.dumps(obj), encoding="utf-8")
    return p


def _count_all_automorphisms(in_nbrs):
    """Exact backtracking count of ALL automorphisms of a 10-vertex directed/undirected graph."""
    n = len(in_nbrs)
    # Precompute in-degree and out-degree signatures for fast exact pruning
    out_nbrs = [frozenset(v for v in range(n) if u in in_nbrs[v]) for u in range(n)]
    sig = [(len(in_nbrs[v]), len(out_nbrs[v])) for v in range(n)]
    cands = [[w for w in range(n) if sig[w] == sig[v]] for v in range(n)]
    perm = [-1] * n
    used = [False] * n
    count = 0

    def dfs(v):
        nonlocal count
        if v == n:
            count += 1
            return
        for w in cands[v]:
            if used[w]:
                continue
            ok = True
            for u in range(v):
                if (u in in_nbrs[v]) != (perm[u] in in_nbrs[w]):
                    ok = False
                    break
                if (v in in_nbrs[u]) != (w in in_nbrs[perm[u]]):
                    ok = False
                    break
            if ok:
                perm[v] = w
                used[w] = True
                dfs(v + 1)
                used[w] = False
                perm[v] = -1

    dfs(0)
    return count


# --- Core Verification & Purity Tests (11 tests) ---

def test_ast_purity_zero_float():
    src = (REPO / "src" / "verify_zero_float.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_lits = [n for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
    float_calls = [
        n for n in ast.walk(tree)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float"
    ]
    forbidden = {"math", "numpy", "scipy", "flint", "sympy", "mpmath", "decimal", "ctypes"}
    bad_imports = []
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            for alias in n.names:
                if alias.name.split(".")[0] in forbidden:
                    bad_imports.append(alias.name)
        elif isinstance(n, ast.ImportFrom) and n.module:
            if n.module.split(".")[0] in forbidden:
                bad_imports.append(n.module)
    assert (len(float_lits), len(float_calls), len(bad_imports)) == (0, 0, 0)


def test_full_end_to_end_verification():
    summary = vzf.run_all_verifications(CERT_DIR)
    assert summary["R_minus_4block"] == "14836/2217"
    assert summary["R_minus_primal"] == "14836/2217"
    assert summary["R_minus_gap_vs_Gurpinar"] == "7/67988"
    assert summary["beta_IC_R_minus"] == "7334/2217"
    assert summary["R_minus_3block"] == "1586/237"
    assert summary["R_L_1block"] == "359/53"
    assert summary["Ingleton_R_minus"] == "20/3"
    assert summary["Ingleton_R_L"] == "27/4"


def test_automorphism_groups_exact_maximality():
    in_rm = vzf.make_in_nbrs_R_minus()
    in_rl = vzf.make_in_nbrs_R_L()
    assert _count_all_automorphisms(in_rm) == 8
    assert _count_all_automorphisms(in_rl) == 12


def test_graph_degrees_and_edge_counts():
    in_rm = vzf.make_in_nbrs_R_minus()
    in_rl = vzf.make_in_nbrs_R_L()
    # R^- is undirected with 26 edges => sum of degrees = 52
    assert sum(len(s) for s in in_rm) == 52
    for u in range(10):
        for v in in_rm[u]:
            assert u in in_rm[v]
    # R_L adds edge (8,9) (undirected, +2) and directed 7->0, 8->0, 9->0 (+3) => sum = 57
    assert sum(len(s) for s in in_rl) == 57
    assert in_rl[0] == frozenset(range(1, 10))


def test_orbit_counts():
    g_rm = vzf.generate_group([
        vzf.perm_from_cycles([(1, 8), (2, 10, 5, 9), (3, 7, 4, 6)]),
        vzf.perm_from_cycles([(2, 5), (3, 6), (4, 7)]),
    ])
    g_rl = vzf.generate_group([
        vzf.perm_from_cycles([(2, 5), (3, 6), (4, 7)]),
        vzf.perm_from_cycles([(2, 6), (3, 5), (8, 10)]),
        vzf.perm_from_cycles([(2, 4), (5, 7), (8, 9)]),
    ])
    _, orbs_rm = vzf.compute_orbits(g_rm, 10)
    _, orbs_rl = vzf.compute_orbits(g_rl, 10)
    assert len(orbs_rm) == 186
    assert len(orbs_rl) == 148


def test_ablation_lattice_strict_4way_synergy_and_antigreedy():
    ab = json.loads((CERT_DIR / "R_minus_ablation_16.json").read_text(encoding="utf-8"))
    assert len(ab) == 16
    by_key = {frozenset(x["subset"]): Fraction(x["num"], x["den"]) for x in ab}
    full4 = by_key[frozenset(["1a", "1b", "1c", "orb12"])]
    assert full4 == Fraction(14836, 2217)
    # Monotonicity across every inclusion S subset T
    for s, vs in by_key.items():
        for t, vt in by_key.items():
            if s.issubset(t):
                assert vt <= vs
    # Strict 4-way synergy: EVERY 3-block subset is strictly worse than full4!
    for drop in ["1a", "1b", "1c", "orb12"]:
        sub3 = frozenset(["1a", "1b", "1c", "orb12"]) - {drop}
        assert by_key[sub3] > full4
    # Anti-greedy inversion: orb12 is strictly weakest alone, yet 1a+1c+orb12 beats 1a+1b+1c!
    for other in ["1a", "1b", "1c"]:
        assert by_key[frozenset(["orb12"])] > by_key[frozenset([other])]
    assert by_key[frozenset(["1a", "1c", "orb12"])] == Fraction(1586, 237)
    assert by_key[frozenset(["1a", "1b", "1c"])] == Fraction(1847, 276)
    assert by_key[frozenset(["1a", "1c", "orb12"])] < by_key[frozenset(["1a", "1b", "1c"])]


def test_independent_sympy_rational_crosscheck():
    sympy = pytest.importorskip("sympy")
    in_rm = vzf.make_in_nbrs_R_minus()
    g_rm = vzf.generate_group([
        vzf.perm_from_cycles([(1, 8), (2, 10, 5, 9), (3, 7, 4, 6)]),
        vzf.perm_from_cycles([(2, 5), (3, 6), (4, 7)]),
    ])
    oid, orbs = vzf.compute_orbits(g_rm, 10)
    data = json.loads((CERT_DIR / "R_minus_14836_2217_exact.json").read_text(encoding="utf-8"))
    lem_map = {
        lem["name"]: {int(k): sympy.Integer(v) for k, v in lem["target_orb_coeffs"].items()}
        for lem in data["lemmas"]
    }
    acc = [sympy.Integer(0)] * len(orbs)
    rhs = sympy.Integer(0)
    full = 1023
    for item in data["master"]["ub_terms"]:
        w = sympy.Integer(item["w"])
        assert w > 0
        tag = item["tag"]
        if tag[0] == "mono":
            acc[oid[full ^ (1 << tag[1])]] += w
            acc[oid[full]] -= w
        elif tag[0] == "sub":
            i, j, sm = tag[1], tag[2], tag[3]
            bi, bj = 1 << i, 1 << j
            acc[oid[sm | bi | bj]] += w
            acc[oid[sm]] += w
            acc[oid[sm | bi]] -= w
            acc[oid[sm | bj]] -= w
        elif tag[0] == "unit":
            acc[oid[1 << tag[1]]] += w
            rhs += w
        elif tag[0] == "lemma":
            for o, c in lem_map[tag[1]].items():
                acc[o] += w * c
    for item in data["master"]["eq_terms"]:
        w = sympy.Integer(item["w"])
        tag = item["tag"]
        if tag[0] == "empty":
            acc[oid[0]] += w
        elif tag[0] == "sight":
            mi = sum(1 << u for u in in_rm[tag[1]])
            acc[oid[mi | (1 << tag[1])]] += w
            acc[oid[mi]] -= w
    for item in data["master"]["slack_terms"]:
        acc[item["orb"]] -= sympy.Integer(item["w"])
    den = sympy.Integer(data["bound_den"])
    for o in range(len(orbs)):
        assert acc[o] == (den if o == oid[full] else sympy.Integer(0))
    assert sympy.Rational(rhs, den) == sympy.Rational(14836, 2217)


def test_primal_dual_complementary_slackness():
    in_rm = vzf.make_in_nbrs_R_minus()
    g_rm = vzf.generate_group([
        vzf.perm_from_cycles([(1, 8), (2, 10, 5, 9), (3, 7, 4, 6)]),
        vzf.perm_from_cycles([(2, 5), (3, 6), (4, 7)]),
    ])
    oid, _ = vzf.compute_orbits(g_rm, 10)
    cdata = json.loads((CERT_DIR / "R_minus_14836_2217_exact.json").read_text(encoding="utf-8"))
    pdata = json.loads((CERT_DIR / "R_minus_14836_2217_primal.json").read_text(encoding="utf-8"))
    h = pdata["h_orb_num"]
    # Every active lemma in Master MUST be tight (= 0) on the exact primal witness!
    for lem in cdata["lemmas"]:
        val = sum(int(c) * h[int(o)] for o, c in lem["target_orb_coeffs"].items())
        assert val == 0


def test_rl_single_block_redundancy_and_compactness():
    rl = json.loads((CERT_DIR / "RL_359_53_exact.json").read_text(encoding="utf-8"))
    assert len(rl["lemmas"]) == 2
    # Both lemmas come from the SAME single 3-step block RL 1a!
    assert rl["lemmas"][0]["steps"] == rl["lemmas"][1]["steps"]
    assert rl["reduced_num"] == 359 and rl["reduced_den"] == 53


def test_ingleton_single_inequality_collapse():
    irm = json.loads((CERT_DIR / "Ingleton_R-_exact.json").read_text(encoding="utf-8"))
    irl = json.loads((CERT_DIR / "Ingleton_RL_exact.json").read_text(encoding="utf-8"))
    assert len(irm["active_ingleton_quads"]) == 1
    assert len(irl["active_ingleton_quads"]) == 1
    assert Fraction(irm["bound_num"], irm["bound_den"]) == Fraction(20, 3)
    assert Fraction(irl["bound_num"], irl["bound_den"]) == Fraction(27, 4)


def test_headline_strict_inequality_chain():
    q_ing = Fraction(20, 3)
    q_4 = Fraction(14836, 2217)
    q_3 = Fraction(1586, 237)
    q_g = Fraction(1847, 276)
    q_b = Fraction(59767, 8929)
    q_s = Fraction(114, 17)
    assert q_ing < q_4 < q_3 < q_g < q_b < q_s
    assert q_g - q_4 == Fraction(7, 67988)
    assert q_g - q_3 == Fraction(1, 21804)
    assert (10 - q_4) == Fraction(7334, 2217)


# --- 15 Adversarial Negative Controls ---

def _load_main_cert():
    return json.loads((CERT_DIR / "R_minus_14836_2217_exact.json").read_text(encoding="utf-8"))


def _rm_setup():
    in_rm = vzf.make_in_nbrs_R_minus()
    g_rm = vzf.generate_group([
        vzf.perm_from_cycles([(1, 8), (2, 10, 5, 9), (3, 7, 4, 6)]),
        vzf.perm_from_cycles([(2, 5), (3, 6), (4, 7)]),
    ])
    return in_rm, g_rm


def test_neg_01_non_bijective_perm():
    in_rm, _ = _rm_setup()
    with pytest.raises(ValueError, match="Non-bijective"):
        vzf.verify_automorphism_group(in_rm, [(0, 0, 2, 3, 4, 5, 6, 7, 8, 9)])


def test_neg_02_non_automorphism_perm():
    in_rm, _ = _rm_setup()
    # Swap vertices 0 and 1 (not an automorphism of R^-)
    with pytest.raises(ValueError, match="fails to preserve"):
        vzf.verify_automorphism_group(in_rm, [(1, 0, 2, 3, 4, 5, 6, 7, 8, 9)])


def test_neg_03_overlapping_Z_and_Y(tmp_path):
    in_rm, g_rm = _rm_setup()
    c = _load_main_cert()
    c["lemmas"][0]["steps"] = [[[1], [1, 2]]]
    p = _write_tmp_json(tmp_path, "bad.json", c)
    with pytest.raises(ValueError, match="not disjoint"):
        vzf.verify_master_cert(p, in_rm, g_rm)


def test_neg_04_out_of_range_copy_index(tmp_path):
    in_rm, g_rm = _rm_setup()
    c = _load_main_cert()
    c["lemmas"][0]["steps"] = [[[1], [10]]]
    p = _write_tmp_json(tmp_path, "bad.json", c)
    with pytest.raises(ValueError, match="out of range"):
        vzf.verify_master_cert(p, in_rm, g_rm)


def test_neg_05_nonpositive_lemma_weight(tmp_path):
    in_rm, g_rm = _rm_setup()
    c = _load_main_cert()
    c["lemmas"][0]["ub_terms"][0]["w"] = -1
    p = _write_tmp_json(tmp_path, "bad.json", c)
    with pytest.raises(ValueError, match="non-positive ub weight"):
        vzf.verify_master_cert(p, in_rm, g_rm)


def test_neg_06_invalid_submodularity_mask_overlap(tmp_path):
    in_rm, g_rm = _rm_setup()
    c = _load_main_cert()
    for t in c["lemmas"][0]["ub_terms"]:
        if t["tag"][0] == "sub":
            i = t["tag"][1]
            t["tag"][3] |= (1 << i)
            break
    p = _write_tmp_json(tmp_path, "bad.json", c)
    with pytest.raises(ValueError, match="invalid sub mask"):
        vzf.verify_master_cert(p, in_rm, g_rm)


def test_neg_07_invalid_submodularity_indices(tmp_path):
    in_rm, g_rm = _rm_setup()
    c = _load_main_cert()
    for t in c["lemmas"][0]["ub_terms"]:
        if t["tag"][0] == "sub":
            t["tag"][1], t["tag"][2] = t["tag"][2], t["tag"][1]
            break
    p = _write_tmp_json(tmp_path, "bad.json", c)
    with pytest.raises(ValueError, match="invalid sub indices"):
        vzf.verify_master_cert(p, in_rm, g_rm)


def test_neg_08_corrupted_ci_tag(tmp_path):
    in_rm, g_rm = _rm_setup()
    c = _load_main_cert()
    c["lemmas"][0]["eq_terms"][0]["tag"][2] ^= 1
    p = _write_tmp_json(tmp_path, "bad.json", c)
    with pytest.raises(ValueError, match="invalid CI tag"):
        vzf.verify_master_cert(p, in_rm, g_rm)


def test_neg_09_perturbed_lemma_weight_residual(tmp_path):
    in_rm, g_rm = _rm_setup()
    c = _load_main_cert()
    c["lemmas"][3]["ub_terms"][0]["w"] += 1
    p = _write_tmp_json(tmp_path, "bad.json", c)
    with pytest.raises(ValueError, match="residual mismatch"):
        vzf.verify_master_cert(p, in_rm, g_rm)


def test_neg_10_nonpositive_master_weight(tmp_path):
    in_rm, g_rm = _rm_setup()
    c = _load_main_cert()
    c["master"]["ub_terms"][0]["w"] = 0
    p = _write_tmp_json(tmp_path, "bad.json", c)
    with pytest.raises(ValueError, match="non-positive master ub weight"):
        vzf.verify_master_cert(p, in_rm, g_rm)


def test_neg_11_perturbed_master_bound_num(tmp_path):
    in_rm, g_rm = _rm_setup()
    c = _load_main_cert()
    c["bound_num"] -= 1
    p = _write_tmp_json(tmp_path, "bad.json", c)
    with pytest.raises(ValueError, match="rhs_sum"):
        vzf.verify_master_cert(p, in_rm, g_rm)


def test_neg_12_unverified_lemma_injected(tmp_path):
    in_rm, g_rm = _rm_setup()
    c = _load_main_cert()
    c["master"]["ub_terms"].append({"w": 1, "rhs": 0, "tag": ["lemma", "FAKE_LEMMA"]})
    p = _write_tmp_json(tmp_path, "bad.json", c)
    with pytest.raises(ValueError, match="unverified lemma"):
        vzf.verify_master_cert(p, in_rm, g_rm)


def test_neg_13_ingleton_rejected_when_disallowed():
    in_rm, g_rm = _rm_setup()
    with pytest.raises(ValueError, match="unverified lemma"):
        vzf.verify_master_cert(CERT_DIR / "Ingleton_R-_exact.json", in_rm, g_rm, allow_ingleton=False)


def test_neg_14_primal_witness_sight_violation(tmp_path):
    in_rm, g_rm = _rm_setup()
    p_orig = json.loads((CERT_DIR / "R_minus_14836_2217_primal.json").read_text(encoding="utf-8"))
    oid, _ = vzf.compute_orbits(g_rm, 10)
    m_in = sum(1 << u for u in in_rm[0])
    p_orig["h_orb_num"][oid[m_in]] -= 1
    p = _write_tmp_json(tmp_path, "bad_primal.json", p_orig)
    with pytest.raises(ValueError, match="Sight equality violated"):
        vzf.verify_primal_witness(p, CERT_DIR / "R_minus_14836_2217_exact.json", in_rm, g_rm)


def test_neg_15_primal_witness_submodularity_violation(tmp_path):
    in_rm, g_rm = _rm_setup()
    p_orig = json.loads((CERT_DIR / "R_minus_14836_2217_primal.json").read_text(encoding="utf-8"))
    # Increase H(V) by 10000 to break submodularity / sight
    oid, _ = vzf.compute_orbits(g_rm, 10)
    p_orig["h_orb_num"][oid[3]] += 5000
    p = _write_tmp_json(tmp_path, "bad_primal2.json", p_orig)
    with pytest.raises(ValueError, match="Submodularity violated"):
        vzf.verify_primal_witness(p, CERT_DIR / "R_minus_14836_2217_exact.json", in_rm, g_rm)
