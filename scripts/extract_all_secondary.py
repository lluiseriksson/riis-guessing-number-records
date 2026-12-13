import sys, time, json
from fractions import Fraction
from math import gcd, lcm
from itertools import combinations
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import flint

sys.path.insert(0, "/srv/work/pc-main/probe-p15-riis")
sys.path.insert(0, "/srv/work/pc-main/p15-riis-guessing-records/scripts")
from ipm_core import in_Rminus, in_RL, G_Rminus, G_RL, compute_orbits, build_and_solve_ipm
from extract_exact_Rminus import build_block_for_dual, extract_sparse_rational_lemma

# ---------------------------------------------------------------------------
# Helper: extract exact rational Master bound + primal witness from a list of
#         exact integer lemmas on (in_n, G)
# ---------------------------------------------------------------------------
def extract_master_exact(name, in_n, G, lemma_specs):
    """lemma_specs: list of (lname, target_orb_dict)"""
    orbit_id, orbits = compute_orbits(G, 10)
    nvar = len(orbits)
    ub_rows = []; seen = set()
    def add_ub(d, rhs, tag):
        d = {k: v for k, v in d.items() if v != 0}
        if not d: return
        key = (tuple(sorted(d.items())), rhs)
        if key in seen: return
        seen.add(key); ub_rows.append((d, rhs, tag))
    full = (1 << 10) - 1
    for i in range(10):
        add_ub({orbit_id[full ^ (1<<i)]: 1, orbit_id[full]: -1}, 0, ("mono", i))
    for i in range(10):
        bi = 1 << i
        for j in range(i+1, 10):
            bj = 1 << j; bij = bi | bj
            for S in range(1 << 10):
                if S & bij: continue
                d = {}
                for m, c in [(S|bij, 1), (S, 1), (S|bi, -1), (S|bj, -1)]:
                    o = orbit_id[m]; d[o] = d.get(o, 0) + c
                add_ub(d, 0, ("sub", i, j, S))
    for v in range(10):
        add_ub({orbit_id[1<<v]: 1}, 1, ("unit", v))
    for lname, tgt in lemma_specs:
        add_ub(dict(tgt), 0, ("lemma", lname))

    eq_rows = [({orbit_id[0]: 1}, ("empty",))]
    seen_eq = set()
    for v in range(10):
        m_in = sum(1<<u for u in in_n[v])
        o1, o2 = orbit_id[m_in | (1<<v)], orbit_id[m_in]
        k = (min(o1, o2), max(o1, o2))
        if o1 != o2 and k not in seen_eq:
            seen_eq.add(k); eq_rows.append(({o1: 1, o2: -1}, ("sight", v)))

    n_ub = len(ub_rows); n_eq = len(eq_rows)
    n_cols = n_ub + 2 * n_eq + nvar
    r_i, c_i, v_i = [], [], []
    c_obj = np.zeros(n_cols)
    for r, (d, rhs, _) in enumerate(ub_rows):
        c_obj[r] = float(rhs)
        for o, coeff in d.items(): r_i.append(o); c_i.append(r); v_i.append(float(coeff))
    for e, (d, _) in enumerate(eq_rows):
        for o, coeff in d.items():
            r_i.append(o); c_i.append(n_ub + 2*e);     v_i.append(float(coeff))
            r_i.append(o); c_i.append(n_ub + 2*e + 1); v_i.append(float(-coeff))
    for o in range(nvar):
        r_i.append(o); c_i.append(n_ub + 2*n_eq + o); v_i.append(-1.0)
    M = coo_matrix((v_i, (r_i, c_i)), shape=(nvar, n_cols)).tocsr()
    b_vec = np.zeros(nvar); b_vec[orbit_id[full]] = 1.0
    res = linprog(c_obj, A_eq=M, b_eq=b_vec, bounds=(0, None), method='highs-ipm')
    assert res.success
    x = res.x
    act = [j for j in range(n_cols) if x[j] > 1e-10]
    aug = flint.fmpq_mat(nvar, len(act) + 1)
    for ci, j in enumerate(act):
        if j < n_ub: d = ub_rows[j][0]
        elif j < n_ub + 2*n_eq:
            e = (j - n_ub) // 2; sgn = 1 if (j - n_ub) % 2 == 0 else -1
            d = {o: sgn * c for o, c in eq_rows[e][0].items()}
        else: d = {j - n_ub - 2*n_eq: -1}
        for o, c in d.items(): aug[o, ci] = c
    aug[orbit_id[full], len(act)] = 1
    rref_mat, rank = aug.rref()
    pivs = []
    for ri in range(rank):
        for ci in range(len(act) + 1):
            if rref_mat[ri, ci] != 0: pivs.append((ri, ci)); break
    assert all(ci < len(act) for _, ci in pivs)
    sol = [Fraction(0)] * len(act)
    for ri, ci in pivs:
        q = rref_mat[ri, len(act)]
        sol[ci] = Fraction(int(q.p), int(q.q))
    assert all(w >= 0 for w in sol)
    obj_q = sum(sol[ci] * ub_rows[j][1] for ci, j in enumerate(act) if j < n_ub and ub_rows[j][1] != 0)
    L = 1
    for w in sol:
        if w != 0: L = lcm(L, w.denominator)
    ints = [int(w * L) for w in sol]
    g = L
    for v in ints:
        if v != 0: g = gcd(g, abs(v))
    L //= g; ints = [v // g for v in ints]
    master_ub, master_eq, master_slack = [], [], []
    for ci, j in enumerate(act):
        if ints[ci] == 0: continue
        if j < n_ub: master_ub.append({"w": ints[ci], "rhs": ub_rows[j][1], "tag": list(ub_rows[j][2])})
        elif j < n_ub + 2*n_eq:
            e = (j - n_ub) // 2; sgn = 1 if (j - n_ub) % 2 == 0 else -1
            master_eq.append({"w": sgn * ints[ci], "tag": list(eq_rows[e][1])})
        else: master_slack.append({"w": ints[ci], "orb": j - n_ub - 2*n_eq})
    print(f"  [Master {name}] EXACT BOUND = {obj_q} ({float(obj_q):.10f}), D={L}, N={int(obj_q*L)}, terms={len(master_ub)+len(master_eq)+len(master_slack)}", flush=True)
    return obj_q, L, int(obj_q * L), {"ub_terms": master_ub, "eq_terms": master_eq, "slack_terms": master_slack}

# ---------------------------------------------------------------------------
if __name__ == "__main__":
    # 1. Exact rational primal witness for R^- = 14836/2217!
    # ---------------------------------------------------------------------------
    print("=== 1. Verify exact rational primal witness h* for R^- = 14836/2217 ===", flush=True)
    h_raw = np.load("/srv/work/pc-main/probe-p15-riis/h_orb_14836.npy")
    h_exact_num = [int((Fraction(float(v)).limit_denominator(50000) * 4434)) for v in h_raw]
    # Verify exact feasibility on ALL Base Shannon + Graph + L1..L4!
    oid_Rm, orbs_Rm = compute_orbits(G_Rminus, 10)
    assert h_exact_num[oid_Rm[0]] == 0
    assert h_exact_num[oid_Rm[(1<<10)-1]] == 29672  # 29672 / 4434 = 14836 / 2217!
    for v in range(10):
        assert h_exact_num[oid_Rm[1<<v]] <= 4434
        m_in = sum(1<<u for u in in_Rminus[v])
        assert h_exact_num[oid_Rm[m_in | (1<<v)]] == h_exact_num[oid_Rm[m_in]]
    full = (1<<10) - 1
    for i in range(10):
        assert h_exact_num[oid_Rm[full ^ (1<<i)]] <= h_exact_num[oid_Rm[full]]
    for i in range(10):
        bi = 1<<i
        for j in range(i+1, 10):
            bj = 1<<j; bij = bi|bj
            for S in range(1024):
                if S & bij: continue
                assert h_exact_num[oid_Rm[S|bij]] + h_exact_num[oid_Rm[S]] <= h_exact_num[oid_Rm[S|bi]] + h_exact_num[oid_Rm[S|bj]]
    cert148 = json.load(open("/srv/work/pc-main/p15-riis-guessing-records/certificates/R_minus_14836_2217_exact.json"))
    for lem in cert148["lemmas"]:
        s = sum(int(c) * h_exact_num[int(o)] for o, c in lem["target_orb_coeffs"].items())
        assert s == 0, f"Lemma {lem['name']} not tight on primal witness: {s}"
    print(f"  EXACT PRIMAL WITNESS VERIFIED: H(V) = {h_exact_num[oid_Rm[full]]}/4434 = 14836/2217, ALL 4 lemmas tight (= 0/4434)!", flush=True)
    with open("/srv/work/pc-main/p15-riis-guessing-records/certificates/R_minus_14836_2217_primal.json", "w") as f:
        json.dump({"den": 4434, "h_orb_num": h_exact_num}, f, indent=2)
    
    # ---------------------------------------------------------------------------
    # 2. Complete 2^4 = 16-subset exact ablation lattice for {1a, 1b, 1c, orb12}!
    # ---------------------------------------------------------------------------
    print("\n=== 2. Complete 16-subset exact ablation lattice on R^- ({1a, 1b, 1c, orb12}) ===", flush=True)
    blocks_map = {
        "1a":    [((1,), (2,))],
        "1b":    [((3, 4), (9,)), ((6,), (10, 4, 9))],
        "1c":    [((5, 6), ()), ((7,), (6, 11))],
        "orb12": [((1, 3), (9,)), ((6,), (3, 11, 9))],
    }
    bnames = ["1a", "1b", "1c", "orb12"]
    ablation = []
    # Empty set = Shannon = 114/17
    ablation.append({"subset": [], "val": 114/17, "frac": "114/17", "num": 114, "den": 17})
    for k in range(1, 5):
        for comb in combinations(bnames, k):
            lbl = "+".join(comb)
            val, frac, _, _ = build_and_solve_ipm(f"ab_{lbl}", in_Rminus, G_Rminus, [blocks_map[b] for b in comb], verbose=False)
            print(f"  subset={lbl:18s} => val={val:.12f} ({frac}, diff={abs(val-float(frac)):.2e})", flush=True)
            ablation.append({"subset": list(comb), "val": float(val), "frac": str(frac), "num": frac.numerator, "den": frac.denominator})
    with open("/srv/work/pc-main/p15-riis-guessing-records/certificates/R_minus_ablation_16.json", "w") as f:
        json.dump(ablation, f, indent=2)
    
    # ---------------------------------------------------------------------------
    # 3. Extract exact sparse integer Farkas certificate for R^- <= 1586/237 (new_B)!
    # ---------------------------------------------------------------------------
    print("\n=== 3. Extracting exact certificate for secondary record R^- <= 1586/237 (1a+1b+1c+new_B) ===", flush=True)
    # Get cut for new_B by separating hstar_Rminus.npy!
    from benders_master import separate_one_block
    H_G = np.load("/srv/work/pc-main/probe-p15-riis/hstar_Rminus.npy")
    h_orb_G = np.array([H_G[rep] for rep in orbs_Rm])
    new_B_steps = [((1, 2), (8,)), ((5,), (2, 11, 8))]
    tv, mu_nB, dt, _ = separate_one_block(("R-", new_B_steps, h_orb_G))
    nz = [(i, mu_nB[i]) for i in range(len(mu_nB)) if abs(mu_nB[i]) > 1e-10]
    scale = min(abs(v) for _, v in nz)
    rats = [(i, Fraction(v / scale).limit_denominator(1000)) for i, v in nz]
    L_nB = 1
    for _, f in rats: L_nB = lcm(L_nB, f.denominator)
    L5_target = {i: int((f * L_nB).numerator) for i, f in rats}
    print(f"  new_B cut: t*={tv:.8f}, nz={len(L5_target)}, LCM={L_nB}, max_coeff={max(abs(v) for v in L5_target.values())}", flush=True)
    cert_L5 = extract_sparse_rational_lemma("L5_newB", in_Rminus, G_Rminus, new_B_steps, L5_target)
    assert cert_L5 is not None
    # Check Master with L1, L2, L3, L5 -> 1586/237!
    L1_target = {int(k): v for k, v in cert148["lemmas"][0]["target_orb_coeffs"].items()}
    L2_target = {int(k): v for k, v in cert148["lemmas"][1]["target_orb_coeffs"].items()}
    L3_target = {int(k): v for k, v in cert148["lemmas"][2]["target_orb_coeffs"].items()}
    obj_1586, D_1586, N_1586, master_1586 = extract_master_exact("R-_1586_237", in_Rminus, G_Rminus,
        [("L1_G1a", L1_target), ("L2_G1b", L2_target), ("L3_G1c", L3_target), ("L5_newB", L5_target)])
    # Also check Master with L1, L2, L3 ONLY -> Gurpinar 1847/276!
    obj_1847, D_1847, N_1847, master_1847 = extract_master_exact("R-_1847_276", in_Rminus, G_Rminus,
        [("L1_G1a", L1_target), ("L2_G1b", L2_target), ("L3_G1c", L3_target)])
    with open("/srv/work/pc-main/p15-riis-guessing-records/certificates/R_minus_1586_237_exact.json", "w") as f:
        json.dump({
            "graph": "R_minus", "bound_num": N_1586, "bound_den": D_1586,
            "reduced_num": obj_1586.numerator, "reduced_den": obj_1586.denominator,
            "master": master_1586,
            "lemmas": [cert148["lemmas"][0], cert148["lemmas"][1], cert148["lemmas"][2], cert_L5],
        }, f, indent=2)
    
    # ---------------------------------------------------------------------------
    # 4. Exact rational certificates for Ingleton Collapse: R^- = 20/3, R_L = 27/4!
    # ---------------------------------------------------------------------------
    print("\n=== 4. Exact rational Ingleton Collapse certificates (R^- = 20/3, R_L = 27/4) ===", flush=True)
    for gname, in_n, G, exp_q in [("R-", in_Rminus, G_Rminus, Fraction(20, 3)), ("RL", in_RL, G_RL, Fraction(27, 4))]:
        oid, orbs = compute_orbits(G, 10)
        # Build conditional Ingleton inequalities violated at Shannon optimum
        # Wait: just run the exact 2-step cutting plane from diag_cond_ing and extract exact rational Master certificate!
        from diag_cond_ing import precompute_cond_ing
        A_arr, B_arr, C_arr, D_arr = precompute_cond_ing()
        # First solve Shannon LP to get violated Ingleton quadruples
        nvar = len(orbs)
        ing_lemmas = []
        # Find minimal set of conditional Ingleton cuts via 2 rounds
        cur_lemmas = []
        for rd in range(3):
            # Solve Master primal with cur_lemmas
            ub_r, ub_c, ub_v, ub_rhs = [], [], [], []
            seen = set(); n_ub = 0
            def au(d, rhs):
                global n_ub
                d = {k: v for k, v in d.items() if v != 0}
                if not d: return
                key = (tuple(sorted(d.items())), rhs)
                if key in seen: return
                seen.add(key)
                for k, v in d.items(): ub_r.append(n_ub); ub_c.append(k); ub_v.append(float(v))
                ub_rhs.append(float(rhs)); n_ub += 1
            for i in range(10): au({oid[full^(1<<i)]: 1, oid[full]: -1}, 0)
            for i in range(10):
                bi = 1<<i
                for j in range(i+1, 10):
                    bj = 1<<j; bij = bi|bj
                    for S in range(1024):
                        if S & bij: continue
                        d = {}
                        for m, c in [(S|bij,1),(S,1),(S|bi,-1),(S|bj,-1)]: o=oid[m]; d[o]=d.get(o,0)+c
                        au(d, 0)
            for v in range(10): au({oid[1<<v]: 1}, 1)
            for nm, tgt in cur_lemmas: au(tgt, 0)
            eq_r, eq_c, eq_v = [0], [oid[0]], [1.0]; n_eq = 1; se = set()
            for v in range(10):
                mi = sum(1<<u for u in in_n[v]); o1, o2 = oid[mi|(1<<v)], oid[mi]
                kk = (min(o1,o2), max(o1,o2))
                if o1 != o2 and kk not in se:
                    se.add(kk); eq_r.extend([n_eq, n_eq]); eq_c.extend([o1, o2]); eq_v.extend([1.0, -1.0]); n_eq += 1
            A_ub = coo_matrix((ub_v, (ub_r, ub_c)), shape=(n_ub, nvar)).tocsr()
            A_eq = coo_matrix((eq_v, (eq_r, eq_c)), shape=(n_eq, nvar)).tocsr()
            c_v = np.zeros(nvar); c_v[oid[full]] = -1.0
            res = linprog(c_v, A_ub=A_ub, b_ub=np.array(ub_rhs), A_eq=A_eq, b_eq=np.zeros(n_eq), bounds=(0, None), method='highs')
            H = np.array([res.x[oid[m]] for m in range(1024)])
            ing = (H[A_arr|B_arr] + H[A_arr|C_arr] + H[A_arr|D_arr] + H[B_arr|C_arr] + H[B_arr|D_arr]
                   - H[A_arr] - H[B_arr] - H[C_arr|D_arr] - H[A_arr|B_arr|C_arr] - H[A_arr|B_arr|D_arr])
            bad = np.flatnonzero(ing < -1e-7)
            if len(bad) == 0: break
            for k in bad[np.argsort(ing[bad])][:50]:
                a, b, cc, d_m = int(A_arr[k]), int(B_arr[k]), int(C_arr[k]), int(D_arr[k])
                d = {}
                for m, w in [(a,1),(b,1),(cc|d_m,1),(a|b|cc,1),(a|b|d_m,1),
                             (a|b,-1),(a|cc,-1),(a|d_m,-1),(b|cc,-1),(b|d_m,-1)]:
                    o = oid[m]; d[o] = d.get(o, 0) + w
                d = {o: w for o, w in d.items() if w != 0}
                cur_lemmas.append((f"ing_{a}_{b}_{cc}_{d_m}", d))
        obj_q, D_q, N_q, m_q = extract_master_exact(f"Ingleton_{gname}", in_n, G, cur_lemmas)
        assert obj_q == exp_q, f"{obj_q} != {exp_q}"
        # Keep only active Ingleton lemmas!
        act_ing = [t["tag"][1] for t in m_q["ub_terms"] if t["tag"][0] == "lemma"]
        print(f"  Ingleton {gname} uses ONLY {len(act_ing)} active conditional Ingleton inequalities: {act_ing}", flush=True)
        with open(f"/srv/work/pc-main/p15-riis-guessing-records/certificates/Ingleton_{gname}_exact.json", "w") as f:
            json.dump({"graph": gname, "bound_num": N_q, "bound_den": D_q,
                       "reduced_num": obj_q.numerator, "reduced_den": obj_q.denominator,
                       "active_ingleton_quads": act_ing, "master": m_q}, f, indent=2)
    
    print("\nALL SECONDARY CERTIFICATES EXTRACTED SUCCESSFULLY!", flush=True)
