import sys, time, json
from fractions import Fraction
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

sys.path.insert(0, "/srv/work/pc-main/probe-p15-riis")
sys.path.insert(0, "/srv/work/pc-main/p15-riis-guessing-records/scripts")
from ipm_core import in_Rminus, in_RL, G_Rminus, G_RL, compute_orbits, build_and_solve_ipm
from extract_exact_Rminus import extract_sparse_rational_lemma
from extract_all_secondary import extract_master_exact
from benders_master import separate_one_block
from diag_cond_ing import precompute_cond_ing

cert148 = json.load(open("/srv/work/pc-main/p15-riis-guessing-records/certificates/R_minus_14836_2217_exact.json"))
L1_target = {int(k): v for k, v in cert148["lemmas"][0]["target_orb_coeffs"].items()}
L2_target = {int(k): v for k, v in cert148["lemmas"][1]["target_orb_coeffs"].items()}
L3_target = {int(k): v for k, v in cert148["lemmas"][2]["target_orb_coeffs"].items()}
L4_target = {int(k): v for k, v in cert148["lemmas"][3]["target_orb_coeffs"].items()}

# 1. Finish the single remaining subset of the 16-subset ablation lattice: 1b + 1c + orb12!
G_1b  = [((3, 4), (9,)), ((6,), (10, 4, 9))]
G_1c  = [((5, 6), ()), ((7,), (6, 11))]
orb12 = [((1, 3), (9,)), ((6,), (3, 11, 9))]
print("=== 1. Final ablation subset: 1b+1c+orb12 ===", flush=True)
v_234, f_234, _, _ = build_and_solve_ipm("1b+1c+orb12", in_Rminus, G_Rminus, [G_1b, G_1c, orb12])

ablation_16 = [
    {"subset": [], "frac": "114/17", "num": 114, "den": 17},
    {"subset": ["1a"], "frac": "897/134", "num": 897, "den": 134},
    {"subset": ["1b"], "frac": "1473/220", "num": 1473, "den": 220},
    {"subset": ["1c"], "frac": "502/75", "num": 502, "den": 75},
    {"subset": ["orb12"], "frac": "248/37", "num": 248, "den": 37},
    {"subset": ["1a", "1b"], "frac": "2771/414", "num": 2771, "den": 414},
    {"subset": ["1a", "1c"], "frac": "87/13", "num": 87, "den": 13},
    {"subset": ["1a", "orb12"], "frac": "937/140", "num": 937, "den": 140},
    {"subset": ["1b", "1c"], "frac": "6485/969", "num": 6485, "den": 969},
    {"subset": ["1b", "orb12"], "frac": "703/105", "num": 703, "den": 105},
    {"subset": ["1c", "orb12"], "frac": "4745/709", "num": 4745, "den": 709},
    {"subset": ["1a", "1b", "1c"], "frac": "1847/276", "num": 1847, "den": 276},
    {"subset": ["1a", "1b", "orb12"], "frac": "937/140", "num": 937, "den": 140},
    {"subset": ["1a", "1c", "orb12"], "frac": "1586/237", "num": 1586, "den": 237},
    {"subset": ["1b", "1c", "orb12"], "frac": str(f_234), "num": f_234.numerator, "den": f_234.denominator},
    {"subset": ["1a", "1b", "1c", "orb12"], "frac": "14836/2217", "num": 14836, "den": 2217},
]
with open("/srv/work/pc-main/p15-riis-guessing-records/certificates/R_minus_ablation_16.json", "w") as f:
    json.dump(ablation_16, f, indent=2)

# 2. Check exact Master bounds using subsets of the 4 lemmas {L1, L2, L3, L4}:
print("\n=== 2. Exact Master certs from {L1,L2,L3} (Gurpinar 1847/276) and {L1,L3,L4} (3-block 1586/237!) ===", flush=True)
obj_1847, D_1847, N_1847, m_1847 = extract_master_exact("R-_1847_276", in_Rminus, G_Rminus,
    [("L1_G1a", L1_target), ("L2_G1b", L2_target), ("L3_G1c", L3_target)])
obj_3blk, D_3blk, N_3blk, m_3blk = extract_master_exact("R-_3blk_1a1corb12", in_Rminus, G_Rminus,
    [("L1_G1a", L1_target), ("L3_G1c", L3_target), ("L4_orb12", L4_target)])
with open("/srv/work/pc-main/p15-riis-guessing-records/certificates/R_minus_3block_1586_237_exact.json", "w") as f:
    json.dump({
        "graph": "R_minus", "bound_num": N_3blk, "bound_den": D_3blk,
        "reduced_num": obj_3blk.numerator, "reduced_den": obj_3blk.denominator,
        "master": m_3blk,
        "lemmas": [cert148["lemmas"][0], cert148["lemmas"][2], cert148["lemmas"][3]],
    }, f, indent=2)

# 3. Also extract L5_newB exact certificate (proving 1586/237 via {1a, 1b, 1c, new_B} independently!)
print("\n=== 3. Exact certificate for independent block L5_newB ===", flush=True)
oid_Rm, orbs_Rm = compute_orbits(G_Rminus, 10)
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
obj_nB, D_nB, N_nB, m_nB = extract_master_exact("R-_newB_1586_237", in_Rminus, G_Rminus,
    [("L1_G1a", L1_target), ("L2_G1b", L2_target), ("L3_G1c", L3_target), ("L5_newB", L5_target)])
with open("/srv/work/pc-main/p15-riis-guessing-records/certificates/R_minus_newB_1586_237_exact.json", "w") as f:
    json.dump({
        "graph": "R_minus", "bound_num": N_nB, "bound_den": D_nB,
        "reduced_num": obj_nB.numerator, "reduced_den": obj_nB.denominator,
        "master": m_nB,
        "lemmas": [cert148["lemmas"][0], cert148["lemmas"][1], cert148["lemmas"][2], cert_L5],
    }, f, indent=2)

# 4. Exact rational Ingleton Collapse certificates: R^- = 20/3, R_L = 27/4!
print("\n=== 4. Exact rational Ingleton Collapse certificates ===", flush=True)
A_arr, B_arr, C_arr, D_arr = precompute_cond_ing()
full = (1 << 10) - 1
def extract_ingleton_cert(gname, in_n, G, exp_q):
    oid, orbs = compute_orbits(G, 10)
    nvar = len(orbs)
    cur_lemmas = []
    for rd in range(3):
        ub_r, ub_c, ub_v, ub_rhs = [], [], [], []
        seen = set(); n_ub = 0
        def au(d, rhs):
            nonlocal n_ub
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
    act_ing = [t["tag"][1] for t in m_q["ub_terms"] if t["tag"][0] == "lemma"]
    print(f"  Ingleton {gname} uses ONLY {len(act_ing)} active conditional Ingleton inequalities!", flush=True)
    with open(f"/srv/work/pc-main/p15-riis-guessing-records/certificates/Ingleton_{gname}_exact.json", "w") as f:
        json.dump({"graph": gname, "bound_num": N_q, "bound_den": D_q,
                   "reduced_num": obj_q.numerator, "reduced_den": obj_q.denominator,
                   "active_ingleton_quads": act_ing, "master": m_q}, f, indent=2)

extract_ingleton_cert("R-", in_Rminus, G_Rminus, Fraction(20, 3))
extract_ingleton_cert("RL", in_RL, G_RL, Fraction(27, 4))
print("\nALL DONE!", flush=True)
