import sys, time, json
from fractions import Fraction
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import flint

sys.path.insert(0, "/srv/work/pc-main/probe-p15-riis")
sys.path.insert(0, "/srv/work/pc-main/p15-riis-guessing-records/scripts")
from ipm_core import in_Rminus, in_RL, G_Rminus, G_RL, compute_orbits
from benders_master import separate_one_block
from extract_exact_Rminus import extract_sparse_rational_lemma
from extract_all_secondary import extract_master_exact

def extract_single_block_via_benders(name, gname, in_n, G, steps, exp_q):
    print(f"\n=== Extracting exact single-block Benders cert for {name} ({gname}, target {exp_q}) ===", flush=True)
    t0 = time.time()
    oid, orbs = compute_orbits(G, 10)
    nvar = len(orbs)
    full = (1 << 10) - 1
    # Run Benders rounds with ONLY this single block until val == exp_q!
    cur_lemmas = []
    for rd in range(1, 10):
        # Solve Master LP
        ub_r, ub_c, ub_v, ub_rhs = [], [], [], []
        seen = set(); n_ub = 0
        def au(d, rhs):
            nonlocal n_ub
            d = {k: v for k, v in d.items() if abs(v) > 1e-12}
            if not d: return
            mx = max(abs(v) for v in d.values())
            key = (tuple((k, round(v/mx, 7)) for k, v in sorted(d.items())), round(rhs/mx, 7))
            if key in seen: return
            seen.add(key)
            for k, v in d.items(): ub_r.append(n_ub); ub_c.append(k); ub_v.append(float(v))
            ub_rhs.append(float(rhs)); n_ub += 1
        for i in range(10): au({oid[full^(1<<i)]: 1.0, oid[full]: -1.0}, 0.0)
        for i in range(10):
            bi = 1<<i
            for j in range(i+1, 10):
                bj = 1<<j; bij = bi|bj
                for S in range(1024):
                    if S & bij: continue
                    d = {}
                    for m, c in [(S|bij,1.0),(S,1.0),(S|bi,-1.0),(S|bj,-1.0)]: o=oid[m]; d[o]=d.get(o,0.0)+c
                    au(d, 0.0)
        for v in range(10): au({oid[1<<v]: 1.0}, 1.0)
        for _, tgt in cur_lemmas: au(tgt, 0.0)
        eq_r, eq_c, eq_v = [0], [oid[0]], [1.0]; n_eq = 1; se = set()
        for v in range(10):
            mi = sum(1<<u for u in in_n[v]); o1, o2 = oid[mi|(1<<v)], oid[mi]
            kk = (min(o1,o2), max(o1,o2))
            if o1 != o2 and kk not in se:
                se.add(kk); eq_r.extend([n_eq, n_eq]); eq_c.extend([o1, o2]); eq_v.extend([1.0, -1.0]); n_eq += 1
        A_ub = coo_matrix((ub_v, (ub_r, ub_c)), shape=(n_ub, nvar)).tocsr()
        A_eq = coo_matrix((eq_v, (eq_r, eq_c)), shape=(n_eq, nvar)).tocsr()
        c_v = np.zeros(nvar); c_v[oid[full]] = -1.0
        res = linprog(c_v, A_ub=A_ub, b_ub=np.array(ub_rhs), A_eq=A_eq, b_eq=np.zeros(n_eq), bounds=(0, None), method='highs-ipm')
        val = -res.fun; h_orb = res.x
        print(f"  rd={rd} val={val:.12f} ({Fraction(val).limit_denominator(10000)}) [{time.time()-t0:.1f}s]", flush=True)
        if abs(val - float(exp_q)) < 1e-9:
            break
        tv, mu, dt, _ = separate_one_block((gname, steps, h_orb))
        if tv <= 1e-7 or mu is None:
            break
        nz = [(i, mu[i]) for i in range(len(mu)) if abs(mu[i]) > 1e-10]
        scale = min(abs(v) for _, v in nz)
        rats = [(i, Fraction(v / scale).limit_denominator(1000)) for i, v in nz]
        L = 1
        for _, f in rats: L = lcm(L, f.denominator)
        tgt = {i: int((f * L).numerator) for i, f in rats}
        cur_lemmas.append((f"{name}_c{rd}", tgt))
        print(f"    added cut c{rd}: t*={tv:.6f}, nz={len(tgt)}, LCM={L}, max_c={max(abs(v) for v in tgt.values())}", flush=True)

    # Extract exact Master + keep ONLY active cuts!
    obj_q, D_q, N_q, m_q = extract_master_exact(name, in_n, G, cur_lemmas)
    assert obj_q == exp_q, f"{obj_q} != {exp_q}"
    act_names = {t["tag"][1] for t in m_q["ub_terms"] if t["tag"][0] == "lemma"}
    print(f"  Active cuts in Master: {act_names}", flush=True)
    lemmas = []
    for lnm, tgt in cur_lemmas:
        if lnm in act_names:
            cert = extract_sparse_rational_lemma(lnm, in_n, G, steps, tgt)
            assert cert is not None
            lemmas.append(cert)
    out = {
        "graph": gname, "name": name, "bound_num": N_q, "bound_den": D_q,
        "reduced_num": obj_q.numerator, "reduced_den": obj_q.denominator,
        "master": m_q, "lemmas": lemmas,
    }
    with open(f"/srv/work/pc-main/p15-riis-guessing-records/certificates/{name}_exact.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"  SAVED certificates/{name}_exact.json!", flush=True)

RL_1a = [((3, 4), ()), ((4,), (0, 3, 10)), ((0,), (3, 10))]
extract_single_block_via_benders("RL_359_53", "RL", in_RL, G_RL, RL_1a, Fraction(359, 53))
