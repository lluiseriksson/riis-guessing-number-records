import sys, time, json
from fractions import Fraction
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack
import flint

sys.path.insert(0, "/srv/work/pc-main/probe-p15-riis")
from ipm_core import in_Rminus, G_Rminus, compute_orbits, UnionFind

# ---------------------------------------------------------------------------
# 1. Exact block builder that records the EXACT semantic tag of every row
#    (submodularity (i, j, S), monotonicity i, CI step k) so certificates are
#    100% self-contained and verifiable without any UF black box!
# ---------------------------------------------------------------------------
def build_block_for_dual(in_n, G, steps):
    orbit_id, orbits = compute_orbits(G, 10)
    n_base = len(orbits)
    cur_n = 10
    step_info = []
    fds = [(sum(1 << u for u in in_n[v]), 1 << v) for v in range(10)]
    for Z, Y in steps:
        Z = tuple(Z); Y = tuple(Y)
        X = tuple(i for i in range(cur_n) if i not in Z and i not in Y)
        Z_new = tuple(range(cur_n, cur_n + len(Z)))
        xz_mask = sum(1 << v for v in X) | sum(1 << v for v in Z)
        z_map = {Z[i]: Z_new[i] for i in range(len(Z))}
        new_fds = []
        for m_in, b_v in fds:
            if ((m_in | b_v) & ~xz_mask) == 0:
                m2 = 0
                for v in range(cur_n):
                    if (m_in >> v) & 1:
                        m2 |= 1 << z_map.get(v, v)
                v_idx = b_v.bit_length() - 1
                b2 = 1 << z_map.get(v_idx, v_idx)
                if m2 != m_in or b2 != b_v:
                    new_fds.append((m2, b2))
        fds.extend(new_fds)
        step_info.append((X, Y, Z, Z_new))
        cur_n += len(Z)

    N = 1 << cur_n
    uf = UnionFind(n_base + N)
    for m in range(1024):
        uf.union(orbit_id[m], n_base + m)
    for m_in, b_v in fds:
        free = ((N - 1) ^ m_in) & ~b_v
        sub = free
        while True:
            m = m_in | sub
            uf.union(n_base + m, n_base + (m | b_v))
            if sub == 0: break
            sub = (sub - 1) & free
    ci_eqs = []
    for s_idx, (X, Y, Z, Z_new) in enumerate(step_info):
        nx, nz = len(X), len(Z)
        x_masks = [0] * (1 << nx)
        for idx, v in enumerate(X):
            bit = 1 << v; half = 1 << idx
            for j in range(half): x_masks[j + half] = x_masks[j] | bit
        z_old = [0] * (1 << nz); z_new = [0] * (1 << nz)
        for idx in range(nz):
            bo = 1 << Z[idx]; bn = 1 << Z_new[idx]; half = 1 << idx
            for j in range(half):
                z_old[j + half] = z_old[j] | bo
                z_new[j + half] = z_new[j] | bn
        for sz in range(1, 1 << nz):
            zo = z_old[sz]; zn = z_new[sz]
            for xm in x_masks:
                uf.union(n_base + (xm | zo), n_base + (xm | zn))
        mX = sum(1 << v for v in X)
        mYZ = sum(1 << v for v in Y) | sum(1 << v for v in Z)
        mZp = sum(1 << v for v in Z_new)
        ci_eqs.append((s_idx, mX | mZp, mX | mYZ, mX | mYZ | mZp, mX))

    root_to_var = {}
    def get_var(idx):
        r = uf.find(idx)
        v = root_to_var.get(r)
        if v is None:
            v = len(root_to_var)
            root_to_var[r] = v
        return v

    base_var_of_oid = [get_var(oid) for oid in range(n_base)]
    m2v = np.array([get_var(n_base + m) for m in range(N)], dtype=np.int32)
    nvar = len(root_to_var)

    # Deduplicated elemental inequalities, preserving ONE exact concrete (type, params) tag per unique row!
    rows_dict = {}  # key -> (terms_dict, tag)
    # Monotonicity: H(full \ {i}) - H(full) <= 0
    full = N - 1; vf = int(m2v[full])
    for i in range(cur_n):
        vi = int(m2v[full ^ (1 << i)])
        if vi != vf:
            d = {vi: 1, vf: -1}
            key = tuple(sorted(d.items()))
            if key not in rows_dict:
                rows_dict[key] = (d, ("mono", i))
    # Submodularity: H(S|i|j) + H(S) - H(S|i) - H(S|j) <= 0
    for i in range(cur_n):
        bi = 1 << i
        for j in range(i + 1, cur_n):
            bj = 1 << j; bij = bi | bj
            for S in range(N):
                if S & bij: continue
                v11 = int(m2v[S | bij]); v00 = int(m2v[S])
                v10 = int(m2v[S | bi]);  v01 = int(m2v[S | bj])
                d = {}
                for v, c in [(v11, 1), (v00, 1), (v10, -1), (v01, -1)]:
                    d[v] = d.get(v, 0) + c
                d = {v: c for v, c in d.items() if c != 0}
                if not d: continue
                key = tuple(sorted(d.items()))
                if key not in rows_dict:
                    rows_dict[key] = (d, ("sub", i, j, S))

    ub_list = list(rows_dict.values())
    # Equalities: H(empty) = 0 + CI equalities
    eq_list = [({int(m2v[0]): 1}, ("empty",))]
    for s_idx, m1, m2, m3, m4 in ci_eqs:
        d = {}
        for m, c in [(m1, 1), (m2, 1), (m3, -1), (m4, -1)]:
            v = int(m2v[m]); d[v] = d.get(v, 0) + c
        d = {v: c for v, c in d.items() if c != 0}
        if d:
            eq_list.append((d, ("ci", s_idx, m1, m2, m3, m4)))

    return cur_n, nvar, base_var_of_oid, ub_list, eq_list

def extract_sparse_rational_lemma(name, in_n, G, steps, target_orb_coeffs):
    """
    Given target integer vector `target_orb_coeffs` (dict oid -> int coeff) representing
      sum_{oid} c[oid] * H(orb[oid]) <= 0,
    find an EXACT RATIONAL nonnegative combination of ub_list + rational combination of eq_list
    whose sum equals target_orb_coeffs IDENTICALLY on ALL nvar variables (0/1 residual)!
    """
    t0 = time.time()
    cur_n, nvar, base_var_of_oid, ub_list, eq_list = build_block_for_dual(in_n, G, steps)
    # Build target vector b in R^{nvar}
    b_int = [0] * nvar
    for oid, coeff in target_orb_coeffs.items():
        b_int[base_var_of_oid[oid]] += coeff

    n_ub = len(ub_list)
    n_eq = len(eq_list)
    # Solve sparse L1-minimizing dual LP:
    #   min sum_{r=0..n_ub-1} y_r + 0.01 * sum_{e} (z_e^+ + z_e^-)
    #   s.t.  sum_r y_r * row_r + sum_e (z_e^+ - z_e^-) * eq_e == b_int
    #         y >= 0, z^+, z^- >= 0
    # Notice: matrix M has shape (nvar, n_ub + 2*n_eq) — ONLY nvar rows!!
    rows, cols, vals = [], [], []
    for r, (d, _) in enumerate(ub_list):
        for v, c in d.items():
            rows.append(v); cols.append(r); vals.append(float(c))
    for e, (d, _) in enumerate(eq_list):
        c_pos = n_ub + 2 * e
        c_neg = n_ub + 2 * e + 1
        for v, c in d.items():
            rows.append(v); cols.append(c_pos); vals.append(float(c))
            rows.append(v); cols.append(c_neg); vals.append(float(-c))
    n_cols = n_ub + 2 * n_eq
    M = coo_matrix((vals, (rows, cols)), shape=(nvar, n_cols)).tocsr()
    c_obj = np.ones(n_cols)
    c_obj[n_ub:] = 0.01
    b_vec = np.array(b_int, dtype=np.float64)

    res = linprog(c_obj, A_eq=M, b_eq=b_vec, bounds=(0, None), method='highs-ipm',
                  options={'presolve': True})
    if not res.success:
        print(f"[{name}] Dual LP FAILED: {res.message}", flush=True)
        return None

    x = res.x
    active_cols = [j for j in range(n_cols) if x[j] > 1e-10]
    print(f"[{name}] Simplex dual solved in {time.time()-t0:.2f}s! "
          f"nvar={nvar}, n_ub={n_ub}, active_cols={len(active_cols)}, L1={res.fun:.4f}", flush=True)

    # Exact rational solve on active_cols using python-flint fmpq_mat!
    # Restrict rows to those touched by active_cols OR with b_int[v] != 0
    active_rows_set = {v for v in range(nvar) if b_int[v] != 0}
    col_dicts = []
    for j in active_cols:
        if j < n_ub:
            d = ub_list[j][0]
        else:
            e = (j - n_ub) // 2
            sgn = 1 if (j - n_ub) % 2 == 0 else -1
            d = {v: sgn * c for v, c in eq_list[e][0].items()}
        col_dicts.append(d)
        active_rows_set.update(d.keys())
    active_rows = sorted(active_rows_set)
    r_map = {v: idx for idx, v in enumerate(active_rows)}
    nr, nc = len(active_rows), len(active_cols)
    print(f"  Exact flint rational solve: {nr} rows x {nc} cols...", flush=True)

    # Build fmpq_mat A_mat (nr x nc) and b_mat (nr x 1)
    # Note: nr >= nc (or nr < nc if degenerate); use flint rref on augmented [A | b] to get exact solution!
    t1 = time.time()
    # If nr >= nc and full column rank, solve directly; more generally, compute RREF of [A | b]!
    aug = flint.fmpq_mat(nr, nc + 1)
    for c_i, d in enumerate(col_dicts):
        for v, val in d.items():
            aug[r_map[v], c_i] = val
    for v in active_rows:
        if b_int[v] != 0:
            aug[r_map[v], nc] = b_int[v]
    rref_mat, rank = aug.rref()
    # Extract pivot columns
    pivots = []
    for r_i in range(rank):
        for c_i in range(nc + 1):
            if rref_mat[r_i, c_i] != 0:
                pivots.append((r_i, c_i))
                break
    assert all(c_i < nc for _, c_i in pivots), f"[{name}] INCONSISTENT exact rational system!"
    # Set any non-pivot free vars to 0 (or exact float rounded? First try 0!)
    sol = [Fraction(0)] * nc
    for r_i, c_i in pivots:
        q = rref_mat[r_i, nc]
        sol[c_i] = Fraction(int(q.p), int(q.q))

    # Verify nonnegativity and exact 0/1 residual on ALL nvar variables!
    min_ub_w = min((sol[i] for i, j in enumerate(active_cols) if j < n_ub), default=Fraction(0))
    # Check if any negative weight (due to degeneracy in RREF picking different free var):
    if min_ub_w < 0:
        print(f"  WARNING: min_ub_w = {min_ub_w} < 0 (degenerate support, free vars = {nc - rank})!", flush=True)
        return None

    # Compute exact residual across ALL nvar variables
    acc = [Fraction(0)] * nvar
    for i, d in enumerate(col_dicts):
        w = sol[i]
        if w == 0: continue
        for v, val in d.items():
            acc[v] += w * val
    for v in range(nvar):
        assert acc[v] == Fraction(b_int[v]), f"Residual mismatch at var {v}: {acc[v]} != {b_int[v]}"

    # Clear denominators to pure integers!
    L = 1
    for w in sol:
        if w != 0:
            L = lcm(L, w.denominator)
    # Divide out common gcd
    ints = [int(w * L) for w in sol]
    g = L
    for val in ints:
        if val != 0: g = gcd(g, abs(val))
    L //= g
    ints = [val // g for val in ints]

    ub_cert = []
    eq_cert = []
    for i, j in enumerate(active_cols):
        if ints[i] == 0: continue
        if j < n_ub:
            assert ints[i] > 0
            ub_cert.append({"w": ints[i], "tag": list(ub_list[j][1])})
        else:
            e = (j - n_ub) // 2
            sgn = 1 if (j - n_ub) % 2 == 0 else -1
            eq_cert.append({"w": sgn * ints[i], "tag": list(eq_list[e][1])})

    print(f"  EXACT ZERO-RESIDUAL CERTIFICATE EXTRACTED in {time.time()-t1:.2f}s! "
          f"scale_D={L}, ub_terms={len(ub_cert)}, eq_terms={len(eq_cert)}, max_w={max(x['w'] for x in ub_cert)}", flush=True)
    return {
        "name": name,
        "steps": [[list(z), list(y)] for z, y in steps],
        "scale_D": L,
        "target_orb_coeffs": {str(k): int(v) for k, v in sorted(target_orb_coeffs.items())},
        "ub_terms": ub_cert,
        "eq_terms": eq_cert,
    }

if __name__ == "__main__":
    # Exact integer targets for L1 (G_1a), L2 (G_1b), L3 (G_1c), L4 (orb12) from cuts_14836.json!
    L1_target = {40:1, 45:-1, 66:1, 71:-1, 80:-3, 81:-3, 85:7, 120:1, 124:1, 130:-1, 132:1, 133:-1, 145:-2, 146:1, 147:1, 150:-1, 162:-1, 172:1, 181:-1}
    L2_target = {73:-5, 79:2, 81:7, 84:2, 85:1, 149:10, 150:-11, 156:-9, 161:3}
    L3_target = {40:1, 45:-1, 80:-1, 81:-6, 85:12, 122:2, 133:-1, 145:3, 147:1, 159:-1, 162:-5, 170:1, 172:2, 181:-7}
    L4_target = {73:-10, 79:6, 81:10, 84:4, 85:5, 149:14, 150:-18, 156:-11}
    
    blocks_spec = [
        ("L1_G1a",   [((1,), (2,))],                        L1_target),
        ("L2_G1b",   [((3, 4), (9,)), ((6,), (10, 4, 9))],  L2_target),
        ("L3_G1c",   [((5, 6), ()), ((7,), (6, 11))],       L3_target),
        ("L4_orb12", [((1, 3), (9,)), ((6,), (3, 11, 9))],  L4_target),
    ]
    
    lemmas = []
    for nm, st, tgt in blocks_spec:
        cert = extract_sparse_rational_lemma(nm, in_Rminus, G_Rminus, st, tgt)
        assert cert is not None
        lemmas.append(cert)
    
    # Now extract EXACT RATIONAL MASTER CERTIFICATE combining Base Shannon + {L1, L2, L3, L4} -> 2217 * H(V) <= 14836!
    print("\n=== Extracting EXACT RATIONAL MASTER CERTIFICATE for 2217 * H(V) <= 14836 ===", flush=True)
    orbit_id, orbits = compute_orbits(G_Rminus, 10)
    nvar = len(orbits)
    # Build exact base Shannon rows on 186 orbits (no UF collapse of graph eqs — keep graph eqs explicit!)
    ub_rows = []
    seen = set()
    def add_ub(d, rhs, tag):
        d = {k: v for k, v in d.items() if v != 0}
        if not d: return
        key = (tuple(sorted(d.items())), rhs)
        if key in seen: return
        seen.add(key)
        ub_rows.append((d, rhs, tag))
    
    full = (1 << 10) - 1
    for i in range(10):
        add_ub({orbit_id[full ^ (1<<i)]: 1, orbit_id[full]: -1}, 0, ("mono", i))
    for i in range(10):
        bi = 1 << i
        for j in range(i + 1, 10):
            bj = 1 << j; bij = bi | bj
            for S in range(1 << 10):
                if S & bij: continue
                d = {}
                for m, c in [(S|bij, 1), (S, 1), (S|bi, -1), (S|bj, -1)]:
                    o = orbit_id[m]; d[o] = d.get(o, 0) + c
                add_ub(d, 0, ("sub", i, j, S))
    for v in range(10):
        add_ub({orbit_id[1 << v]: 1}, 1, ("unit", v))
    # Add the 4 exact integer non-Shannon lemmas L1, L2, L3, L4!
    for k, (nm, _, tgt) in enumerate(blocks_spec):
        add_ub(dict(tgt), 0, ("lemma", nm))
    
    eq_rows = [({orbit_id[0]: 1}, ("empty",))]
    seen_eq = set()
    for v in range(10):
        m_in = sum(1 << u for u in in_Rminus[v])
        o1, o2 = orbit_id[m_in | (1 << v)], orbit_id[m_in]
        k = (min(o1, o2), max(o1, o2))
        if o1 != o2 and k not in seen_eq:
            seen_eq.add(k)
            eq_rows.append(({o1: 1, o2: -1}, ("sight", v)))
    
    # Dual of max H(V) s.t. A_ub h <= b_ub, A_eq h = 0, h >= 0:
    #   min b_ub^T y  s.t. A_ub^T y + A_eq^T z >= e_full, y >= 0
    # Equivalently, with slack s >= 0: A_ub^T y + A_eq^T z - s = e_full!
    n_ub = len(ub_rows); n_eq = len(eq_rows)
    # Columns: y (n_ub), z^+ (n_eq), z^- (n_eq), s (nvar)
    n_cols = n_ub + 2 * n_eq + nvar
    r_i, c_i, v_i = [], [], []
    c_obj = np.zeros(n_cols)
    for r, (d, rhs, _) in enumerate(ub_rows):
        c_obj[r] = float(rhs)
        for o, coeff in d.items():
            r_i.append(o); c_i.append(r); v_i.append(float(coeff))
    for e, (d, _) in enumerate(eq_rows):
        for o, coeff in d.items():
            r_i.append(o); c_i.append(n_ub + 2*e);     v_i.append(float(coeff))
            r_i.append(o); c_i.append(n_ub + 2*e + 1); v_i.append(float(-coeff))
    for o in range(nvar):
        r_i.append(o); c_i.append(n_ub + 2*n_eq + o); v_i.append(-1.0)
    M = coo_matrix((v_i, (r_i, c_i)), shape=(nvar, n_cols)).tocsr()
    b_vec = np.zeros(nvar); b_vec[orbit_id[full]] = 1.0
    res = linprog(c_obj, A_eq=M, b_eq=b_vec, bounds=(0, None), method='highs-ipm')
    print(f"Master simplex dual val = {res.fun:.12f} (14836/2217 = {14836/2217:.12f})", flush=True)
    x = res.x
    act = [j for j in range(n_cols) if x[j] > 1e-10]
    print(f"Master active cols = {len(act)}", flush=True)
    
    # Exact flint solve!
    aug = flint.fmpq_mat(nvar, len(act) + 1)
    col_d = []
    for ci, j in enumerate(act):
        if j < n_ub: d = ub_rows[j][0]
        elif j < n_ub + 2*n_eq:
            e = (j - n_ub) // 2
            sgn = 1 if (j - n_ub) % 2 == 0 else -1
            d = {o: sgn * c for o, c in eq_rows[e][0].items()}
        else:
            o = j - n_ub - 2*n_eq
            d = {o: -1}
        col_d.append(d)
        for o, c in d.items(): aug[o, ci] = c
    aug[orbit_id[full], len(act)] = 1
    rref_mat, rank = aug.rref()
    pivs = []
    for ri in range(rank):
        for ci in range(len(act) + 1):
            if rref_mat[ri, ci] != 0:
                pivs.append((ri, ci)); break
    assert all(ci < len(act) for _, ci in pivs)
    sol = [Fraction(0)] * len(act)
    for ri, ci in pivs:
        q = rref_mat[ri, len(act)]
        sol[ci] = Fraction(int(q.p), int(q.q))
    assert all(w >= 0 for w in sol)
    
    # Verify exact objective value == 14836/2217!
    obj_q = Fraction(0)
    for ci, j in enumerate(act):
        if j < n_ub and ub_rows[j][1] != 0:
            obj_q += sol[ci] * ub_rows[j][1]
    print(f"EXACT RATIONAL MASTER BOUND = {obj_q} (expected 14836/2217)!", flush=True)
    assert obj_q == Fraction(14836, 2217)
    
    # Scale to pure integers!
    L = 1
    for w in sol:
        if w != 0: L = lcm(L, w.denominator)
    ints = [int(w * L) for w in sol]
    g = L
    for v in ints:
        if v != 0: g = gcd(g, abs(v))
    L //= g; ints = [v // g for v in ints]
    print(f"MASTER PURE-INTEGER CERTIFICATE: D = {L}, N = {int(obj_q * L)}, terms = {sum(1 for v in ints if v != 0)}", flush=True)
    
    master_ub, master_eq, master_slack = [], [], []
    for ci, j in enumerate(act):
        if ints[ci] == 0: continue
        if j < n_ub:
            master_ub.append({"w": ints[ci], "rhs": ub_rows[j][1], "tag": list(ub_rows[j][2])})
        elif j < n_ub + 2*n_eq:
            e = (j - n_ub) // 2
            sgn = 1 if (j - n_ub) % 2 == 0 else -1
            master_eq.append({"w": sgn * ints[ci], "tag": list(eq_rows[e][1])})
        else:
            o = j - n_ub - 2*n_eq
            master_slack.append({"w": ints[ci], "orb": o})
    
    out_cert = {
        "graph": "R_minus",
        "bound_num": int(obj_q * L),
        "bound_den": L,
        "reduced_num": 14836,
        "reduced_den": 2217,
        "master": {
            "ub_terms": master_ub,
            "eq_terms": master_eq,
            "slack_terms": master_slack,
        },
        "lemmas": lemmas,
    }
    with open("/srv/work/pc-main/p15-riis-guessing-records/certificates/R_minus_14836_2217_exact.json", "w") as f:
        json.dump(out_cert, f, indent=2)
    print("SAVED certificates/R_minus_14836_2217_exact.json SUCCESSFULLY!", flush=True)
