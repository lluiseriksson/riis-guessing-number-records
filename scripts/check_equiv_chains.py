import json, sys
from collections import deque
from pathlib import Path

sys.path.insert(0, "/srv/work/pc-main/p15-riis-guessing-records/src")
import verify_zero_float as vzf

def perm_mask(g, m):
    out = 0
    for i in range(10):
        if (m >> i) & 1:
            out |= (1 << g[i])
    return out

def compute_atomic_chains(in_nbrs, group, lem):
    """
    Find explicit shortest atomic equivalence chains (edges = Aut(G), FD, CopyEq)
    connecting every mask touched by lem's ub_terms, eq_terms, and target_orb_coeffs
    to a unique canonical mask representative per equivalence class!
    """
    steps = lem["steps"]
    orbit_id, orbits = vzf.compute_orbits(group, 10)
    n_base = len(orbits)
    cur_n = 10
    step_info = []
    # Keep track of FDs with provenance: (m_in, v_idx)
    fds = [(sum(1 << u for u in in_nbrs[v]), v) for v in range(10)]
    for z_list, y_list in steps:
        z_tup = tuple(z_list); y_tup = tuple(y_list)
        x_tup = tuple(i for i in range(cur_n) if i not in z_tup and i not in y_tup)
        z_new = tuple(range(cur_n, cur_n + len(z_tup)))
        xz_mask = sum(1 << v for v in x_tup) | sum(1 << v for v in z_tup)
        z_map = {z_tup[i]: z_new[i] for i in range(len(z_tup))}
        new_fds = []
        for m_in, v_idx in fds:
            if ((m_in | (1 << v_idx)) & ~xz_mask) == 0:
                m2 = 0
                for v in range(cur_n):
                    if (m_in >> v) & 1: m2 |= (1 << z_map.get(v, v))
                v2 = z_map.get(v_idx, v_idx)
                if m2 != m_in or v2 != v_idx:
                    new_fds.append((m2, v2))
        fds.extend(new_fds)
        step_info.append((x_tup, y_tup, z_tup, z_new))
        cur_n += len(z_tup)

    N = 1 << cur_n
    # Build adjacency graph ONLY lazily via BFS from each touched mask!
    # Wait: N <= 16384, so building exact UF classes + BFS inside each touched component is instant!
    _, _, base_var, m2v, valid_ci = vzf.build_block_equivalence(in_nbrs, orbit_id, n_base, steps)

    # Collect all masks touched by lem
    full = N - 1
    touched = set()
    for item in lem["ub_terms"]:
        tag = item["tag"]
        if tag[0] == "mono":
            touched.add(full ^ (1 << tag[1])); touched.add(full)
        elif tag[0] == "sub":
            i, j, sm = tag[1], tag[2], tag[3]
            bi, bj = 1 << i, 1 << j
            touched.update([sm | bi | bj, sm, sm | bi, sm | bj])
    for item in lem["eq_terms"]:
        tag = item["tag"]
        if tag[0] == "empty": touched.add(0)
        elif tag[0] == "ci": touched.update(tag[2:6])
    for oid_str in lem["target_orb_coeffs"]:
        touched.add(orbits[int(oid_str)])

    # For each equivalence class v touched, pick canonical mask = min(base orbit rep if any, else min mask in touched)
    cls_to_canon = {}
    for oid in range(n_base):
        v = base_var[oid]
        if v not in cls_to_canon or orbits[oid] < cls_to_canon[v]:
            cls_to_canon[v] = orbits[oid]
    for m in touched:
        v = m2v[m]
        if v not in cls_to_canon or m < cls_to_canon[v]:
            cls_to_canon[v] = m

    # Precompute neighbor generator for atomic steps on any mask m:
    # 1) aut(g_idx): if m < 1024 -> perm_mask(group[g_idx], m)
    # 2) fd(fd_idx, dir): if (m & m_in) == m_in -> m ^ (1 << v)
    # 3) copy(s_idx): if (m & y_mask) == 0 and ((m & z_old_mask) == 0 or (m & z_new_mask) == 0): swap Z <-> Z'
    copy_meta = []
    for s_idx, (x_tup, y_tup, z_tup, z_new) in enumerate(step_info):
        m_y = sum(1 << v for v in y_tup)
        m_z = sum(1 << v for v in z_tup)
        m_zp = sum(1 << v for v in z_new)
        m_above = ((1 << cur_n) - 1) ^ ((1 << (z_new[-1] + 1)) - 1)
        # Note: copy step s_idx only applies to subsets of X u Z or X u Z' (no vars from Y or later steps!)
        forbid = m_y | m_above
        copy_meta.append((s_idx, forbid, m_z, m_zp, z_tup, z_new))

    def neighbors(m):
        # Aut steps
        if m < 1024:
            for gi, g in enumerate(group):
                m2 = perm_mask(g, m)
                if m2 != m:
                    yield (m2, ("aut", gi))
        # FD steps (add or remove v when m_in subset m)
        for fi, (m_in, v_idx) in enumerate(fds):
            if (m & m_in) == m_in:
                m2 = m ^ (1 << v_idx)
                yield (m2, ("fd", fi))
        # Copy steps
        for s_idx, forbid, m_z, m_zp, z_tup, z_new in copy_meta:
            if (m & forbid) != 0:
                continue
            has_z = (m & m_z) != 0
            has_zp = (m & m_zp) != 0
            if has_z and not has_zp:
                m2 = m & ~m_z
                for k in range(len(z_tup)):
                    if (m >> z_tup[k]) & 1: m2 |= (1 << z_new[k])
                yield (m2, ("copy_fwd", s_idx))
            elif has_zp and not has_z:
                m2 = m & ~m_zp
                for k in range(len(z_tup)):
                    if (m >> z_new[k]) & 1: m2 |= (1 << z_tup[k])
                yield (m2, ("copy_bwd", s_idx))

    # BFS from each needed canonical mask to all touched masks in its class!
    needed_classes = {m2v[m] for m in touched}
    chains = {}
    max_len = 0
    total_steps = 0
    for cls in needed_classes:
        src = cls_to_canon[cls]
        targets = {m for m in touched if m2v[m] == cls}
        parent = {src: None}
        q = deque([src])
        rem = set(targets) - {src}
        while q and rem:
            u = q.popleft()
            for v, edge in neighbors(u):
                if v not in parent:
                    parent[v] = (u, edge)
                    if v in rem:
                        rem.remove(v)
                    q.append(v)
        assert not rem, f"Unreached masks in {lem['name']}: {rem}"
        for t in targets:
            # Reconstruct path from t -> src (reversing each edge cleanly!)
            path = []
            cur = t
            while cur != src:
                prev, edge = parent[cur]
                path.append((cur, prev, edge))
                cur = prev
            chains[t] = (src, path)
            max_len = max(max_len, len(path))
            total_steps += len(path)
    print(f"  [{lem['name']:14s}] cur_n={cur_n}, fds={len(fds)}, touched={len(touched):3d}, classes={len(needed_classes):2d}, "
          f"max_chain_len={max_len}, total_atomic_steps={total_steps}", flush=True)
    return cur_n, fds, step_info, chains

in_rm = vzf.make_in_nbrs_R_minus()
g_rm = vzf.generate_group([
    vzf.perm_from_cycles([(1, 8), (2, 10, 5, 9), (3, 7, 4, 6)]),
    vzf.perm_from_cycles([(2, 5), (3, 6), (4, 7)]),
])
in_rl = vzf.make_in_nbrs_R_L()
g_rl = vzf.generate_group([
    vzf.perm_from_cycles([(2, 5), (3, 6), (4, 7)]),
    vzf.perm_from_cycles([(2, 6), (3, 5), (8, 10)]),
    vzf.perm_from_cycles([(2, 4), (5, 7), (8, 9)]),
])

c_rm = json.loads(Path("/srv/work/pc-main/p15-riis-guessing-records/certificates/R_minus_14836_2217_exact.json").read_text())
print("=== R^- 4-block lemmas ===")
for lem in c_rm["lemmas"]:
    compute_atomic_chains(in_rm, g_rm, lem)

c_rl = json.loads(Path("/srv/work/pc-main/p15-riis-guessing-records/certificates/RL_359_53_exact.json").read_text())
print("=== R_L 1-block lemmas ===")
for lem in c_rl["lemmas"]:
    compute_atomic_chains(in_rl, g_rl, lem)
