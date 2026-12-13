"""
Pure-stdlib, zero-float exact integer verifier for Riis graph guessing number
and dual index coding broadcast rate certificates (R^- and R_L).

Zero floating-point literals, zero float() calls, zero third-party imports.
"""

from fractions import Fraction
import json
from pathlib import Path
import sys


# ---------------------------------------------------------------------------
# 1. Exact Graph Definitions (0-indexed vertices 0..9 = 1..10 in BCDRV/Gurpinar)
# ---------------------------------------------------------------------------
EDGES_R_MINUS = (
    (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 1),
    (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
    (7, 8), (7, 9),
    (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9),
    (4, 8), (4, 9), (5, 7), (5, 8), (6, 7), (6, 9),
)


def make_in_nbrs_R_minus():
    adj = [set() for _ in range(10)]
    for u, v in EDGES_R_MINUS:
        adj[u].add(v)
        adj[v].add(u)
    return tuple(frozenset(s) for s in adj)


def make_in_nbrs_R_L():
    adj = [set() for _ in range(10)]
    for u, v in EDGES_R_MINUS + ((8, 9),):
        adj[u].add(v)
        adj[v].add(u)
    # Luthor directed edges 7->0, 8->0, 9->0 (vertex 0 sees all 1..9)
    for u in (7, 8, 9):
        adj[0].add(u)
    return tuple(frozenset(s) for s in adj)


def perm_from_cycles(cycles, n=10):
    p = list(range(n))
    for cyc in cycles:
        k = len(cyc)
        for i in range(k):
            p[cyc[i] - 1] = cyc[(i + 1) % k] - 1
    return tuple(p)


def generate_group(gens, n=10):
    def comp(p, q):
        return tuple(p[q[i]] for i in range(n))

    id_p = tuple(range(n))
    group = {id_p}
    frontier = [id_p]
    while frontier:
        g = frontier.pop()
        for gen in gens:
            ng = comp(g, gen)
            if ng not in group:
                group.add(ng)
                frontier.append(ng)
    return tuple(sorted(group))


def verify_automorphism_group(in_nbrs, group):
    n = len(in_nbrs)
    for g in group:
        if len(g) != n or set(g) != set(range(n)):
            raise ValueError(f"Non-bijective permutation: {g}")
        for v in range(n):
            img = frozenset(g[u] for u in in_nbrs[v])
            if img != in_nbrs[g[v]]:
                raise ValueError(f"Permutation {g} fails to preserve in_nbrs({v})")


def compute_orbits(group, n=10):
    orbit_id = [-1] * (1 << n)
    orbits = []
    for mask in range(1 << n):
        if orbit_id[mask] != -1:
            continue
        oid = len(orbits)
        orb = set()
        for g in group:
            m2 = 0
            for i in range(n):
                if (mask >> i) & 1:
                    m2 |= 1 << g[i]
            orb.add(m2)
        for m2 in orb:
            orbit_id[m2] = oid
        orbits.append(min(orb))
    return tuple(orbit_id), tuple(orbits)


class UnionFind:
    def __init__(self, n):
        self.parent = list(range(n))

    def find(self, x):
        p = self.parent
        while p[x] != x:
            p[x] = p[p[x]]
            x = p[x]
        return x

    def union(self, a, b):
        ra = self.find(a)
        rb = self.find(b)
        if ra != rb:
            if ra < rb:
                self.parent[rb] = ra
            else:
                self.parent[ra] = rb


# ---------------------------------------------------------------------------
# 2. Exact Single-Block Copy-Lemma Certificate Verifier
# ---------------------------------------------------------------------------
def build_block_equivalence(in_nbrs, orbit_id, n_base, steps):
    cur_n = 10
    step_info = []
    fds = [(sum(1 << u for u in in_nbrs[v]), 1 << v) for v in range(10)]
    for z_list, y_list in steps:
        z_tup = tuple(z_list)
        y_tup = tuple(y_list)
        if not z_tup:
            raise ValueError("Copy step has empty Z")
        if set(z_tup) & set(y_tup):
            raise ValueError(f"Copy step Z={z_tup} and Y={y_tup} not disjoint")
        if any(v < 0 or v >= cur_n for v in z_tup + y_tup):
            raise ValueError(f"Copy step index out of range 0..{cur_n - 1}")
        x_tup = tuple(i for i in range(cur_n) if i not in z_tup and i not in y_tup)
        z_new = tuple(range(cur_n, cur_n + len(z_tup)))
        xz_mask = sum(1 << v for v in x_tup) | sum(1 << v for v in z_tup)
        z_map = {z_tup[i]: z_new[i] for i in range(len(z_tup))}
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
        step_info.append((x_tup, y_tup, z_tup, z_new))
        cur_n += len(z_tup)

    n_subsets = 1 << cur_n
    uf = UnionFind(n_base + n_subsets)
    for m in range(1024):
        uf.union(orbit_id[m], n_base + m)
    for m_in, b_v in fds:
        free = ((n_subsets - 1) ^ m_in) & ~b_v
        sub = free
        while True:
            m = m_in | sub
            uf.union(n_base + m, n_base + (m | b_v))
            if sub == 0:
                break
            sub = (sub - 1) & free

    valid_ci = {}
    for s_idx, (x_tup, y_tup, z_tup, z_new) in enumerate(step_info):
        nx = len(x_tup)
        nz = len(z_tup)
        x_masks = [0] * (1 << nx)
        for idx, v in enumerate(x_tup):
            bit = 1 << v
            half = 1 << idx
            for j in range(half):
                x_masks[j + half] = x_masks[j] | bit
        z_old = [0] * (1 << nz)
        z_new_m = [0] * (1 << nz)
        for idx in range(nz):
            bo = 1 << z_tup[idx]
            bn = 1 << z_new[idx]
            half = 1 << idx
            for j in range(half):
                z_old[j + half] = z_old[j] | bo
                z_new_m[j + half] = z_new_m[j] | bn
        for sz in range(1, 1 << nz):
            zo = z_old[sz]
            zn = z_new_m[sz]
            for xm in x_masks:
                uf.union(n_base + (xm | zo), n_base + (xm | zn))
        m_x = sum(1 << v for v in x_tup)
        m_yz = sum(1 << v for v in y_tup) | sum(1 << v for v in z_tup)
        m_zp = sum(1 << v for v in z_new)
        valid_ci[s_idx] = (m_x | m_zp, m_x | m_yz, m_x | m_yz | m_zp, m_x)

    root_to_var = {}

    def get_var(idx):
        r = uf.find(idx)
        v = root_to_var.get(r)
        if v is None:
            v = len(root_to_var)
            root_to_var[r] = v
        return v

    base_var = [get_var(oid) for oid in range(n_base)]
    m2v = [get_var(n_base + m) for m in range(n_subsets)]
    return cur_n, len(root_to_var), base_var, m2v, valid_ci


def verify_lemma_cert(in_nbrs, orbit_id, n_base, lem):
    name = lem["name"]
    steps = lem["steps"]
    scale_d = lem["scale_D"]
    if not isinstance(scale_d, int) or scale_d <= 0:
        raise ValueError(f"Lemma {name}: invalid scale_D={scale_d}")

    cur_n, nvar, base_var, m2v, valid_ci = build_block_equivalence(
        in_nbrs, orbit_id, n_base, steps
    )
    full = (1 << cur_n) - 1
    acc = [0] * nvar

    for item in lem["ub_terms"]:
        w = item["w"]
        if not isinstance(w, int) or w <= 0:
            raise ValueError(f"Lemma {name}: non-positive ub weight {w}")
        tag = item["tag"]
        kind = tag[0]
        if kind == "mono":
            i = tag[1]
            if not (0 <= i < cur_n):
                raise ValueError(f"Lemma {name}: invalid mono index {i}")
            acc[m2v[full ^ (1 << i)]] += w
            acc[m2v[full]] -= w
        elif kind == "sub":
            i, j, s_mask = tag[1], tag[2], tag[3]
            if not (0 <= i < j < cur_n):
                raise ValueError(f"Lemma {name}: invalid sub indices ({i}, {j})")
            bi = 1 << i
            bj = 1 << j
            bij = bi | bj
            if s_mask < 0 or s_mask > full or (s_mask & bij) != 0:
                raise ValueError(f"Lemma {name}: invalid sub mask {s_mask}")
            acc[m2v[s_mask | bij]] += w
            acc[m2v[s_mask]] += w
            acc[m2v[s_mask | bi]] -= w
            acc[m2v[s_mask | bj]] -= w
        else:
            raise ValueError(f"Lemma {name}: unknown ub tag {tag}")

    for item in lem["eq_terms"]:
        w = item["w"]
        if not isinstance(w, int):
            raise ValueError(f"Lemma {name}: non-int eq weight {w}")
        tag = item["tag"]
        kind = tag[0]
        if kind == "empty":
            acc[m2v[0]] += w
        elif kind == "ci":
            s_idx, m1, m2, m3, m4 = tag[1], tag[2], tag[3], tag[4], tag[5]
            if s_idx not in valid_ci or valid_ci[s_idx] != (m1, m2, m3, m4):
                raise ValueError(f"Lemma {name}: invalid CI tag {tag}")
            acc[m2v[m1]] += w
            acc[m2v[m2]] += w
            acc[m2v[m3]] -= w
            acc[m2v[m4]] -= w
        else:
            raise ValueError(f"Lemma {name}: unknown eq tag {tag}")

    # Expected exact target vector: scale_D * target_orb_coeffs (mapped to base_var)
    expected = [0] * nvar
    tgt_dict = {}
    for oid_str, coeff in lem["target_orb_coeffs"].items():
        oid = int(oid_str)
        if not (0 <= oid < n_base) or not isinstance(coeff, int):
            raise ValueError(f"Lemma {name}: invalid target entry {oid_str}: {coeff}")
        expected[base_var[oid]] += scale_d * coeff
        tgt_dict[oid] = coeff

    for v in range(nvar):
        if acc[v] != expected[v]:
            raise ValueError(
                f"Lemma {name}: residual mismatch at var {v}: got {acc[v]}, expected {expected[v]}"
            )
    return tgt_dict


# ---------------------------------------------------------------------------
# 3. Exact Master Farkas Certificate Verifier
# ---------------------------------------------------------------------------
def parse_ingleton_tag(tag_name):
    # Format: "ing_a_b_c_d" where a, b, c, d are 10-bit masks with Ing(a, b; c, d) >= 0
    parts = tag_name.split("_")
    if len(parts) != 5 or parts[0] != "ing":
        raise ValueError(f"Invalid Ingleton tag: {tag_name}")
    a, b, c, d = int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4])
    for m in (a, b, c, d):
        if not (0 <= m < 1024):
            raise ValueError(f"Ingleton mask out of range: {m}")
    # -Ing(a, b; c, d) <= 0:
    # H(a)+H(b)+H(cd)+H(abc)+H(abd) - H(ab)-H(ac)-H(ad)-H(bc)-H(bd) <= 0
    return (
        (a, 1), (b, 1), (c | d, 1), (a | b | c, 1), (a | b | d, 1),
        (a | b, -1), (a | c, -1), (a | d, -1), (b | c, -1), (b | d, -1),
    )


def verify_master_cert(cert_path, in_nbrs, group, allow_ingleton=False):
    data = json.loads(Path(cert_path).read_text(encoding="utf-8"))
    orbit_id, orbits = compute_orbits(group, 10)
    n_base = len(orbits)
    full = (1 << 10) - 1

    # Verify all embedded non-Shannon lemmas first!
    verified_lemmas = {}
    for lem in data.get("lemmas", []):
        verified_lemmas[lem["name"]] = verify_lemma_cert(in_nbrs, orbit_id, n_base, lem)

    master = data["master"]
    acc = [0] * n_base
    rhs_sum = 0

    for item in master["ub_terms"]:
        w = item["w"]
        rhs = item["rhs"]
        if not isinstance(w, int) or w <= 0:
            raise ValueError(f"{cert_path}: non-positive master ub weight {w}")
        tag = item["tag"]
        kind = tag[0]
        if kind == "mono":
            if rhs != 0:
                raise ValueError(f"{cert_path}: mono rhs must be 0")
            i = tag[1]
            if not (0 <= i < 10):
                raise ValueError(f"{cert_path}: invalid mono index {i}")
            acc[orbit_id[full ^ (1 << i)]] += w
            acc[orbit_id[full]] -= w
        elif kind == "sub":
            if rhs != 0:
                raise ValueError(f"{cert_path}: sub rhs must be 0")
            i, j, s_mask = tag[1], tag[2], tag[3]
            if not (0 <= i < j < 10):
                raise ValueError(f"{cert_path}: invalid sub indices ({i}, {j})")
            bi = 1 << i
            bj = 1 << j
            bij = bi | bj
            if s_mask < 0 or s_mask > full or (s_mask & bij) != 0:
                raise ValueError(f"{cert_path}: invalid sub mask {s_mask}")
            acc[orbit_id[s_mask | bij]] += w
            acc[orbit_id[s_mask]] += w
            acc[orbit_id[s_mask | bi]] -= w
            acc[orbit_id[s_mask | bj]] -= w
        elif kind == "unit":
            v = tag[1]
            if not (0 <= v < 10) or rhs != 1:
                raise ValueError(f"{cert_path}: invalid unit tag {tag}, rhs={rhs}")
            acc[orbit_id[1 << v]] += w
            rhs_sum += w
        elif kind == "lemma":
            if rhs != 0:
                raise ValueError(f"{cert_path}: lemma rhs must be 0")
            lname = tag[1]
            if lname in verified_lemmas:
                for oid, coeff in verified_lemmas[lname].items():
                    acc[oid] += w * coeff
            elif allow_ingleton and lname.startswith("ing_"):
                for mask, coeff in parse_ingleton_tag(lname):
                    acc[orbit_id[mask]] += w * coeff
            else:
                raise ValueError(f"{cert_path}: unverified lemma {lname}")
        else:
            raise ValueError(f"{cert_path}: unknown master ub tag {tag}")

    for item in master["eq_terms"]:
        w = item["w"]
        if not isinstance(w, int):
            raise ValueError(f"{cert_path}: non-int master eq weight {w}")
        tag = item["tag"]
        kind = tag[0]
        if kind == "empty":
            acc[orbit_id[0]] += w
        elif kind == "sight":
            v = tag[1]
            if not (0 <= v < 10):
                raise ValueError(f"{cert_path}: invalid sight vertex {v}")
            m_in = sum(1 << u for u in in_nbrs[v])
            acc[orbit_id[m_in | (1 << v)]] += w
            acc[orbit_id[m_in]] -= w
        else:
            raise ValueError(f"{cert_path}: unknown master eq tag {tag}")

    for item in master["slack_terms"]:
        w = item["w"]
        orb = item["orb"]
        if not isinstance(w, int) or w <= 0 or not (0 <= orb < n_base):
            raise ValueError(f"{cert_path}: invalid slack term {item}")
        # Using -H(orb) <= 0 (nonnegativity of entropy)
        acc[orb] -= w

    bound_den = data["bound_den"]
    bound_num = data["bound_num"]
    if bound_den <= 0 or rhs_sum != bound_num:
        raise ValueError(
            f"{cert_path}: rhs_sum={rhs_sum} != bound_num={bound_num} (den={bound_den})"
        )
    oid_full = orbit_id[full]
    for oid in range(n_base):
        exp = bound_den if oid == oid_full else 0
        if acc[oid] != exp:
            raise ValueError(
                f"{cert_path}: master residual mismatch at orbit {oid}: got {acc[oid]}, expected {exp}"
            )

    q = Fraction(bound_num, bound_den)
    q_exp = Fraction(data["reduced_num"], data["reduced_den"])
    if q != q_exp:
        raise ValueError(f"{cert_path}: fraction mismatch {q} != {q_exp}")
    return q, len(verified_lemmas), len(master["ub_terms"])


def verify_primal_witness(primal_path, cert_path, in_nbrs, group):
    pdata = json.loads(Path(primal_path).read_text(encoding="utf-8"))
    cdata = json.loads(Path(cert_path).read_text(encoding="utf-8"))
    orbit_id, orbits = compute_orbits(group, 10)
    n_base = len(orbits)
    den = pdata["den"]
    h = pdata["h_orb_num"]
    if den <= 0 or len(h) != n_base:
        raise ValueError("Invalid primal witness shape")
    if any((not isinstance(x, int)) or x < 0 for x in h):
        raise ValueError("Primal witness must be nonnegative integers")
    if h[orbit_id[0]] != 0:
        raise ValueError("H(empty) != 0 in primal witness")
    full = (1 << 10) - 1
    for v in range(10):
        if h[orbit_id[1 << v]] > den:
            raise ValueError(f"H({v}) > 1 in primal witness")
        m_in = sum(1 << u for u in in_nbrs[v])
        if h[orbit_id[m_in | (1 << v)]] != h[orbit_id[m_in]]:
            raise ValueError(f"Sight equality violated at vertex {v}")
        if h[orbit_id[full ^ (1 << v)]] > h[orbit_id[full]]:
            raise ValueError(f"Monotonicity violated at vertex {v}")
    for i in range(10):
        bi = 1 << i
        for j in range(i + 1, 10):
            bj = 1 << j
            bij = bi | bj
            for s_mask in range(1024):
                if s_mask & bij:
                    continue
                lhs = h[orbit_id[s_mask | bij]] + h[orbit_id[s_mask]]
                rhs = h[orbit_id[s_mask | bi]] + h[orbit_id[s_mask | bj]]
                if lhs > rhs:
                    raise ValueError(f"Submodularity violated at ({i}, {j}, {s_mask})")
    for lem in cdata["lemmas"]:
        val = sum(int(coeff) * h[int(oid)] for oid, coeff in lem["target_orb_coeffs"].items())
        if val > 0:
            raise ValueError(f"Lemma {lem['name']} violated by primal witness: {val}")
    return Fraction(h[orbit_id[full]], den)


def run_all_verifications(cert_dir=None):
    if cert_dir is None:
        cert_dir = Path(__file__).resolve().parent.parent / "certificates"
    else:
        cert_dir = Path(cert_dir)

    in_rm = make_in_nbrs_R_minus()
    in_rl = make_in_nbrs_R_L()
    g_rm = generate_group([
        perm_from_cycles([(1, 8), (2, 10, 5, 9), (3, 7, 4, 6)]),
        perm_from_cycles([(2, 5), (3, 6), (4, 7)]),
    ])
    g_rl = generate_group([
        perm_from_cycles([(2, 5), (3, 6), (4, 7)]),
        perm_from_cycles([(2, 6), (3, 5), (8, 10)]),
        perm_from_cycles([(2, 4), (5, 7), (8, 9)]),
    ])
    if len(g_rm) != 8 or len(g_rl) != 12:
        raise ValueError("Unexpected automorphism group orders")
    verify_automorphism_group(in_rm, g_rm)
    verify_automorphism_group(in_rl, g_rl)

    q_4blk, n_lem4, n_ub4 = verify_master_cert(
        cert_dir / "R_minus_14836_2217_exact.json", in_rm, g_rm
    )
    q_primal = verify_primal_witness(
        cert_dir / "R_minus_14836_2217_primal.json",
        cert_dir / "R_minus_14836_2217_exact.json",
        in_rm,
        g_rm,
    )
    if q_4blk != Fraction(14836, 2217) or q_primal != q_4blk:
        raise ValueError(f"Primal-dual mismatch on R^- 4-block: {q_primal} vs {q_4blk}")

    q_3blk, n_lem3, n_ub3 = verify_master_cert(
        cert_dir / "R_minus_3block_1586_237_exact.json", in_rm, g_rm
    )
    if q_3blk != Fraction(1586, 237):
        raise ValueError(f"Unexpected 3-block bound: {q_3blk}")

    q_rl, n_lem_rl, n_ub_rl = verify_master_cert(
        cert_dir / "RL_359_53_exact.json", in_rl, g_rl
    )
    if q_rl != Fraction(359, 53):
        raise ValueError(f"Unexpected R_L bound: {q_rl}")

    q_ing_rm, _, n_ub_irm = verify_master_cert(
        cert_dir / "Ingleton_R-_exact.json", in_rm, g_rm, allow_ingleton=True
    )
    q_ing_rl, _, n_ub_irl = verify_master_cert(
        cert_dir / "Ingleton_RL_exact.json", in_rl, g_rl, allow_ingleton=True
    )
    if q_ing_rm != Fraction(20, 3) or q_ing_rl != Fraction(27, 4):
        raise ValueError("Unexpected Ingleton collapse bounds")

    # Exact rational comparison chain vs standing literature records
    q_gurpinar = Fraction(1847, 276)
    q_bcdrv = Fraction(59767, 8929)
    q_shannon = Fraction(114, 17)
    if not (q_ing_rm < q_4blk < q_3blk < q_gurpinar < q_bcdrv < q_shannon):
        raise ValueError("Headline ordering chain violated")
    if (10 - q_4blk) != Fraction(7334, 2217) or (10 - q_4blk) <= (10 - q_gurpinar):
        raise ValueError("Dual index coding lower bound check failed")
    if (q_gurpinar - q_4blk) != Fraction(7, 67988):
        raise ValueError("Exact improvement gap mismatch")

    return {
        "Aut_R_minus": len(g_rm),
        "Aut_R_L": len(g_rl),
        "R_minus_4block": str(q_4blk),
        "R_minus_primal": str(q_primal),
        "R_minus_gap_vs_Gurpinar": str(q_gurpinar - q_4blk),
        "beta_IC_R_minus": str(10 - q_4blk),
        "R_minus_3block": str(q_3blk),
        "R_L_1block": str(q_rl),
        "Ingleton_R_minus": str(q_ing_rm),
        "Ingleton_R_L": str(q_ing_rl),
        "counts": {
            "R_minus_4block": (n_lem4, n_ub4),
            "R_minus_3block": (n_lem3, n_ub3),
            "R_L_1block": (n_lem_rl, n_ub_rl),
            "Ingleton_R_minus": n_ub_irm,
            "Ingleton_R_L": n_ub_irl,
        },
    }


if __name__ == "__main__":
    summary = run_all_verifications()
    print("ALL ZERO-FLOAT EXACT CERTIFICATES VERIFIED WITH 0/1 RESIDUAL:")
    print(json.dumps(summary, indent=2))
    sys.exit(0)
