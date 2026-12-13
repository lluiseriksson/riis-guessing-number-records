import json, sys
from collections import deque
from pathlib import Path

REPO = Path("/srv/work/pc-main/p15-riis-guessing-records")
sys.path.insert(0, str(REPO / "src"))
import verify_zero_float as vzf

def build_tree(vals, lo, hi):
    if lo + 1 == hi:
        return f"(NatTree.leaf {vals[lo]})"
    mid = (lo + hi) // 2
    return f"(NatTree.node {build_tree(vals, lo, mid)} {build_tree(vals, mid, hi)})"

def perm_mask(g, m):
    out = 0
    for i in range(10):
        if (m >> i) & 1:
            out |= (1 << g[i])
    return out

def build_block_lean_data(in_nbrs, group, lem):
    steps = lem["steps"]
    orbit_id, orbits = vzf.compute_orbits(group, 10)
    n_base = len(orbits)
    cur_n = 10
    step_info = []
    # Track FDs with exact FDProof provenance: (m_in, v_idx, proof_str)
    fds = [(sum(1 << u for u in in_nbrs[v]), v, f".baseSight {v}") for v in range(10)]
    for s_idx, (z_list, y_list) in enumerate(steps):
        z_tup = tuple(z_list); y_tup = tuple(y_list)
        x_tup = tuple(i for i in range(cur_n) if i not in z_tup and i not in y_tup)
        z_new = tuple(range(cur_n, cur_n + len(z_tup)))
        xz_mask = sum(1 << v for v in x_tup) | sum(1 << v for v in z_tup)
        z_map = {z_tup[i]: z_new[i] for i in range(len(z_tup))}
        new_fds = []
        for p_idx, (m_in, v_idx, _) in enumerate(fds):
            if ((m_in | (1 << v_idx)) & ~xz_mask) == 0:
                m2 = 0
                for v in range(cur_n):
                    if (m_in >> v) & 1: m2 |= (1 << z_map.get(v, v))
                v2 = z_map.get(v_idx, v_idx)
                if m2 != m_in or v2 != v_idx:
                    new_fds.append((m2, v2, f".copyTransfer {p_idx} {s_idx}"))
        fds.extend(new_fds)
        step_info.append((z_tup, y_tup, cur_n, x_tup, z_new))
        cur_n += len(z_tup)

    N = 1 << cur_n
    _, _, base_var, m2v, valid_ci = vzf.build_block_equivalence(in_nbrs, orbit_id, n_base, steps)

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

    # Canonical mask per touched class
    cls_to_canon = {}
    for oid in range(n_base):
        v = base_var[oid]
        if v not in cls_to_canon or orbits[oid] < cls_to_canon[v]:
            cls_to_canon[v] = orbits[oid]
    for m in touched:
        v = m2v[m]
        if v not in cls_to_canon or m < cls_to_canon[v]:
            cls_to_canon[v] = m

    # Build inverse permutation index map for Aut(G) so reversed aut steps are exact!
    g_to_idx = {g: gi for gi, g in enumerate(group)}
    inv_idx = {}
    for gi, g in enumerate(group):
        inv = [0] * 10
        for i in range(10): inv[g[i]] = i
        inv_idx[gi] = g_to_idx[tuple(inv)]

    copy_meta = []
    for s_idx, (z_tup, y_tup, prev_n, x_tup, z_new) in enumerate(step_info):
        m_y = sum(1 << v for v in y_tup)
        m_z = sum(1 << v for v in z_tup)
        m_zp = sum(1 << v for v in z_new)
        m_above = ((1 << cur_n) - 1) ^ ((1 << (z_new[-1] + 1)) - 1)
        forbid = m_y | m_above
        copy_meta.append((s_idx, forbid, m_z, m_zp, z_tup, z_new))

    def neighbors(m):
        if m < 1024:
            for gi, g in enumerate(group):
                m2 = perm_mask(g, m)
                if m2 != m:
                    # Edge u -> v by g means v -> u by g^{-1}!
                    yield (m2, f".aut {inv_idx[gi]}")
        for fi, (m_in, v_idx, _) in enumerate(fds):
            if (m & m_in) == m_in:
                m2 = m ^ (1 << v_idx)
                yield (m2, f".fd {fi}")
        for s_idx, forbid, m_z, m_zp, z_tup, z_new in copy_meta:
            if (m & forbid) != 0: continue
            has_z = (m & m_z) != 0; has_zp = (m & m_zp) != 0
            if has_z and not has_zp:
                m2 = m & ~m_z
                for k in range(len(z_tup)):
                    if (m >> z_tup[k]) & 1: m2 |= (1 << z_new[k])
                yield (m2, f".copySwap {s_idx}")
            elif has_zp and not has_z:
                m2 = m & ~m_zp
                for k in range(len(z_tup)):
                    if (m >> z_new[k]) & 1: m2 |= (1 << z_tup[k])
                yield (m2, f".copySwap {s_idx}")

    needed_classes = sorted({m2v[m] for m in touched})
    cls_to_cid = {cls: cid for cid, cls in enumerate(needed_classes)}
    canon_masks = [cls_to_canon[cls] for cls in needed_classes]

    chains_out = []
    for cls in needed_classes:
        src = cls_to_canon[cls]
        cid = cls_to_cid[cls]
        targets = sorted(m for m in touched if m2v[m] == cls)
        parent = {src: None}
        q = deque([src])
        rem = set(targets) - {src}
        while q and rem:
            u = q.popleft()
            for v, rev_step in neighbors(u):
                if v not in parent:
                    parent[v] = (u, rev_step)
                    if v in rem: rem.remove(v)
                    q.append(v)
        assert not rem
        for t in targets:
            steps_list = []
            cur = t
            while cur != src:
                prev, rev_step = parent[cur]
                steps_list.append(rev_step)
                cur = prev
            chains_out.append((t, cid, steps_list))

    # Format Lean BlockCert
    steps_lean = ", ".join(
        f"⟨[{', '.join(map(str, z_tup))}], [{', '.join(map(str, y_tup))}], {prev_n}⟩"
        for z_tup, y_tup, prev_n, _, _ in step_info
    )
    fds_lean = ",\n    ".join(f"(⟨{m_in}, {v_idx}⟩, {prf})" for m_in, v_idx, prf in fds)
    chains_lean = ",\n    ".join(
        f"⟨{m}, {cid}, [{', '.join(st)}]⟩" for m, cid, st in chains_out
    )
    tgt_lean = ", ".join(
        f"({int(oid)}, ({int(c)} : Int))" for oid, c in sorted(lem["target_orb_coeffs"].items(), key=lambda kv: int(kv[0]))
    )
    ub_lean = ",\n    ".join(
        f"⟨{it['w']}, .mono {it['tag'][1]}⟩" if it['tag'][0] == 'mono'
        else f"⟨{it['w']}, .sub {it['tag'][1]} {it['tag'][2]} {it['tag'][3]}⟩"
        for it in lem["ub_terms"]
    )
    eq_lean = ",\n    ".join(
        f"⟨({it['w']} : Int), .empty⟩" if it['tag'][0] == 'empty'
        else f"⟨({it['w']} : Int), .ci {it['tag'][1]}⟩"
        for it in lem["eq_terms"]
    )
    return f"""{{
  totalN := {cur_n}
  steps := #[{steps_lean}]
  fdTable := #[
    {fds_lean}
  ]
  canonMasks := #[{', '.join(map(str, canon_masks))}]
  chains := [
    {chains_lean}
  ]
  scaleD := {lem['scale_D']}
  targetOrbCoeffs := [{tgt_lean}]
  ubTerms := [
    {ub_lean}
  ]
  eqTerms := [
    {eq_lean}
  ]
}}"""

def format_master_cert(data, lemma_name_to_idx):
    m = data["master"]
    ub_parts = []
    for it in m["ub_terms"]:
        w, rhs, tag = it["w"], it["rhs"], it["tag"]
        k = tag[0]
        if k == "mono": ts = f".mono {tag[1]}"
        elif k == "sub": ts = f".sub {tag[1]} {tag[2]} {tag[3]}"
        elif k == "unit": ts = f".unit {tag[1]}"
        elif k == "lemma":
            lname = tag[1]
            if lname in lemma_name_to_idx:
                ts = f".lemmaIdx {lemma_name_to_idx[lname]}"
            elif lname.startswith("ing_"):
                ps = lname.split("_")
                ts = f".ingleton {ps[1]} {ps[2]} {ps[3]} {ps[4]}"
            else:
                raise ValueError(f"Unknown lemma {lname}")
        else:
            raise ValueError(f"Unknown tag {tag}")
        ub_parts.append(f"⟨{w}, {rhs}, {ts}⟩")
    eq_parts = []
    for it in m["eq_terms"]:
        w, tag = it["w"], it["tag"]
        ts = ".empty" if tag[0] == "empty" else f".sight {tag[1]}"
        eq_parts.append(f"⟨({w} : Int), {ts}⟩")
    sl_parts = [f"⟨{it['w']}, {it['orb']}⟩" for it in m["slack_terms"]]
    return f"""{{
  boundNum := {data['bound_num']}
  boundDen := {data['bound_den']}
  ubTerms := [
    {',\n    '.join(ub_parts)}
  ]
  eqTerms := [
    {',\n    '.join(eq_parts)}
  ]
  slackTerms := [
    {',\n    '.join(sl_parts)}
  ]
}}"""

def main():
    in_rm = vzf.make_in_nbrs_R_minus()
    in_rl = vzf.make_in_nbrs_R_L()
    g_rm = vzf.generate_group([
        vzf.perm_from_cycles([(1, 8), (2, 10, 5, 9), (3, 7, 4, 6)]),
        vzf.perm_from_cycles([(2, 5), (3, 6), (4, 7)]),
    ])
    g_rl = vzf.generate_group([
        vzf.perm_from_cycles([(2, 5), (3, 6), (4, 7)]),
        vzf.perm_from_cycles([(2, 6), (3, 5), (8, 10)]),
        vzf.perm_from_cycles([(2, 4), (5, 7), (8, 9)]),
    ])
    oid_rm, orbs_rm = vzf.compute_orbits(g_rm, 10)
    oid_rl, orbs_rl = vzf.compute_orbits(g_rl, 10)

    def fmt_graph(name, wit_name, in_n, grp, oid, orbs):
        in_masks = [sum(1 << u for u in in_n[v]) for v in range(10)]
        auts_str = ",\n    ".join(f"#[{', '.join(map(str, g))}]" for g in grp)
        wit = []
        for m in range(1024):
            rep = orbs[oid[m]]
            found = None
            for gi, g in enumerate(grp):
                if perm_mask(g, m) == rep:
                    found = gi; break
            assert found is not None
            wit.append(found)
        return f"""def {name} : GraphSpec where
  inMasks := #[{', '.join(map(str, in_masks))}]
  auts := #[
    {auts_str}
  ]
  orbitId := {build_tree(oid, 0, 1024)}
  orbRep := #[{', '.join(map(str, orbs))}]

def {wit_name} : List Nat := [{', '.join(map(str, wit))}]
"""

    graphs_lean = """/-
  RiisGuessing/Graphs.lean
  Exact definitions and kernel-verified automorphism / orbit properties of
  Riis's 10-vertex graphs R^- (26 undirected edges, |Aut|=8, 186 orbits)
  and R_L ("Luthor", 27 undirected + 3 directed edges, |Aut|=12, 148 orbits).
-/

import RiisGuessing.Soundness

namespace RiisGuessing

""" + fmt_graph("graphRMinus", "witRMinus", in_rm, g_rm, oid_rm, orbs_rm) + "\n" + fmt_graph("graphRL", "witRL", in_rl, g_rl, oid_rl, orbs_rl) + """
/-- Verify every listed permutation is a bijection preserving all in-neighborhoods. -/
def checkAutsValid (G : GraphSpec) : Bool :=
  (G.inMasks.size == 10) &&
  G.auts.toList.all (fun g =>
    (g.size == 10) &&
    (List.range 10).all (fun v =>
      let img := permMask g (G.inMasks.getD v 0)
      img == G.inMasks.getD (g.getD v 0) 0) &&
    (List.range 10).all (fun w => (List.range 10).any (fun v => g.getD v 0 == w)))

/-- Fast O(1024) linear-walk verifier: every mask m < 1024 maps to its orbit representative
    under the supplied automorphism witness `wit[m] ∈ Aut(G)`. -/
def checkOrbitsValidLoop (G : GraphSpec) (m : Nat) : List Nat → Bool
  | [] => m == 1024
  | gi :: gis =>
    let oid := G.orbitId.get10 m
    (oid < G.orbRep.size) && (gi < G.auts.size) &&
    (permMask (G.auts.getD gi #[]) m == G.orbRep.getD oid 0) &&
    checkOrbitsValidLoop G (m + 1) gis

def checkOrbitsValid (G : GraphSpec) (wit : List Nat) : Bool :=
  checkOrbitsValidLoop G 0 wit

set_option maxRecDepth 8192 in
theorem autRMinus_valid : checkAutsValid graphRMinus = true := by decide
theorem autRL_valid : checkAutsValid graphRL = true := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem orbitsRMinus_valid : checkOrbitsValid graphRMinus witRMinus = true := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem orbitsRL_valid : checkOrbitsValid graphRL witRL = true := by decide
theorem graphRMinus_counts : graphRMinus.auts.size = 8 ∧ graphRMinus.orbRep.size = 186 := ⟨rfl, rfl⟩
theorem graphRL_counts : graphRL.auts.size = 12 ∧ graphRL.orbRep.size = 148 := ⟨rfl, rfl⟩

end RiisGuessing
"""
    (REPO / "lean/RiisGuessing/Graphs.lean").write_text(graphs_lean, encoding="utf-8")

    # Load all 5 certificates + primal witness
    c_rm4 = json.loads((REPO / "certificates/R_minus_14836_2217_exact.json").read_text())
    c_rm3 = json.loads((REPO / "certificates/R_minus_3block_1586_237_exact.json").read_text())
    c_rl  = json.loads((REPO / "certificates/RL_359_53_exact.json").read_text())
    c_irm = json.loads((REPO / "certificates/Ingleton_R-_exact.json").read_text())
    c_irl = json.loads((REPO / "certificates/Ingleton_RL_exact.json").read_text())
    p_rm4 = json.loads((REPO / "certificates/R_minus_14836_2217_primal.json").read_text())

    certs_lean = """/-
  RiisGuessing/Certificates.lean
  Auto-generated exact integer Copy-Lemma block certificates (with explicit
  atomic Aut(G)/FD/Copy equivalence chains), exact Master Farkas certificates,
  and exact primal zero-gap witness.
-/

import RiisGuessing.Graphs

namespace RiisGuessing

"""
    for idx, lem in enumerate(c_rm4["lemmas"], 1):
        certs_lean += f"def cert_RMinus_L{idx} : BlockCert := " + build_block_lean_data(in_rm, g_rm, lem) + "\n\n"
    for idx, lem in enumerate(c_rl["lemmas"], 1):
        certs_lean += f"def cert_RL_L{idx} : BlockCert := " + build_block_lean_data(in_rl, g_rl, lem) + "\n\n"

    rm4_map = {lem["name"]: idx for idx, lem in enumerate(c_rm4["lemmas"])}
    rm3_map = {lem["name"]: idx for idx, lem in enumerate(c_rm3["lemmas"])}
    rl_map  = {lem["name"]: idx for idx, lem in enumerate(c_rl["lemmas"])}

    certs_lean += "def master_RMinus_4block : MasterCert := " + format_master_cert(c_rm4, rm4_map) + "\n\n"
    certs_lean += "def master_RMinus_3block : MasterCert := " + format_master_cert(c_rm3, rm3_map) + "\n\n"
    certs_lean += "def master_RL_1block : MasterCert := " + format_master_cert(c_rl, rl_map) + "\n\n"
    certs_lean += "def master_Ingleton_RMinus : MasterCert := " + format_master_cert(c_irm, {}) + "\n\n"
    certs_lean += "def master_Ingleton_RL : MasterCert := " + format_master_cert(c_irl, {}) + "\n\n"

    h_all_1024 = [p_rm4['h_orb_num'][oid_rm[m]] for m in range(1024)]
    tree_str = build_tree(h_all_1024, 0, 1024)
    certs_lean += f"def primal_RMinus_den : Nat := {p_rm4['den']}\n"
    certs_lean += f"def primal_RMinus_hOrb : Array Nat := #[{', '.join(map(str, p_rm4['h_orb_num']))}]\n"
    certs_lean += f"def primal_RMinus_tree : NatTree := {tree_str}\n\n"
    certs_lean += """def checkPrimalRMinusBase : Bool :=
  let h := fun m => primal_RMinus_tree.get10 m
  let D := primal_RMinus_den
  (primal_RMinus_hOrb.size == 186) &&
  (List.range 32).all (fun hi =>
    (List.range 32).all (fun lo =>
      let m := hi * 32 + lo
      primal_RMinus_tree.get10 m == primal_RMinus_hOrb.getD (graphRMinus.orbitId.get10 m) 0)) &&
  (h 0 == 0) &&
  (h 1023 == 29672) &&
  (List.range 10).all (fun v =>
    (h (1 <<< v) <= D) &&
    (h (graphRMinus.inMasks.getD v 0 ||| (1 <<< v)) == h (graphRMinus.inMasks.getD v 0)) &&
    (h (1023 ^^^ (1 <<< v)) <= h 1023)) &&
  ([cert_RMinus_L1.targetOrbCoeffs, cert_RMinus_L2.targetOrbCoeffs,
    cert_RMinus_L3.targetOrbCoeffs, cert_RMinus_L4.targetOrbCoeffs].all (fun tgt =>
      intEq (tgt.foldl (fun acc (o, c) => acc + c * (primal_RMinus_hOrb.getD o 0 : Int)) 0) 0))

def checkPrimalRMinusSub (i : Nat) : Bool :=
  let h := fun m => primal_RMinus_tree.get10 m
  (List.range 10).all (fun j =>
    if i < j then
      let bi := 1 <<< i; let bj := 1 <<< j; let bij := bi ||| bj
      (List.range 32).all (fun hi =>
        (List.range 32).all (fun lo =>
          let s := hi * 32 + lo
          if (s &&& bij) == 0 then
            h (s ||| bij) + h s <= h (s ||| bi) + h (s ||| bj)
          else true))
    else true)

/-- Decidable O(10)-lookup checker for exact primal witness feasibility on R^- (Base Shannon + Sight + 4 Lemmas). -/
def checkPrimalRMinus : Bool :=
  checkPrimalRMinusBase && (List.range 10).all checkPrimalRMinusSub

end RiisGuessing
"""
    (REPO / "lean/RiisGuessing/Certificates.lean").write_text(certs_lean, encoding="utf-8")

    # Split into parallel modules: VerifyRMinus.lean, VerifyRL.lean, MainTheorems.lean!
    verify_rm_lean = """/-
  RiisGuessing/VerifyRMinus.lean
  Kernel-verified proofs of all 4 Copy-Lemma blocks (L1..L4) and both
  world-record Master certificates on R^- (4-block 14836/2217 & 3-block 1586/237).
-/

import RiisGuessing.Certificates

namespace RiisGuessing

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

open OrderedAddCommGroup

theorem verified_RMinus_L1 : checkBlockCert graphRMinus cert_RMinus_L1 = true := by decide
theorem verified_RMinus_L2 : checkBlockCert graphRMinus cert_RMinus_L2 = true := by decide
theorem verified_RMinus_L3 : checkBlockCert graphRMinus cert_RMinus_L3 = true := by decide
theorem verified_RMinus_L4 : checkBlockCert graphRMinus cert_RMinus_L4 = true := by decide

def rm4Lemmas : Array (List (Nat × Int)) :=
  #[cert_RMinus_L1.targetOrbCoeffs, cert_RMinus_L2.targetOrbCoeffs,
    cert_RMinus_L3.targetOrbCoeffs, cert_RMinus_L4.targetOrbCoeffs]

def rm3Lemmas : Array (List (Nat × Int)) :=
  #[cert_RMinus_L1.targetOrbCoeffs, cert_RMinus_L3.targetOrbCoeffs,
    cert_RMinus_L4.targetOrbCoeffs]

theorem verified_master_RMinus_4block :
    checkMasterCert graphRMinus rm4Lemmas false master_RMinus_4block = true := by decide

theorem verified_master_RMinus_3block :
    checkMasterCert graphRMinus rm3Lemmas false master_RMinus_3block = true := by decide

theorem evalTarget_congr {α : Type} [OrderedAddCommGroup α] (G : GraphSpec)
    {h1 h2 : Nat → α} (terms : List (Nat × Int))
    (heq : ∀ p, p ∈ terms → h1 (G.orbRep.getD p.1 0) = h2 (G.orbRep.getD p.1 0)) :
    evalTarget G h1 terms = evalTarget G h2 terms := by
  suffices ∀ (ts : List (Nat × Int)) (init : α),
      (∀ p, p ∈ ts → h1 (G.orbRep.getD p.1 0) = h2 (G.orbRep.getD p.1 0)) →
      ts.foldl (fun acc (oid, c) => add acc (zsmul c (h1 (G.orbRep.getD oid 0)))) init =
      ts.foldl (fun acc (oid, c) => add acc (zsmul c (h2 (G.orbRep.getD oid 0)))) init by
    exact this terms zero heq
  intro ts
  induction ts with
  | nil => intro init _; rfl
  | cons p rest ih =>
    intro init hmem
    rcases p with ⟨oid, c⟩
    simp only [List.foldl_cons]
    have hhead : h1 (G.orbRep.getD oid 0) = h2 (G.orbRep.getD oid 0) :=
      hmem (oid, c) (List.mem_cons_self ..)
    rw [hhead]
    exact ih _ (fun q hq => hmem q (List.mem_cons_of_mem _ hq))

/-- THEOREM 1 (WORLD RECORD ON R^-):
    2217 * H(X_1, ..., X_10) ≤ 14836 * U   (gn(R^-) ≤ 14836 / 2217 = 6.691926026... < 1847/276). -/
theorem riis_R_minus_world_record {α : Type} [OrderedAddCommGroup α] {U : α}
    (M : MasterModel α graphRMinus U)
    (B1 : BlockModel α graphRMinus cert_RMinus_L1.totalN cert_RMinus_L1.steps)
    (B2 : BlockModel α graphRMinus cert_RMinus_L2.totalN cert_RMinus_L2.steps)
    (B3 : BlockModel α graphRMinus cert_RMinus_L3.totalN cert_RMinus_L3.steps)
    (B4 : BlockModel α graphRMinus cert_RMinus_L4.totalN cert_RMinus_L4.steps)
    (hAgree1 : ∀ m, m < 1024 → B1.h m = M.h m)
    (hAgree2 : ∀ m, m < 1024 → B2.h m = M.h m)
    (hAgree3 : ∀ m, m < 1024 → B3.h m = M.h m)
    (hAgree4 : ∀ m, m < 1024 → B4.h m = M.h m) :
    le (nsmul 2217 (M.h 1023)) (nsmul 14836 U) := by
  have horbLt : graphRMinus.orbRep.toList.all (fun m => m < 1024) = true := by decide
  have hrepLtAny : ∀ o, graphRMinus.orbRep.getD o 0 < 1024 := by
    intro o
    if ho : o < graphRMinus.orbRep.size then
      have hmem : graphRMinus.orbRep[o]'ho ∈ graphRMinus.orbRep.toList := Array.getElem_mem_toList ho
      have h1 := List.all_eq_true.mp horbLt _ hmem
      simp only [decide_eq_true_eq] at h1
      have hg : graphRMinus.orbRep.getD o 0 = graphRMinus.orbRep[o]'ho := by simp [Array.getD, ho]
      rw [hg]; exact h1
    else simp [Array.getD, ho]
  have hL1 : le (evalTarget graphRMinus M.h cert_RMinus_L1.targetOrbCoeffs) zero := by
    rw [← evalTarget_congr graphRMinus cert_RMinus_L1.targetOrbCoeffs (fun p _ => hAgree1 _ (hrepLtAny p.1))]
    exact checkBlockCert_sound B1 verified_RMinus_L1
  have hL2 : le (evalTarget graphRMinus M.h cert_RMinus_L2.targetOrbCoeffs) zero := by
    rw [← evalTarget_congr graphRMinus cert_RMinus_L2.targetOrbCoeffs (fun p _ => hAgree2 _ (hrepLtAny p.1))]
    exact checkBlockCert_sound B2 verified_RMinus_L2
  have hL3 : le (evalTarget graphRMinus M.h cert_RMinus_L3.targetOrbCoeffs) zero := by
    rw [← evalTarget_congr graphRMinus cert_RMinus_L3.targetOrbCoeffs (fun p _ => hAgree3 _ (hrepLtAny p.1))]
    exact checkBlockCert_sound B3 verified_RMinus_L3
  have hL4 : le (evalTarget graphRMinus M.h cert_RMinus_L4.targetOrbCoeffs) zero := by
    rw [← evalTarget_congr graphRMinus cert_RMinus_L4.targetOrbCoeffs (fun p _ => hAgree4 _ (hrepLtAny p.1))]
    exact checkBlockCert_sound B4 verified_RMinus_L4
  have hlemmas : ∀ k, k < rm4Lemmas.size → le (evalTarget graphRMinus M.h (rm4Lemmas.getD k [])) zero := by
    intro k hk
    match k with
    | 0 => exact hL1
    | 1 => exact hL2
    | 2 => exact hL3
    | 3 => exact hL4
    | k + 4 => exfalso; have : rm4Lemmas.size = 4 := rfl; omega
  have hraw := checkMasterCert_sound M hlemmas (fun h => absurd h (by decide)) verified_master_RMinus_4block
  exact cancel_common_factor (k := 2) (by decide) hraw

/-- THEOREM 2 (3-BLOCK WORLD RECORD ON R^-):
    237 * H(X_1, ..., X_10) ≤ 1586 * U   (gn(R^-) ≤ 1586 / 237 = 6.691983122... < 1847/276). -/
theorem riis_R_minus_3block_record {α : Type} [OrderedAddCommGroup α] {U : α}
    (M : MasterModel α graphRMinus U)
    (B1 : BlockModel α graphRMinus cert_RMinus_L1.totalN cert_RMinus_L1.steps)
    (B3 : BlockModel α graphRMinus cert_RMinus_L3.totalN cert_RMinus_L3.steps)
    (B4 : BlockModel α graphRMinus cert_RMinus_L4.totalN cert_RMinus_L4.steps)
    (hAgree1 : ∀ m, m < 1024 → B1.h m = M.h m)
    (hAgree3 : ∀ m, m < 1024 → B3.h m = M.h m)
    (hAgree4 : ∀ m, m < 1024 → B4.h m = M.h m) :
    le (nsmul 237 (M.h 1023)) (nsmul 1586 U) := by
  have horbLt : graphRMinus.orbRep.toList.all (fun m => m < 1024) = true := by decide
  have hrepLtAny : ∀ o, graphRMinus.orbRep.getD o 0 < 1024 := by
    intro o
    if ho : o < graphRMinus.orbRep.size then
      have hmem : graphRMinus.orbRep[o]'ho ∈ graphRMinus.orbRep.toList := Array.getElem_mem_toList ho
      have h1 := List.all_eq_true.mp horbLt _ hmem
      simp only [decide_eq_true_eq] at h1
      have hg : graphRMinus.orbRep.getD o 0 = graphRMinus.orbRep[o]'ho := by simp [Array.getD, ho]
      rw [hg]; exact h1
    else simp [Array.getD, ho]
  have hL1 : le (evalTarget graphRMinus M.h cert_RMinus_L1.targetOrbCoeffs) zero := by
    rw [← evalTarget_congr graphRMinus cert_RMinus_L1.targetOrbCoeffs (fun p _ => hAgree1 _ (hrepLtAny p.1))]
    exact checkBlockCert_sound B1 verified_RMinus_L1
  have hL3 : le (evalTarget graphRMinus M.h cert_RMinus_L3.targetOrbCoeffs) zero := by
    rw [← evalTarget_congr graphRMinus cert_RMinus_L3.targetOrbCoeffs (fun p _ => hAgree3 _ (hrepLtAny p.1))]
    exact checkBlockCert_sound B3 verified_RMinus_L3
  have hL4 : le (evalTarget graphRMinus M.h cert_RMinus_L4.targetOrbCoeffs) zero := by
    rw [← evalTarget_congr graphRMinus cert_RMinus_L4.targetOrbCoeffs (fun p _ => hAgree4 _ (hrepLtAny p.1))]
    exact checkBlockCert_sound B4 verified_RMinus_L4
  have hlemmas : ∀ k, k < rm3Lemmas.size → le (evalTarget graphRMinus M.h (rm3Lemmas.getD k [])) zero := by
    intro k hk
    match k with
    | 0 => exact hL1
    | 1 => exact hL3
    | 2 => exact hL4
    | k + 3 => exfalso; have : rm3Lemmas.size = 3 := rfl; omega
  have hraw := checkMasterCert_sound M hlemmas (fun h => absurd h (by decide)) verified_master_RMinus_3block
  exact cancel_common_factor (k := 2) (by decide) hraw

end RiisGuessing
"""
    (REPO / "lean/RiisGuessing/VerifyRMinus.lean").write_text(verify_rm_lean, encoding="utf-8")

    verify_rl_lean = """/-
  RiisGuessing/VerifyRL.lean
  Kernel-verified proofs of single-block R_L <= 359/53 (RL 1a alone) and both
  exact Linear-Ingleton Collapse theorems (R^- <= 20/3 and R_L <= 27/4).
-/

import RiisGuessing.VerifyRMinus

namespace RiisGuessing

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

open OrderedAddCommGroup

theorem verified_RL_L1 : checkBlockCert graphRL cert_RL_L1 = true := by decide
theorem verified_RL_L2 : checkBlockCert graphRL cert_RL_L2 = true := by decide

def rlLemmas : Array (List (Nat × Int)) :=
  #[cert_RL_L1.targetOrbCoeffs, cert_RL_L2.targetOrbCoeffs]

theorem verified_master_RL_1block :
    checkMasterCert graphRL rlLemmas false master_RL_1block = true := by decide

theorem verified_master_Ingleton_RMinus :
    checkMasterCert graphRMinus #[] true master_Ingleton_RMinus = true := by decide

theorem verified_master_Ingleton_RL :
    checkMasterCert graphRL #[] true master_Ingleton_RL = true := by decide

theorem RL_single_block_same_n : cert_RL_L1.totalN = cert_RL_L2.totalN := rfl
theorem RL_single_block_same_steps : cert_RL_L1.steps = cert_RL_L2.steps := rfl

/-- THEOREM 3 (SINGLE-BLOCK LUTHOR CERTIFICATE ON R_L): 53 * H(V) ≤ 359 * U. -/
theorem riis_R_L_single_block_359_53 {α : Type} [OrderedAddCommGroup α] {U : α}
    (M : MasterModel α graphRL U)
    (B : BlockModel α graphRL cert_RL_L1.totalN cert_RL_L1.steps)
    (hAgree : ∀ m, m < 1024 → B.h m = M.h m) :
    le (nsmul 53 (M.h 1023)) (nsmul 359 U) := by
  have B2 : BlockModel α graphRL cert_RL_L2.totalN cert_RL_L2.steps :=
    RL_single_block_same_steps ▸ RL_single_block_same_n ▸ B
  have horbLt : graphRL.orbRep.toList.all (fun m => m < 1024) = true := by decide
  have hrepLtAny : ∀ o, graphRL.orbRep.getD o 0 < 1024 := by
    intro o
    if ho : o < graphRL.orbRep.size then
      have hmem : graphRL.orbRep[o]'ho ∈ graphRL.orbRep.toList := Array.getElem_mem_toList ho
      have h1 := List.all_eq_true.mp horbLt _ hmem
      simp only [decide_eq_true_eq] at h1
      have hg : graphRL.orbRep.getD o 0 = graphRL.orbRep[o]'ho := by simp [Array.getD, ho]
      rw [hg]; exact h1
    else simp [Array.getD, ho]
  have hL1 : le (evalTarget graphRL M.h cert_RL_L1.targetOrbCoeffs) zero := by
    rw [← evalTarget_congr graphRL cert_RL_L1.targetOrbCoeffs (fun p _ => hAgree _ (hrepLtAny p.1))]
    exact checkBlockCert_sound B verified_RL_L1
  have hL2 : le (evalTarget graphRL M.h cert_RL_L2.targetOrbCoeffs) zero := by
    rw [← evalTarget_congr graphRL cert_RL_L2.targetOrbCoeffs (fun p _ => hAgree _ (hrepLtAny p.1))]
    exact checkBlockCert_sound B2 verified_RL_L2
  have hlemmas : ∀ k, k < rlLemmas.size → le (evalTarget graphRL M.h (rlLemmas.getD k [])) zero := by
    intro k hk
    match k with
    | 0 => exact hL1
    | 1 => exact hL2
    | k + 2 => exfalso; have : rlLemmas.size = 2 := rfl; omega
  have hraw := checkMasterCert_sound M hlemmas (fun h => absurd h (by decide)) verified_master_RL_1block
  exact cancel_common_factor (k := 2) (by decide) hraw

/-- THEOREM 4 (EXACT LINEAR-INGLETON COLLAPSE ON R^-): 3 * H(V) ≤ 20 * U. -/
theorem riis_R_minus_ingleton_collapse {α : Type} [OrderedAddCommGroup α] {U : α}
    (M : MasterModel α graphRMinus U) (hing : SatisfiesIngleton M.h) :
    le (nsmul 3 (M.h 1023)) (nsmul 20 U) :=
  checkMasterCert_sound M (fun _ hk => by have : (#[] : Array (List (Nat × Int))).size = 0 := rfl; omega) (fun _ => hing) verified_master_Ingleton_RMinus

/-- THEOREM 5 (EXACT LINEAR-INGLETON COLLAPSE ON R_L): 4 * H(V) ≤ 27 * U. -/
theorem riis_R_L_ingleton_collapse {α : Type} [OrderedAddCommGroup α] {U : α}
    (M : MasterModel α graphRL U) (hing : SatisfiesIngleton M.h) :
    le (nsmul 4 (M.h 1023)) (nsmul 27 U) :=
  checkMasterCert_sound M (fun _ hk => by have : (#[] : Array (List (Nat × Int))).size = 0 := rfl; omega) (fun _ => hing) verified_master_Ingleton_RL

end RiisGuessing
"""
    (REPO / "lean/RiisGuessing/VerifyRL.lean").write_text(verify_rl_lean, encoding="utf-8")

    main_lean = """/-
  RiisGuessing/MainTheorems.lean
  Top-level summary module re-exporting all kernel-verified theorems plus
  the exact primal zero-gap witness verification and exact rational ordering chain.
-/

import RiisGuessing.VerifyRL

namespace RiisGuessing

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

/-- THEOREM 6 (ZERO PRIMAL-DUAL GAP ON R^-):
    Exact primal witness H(V) = 29672/4434 = 14836/2217 satisfies all 1024 orbit symmetries,
    unit bounds, graph sight equalities, monotonicity, all 11,520 submodularity inequalities,
    and all 4 non-Shannon lemmas with exact equality (= 0). -/
theorem verified_primal_RMinus_zero_gap : checkPrimalRMinus = true := by decide

/-- THEOREM 7 (EXACT ARITHMETIC ORDERING CHAIN & DUAL INDEX CODING COROLLARIES). -/
theorem headline_strict_improvements :
    (20 * 2217 < 14836 * 3) ∧
    (14836 * 237 < 1586 * 2217) ∧
    (1586 * 276 < 1847 * 237) ∧
    (14836 * 276 < 1847 * 2217) ∧
    (1847 * 8929 < 59767 * 276) ∧
    (59767 * 17 < 114 * 8929) ∧
    (1847 * 2217 - 14836 * 276 = 21) ∧
    (21 * 67988 = 7 * (276 * 2217)) ∧
    (10 * 2217 - 14836 = 7334) ∧
    (7334 * 276 > 913 * 2217) := by
  decide

end RiisGuessing
"""
    (REPO / "lean/RiisGuessing/MainTheorems.lean").write_text(main_lean, encoding="utf-8")

    root_lean = """import RiisGuessing.Bridge
import RiisGuessing.Soundness
import RiisGuessing.Graphs
import RiisGuessing.Certificates
import RiisGuessing.VerifyRMinus
import RiisGuessing.VerifyRL
import RiisGuessing.MainTheorems
"""
    (REPO / "lean/RiisGuessing.lean").write_text(root_lean, encoding="utf-8")

    audit_lean = """import RiisGuessing.MainTheorems

#print axioms RiisGuessing.autRMinus_valid
#print axioms RiisGuessing.autRL_valid
#print axioms RiisGuessing.orbitsRMinus_valid
#print axioms RiisGuessing.orbitsRL_valid
#print axioms RiisGuessing.riis_R_minus_world_record
#print axioms RiisGuessing.riis_R_minus_3block_record
#print axioms RiisGuessing.verified_primal_RMinus_zero_gap
#print axioms RiisGuessing.riis_R_L_single_block_359_53
#print axioms RiisGuessing.riis_R_minus_ingleton_collapse
#print axioms RiisGuessing.riis_R_L_ingleton_collapse
#print axioms RiisGuessing.headline_strict_improvements
"""
    (REPO / "lean/RiisGuessing/AuditAxioms.lean").write_text(audit_lean, encoding="utf-8")
    print("Generated all split Lean 4.36.0 modules cleanly!", flush=True)

if __name__ == "__main__":
    main()
