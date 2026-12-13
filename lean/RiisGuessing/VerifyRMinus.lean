/-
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
