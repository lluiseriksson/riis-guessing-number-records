/-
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

def castBlockModel {α : Type} [OrderedAddCommGroup α] {G : GraphSpec}
    {n₁ n₂ : Nat} {s₁ s₂ : Array CopyStep}
    (hn : n₁ = n₂) (hs : s₁ = s₂)
    (B : BlockModel α G n₁ s₁) : BlockModel α G n₂ s₂ := by
  subst hn; subst hs; exact B

theorem castBlockModel_h {α : Type} [OrderedAddCommGroup α] {G : GraphSpec}
    {n₁ n₂ : Nat} {s₁ s₂ : Array CopyStep}
    (hn : n₁ = n₂) (hs : s₁ = s₂)
    (B : BlockModel α G n₁ s₁) (m : Nat) :
    (castBlockModel hn hs B).h m = B.h m := by
  subst hn; subst hs; rfl

theorem RL_single_block_same_n : cert_RL_L1.totalN = cert_RL_L2.totalN := rfl
theorem RL_single_block_same_steps : cert_RL_L1.steps = cert_RL_L2.steps := rfl

/-- THEOREM 3 (SINGLE-BLOCK LUTHOR CERTIFICATE ON R_L): 53 * H(V) ≤ 359 * U. -/
theorem riis_R_L_single_block_359_53 {α : Type} [OrderedAddCommGroup α] {U : α}
    (M : MasterModel α graphRL U)
    (B : BlockModel α graphRL cert_RL_L1.totalN cert_RL_L1.steps)
    (hAgree : ∀ m, m < 1024 → B.h m = M.h m) :
    le (nsmul 53 (M.h 1023)) (nsmul 359 U) := by
  let B2 := castBlockModel RL_single_block_same_n RL_single_block_same_steps B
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
    rw [← evalTarget_congr graphRL cert_RL_L2.targetOrbCoeffs (fun p _ => by
      change B2.h (graphRL.orbRep.getD p.1 0) = M.h (graphRL.orbRep.getD p.1 0)
      rw [castBlockModel_h]; exact hAgree _ (hrepLtAny p.1))]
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
  checkMasterCert_sound M (fun _ hk => False.elim (Nat.not_lt_zero _ hk)) (fun _ => hing) verified_master_Ingleton_RMinus

/-- THEOREM 5 (EXACT LINEAR-INGLETON COLLAPSE ON R_L): 4 * H(V) ≤ 27 * U. -/
theorem riis_R_L_ingleton_collapse {α : Type} [OrderedAddCommGroup α] {U : α}
    (M : MasterModel α graphRL U) (hing : SatisfiesIngleton M.h) :
    le (nsmul 4 (M.h 1023)) (nsmul 27 U) :=
  checkMasterCert_sound M (fun _ hk => False.elim (Nat.not_lt_zero _ hk)) (fun _ => hing) verified_master_Ingleton_RL

end RiisGuessing
