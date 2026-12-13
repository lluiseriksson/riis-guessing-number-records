/-
  RiisGuessing/MainTheorems.lean
  Top-level summary module re-exporting all kernel-verified theorems plus
  the exact primal zero-gap witness verification and exact rational ordering chain.
-/

import RiisGuessing.VerifyRL

namespace RiisGuessing

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem primal_base_ok : checkPrimalRMinusBase = true := by decide
private theorem primal_sub_0 : checkPrimalRMinusSub 0 = true := by decide
private theorem primal_sub_1 : checkPrimalRMinusSub 1 = true := by decide
private theorem primal_sub_2 : checkPrimalRMinusSub 2 = true := by decide
private theorem primal_sub_3 : checkPrimalRMinusSub 3 = true := by decide
private theorem primal_sub_4 : checkPrimalRMinusSub 4 = true := by decide
private theorem primal_sub_5 : checkPrimalRMinusSub 5 = true := by decide
private theorem primal_sub_6 : checkPrimalRMinusSub 6 = true := by decide
private theorem primal_sub_7 : checkPrimalRMinusSub 7 = true := by decide
private theorem primal_sub_8 : checkPrimalRMinusSub 8 = true := by decide
private theorem primal_sub_9 : checkPrimalRMinusSub 9 = true := by decide

/-- THEOREM 6 (ZERO PRIMAL-DUAL GAP ON R^-):
    Exact primal witness H(V) = 29672/4434 = 14836/2217 satisfies all 1024 orbit symmetries,
    unit bounds, graph sight equalities, monotonicity, all 11,520 submodularity inequalities,
    and all 4 non-Shannon lemmas with exact equality (= 0). -/
theorem verified_primal_RMinus_zero_gap : checkPrimalRMinus = true := by
  unfold checkPrimalRMinus
  simp [List.range, List.range.loop, primal_base_ok,
    primal_sub_0, primal_sub_1, primal_sub_2, primal_sub_3, primal_sub_4,
    primal_sub_5, primal_sub_6, primal_sub_7, primal_sub_8, primal_sub_9]

/-- THEOREM 7 (EXACT ARITHMETIC ORDERING CHAIN & DUAL INDEX CODING COROLLARIES). -/
theorem headline_strict_improvements :
    (20 * 2217 < 14836 * 3) ∧
    (14836 * 237 < 1586 * 2217) ∧
    (1586 * 276 < 1847 * 237) ∧
    (14836 * 276 < 1847 * 2217) ∧
    (1847 * 8929 < 59767 * 276) ∧
    (59767 * 17 < 114 * 8929) ∧
    (1847 * 2217 - 14836 * 276 = 63) ∧
    (63 * 67988 = 7 * (276 * 2217)) ∧
    (10 * 2217 - 14836 = 7334) ∧
    (7334 * 276 > 913 * 2217) ∧
    (10 * 237 - 1586 = 784) ∧
    (784 * 276 > 913 * 237) ∧
    (10 * 53 - 359 = 171) := by
  decide

end RiisGuessing
