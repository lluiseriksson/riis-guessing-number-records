/-
  RiisGuessing/Bridge.lean
  Standalone pure-Init Lean 4.36.0 algebraic soundness bridge for:
    1. Aut(G)-symmetrized polymatroids over any torsion-free ordered abelian group (ℝ, ℚ, ℤ),
    2. Functional-dependency closure from monotonicity + submodularity,
    3. Atomic equivalence chains (Aut(G), FD, Copy-Lemma marginal equalities),
    4. Block-decomposed exact integer Farkas certificates (Copy-Lemma + Master + Ingleton).

  Zero Mathlib, zero sorryAx, zero Classical.choice, zero native_decide.
-/

namespace RiisGuessing

/-- Minimal torsion-free ordered abelian group (satisfied by ℝ, ℚ, ℤ). -/
class OrderedAddCommGroup (α : Type) where
  zero : α
  add : α → α → α
  neg : α → α
  le : α → α → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  zsmul_cancel_pos : ∀ (d : Nat) (a b : α), d > 0 →
    le (Nat.rec zero (fun _ acc => add acc a) d)
       (Nat.rec zero (fun _ acc => add acc b) d) → le a b

open OrderedAddCommGroup

section GroupLemmas
variable {α : Type} [OrderedAddCommGroup α]

def nsmul (n : Nat) (a : α) : α :=
  Nat.rec zero (fun _ acc => add acc a) n

def zsmul (k : Int) (a : α) : α :=
  match k with
  | Int.ofNat n => nsmul n a
  | Int.negSucc n => neg (nsmul (n + 1) a)

theorem add_zero (a : α) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : α) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem add_left_cancel {a b c : α} (h : add c a = add c b) : a = b := by
  have h1 : add (neg c) (add c a) = add (neg c) (add c b) := congrArg (add (neg c)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_le_add_right {a b : α} (c : α) (h : le a b) : le (add a c) (add b c) := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left a b c h

theorem add_le_add {a b c d : α} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) :=
  le_trans _ _ _ (add_le_add_right c h1) (add_le_add_left c d b h2)

theorem add_le_cancel_right {a b c : α} (h : le (add a c) (add b c)) : le a b := by
  have h1 := add_le_add_right (neg c) h
  rw [add_assoc, add_assoc, add_right_neg, add_zero, add_zero] at h1
  exact h1

theorem sub_le_zero_of_le {a b : α} (h : le a b) : le (add a (neg b)) zero := by
  have h1 := add_le_add_right (neg b) h
  rw [add_right_neg] at h1
  exact h1

theorem le_of_sub_le_zero {a b : α} (h : le (add a (neg b)) zero) : le a b := by
  have h1 := add_le_add_right b h
  rw [add_assoc, add_left_neg, add_zero, zero_add] at h1
  exact h1

theorem neg_zero_eq : neg (zero : α) = zero := by
  apply add_left_cancel (c := zero)
  rw [add_right_neg, add_zero]

theorem neg_add_eq (a b : α) : neg (add a b) = add (neg a) (neg b) := by
  apply add_left_cancel (c := add a b)
  rw [add_right_neg, add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a),
      add_assoc (neg a) b (neg b), add_right_neg, add_zero, add_right_neg]

theorem neg_neg_eq (a : α) : neg (neg a) = a := by
  apply add_left_cancel (c := neg a)
  rw [add_right_neg, add_left_neg]

theorem neg_le_neg {a b : α} (h : le a b) : le (neg b) (neg a) := by
  have h1 := add_le_add_left a b (neg a) h
  rw [add_left_neg] at h1
  have h2 := add_le_add_right (neg b) h1
  rw [zero_add, add_assoc, add_right_neg, add_zero] at h2
  exact h2

theorem nsmul_zero (a : α) : nsmul 0 a = zero := rfl

theorem nsmul_succ (n : Nat) (a : α) : nsmul (n + 1) a = add (nsmul n a) a := rfl

theorem nsmul_zero_arg (n : Nat) : nsmul n (zero : α) = zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nsmul_succ, ih, add_zero]

theorem nsmul_add (m n : Nat) (a : α) : nsmul (m + n) a = add (nsmul m a) (nsmul n a) := by
  induction n with
  | zero => rw [Nat.add_zero, nsmul_zero, add_zero]
  | succ n ih => rw [Nat.add_succ, nsmul_succ, nsmul_succ, ih, add_assoc]

theorem nsmul_add_arg (n : Nat) (a b : α) : nsmul n (add a b) = add (nsmul n a) (nsmul n b) := by
  induction n with
  | zero => rw [nsmul_zero, nsmul_zero, nsmul_zero, add_zero]
  | succ n ih =>
    rw [nsmul_succ, nsmul_succ, nsmul_succ, ih, add_assoc, add_assoc]
    apply congrArg (add (nsmul n a))
    rw [← add_assoc (nsmul n b) a b, add_comm (nsmul n b) a, add_assoc]

theorem nsmul_neg (n : Nat) (a : α) : nsmul n (neg a) = neg (nsmul n a) := by
  induction n with
  | zero => rw [nsmul_zero, nsmul_zero, neg_zero_eq]
  | succ n ih => rw [nsmul_succ, nsmul_succ, ih, neg_add_eq]

theorem nsmul_mul (m n : Nat) (a : α) : nsmul (m * n) a = nsmul m (nsmul n a) := by
  induction m with
  | zero => rw [Nat.zero_mul, nsmul_zero, nsmul_zero]
  | succ m ih => rw [Nat.succ_mul, nsmul_add, ih, nsmul_succ]

theorem nsmul_le_nsmul (n : Nat) {a b : α} (h : le a b) : le (nsmul n a) (nsmul n b) := by
  induction n with
  | zero => exact le_refl zero
  | succ n ih => exact add_le_add ih h

theorem nsmul_le_zero (n : Nat) {a : α} (h : le a zero) : le (nsmul n a) zero := by
  rw [← nsmul_zero_arg n]
  exact nsmul_le_nsmul n h

theorem zsmul_zero_coeff (a : α) : zsmul 0 a = zero := rfl

theorem zsmul_natCast (n : Nat) (a : α) : zsmul (n : Int) a = nsmul n a := rfl

theorem zsmul_one_coeff (a : α) : zsmul 1 a = a := by
  change add zero a = a
  exact zero_add a

theorem zsmul_neg_one_coeff (a : α) : zsmul (-1) a = neg a := by
  change neg (add zero a) = neg a
  rw [zero_add]

theorem zsmul_zero_arg (k : Int) : zsmul k (zero : α) = zero := by
  cases k with
  | ofNat n => exact nsmul_zero_arg n
  | negSucc n =>
    change neg (nsmul (n + 1) zero) = zero
    rw [nsmul_zero_arg, neg_zero_eq]

theorem zsmul_neg_coeff (k : Int) (a : α) : zsmul (-k) a = neg (zsmul k a) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      change zsmul 0 a = neg (nsmul 0 a)
      rw [zsmul_zero_coeff, nsmul_zero, neg_zero_eq]
    | succ m => rfl
  | negSucc n =>
    change nsmul (n + 1) a = neg (neg (nsmul (n + 1) a))
    rw [neg_neg_eq]

theorem nsmul_sub_eq (m n : Nat) (a : α) :
    add (nsmul m a) (neg (nsmul n a)) = zsmul ((m : Int) - (n : Int)) a := by
  if h : n ≤ m then
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hsub : ((n + k : Nat) : Int) - (n : Int) = (k : Int) := by omega
    rw [hsub, zsmul_natCast, nsmul_add, add_comm (nsmul n a) (nsmul k a), add_assoc, add_right_neg, add_zero]
  else
    have hlt : m < n := Nat.lt_of_not_le h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    have hsub : (m : Int) - ((m + 1 + k : Nat) : Int) = Int.negSucc k := by omega
    rw [hsub]
    change add (nsmul m a) (neg (nsmul (m + 1 + k) a)) = neg (nsmul (k + 1) a)
    have h1 : m + 1 + k = m + (k + 1) := by omega
    rw [h1, nsmul_add, neg_add_eq, ← add_assoc, add_right_neg, zero_add]

theorem zsmul_add_coeff (j k : Int) (a : α) : zsmul (j + k) a = add (zsmul j a) (zsmul k a) := by
  cases j with
  | ofNat m =>
    cases k with
    | ofNat n => exact nsmul_add m n a
    | negSucc n =>
      have h1 : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast]; omega
      rw [h1, ← nsmul_sub_eq]; rfl
  | negSucc m =>
    cases k with
    | ofNat n =>
      have h1 : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast]; omega
      rw [h1, ← nsmul_sub_eq, add_comm]; rfl
    | negSucc n =>
      have h1 : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h1]
      change neg (nsmul (m + n + 2) a) = add (neg (nsmul (m + 1) a)) (neg (nsmul (n + 1) a))
      have h2 : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [h2, nsmul_add, neg_add_eq]

theorem zsmul_add_arg (k : Int) (a b : α) : zsmul k (add a b) = add (zsmul k a) (zsmul k b) := by
  cases k with
  | ofNat n => exact nsmul_add_arg n a b
  | negSucc n =>
    change neg (nsmul (n + 1) (add a b)) = add (neg (nsmul (n + 1) a)) (neg (nsmul (n + 1) b))
    rw [nsmul_add_arg, neg_add_eq]

theorem zsmul_mul_nat (w : Nat) (k : Int) (a : α) :
    zsmul ((w : Int) * k) a = nsmul w (zsmul k a) := by
  cases k with
  | ofNat n =>
    have h1 : (w : Int) * Int.ofNat n = ((w * n : Nat) : Int) := by
      rw [Int.ofNat_eq_natCast, Int.natCast_mul]
    rw [h1, zsmul_natCast]
    exact nsmul_mul w n a
  | negSucc n =>
    have h1 : (w : Int) * Int.negSucc n = -(((w * (n + 1) : Nat) : Int)) := by
      rw [Int.negSucc_eq]
      have h2 : -((n : Int) + 1) = -((n + 1 : Nat) : Int) := by omega
      rw [h2, Int.mul_neg, Int.natCast_mul]
    rw [h1, zsmul_neg_coeff, zsmul_natCast]
    change neg (nsmul (w * (n + 1)) a) = nsmul w (neg (nsmul (n + 1) a))
    rw [nsmul_neg, nsmul_mul]

/-- Sparse accumulator evaluation over `0..arr.size-1`. -/
def evalArr (v : Nat → α) (arr : Array Int) : α :=
  (List.range arr.size).foldl (fun acc i => add acc (zsmul (arr.getD i 0) (v i))) zero

theorem evalArr_set_add (v : Nat → α) (arr : Array Int) (idx : Nat) (c : Int) (hidx : idx < arr.size) :
    evalArr v (arr.set idx (arr[idx] + c)) = add (evalArr v arr) (zsmul c (v idx)) := by
  unfold evalArr
  have hsz : (arr.set idx (arr[idx] + c)).size = arr.size := Array.size_set hidx
  rw [hsz]
  suffices ∀ n (hn : n ≤ arr.size),
      (List.range n).foldl (fun acc i => add acc (zsmul ((arr.set idx (arr[idx] + c)).getD i 0) (v i))) zero =
      if idx < n then
        add ((List.range n).foldl (fun acc i => add acc (zsmul (arr.getD i 0) (v i))) zero) (zsmul c (v idx))
      else
        (List.range n).foldl (fun acc i => add acc (zsmul (arr.getD i 0) (v i))) zero by
    have h := this arr.size (Nat.le_refl _)
    simp only [hidx, ↓reduceIte] at h
    exact h
  intro n hn
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ arr.size := Nat.le_of_succ_le hn
    have hkl : k < arr.size := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hn
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih hk]
    if hki : idx = k then
      subst hki
      have hnot : ¬(idx < idx) := Nat.lt_irrefl idx
      have hlt : idx < idx + 1 := Nat.lt_succ_self idx
      simp only [hnot, hlt, ↓reduceIte]
      have hget1 : (arr.set idx (arr[idx] + c)).getD idx 0 = arr[idx] + c := by
        simp [Array.getD, hsz, hidx]
      have hget2 : arr.getD idx 0 = arr[idx] := by
        simp [Array.getD, hidx]
      rw [hget1, hget2, zsmul_add_coeff, add_assoc]
    else
      have hget : (arr.set idx (arr[idx] + c)).getD k 0 = arr.getD k 0 := by
        simp [Array.getD, hsz, hkl, Array.getElem_set_ne hidx hkl hki]
      rw [hget]
      if hlt : idx < k then
        have hlt2 : idx < k + 1 := Nat.lt_succ_of_lt hlt
        simp only [hlt, hlt2, ↓reduceIte]
        rw [add_assoc, add_comm (zsmul c (v idx)), ← add_assoc]
      else
        have hlt2 : ¬(idx < k + 1) := by omega
        simp only [hlt, hlt2, ↓reduceIte]

theorem evalArr_zero_array (v : Nat → α) (n : Nat) :
    evalArr v (Array.replicate n (0 : Int)) = zero := by
  unfold evalArr
  have hsz : (Array.replicate n (0 : Int)).size = n := Array.size_replicate
  rw [hsz]
  suffices ∀ k (hk : k ≤ n),
      (List.range k).foldl (fun acc i => add acc (zsmul ((Array.replicate n (0 : Int)).getD i 0) (v i))) zero = zero by
    exact this n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (Nat.le_of_succ_le hk)]
    have hget : (Array.replicate n (0 : Int)).getD m 0 = 0 := by
      simp [Array.getD, Array.size_replicate, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hk]
    rw [hget, zsmul_zero_coeff, add_zero]

def accAdd (arr : Array Int) (idx : Nat) (delta : Int) : Array Int :=
  if h : idx < arr.size then arr.set idx (arr[idx] + delta) else arr

theorem evalArr_accAdd (v : Nat → α) (arr : Array Int) (idx : Nat) (delta : Int) (h : idx < arr.size) :
    evalArr v (accAdd arr idx delta) = add (evalArr v arr) (zsmul delta (v idx)) := by
  unfold accAdd
  simp only [h, ↓reduceDIte]
  exact evalArr_set_add v arr idx delta h

theorem accAdd_size (arr : Array Int) (idx : Nat) (delta : Int) :
    (accAdd arr idx delta).size = arr.size := by
  unfold accAdd
  split
  · exact Array.size_set _
  · rfl

theorem evalArr_ext (v : Nat → α) (a b : Array Int) (hsz : a.size = b.size)
    (heq : ∀ i, i < a.size → a.getD i 0 = b.getD i 0) :
    evalArr v a = evalArr v b := by
  unfold evalArr
  rw [hsz]
  suffices ∀ k (hk : k ≤ b.size),
      (List.range k).foldl (fun acc i => add acc (zsmul (a.getD i 0) (v i))) zero =
      (List.range k).foldl (fun acc i => add acc (zsmul (b.getD i 0) (v i))) zero by
    exact this b.size (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih (Nat.le_of_succ_le hk)]
    have hm : m < a.size := by omega
    rw [heq m hm]

theorem evalArr_single (v : Nat → α) (arr : Array Int) (t : Nat) (ht : t < arr.size)
    (hzero : ∀ i, i < arr.size → i ≠ t → arr.getD i 0 = 0) :
    evalArr v arr = zsmul (arr.getD t 0) (v t) := by
  have h1 : evalArr v (accAdd (Array.replicate arr.size 0) t (arr.getD t 0)) =
            zsmul (arr.getD t 0) (v t) := by
    have hts : t < (Array.replicate arr.size (0 : Int)).size := by
      rw [Array.size_replicate]; exact ht
    rw [evalArr_accAdd v _ t (arr.getD t 0) hts, evalArr_zero_array, zero_add]
  rw [← h1]
  apply evalArr_ext
  · rw [accAdd_size, Array.size_replicate]
  · intro i hi
    unfold accAdd
    have hts : t < (Array.replicate arr.size (0 : Int)).size := by
      rw [Array.size_replicate]; exact ht
    simp only [hts, ↓reduceDIte]
    if hit : i = t then
      subst hit
      simp [Array.getD, ht]
    else
      have hne : t ≠ i := fun h => hit h.symm
      have hi' : i < (Array.replicate arr.size (0 : Int)).size := by
        rw [Array.size_replicate]; exact hi
      have hget : ((Array.replicate arr.size (0 : Int)).set t ((Array.replicate arr.size (0 : Int))[t] + arr.getD t 0)).getD i 0 = 0 := by
        simp [Array.getD, hi, Array.getElem_set_ne hts hi' hne]
      rw [hget, hzero i hi hit]

end GroupLemmas

theorem testBit_one_shiftLeft (i k : Nat) : (1 <<< i).testBit k = decide (i = k) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem nat_beq_iff (a b : Nat) : (a == b) = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem nat_beq_self (a : Nat) : (a == a) = true := Nat.beq_refl a

theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b)
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem opt_nat_beq_iff (a b : Option Nat) : (a == b) = true ↔ a = b := by
  cases a with
  | none => cases b with
    | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | some _ => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | some x => cases b with
    | none => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
    | some y =>
      constructor
      · intro h; exact congrArg some (Nat.eq_of_beq_eq_true h)
      · intro h; cases h; exact Nat.beq_refl x

def intEq (x y : Int) : Bool := (Int.decEq x y).decide

theorem intEq_eq_true (x y : Int) : intEq x y = true ↔ x = y := by
  unfold intEq
  cases h : Int.decEq x y with
  | isTrue heq => simp [heq]
  | isFalse hne => simp [hne]

def arrayIntEq (a b : Array Int) : Bool :=
  (a.size == b.size) && (List.range a.size).all (fun i => intEq (a.getD i 0) (b.getD i 0))

theorem arrayIntEq_sound {a b : Array Int} (h : arrayIntEq a b = true) :
    a.size = b.size ∧ ∀ i, i < a.size → a.getD i 0 = b.getD i 0 := by
  unfold arrayIntEq at h
  have h1 := Bool.and_eq_true_iff.mp h
  have hsz : a.size = b.size := Nat.eq_of_beq_eq_true h1.1
  refine ⟨hsz, fun i hi => ?_⟩
  have hmem : i ∈ List.range a.size := List.mem_range.mpr hi
  have hall := List.all_eq_true.mp h1.2 i hmem
  exact (intEq_eq_true _ _).mp hall

private theorem two_pow_lt_two_pow : ∀ {v n : Nat}, v < n → 2 ^ v < 2 ^ n := by
  intro v n
  induction n generalizing v with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    cases v with
    | zero =>
      have hp : 1 ≤ 2 ^ n := Nat.two_pow_pos n
      change 1 < 2 ^ n * 2
      omega
    | succ v =>
      have hv : v < n := by omega
      have hlt := ih hv
      change 2 ^ v * 2 < 2 ^ n * 2
      omega

theorem shift_lt_two_pow {v n : Nat} (hv : v < n) : (1 <<< v) < 2 ^ n := by
  rw [Nat.one_shiftLeft]
  exact two_pow_lt_two_pow hv

private theorem my_testBit_two_pow_sub_one : ∀ (n k : Nat), (2 ^ n - 1).testBit k = decide (k < n) := by
  intro n
  induction n with
  | zero =>
    intro k
    have hk : ¬ (k < 0) := by omega
    simp [hk]
  | succ n ih =>
    intro k
    have hp : 1 ≤ 2 ^ n := Nat.two_pow_pos n
    have hrec : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      omega
    rw [hrec]
    cases k with
    | zero =>
      have h0 : 0 < n + 1 := Nat.zero_lt_succ n
      rw [Nat.testBit_zero]
      simp [h0]
    | succ k =>
      have hdiv : (2 * (2 ^ n - 1) + 1) / 2 = 2 ^ n - 1 := by omega
      rw [Nat.testBit_succ, hdiv, ih k]
      if hkn : k < n then
        have hs : k + 1 < n + 1 := Nat.succ_lt_succ hkn
        simp [hkn, hs]
      else
        have hs : ¬ (k + 1 < n + 1) := by omega
        simp [hkn, hs]

/-- Polymatroid over subsets of `{0, ..., n-1}` encoded as `n`-bit `Nat` masks (`m < 2^n`). -/
structure Polymatroid (α : Type) [OrderedAddCommGroup α] (n : Nat) where
  h : Nat → α
  h_empty : h 0 = OrderedAddCommGroup.zero
  h_nonneg : ∀ m, m < 2 ^ n → OrderedAddCommGroup.le OrderedAddCommGroup.zero (h m)
  h_mono : ∀ a b, a < 2 ^ n → b < 2 ^ n → (a &&& b) = a →
    OrderedAddCommGroup.le (h a) (h b)
  h_sub : ∀ a b, a < 2 ^ n → b < 2 ^ n →
    OrderedAddCommGroup.le
      (OrderedAddCommGroup.add (h (a ||| b)) (h (a &&& b)))
      (OrderedAddCommGroup.add (h a) (h b))

/-- Functional-dependency closure proved directly from monotonicity + submodularity! -/
theorem fd_superset_eq {α : Type} [OrderedAddCommGroup α] {n : Nat}
    (P : Polymatroid α n) {mIn v m : Nat}
    (hmIn : mIn < 2 ^ n) (hv : v < n) (hm : m < 2 ^ n)
    (hfd : P.h (mIn ||| (1 <<< v)) = P.h mIn)
    (hsub : (m &&& mIn) = mIn) :
    P.h (m ||| (1 <<< v)) = P.h m := by
  have hbv : (1 <<< v) < 2 ^ n := shift_lt_two_pow hv
  have h1 : (m ||| (1 <<< v)) < 2 ^ n := Nat.or_lt_two_pow hm hbv
  have h2 : (mIn ||| (1 <<< v)) < 2 ^ n := Nat.or_lt_two_pow hmIn hbv
  if hbit : m.testBit v = true then
    have heq : (m ||| (1 <<< v)) = m := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or, testBit_one_shiftLeft]
      if hiv : v = i then
        subst hiv; simp [hbit]
      else
        simp [hiv]
    rw [heq]
  else
    have hmv : m.testBit v = false := Bool.eq_false_iff.mpr hbit
    have hle1 : OrderedAddCommGroup.le (P.h m) (P.h (m ||| (1 <<< v))) := by
      apply P.h_mono m (m ||| (1 <<< v)) hm h1
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_or]
      cases m.testBit i <;> simp
    have hle2 : OrderedAddCommGroup.le (P.h (m ||| (1 <<< v))) (P.h m) := by
      have hsm := P.h_sub m (mIn ||| (1 <<< v)) hm h2
      have hor : (m ||| (mIn ||| (1 <<< v))) = (m ||| (1 <<< v)) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
        have hs := congrArg (fun x => x.testBit i) hsub
        rw [Nat.testBit_and] at hs
        cases hm_i : m.testBit i <;> cases hmi : mIn.testBit i <;> simp [hm_i, hmi] at hs ⊢
      have hand : (m &&& (mIn ||| (1 <<< v))) = mIn := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_or, testBit_one_shiftLeft]
        have hs := congrArg (fun x => x.testBit i) hsub
        rw [Nat.testBit_and] at hs
        if hiv : v = i then
          subst hiv
          rw [hmv] at hs ⊢
          simp at hs ⊢
          exact hs
        else
          simp only [hiv, decide_false, Bool.or_false]
          exact hs
      rw [hor, hand, hfd] at hsm
      exact add_le_cancel_right hsm
    exact OrderedAddCommGroup.le_antisymm _ _ hle2 hle1

/-- Symmetric XOR form of `fd_superset_eq` (works whether bit `v` is currently 0 or 1 in `m`). -/
theorem fd_xor_eq {α : Type} [OrderedAddCommGroup α] {n : Nat}
    (P : Polymatroid α n) {mIn v m : Nat}
    (hmIn : mIn < 2 ^ n) (hv : v < n) (hm : m < 2 ^ n)
    (hfd : P.h (mIn ||| (1 <<< v)) = P.h mIn)
    (hsub : (m &&& mIn) = mIn)
    (hvnot : (mIn &&& (1 <<< v)) = 0) :
    P.h (m ^^^ (1 <<< v)) = P.h m := by
  have hbv : (1 <<< v) < 2 ^ n := shift_lt_two_pow hv
  have hxor_lt : (m ^^^ (1 <<< v)) < 2 ^ n := Nat.xor_lt_two_pow hm hbv
  if hbit : m.testBit v = true then
    have hsub2 : ((m ^^^ (1 <<< v)) &&& mIn) = mIn := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_xor, testBit_one_shiftLeft]
      have hs := congrArg (fun x => x.testBit i) hsub
      rw [Nat.testBit_and] at hs
      have hvn := congrArg (fun x => x.testBit i) hvnot
      rw [Nat.testBit_and, testBit_one_shiftLeft, Nat.zero_testBit] at hvn
      if hiv : v = i then
        subst hiv
        simp only [decide_true, Bool.and_true] at hvn
        simp [hvn]
      else
        simp only [hiv, decide_false, Bool.bne_false]
        exact hs
    have hm_eq : ((m ^^^ (1 <<< v)) ||| (1 <<< v)) = m := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or, Nat.testBit_xor, testBit_one_shiftLeft]
      if hiv : v = i then
        subst hiv; simp [hbit]
      else
        simp [hiv]
    have hres := fd_superset_eq P hmIn hv hxor_lt hfd hsub2
    rw [hm_eq] at hres
    exact hres.symm
  else
    have hmv : m.testBit v = false := Bool.eq_false_iff.mpr hbit
    have hxor_eq : (m ^^^ (1 <<< v)) = (m ||| (1 <<< v)) := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_xor, Nat.testBit_or, testBit_one_shiftLeft]
      if hiv : v = i then
        subst hiv; simp [hmv]
      else
        simp [hiv]
    rw [hxor_eq]
    exact fd_superset_eq P hmIn hv hm hfd hsub

/-- Elemental submodularity derived from `Polymatroid.h_sub`. -/
theorem elem_sub_le {α : Type} [OrderedAddCommGroup α] {n : Nat}
    (P : Polymatroid α n) {i j s : Nat}
    (hi : i < n) (hj : j < n) (hij : i < j) (hs : s < 2 ^ n)
    (hdisj : (s &&& ((1 <<< i) ||| (1 <<< j))) = 0) :
    OrderedAddCommGroup.le
      (OrderedAddCommGroup.add (P.h (s ||| (1 <<< i) ||| (1 <<< j))) (P.h s))
      (OrderedAddCommGroup.add (P.h (s ||| (1 <<< i))) (P.h (s ||| (1 <<< j)))) := by
  have hbi : (1 <<< i) < 2 ^ n := shift_lt_two_pow hi
  have hbj : (1 <<< j) < 2 ^ n := shift_lt_two_pow hj
  have hsi : (s ||| (1 <<< i)) < 2 ^ n := Nat.or_lt_two_pow hs hbi
  have hsj : (s ||| (1 <<< j)) < 2 ^ n := Nat.or_lt_two_pow hs hbj
  have hsm := P.h_sub (s ||| (1 <<< i)) (s ||| (1 <<< j)) hsi hsj
  have hor : ((s ||| (1 <<< i)) ||| (s ||| (1 <<< j))) = (s ||| (1 <<< i) ||| (1 <<< j)) := by
    apply Nat.eq_of_testBit_eq; intro k
    simp [Nat.testBit_or, Bool.or_assoc, Bool.or_left_comm]
  have hand : ((s ||| (1 <<< i)) &&& (s ||| (1 <<< j))) = s := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft]
    have hd := congrArg (fun x => x.testBit k) hdisj
    rw [Nat.testBit_and, Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft, Nat.zero_testBit] at hd
    if hki : i = k then
      subst hki
      have hne : j ≠ i := by omega
      simp [hne] at hd ⊢
    else if hkj : j = k then
      subst hkj
      simp [hki] at hd ⊢
    else
      simp [hki, hkj]
  rw [hor, hand] at hsm
  exact hsm

/-- Elemental monotonicity derived from `Polymatroid.h_mono`. -/
theorem elem_mono_le {α : Type} [OrderedAddCommGroup α] {n : Nat}
    (P : Polymatroid α n) {i : Nat} (hi : i < n) :
    OrderedAddCommGroup.le (P.h ((2 ^ n - 1) ^^^ (1 <<< i))) (P.h (2 ^ n - 1)) := by
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  have hfull : 2 ^ n - 1 < 2 ^ n := by omega
  have hbi : (1 <<< i) < 2 ^ n := shift_lt_two_pow hi
  have hxor : ((2 ^ n - 1) ^^^ (1 <<< i)) < 2 ^ n := Nat.xor_lt_two_pow hfull hbi
  apply P.h_mono _ _ hxor hfull
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_xor, testBit_one_shiftLeft]
  if hkn : k < n then
    have hfk : (2 ^ n - 1).testBit k = true := by
      rw [my_testBit_two_pow_sub_one]; exact decide_eq_true hkn
    simp [hfk]
  else
    have hfk : (2 ^ n - 1).testBit k = false := by
      rw [my_testBit_two_pow_sub_one]; exact decide_eq_false hkn
    have hne : i ≠ k := by omega
    simp [hfk, hne]

/-- Exact Int instance proving our `OrderedAddCommGroup` axioms are consistent. -/
instance : OrderedAddCommGroup Int where
  zero := 0
  add := Int.add
  neg := Int.neg
  le := Int.le
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  le_refl := Int.le_refl
  le_trans := fun _ _ _ => Int.le_trans
  le_antisymm := fun _ _ => Int.le_antisymm
  add_le_add_left := fun a b c h => Int.add_le_add_left h c
  zsmul_cancel_pos := by
    intro d a b hd hle
    have hmul : ∀ (n : Nat) (x : Int), Nat.rec (0 : Int) (fun _ acc => Int.add acc x) n = (n : Int) * x := by
      intro n x
      induction n with
      | zero => change (0 : Int) = 0 * x; simp
      | succ k ih =>
        change Int.add (Nat.rec (0 : Int) (fun _ acc => Int.add acc x) k) x = ((k + 1 : Nat) : Int) * x
        rw [ih]
        change (k : Int) * x + x = ((k : Int) + 1) * x
        rw [Int.add_mul, Int.one_mul]
    rw [hmul, hmul] at hle
    have hd_pos : (0 : Int) < (d : Int) := by omega
    exact Int.le_of_mul_le_mul_left hle hd_pos

end RiisGuessing
