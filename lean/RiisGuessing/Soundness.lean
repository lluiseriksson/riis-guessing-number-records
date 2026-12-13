/-
  RiisGuessing/Soundness.lean
  Complete pure-Init Lean 4.36.0 soundness theorems for:
    - Graph automorphism invariance & functional-dependency propagation under Copy Lemma,
    - Atomic equivalence chains (Aut(G), FD, Copy-Lemma marginal equalities),
    - Decidable single-block Copy-Lemma Farkas certificate checker -> exact inequality soundness,
    - Decidable Master Farkas certificate checker (non-Shannon + Ingleton) -> exact guessing-number bound.

  Zero Mathlib, zero sorryAx, zero Classical.choice, zero native_decide.
-/

import RiisGuessing.Bridge

namespace RiisGuessing

open OrderedAddCommGroup

/-- Depth-10 binary decision tree for O(10) kernel lookup on 10-bit masks (0..1023). -/
inductive NatTree where
  | leaf (v : Nat)
  | node (l r : NatTree)

def NatTree.get10 (t : NatTree) (m : Nat) : Nat :=
  let rec go (d : Nat) (t : NatTree) : Nat :=
    match t with
    | .leaf v => v
    | .node l r => if m.testBit d then go (d - 1) r else go (d - 1) l
  go 9 t

def NatTree.getD (t : NatTree) (m : Nat) (_ : Nat := 0) : Nat :=
  t.get10 m


/-- Apply a permutation `g : Array Nat` (length 10) to a 10-bit subset mask `m`. -/
def permMask (g : Array Nat) (m : Nat) : Nat :=
  (List.range 10).foldl (fun acc i =>
    if m.testBit i then acc ||| (1 <<< g.getD i i) else acc) 0

/-- Bitmask of a list of variable indices. -/
def listMask (xs : List Nat) : Nat :=
  xs.foldl (fun acc v => acc ||| (1 <<< v)) 0

/-- Swap copy step bits `zOld ↔ zNew` in mask `m`. -/
def swapBits (zOld zNew : List Nat) (m : Nat) : Nat :=
  let mZ := listMask zOld
  let mZp := listMask zNew
  let base := m &&& (m ^^^ (mZ ||| mZp))
  let pairs := zOld.zip zNew
  pairs.foldl (fun acc (zo, zn) =>
    let a1 := if m.testBit zo then acc ||| (1 <<< zn) else acc
    if m.testBit zn then a1 ||| (1 <<< zo) else a1) base

/-- Specification of a 10-vertex sight graph and its automorphism orbits. -/
structure GraphSpec where
  inMasks : Array Nat          -- length 10: bitmask of in-neighbors of vertex v
  auts : Array (Array Nat)     -- automorphism permutations of length 10
  orbitId : NatTree            -- depth-10 tree: mask -> orbit index (O(10) lookup!)
  orbRep : Array Nat           -- length numOrbs: canonical representative mask of orbit

/-- One Copy-Lemma step: copy `zVars` to `[prevN .. prevN + |zVars| - 1]` excluding `yVars`. -/
structure CopyStep where
  zVars : List Nat
  yVars : List Nat
  prevN : Nat

def CopyStep.zNew (cs : CopyStep) : List Nat :=
  (List.range cs.zVars.length).map (fun i => cs.prevN + i)

def CopyStep.nextN (cs : CopyStep) : Nat :=
  cs.prevN + cs.zVars.length

def CopyStep.xMask (cs : CopyStep) : Nat :=
  ((2 ^ cs.prevN) - 1) ^^^ (listMask cs.zVars ||| listMask cs.yVars)

def CopyStep.ciMasks (cs : CopyStep) : Nat × Nat × Nat × Nat :=
  let mX := cs.xMask
  let mYZ := listMask cs.yVars ||| listMask cs.zVars
  let mZp := listMask cs.zNew
  (mX ||| mZp, mX ||| mYZ, mX ||| mYZ ||| mZp, mX)

def CopyStep.validCopyDomain (cs : CopyStep) (totalN : Nat) (m : Nat) : Bool :=
  let mZ := listMask cs.zVars
  let mZp := listMask cs.zNew
  let mY := listMask cs.yVars
  let mAbove := ((2 ^ totalN) - 1) ^^^ ((2 ^ cs.nextN) - 1)
  let forbid := mY ||| mAbove
  (m < 2 ^ totalN) && ((m &&& forbid) == 0) && (((m &&& mZ) == 0) || ((m &&& mZp) == 0))

structure FDEntry where
  mIn : Nat
  v : Nat

inductive FDProof where
  | baseSight (v : Nat)
  | copyTransfer (prevIdx : Nat) (stepIdx : Nat)

inductive AtomicStep where
  | aut (gIdx : Nat)
  | fd (fdIdx : Nat)
  | copySwap (stepIdx : Nat)

structure MaskChain where
  mask : Nat
  canonId : Nat
  steps : List AtomicStep

inductive BlockUbTag where
  | mono (i : Nat)
  | sub (i j s : Nat)

inductive BlockEqTag where
  | empty
  | ci (stepIdx : Nat)

structure BlockUbTerm where
  w : Nat
  tag : BlockUbTag

structure BlockEqTerm where
  w : Int
  tag : BlockEqTag

structure BlockCert where
  totalN : Nat
  steps : Array CopyStep
  fdTable : Array (FDEntry × FDProof)
  canonMasks : Array Nat
  chains : List MaskChain
  scaleD : Nat
  targetOrbCoeffs : List (Nat × Int)
  ubTerms : List BlockUbTerm
  eqTerms : List BlockEqTerm

structure BlockModel (α : Type) [OrderedAddCommGroup α] (G : GraphSpec)
    (totalN : Nat) (steps : Array CopyStep) extends Polymatroid α totalN where
  h_aut : ∀ gi m, gi < G.auts.size → m < 1024 → h (permMask (G.auts.getD gi #[]) m) = h m
  h_sight : ∀ v, v < 10 → h (G.inMasks.getD v 0 ||| (1 <<< v)) = h (G.inMasks.getD v 0)
  h_copy_eq : ∀ si m, si < steps.size →
    (steps.getD si ⟨[], [], 10⟩).validCopyDomain totalN m = true →
    h (swapBits (steps.getD si ⟨[], [], 10⟩).zVars (steps.getD si ⟨[], [], 10⟩).zNew m) = h m
  h_copy_ci : ∀ si, si < steps.size →
    let (m1, m2, m3, m4) := (steps.getD si ⟨[], [], 10⟩).ciMasks
    add (h m1) (h m2) = add (h m3) (h m4)

def checkFDEntry (G : GraphSpec) (totalN : Nat) (steps : Array CopyStep)
    (fdTable : Array (FDEntry × FDProof)) (idx : Nat) : Bool :=
  match fdTable.getD idx (⟨0, 0⟩, .baseSight 0) with
  | (fd, .baseSight v) =>
    (v < 10) && (v < totalN) && (fd.v == v) && (fd.mIn == G.inMasks.getD v 0) &&
    (fd.mIn < 2 ^ totalN) && ((fd.mIn &&& (1 <<< v)) == 0)
  | (fd, .copyTransfer pIdx sIdx) =>
    if (pIdx < idx) && (sIdx < steps.size) then
      let prev := (fdTable.getD pIdx (⟨0, 0⟩, .baseSight 0)).1
      let cs := steps.getD sIdx ⟨[], [], 10⟩
      let mIn2 := swapBits cs.zVars cs.zNew prev.mIn
      let vMask2 := swapBits cs.zVars cs.zNew (1 <<< prev.v)
      (fd.v < totalN) && (fd.mIn < 2 ^ totalN) && ((fd.mIn &&& (1 <<< fd.v)) == 0) &&
      (fd.mIn == mIn2) && ((1 <<< fd.v) == vMask2) &&
      cs.validCopyDomain totalN prev.mIn &&
      cs.validCopyDomain totalN (prev.mIn ||| (1 <<< prev.v)) &&
      ((mIn2 ||| vMask2) == swapBits cs.zVars cs.zNew (prev.mIn ||| (1 <<< prev.v)))
    else false

def checkAllFDs (G : GraphSpec) (totalN : Nat) (steps : Array CopyStep)
    (fdTable : Array (FDEntry × FDProof)) : Bool :=
  (List.range fdTable.size).all (fun i => checkFDEntry G totalN steps fdTable i)

theorem checkAllFDs_sound {α : Type} [OrderedAddCommGroup α] {G : GraphSpec}
    {totalN : Nat} {steps : Array CopyStep} {fdTable : Array (FDEntry × FDProof)}
    (M : BlockModel α G totalN steps)
    (hcheck : checkAllFDs G totalN steps fdTable = true) :
    ∀ i, i < fdTable.size →
      let fd := (fdTable.getD i (⟨0, 0⟩, .baseSight 0)).1
      fd.mIn < 2 ^ totalN ∧ fd.v < totalN ∧ (fd.mIn &&& (1 <<< fd.v)) = 0 ∧
      M.h (fd.mIn ||| (1 <<< fd.v)) = M.h fd.mIn := by
  have hall : ∀ i, i < fdTable.size → checkFDEntry G totalN steps fdTable i = true := by
    intro i hi
    unfold checkAllFDs at hcheck
    exact List.all_eq_true.mp hcheck i (List.mem_range.mpr hi)
  intro i
  induction i using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have hck := hall k hk
    unfold checkFDEntry at hck
    cases hpair : fdTable.getD k (⟨0, 0⟩, .baseSight 0) with
    | mk fd prf =>
      rw [hpair] at hck
      cases prf with
      | baseSight v =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, nat_beq_iff] at hck
        rcases hck with ⟨⟨⟨⟨⟨hv10, hvN⟩, hfv⟩, hfm⟩, hmLt⟩, hdisj⟩
        dsimp only
        refine ⟨hmLt, by rw [hfv]; exact hvN, by rw [hfv]; exact hdisj, ?_⟩
        rw [hfv, hfm]
        exact M.h_sight v hv10
      | copyTransfer pIdx sIdx =>
        dsimp only at hck
        split at hck
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq, nat_beq_iff] at hcond hck
          rcases hcond with ⟨hpLt, hsLt⟩
          rcases hck with ⟨⟨⟨⟨⟨⟨⟨hvN, hmLt⟩, hdisj⟩, hmInEq⟩, hvMaskEq⟩, hdom1⟩, hdom2⟩, horEq⟩
          have hp := ih pIdx hpLt (Nat.lt_trans hpLt hk)
          rcases hp with ⟨_, _, _, hpEq⟩
          refine ⟨hmLt, hvN, hdisj, ?_⟩
          let prev := (fdTable.getD pIdx (⟨0, 0⟩, .baseSight 0)).1
          have h1 := M.h_copy_eq sIdx prev.mIn hsLt hdom1
          have h2 := M.h_copy_eq sIdx (prev.mIn ||| (1 <<< prev.v)) hsLt hdom2
          rw [hmInEq, hvMaskEq, horEq, h2, hpEq, ← h1]
        · exact absurd hck (by decide)

def execAtomicStep (G : GraphSpec) (totalN : Nat) (steps : Array CopyStep)
    (fdTable : Array (FDEntry × FDProof)) (m : Nat) (st : AtomicStep) : Option Nat :=
  match st with
  | .aut gi =>
    if (gi < G.auts.size) && (m < 1024) then
      some (permMask (G.auts.getD gi #[]) m)
    else none
  | .fd fi =>
    let fd := (fdTable.getD fi (⟨0, 0⟩, .baseSight 0)).1
    if (fi < fdTable.size) && (m < 2 ^ totalN) && ((m &&& fd.mIn) == fd.mIn) then
      some (m ^^^ (1 <<< fd.v))
    else none
  | .copySwap si =>
    let cs := steps.getD si ⟨[], [], 10⟩
    if (si < steps.size) && cs.validCopyDomain totalN m then
      some (swapBits cs.zVars cs.zNew m)
    else none

def execAtomicChain (G : GraphSpec) (totalN : Nat) (steps : Array CopyStep)
    (fdTable : Array (FDEntry × FDProof)) (m : Nat) : List AtomicStep → Option Nat
  | [] => some m
  | st :: rest =>
    match execAtomicStep G totalN steps fdTable m st with
    | some m' => execAtomicChain G totalN steps fdTable m' rest
    | none => none

theorem execAtomicStep_sound {α : Type} [OrderedAddCommGroup α] {G : GraphSpec}
    {totalN : Nat} {steps : Array CopyStep} {fdTable : Array (FDEntry × FDProof)}
    (M : BlockModel α G totalN steps)
    (hfdAll : checkAllFDs G totalN steps fdTable = true)
    {m m' : Nat} {st : AtomicStep}
    (hstep : execAtomicStep G totalN steps fdTable m st = some m') :
    M.h m' = M.h m := by
  cases st with
  | aut gi =>
    unfold execAtomicStep at hstep; dsimp only at hstep
    split at hstep
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases hstep
      exact M.h_aut gi m hc.1 hc.2
    · cases hstep
  | fd fi =>
    unfold execAtomicStep at hstep; dsimp only at hstep
    split at hstep
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, nat_beq_iff] at hc
      cases hstep
      have hfd := checkAllFDs_sound M hfdAll fi hc.1.1
      rcases hfd with ⟨hmInLt, hvLt, hvNot, hfdEq⟩
      exact fd_xor_eq M.toPolymatroid hmInLt hvLt hc.1.2 hfdEq hc.2 hvNot
    · cases hstep
  | copySwap si =>
    unfold execAtomicStep at hstep; dsimp only at hstep
    split at hstep
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases hstep
      exact M.h_copy_eq si m hc.1 hc.2
    · cases hstep

theorem execAtomicChain_sound {α : Type} [OrderedAddCommGroup α] {G : GraphSpec}
    {totalN : Nat} {steps : Array CopyStep} {fdTable : Array (FDEntry × FDProof)}
    (M : BlockModel α G totalN steps)
    (hfdAll : checkAllFDs G totalN steps fdTable = true)
    {m dst : Nat} {chain : List AtomicStep}
    (hchain : execAtomicChain G totalN steps fdTable m chain = some dst) :
    M.h dst = M.h m := by
  induction chain generalizing m with
  | nil => unfold execAtomicChain at hchain; cases hchain; rfl
  | cons st rest ih =>
    unfold execAtomicChain at hchain
    cases h1 : execAtomicStep G totalN steps fdTable m st with
    | none => rw [h1] at hchain; cases hchain
    | some m' =>
      rw [h1] at hchain; dsimp only at hchain
      have hs1 := execAtomicStep_sound M hfdAll h1
      have hs2 := ih hchain
      rw [hs2, hs1]

def lookupCanonId (chains : List MaskChain) (m : Nat) : Option Nat :=
  (chains.find? (fun c => c.mask == m)).map (fun c => c.canonId)

def checkAllChains (G : GraphSpec) (cert : BlockCert) : Bool :=
  cert.chains.all (fun ch =>
    (ch.canonId < cert.canonMasks.size) &&
    (execAtomicChain G cert.totalN cert.steps cert.fdTable ch.mask ch.steps ==
     some (cert.canonMasks.getD ch.canonId 0)))

theorem lookupCanonId_sound {α : Type} [OrderedAddCommGroup α] {G : GraphSpec}
    {cert : BlockCert}
    (M : BlockModel α G cert.totalN cert.steps)
    (hfdAll : checkAllFDs G cert.totalN cert.steps cert.fdTable = true)
    (hchAll : checkAllChains G cert = true)
    {m cid : Nat}
    (hlook : lookupCanonId cert.chains m = some cid) :
    cid < cert.canonMasks.size ∧ M.h m = M.h (cert.canonMasks.getD cid 0) := by
  unfold lookupCanonId at hlook
  cases hf : cert.chains.find? (fun c => c.mask == m) with
  | none => rw [hf] at hlook; cases hlook
  | some ch =>
    rw [hf] at hlook; dsimp only [Option.map] at hlook
    cases hlook
    have hmem : ch ∈ cert.chains := List.mem_of_find?_eq_some hf
    have hpred : (ch.mask == m) = true := @List.find?_some _ (fun c : MaskChain => c.mask == m) _ _ hf
    have hmeq : ch.mask = m := Nat.eq_of_beq_eq_true hpred
    unfold checkAllChains at hchAll
    have hch := List.all_eq_true.mp hchAll ch hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, opt_nat_beq_iff] at hch
    have heq := execAtomicChain_sound M hfdAll hch.2
    rw [hmeq] at heq
    exact ⟨hch.1, heq.symm⟩

def applyBlockUbTerm (cert : BlockCert) (acc : Array Int) (t : BlockUbTerm) : Option (Array Int) :=
  if t.w == 0 then none
  else
    let wI : Int := (t.w : Int)
    match t.tag with
    | .mono i =>
      if i < cert.totalN then
        let full := 2 ^ cert.totalN - 1
        match lookupCanonId cert.chains (full ^^^ (1 <<< i)), lookupCanonId cert.chains full with
        | some c1, some c2 => some (accAdd (accAdd acc c1 wI) c2 (-wI))
        | _, _ => none
      else none
    | .sub i j s =>
      if (i < j) && (j < cert.totalN) && (s < 2 ^ cert.totalN) &&
         ((s &&& ((1 <<< i) ||| (1 <<< j))) == 0) then
        let bi := 1 <<< i
        let bj := 1 <<< j
        match lookupCanonId cert.chains (s ||| bi ||| bj),
              lookupCanonId cert.chains s,
              lookupCanonId cert.chains (s ||| bi),
              lookupCanonId cert.chains (s ||| bj) with
        | some c11, some c00, some c10, some c01 =>
          some (accAdd (accAdd (accAdd (accAdd acc c11 wI) c00 wI) c10 (-wI)) c01 (-wI))
        | _, _, _, _ => none
      else none

def applyBlockUbList (cert : BlockCert) (acc : Array Int) : List BlockUbTerm → Option (Array Int)
  | [] => some acc
  | t :: rest =>
    match applyBlockUbTerm cert acc t with
    | some acc' => applyBlockUbList cert acc' rest
    | none => none

def applyBlockEqTerm (cert : BlockCert) (acc : Array Int) (t : BlockEqTerm) : Option (Array Int) :=
  match t.tag with
  | .empty =>
    match lookupCanonId cert.chains 0 with
    | some c0 => some (accAdd acc c0 t.w)
    | none => none
  | .ci si =>
    if si < cert.steps.size then
      let (m1, m2, m3, m4) := (cert.steps.getD si ⟨[], [], 10⟩).ciMasks
      match lookupCanonId cert.chains m1, lookupCanonId cert.chains m2,
            lookupCanonId cert.chains m3, lookupCanonId cert.chains m4 with
      | some c1, some c2, some c3, some c4 =>
        some (accAdd (accAdd (accAdd (accAdd acc c1 t.w) c2 t.w) c3 (-t.w)) c4 (-t.w))
      | _, _, _, _ => none
    else none

def applyBlockEqList (cert : BlockCert) (acc : Array Int) : List BlockEqTerm → Option (Array Int)
  | [] => some acc
  | t :: rest =>
    match applyBlockEqTerm cert acc t with
    | some acc' => applyBlockEqList cert acc' rest
    | none => none

def buildTargetAcc (G : GraphSpec) (cert : BlockCert) : Option (Array Int) :=
  let init := Array.replicate cert.canonMasks.size (0 : Int)
  cert.targetOrbCoeffs.foldlM (fun acc (oid, coeff) =>
    let rep := G.orbRep.getD oid 0
    if oid < G.orbRep.size then
      match lookupCanonId cert.chains rep with
      | some cid => some (accAdd acc cid ((cert.scaleD : Int) * coeff))
      | none => none
    else none) init

def checkBlockCert (G : GraphSpec) (cert : BlockCert) : Bool :=
  (cert.scaleD > 0) &&
  checkAllFDs G cert.totalN cert.steps cert.fdTable &&
  checkAllChains G cert &&
  match applyBlockUbList cert (Array.replicate cert.canonMasks.size 0) cert.ubTerms with
  | none => false
  | some acc1 =>
    match applyBlockEqList cert acc1 cert.eqTerms with
    | none => false
    | some acc2 =>
      match buildTargetAcc G cert with
      | none => false
      | some expAcc => arrayIntEq acc2 expAcc

theorem applyBlockUbTerm_sound {α : Type} [OrderedAddCommGroup α] {G : GraphSpec}
    {cert : BlockCert} (M : BlockModel α G cert.totalN cert.steps)
    (hfdAll : checkAllFDs G cert.totalN cert.steps cert.fdTable = true)
    (hchAll : checkAllChains G cert = true)
    {acc acc' : Array Int} {t : BlockUbTerm}
    (hsz : acc.size = cert.canonMasks.size)
    (happ : applyBlockUbTerm cert acc t = some acc') :
    acc'.size = cert.canonMasks.size ∧
    le (evalArr (fun c => M.h (cert.canonMasks.getD c 0)) acc')
       (evalArr (fun c => M.h (cert.canonMasks.getD c 0)) acc) := by
  let v : Nat → α := fun c => M.h (cert.canonMasks.getD c 0)
  unfold applyBlockUbTerm at happ
  split at happ
  · cases happ
  · cases htag : t.tag with
    | mono i =>
      rw [htag] at happ; dsimp only at happ
      split at happ
      · rename_i hi
        cases hl1 : lookupCanonId cert.chains ((2 ^ cert.totalN - 1) ^^^ (1 <<< i)) with
        | none => rw [hl1] at happ; cases happ
        | some c1 =>
          cases hl2 : lookupCanonId cert.chains (2 ^ cert.totalN - 1) with
          | none => rw [hl1, hl2] at happ; cases happ
          | some c2 =>
            rw [hl1, hl2] at happ; dsimp only at happ; cases happ
            rcases lookupCanonId_sound M hfdAll hchAll hl1 with ⟨hc1, he1⟩
            rcases lookupCanonId_sound M hfdAll hchAll hl2 with ⟨hc2, he2⟩
            have hs1 : (accAdd acc c1 (t.w : Int)).size = cert.canonMasks.size := by rw [accAdd_size, hsz]
            refine ⟨by rw [accAdd_size, hs1], ?_⟩
            rw [evalArr_accAdd v _ c2 (-(t.w : Int)) (by rw [hs1]; exact hc2),
                evalArr_accAdd v _ c1 (t.w : Int) (by rw [hsz]; exact hc1),
                add_assoc, zsmul_neg_coeff, zsmul_natCast, zsmul_natCast]
            have hmono := elem_mono_le M.toPolymatroid hi
            rw [he1, he2] at hmono
            have hle : le (add (nsmul t.w (v c1)) (neg (nsmul t.w (v c2)))) zero :=
              sub_le_zero_of_le (nsmul_le_nsmul t.w hmono)
            have hstep := add_le_add_left _ _ (evalArr v acc) hle
            rw [add_zero] at hstep
            exact hstep
      · cases happ
    | sub i j s =>
      rw [htag] at happ; dsimp only at happ
      split at happ
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, nat_beq_iff] at hcond
        rcases hcond with ⟨⟨⟨hij, hjN⟩, hsLt⟩, hdisj⟩
        have hiN : i < cert.totalN := Nat.lt_trans hij hjN
        cases hl11 : lookupCanonId cert.chains (s ||| (1 <<< i) ||| (1 <<< j)) with
        | none => rw [hl11] at happ; cases happ
        | some c11 =>
          cases hl00 : lookupCanonId cert.chains s with
          | none => rw [hl11, hl00] at happ; cases happ
          | some c00 =>
            cases hl10 : lookupCanonId cert.chains (s ||| (1 <<< i)) with
            | none => rw [hl11, hl00, hl10] at happ; cases happ
            | some c10 =>
              cases hl01 : lookupCanonId cert.chains (s ||| (1 <<< j)) with
              | none => rw [hl11, hl00, hl10, hl01] at happ; cases happ
              | some c01 =>
                rw [hl11, hl00, hl10, hl01] at happ; dsimp only at happ; cases happ
                rcases lookupCanonId_sound M hfdAll hchAll hl11 with ⟨hc11, he11⟩
                rcases lookupCanonId_sound M hfdAll hchAll hl00 with ⟨hc00, he00⟩
                rcases lookupCanonId_sound M hfdAll hchAll hl10 with ⟨hc10, he10⟩
                rcases lookupCanonId_sound M hfdAll hchAll hl01 with ⟨hc01, he01⟩
                have hs1 : (accAdd acc c11 (t.w : Int)).size = cert.canonMasks.size := by rw [accAdd_size, hsz]
                have hs2 : (accAdd (accAdd acc c11 (t.w : Int)) c00 (t.w : Int)).size = cert.canonMasks.size := by rw [accAdd_size, hs1]
                have hs3 : (accAdd (accAdd (accAdd acc c11 (t.w : Int)) c00 (t.w : Int)) c10 (-(t.w : Int))).size = cert.canonMasks.size := by rw [accAdd_size, hs2]
                refine ⟨by rw [accAdd_size, hs3], ?_⟩
                rw [evalArr_accAdd v _ c01 (-(t.w : Int)) (by rw [hs3]; exact hc01),
                    evalArr_accAdd v _ c10 (-(t.w : Int)) (by rw [hs2]; exact hc10),
                    evalArr_accAdd v _ c00 (t.w : Int) (by rw [hs1]; exact hc00),
                    evalArr_accAdd v _ c11 (t.w : Int) (by rw [hsz]; exact hc11)]
                have hsm := elem_sub_le M.toPolymatroid hiN hjN hij hsLt hdisj
                rw [he11, he00, he10, he01] at hsm
                have hnsm := nsmul_le_nsmul t.w hsm
                rw [nsmul_add_arg, nsmul_add_arg] at hnsm
                have hle := sub_le_zero_of_le hnsm
                rw [neg_add_eq] at hle
                have hrearr :
                    add (add (add (add (evalArr v acc) (zsmul (t.w : Int) (v c11))) (zsmul (t.w : Int) (v c00)))
                             (zsmul (-(t.w : Int)) (v c10))) (zsmul (-(t.w : Int)) (v c01)) =
                    add (evalArr v acc)
                        (add (add (nsmul t.w (v c11)) (nsmul t.w (v c00)))
                             (add (neg (nsmul t.w (v c10))) (neg (nsmul t.w (v c01))))) := by
                  simp only [zsmul_neg_coeff, zsmul_natCast, add_assoc]
                rw [hrearr]
                have hstep := add_le_add_left _ _ (evalArr v acc) hle
                rw [add_zero] at hstep
                exact hstep
      · cases happ

theorem applyBlockUbList_sound {α : Type} [OrderedAddCommGroup α] {G : GraphSpec}
    {cert : BlockCert} (M : BlockModel α G cert.totalN cert.steps)
    (hfdAll : checkAllFDs G cert.totalN cert.steps cert.fdTable = true)
    (hchAll : checkAllChains G cert = true)
    {acc acc' : Array Int} {ts : List BlockUbTerm}
    (hsz : acc.size = cert.canonMasks.size)
    (happ : applyBlockUbList cert acc ts = some acc') :
    acc'.size = cert.canonMasks.size ∧
    le (evalArr (fun c => M.h (cert.canonMasks.getD c 0)) acc')
       (evalArr (fun c => M.h (cert.canonMasks.getD c 0)) acc) := by
  induction ts generalizing acc with
  | nil => unfold applyBlockUbList at happ; cases happ; exact ⟨hsz, le_refl _⟩
  | cons t rest ih =>
    unfold applyBlockUbList at happ
    cases h1 : applyBlockUbTerm cert acc t with
    | none => rw [h1] at happ; cases happ
    | some acc1 =>
      rw [h1] at happ; dsimp only at happ
      rcases applyBlockUbTerm_sound M hfdAll hchAll hsz h1 with ⟨hs1, hle1⟩
      rcases ih hs1 happ with ⟨hs2, hle2⟩
      exact ⟨hs2, le_trans _ _ _ hle2 hle1⟩

theorem applyBlockEqTerm_sound {α : Type} [OrderedAddCommGroup α] {G : GraphSpec}
    {cert : BlockCert} (M : BlockModel α G cert.totalN cert.steps)
    (hfdAll : checkAllFDs G cert.totalN cert.steps cert.fdTable = true)
    (hchAll : checkAllChains G cert = true)
    {acc acc' : Array Int} {t : BlockEqTerm}
    (hsz : acc.size = cert.canonMasks.size)
    (happ : applyBlockEqTerm cert acc t = some acc') :
    acc'.size = cert.canonMasks.size ∧
    evalArr (fun c => M.h (cert.canonMasks.getD c 0)) acc' =
    evalArr (fun c => M.h (cert.canonMasks.getD c 0)) acc := by
  let v : Nat → α := fun c => M.h (cert.canonMasks.getD c 0)
  unfold applyBlockEqTerm at happ
  cases htag : t.tag with
  | empty =>
    rw [htag] at happ; dsimp only at happ
    cases hl0 : lookupCanonId cert.chains 0 with
    | none => rw [hl0] at happ; cases happ
    | some c0 =>
      rw [hl0] at happ; dsimp only at happ; cases happ
      rcases lookupCanonId_sound M hfdAll hchAll hl0 with ⟨hc0, he0⟩
      refine ⟨by rw [accAdd_size, hsz], ?_⟩
      rw [evalArr_accAdd v _ c0 t.w (by rw [hsz]; exact hc0)]
      have hv0 : v c0 = zero := by
        change M.h (cert.canonMasks.getD c0 0) = zero
        rw [← he0]; exact M.h_empty
      rw [hv0, zsmul_zero_arg, add_zero]
  | ci si =>
    rw [htag] at happ; dsimp only at happ
    split at happ
    · rename_i hsi
      have hgetS : cert.steps.getD si ⟨[], [], 10⟩ = cert.steps.getInternal si hsi := by
        simp [Array.getD, hsi]
      rcases hciTup : (cert.steps.getD si ⟨[], [], 10⟩).ciMasks with ⟨m1, m2, m3, m4⟩
      rw [← hgetS, hciTup] at happ; dsimp only at happ
      cases hl1 : lookupCanonId cert.chains m1 with
      | none => rw [hl1] at happ; cases happ
      | some c1 =>
        cases hl2 : lookupCanonId cert.chains m2 with
        | none => rw [hl1, hl2] at happ; cases happ
        | some c2 =>
          cases hl3 : lookupCanonId cert.chains m3 with
          | none => rw [hl1, hl2, hl3] at happ; cases happ
          | some c3 =>
            cases hl4 : lookupCanonId cert.chains m4 with
            | none => rw [hl1, hl2, hl3, hl4] at happ; cases happ
            | some c4 =>
              rw [hl1, hl2, hl3, hl4] at happ; dsimp only at happ; cases happ
              rcases lookupCanonId_sound M hfdAll hchAll hl1 with ⟨hc1, he1⟩
              rcases lookupCanonId_sound M hfdAll hchAll hl2 with ⟨hc2, he2⟩
              rcases lookupCanonId_sound M hfdAll hchAll hl3 with ⟨hc3, he3⟩
              rcases lookupCanonId_sound M hfdAll hchAll hl4 with ⟨hc4, he4⟩
              have hs1 : (accAdd acc c1 t.w).size = cert.canonMasks.size := by rw [accAdd_size, hsz]
              have hs2 : (accAdd (accAdd acc c1 t.w) c2 t.w).size = cert.canonMasks.size := by rw [accAdd_size, hs1]
              have hs3 : (accAdd (accAdd (accAdd acc c1 t.w) c2 t.w) c3 (-t.w)).size = cert.canonMasks.size := by rw [accAdd_size, hs2]
              refine ⟨by rw [accAdd_size, hs3], ?_⟩
              rw [evalArr_accAdd v _ c4 (-t.w) (by rw [hs3]; exact hc4),
                  evalArr_accAdd v _ c3 (-t.w) (by rw [hs2]; exact hc3),
                  evalArr_accAdd v _ c2 t.w (by rw [hs1]; exact hc2),
                  evalArr_accAdd v _ c1 t.w (by rw [hsz]; exact hc1)]
              have hci := M.h_copy_ci si hsi
              rw [hciTup] at hci
              dsimp only at hci
              rw [he1, he2, he3, he4] at hci
              have hsum : add (add (zsmul t.w (v c1)) (zsmul t.w (v c2)))
                              (add (zsmul (-t.w) (v c3)) (zsmul (-t.w) (v c4))) = zero := by
                rw [← zsmul_add_arg, zsmul_neg_coeff, zsmul_neg_coeff, ← neg_add_eq,
                    ← zsmul_add_arg, hci, add_right_neg]
              have hrearr :
                  add (add (add (add (evalArr v acc) (zsmul t.w (v c1))) (zsmul t.w (v c2)))
                           (zsmul (-t.w) (v c3))) (zsmul (-t.w) (v c4)) =
                  add (evalArr v acc)
                      (add (add (zsmul t.w (v c1)) (zsmul t.w (v c2)))
                           (add (zsmul (-t.w) (v c3)) (zsmul (-t.w) (v c4)))) := by
                simp only [add_assoc]
              rw [hrearr, hsum, add_zero]
    · cases happ

theorem applyBlockEqList_sound {α : Type} [OrderedAddCommGroup α] {G : GraphSpec}
    {cert : BlockCert} (M : BlockModel α G cert.totalN cert.steps)
    (hfdAll : checkAllFDs G cert.totalN cert.steps cert.fdTable = true)
    (hchAll : checkAllChains G cert = true)
    {acc acc' : Array Int} {ts : List BlockEqTerm}
    (hsz : acc.size = cert.canonMasks.size)
    (happ : applyBlockEqList cert acc ts = some acc') :
    acc'.size = cert.canonMasks.size ∧
    evalArr (fun c => M.h (cert.canonMasks.getD c 0)) acc' =
    evalArr (fun c => M.h (cert.canonMasks.getD c 0)) acc := by
  induction ts generalizing acc with
  | nil => unfold applyBlockEqList at happ; cases happ; exact ⟨hsz, rfl⟩
  | cons t rest ih =>
    unfold applyBlockEqList at happ
    cases h1 : applyBlockEqTerm cert acc t with
    | none => rw [h1] at happ; cases happ
    | some acc1 =>
      rw [h1] at happ; dsimp only at happ
      rcases applyBlockEqTerm_sound M hfdAll hchAll hsz h1 with ⟨hs1, he1⟩
      rcases ih hs1 happ with ⟨hs2, he2⟩
      exact ⟨hs2, he2.trans he1⟩

def evalTarget {α : Type} [OrderedAddCommGroup α] (G : GraphSpec) (h : Nat → α)
    (terms : List (Nat × Int)) : α :=
  terms.foldl (fun acc (oid, c) => add acc (zsmul c (h (G.orbRep.getD oid 0)))) zero

theorem evalTarget_foldl_shift {α : Type} [OrderedAddCommGroup α] (G : GraphSpec) (h : Nat → α)
    (terms : List (Nat × Int)) (init : α) :
    terms.foldl (fun acc (oid, c) => add acc (zsmul c (h (G.orbRep.getD oid 0)))) init =
    add init (evalTarget G h terms) := by
  induction terms generalizing init with
  | nil => unfold evalTarget; simp [add_zero]
  | cons p rest ih =>
    rcases p with ⟨oid, c⟩
    unfold evalTarget
    simp only [List.foldl_cons, zero_add]
    rw [ih (add init (zsmul c (h (G.orbRep.getD oid 0)))), ih (zsmul c (h (G.orbRep.getD oid 0))), add_assoc]

theorem buildTargetAcc_sound {α : Type} [OrderedAddCommGroup α] {G : GraphSpec}
    {cert : BlockCert} (M : BlockModel α G cert.totalN cert.steps)
    (hfdAll : checkAllFDs G cert.totalN cert.steps cert.fdTable = true)
    (hchAll : checkAllChains G cert = true)
    {expAcc : Array Int}
    (hb : buildTargetAcc G cert = some expAcc) :
    evalArr (fun c => M.h (cert.canonMasks.getD c 0)) expAcc =
    nsmul cert.scaleD (evalTarget G M.h cert.targetOrbCoeffs) := by
  let v : Nat → α := fun c => M.h (cert.canonMasks.getD c 0)
  unfold buildTargetAcc at hb
  suffices ∀ (ts : List (Nat × Int)) (init : Array Int) (out : Array Int),
      init.size = cert.canonMasks.size →
      ts.foldlM (fun acc (oid, coeff) =>
        let rep := G.orbRep.getD oid 0
        if oid < G.orbRep.size then
          match lookupCanonId cert.chains rep with
          | some cid => some (accAdd acc cid ((cert.scaleD : Int) * coeff))
          | none => none
        else none) init = some out →
      evalArr v out = add (evalArr v init) (nsmul cert.scaleD (evalTarget G M.h ts)) by
    have h0 := this cert.targetOrbCoeffs (Array.replicate cert.canonMasks.size 0) expAcc
      Array.size_replicate hb
    rw [evalArr_zero_array, zero_add] at h0
    exact h0
  intro ts
  induction ts with
  | nil =>
    intro init out _ hfold
    cases hfold
    unfold evalTarget
    simp [nsmul_zero_arg, add_zero]
  | cons p rest ih =>
    rcases p with ⟨oid, coeff⟩
    intro init out hsz hfold
    simp only [List.foldlM_cons] at hfold
    split at hfold
    · rename_i hoidLt
      have hgetR : G.orbRep.getD oid 0 = G.orbRep.getInternal oid hoidLt := by
        simp [Array.getD, hoidLt]
      rw [← hgetR] at hfold
      cases hl : lookupCanonId cert.chains (G.orbRep.getD oid 0) with
      | none => rw [hl] at hfold; cases hfold
      | some cid =>
        rw [hl] at hfold; dsimp only [bind, Option.bind] at hfold
        rcases lookupCanonId_sound M hfdAll hchAll hl with ⟨hcid, heq⟩
        have hs1 : (accAdd init cid ((cert.scaleD : Int) * coeff)).size = cert.canonMasks.size := by
          rw [accAdd_size, hsz]
        have hrec := ih _ out hs1 hfold
        rw [hrec, evalArr_accAdd v _ cid ((cert.scaleD : Int) * coeff) (by rw [hsz]; exact hcid),
            zsmul_mul_nat, add_assoc]
        apply congrArg (add (evalArr v init))
        rw [← nsmul_add_arg]
        apply congrArg (nsmul cert.scaleD)
        unfold evalTarget
        simp only [List.foldl_cons, zero_add]
        change add (zsmul coeff (M.h (cert.canonMasks.getD cid 0))) _ = _
        rw [← heq]; exact (evalTarget_foldl_shift G M.h rest (zsmul coeff (M.h (G.orbRep.getD oid 0)))).symm
    · cases hfold

theorem checkBlockCert_sound {α : Type} [OrderedAddCommGroup α] {G : GraphSpec}
    {cert : BlockCert} (M : BlockModel α G cert.totalN cert.steps)
    (hcheck : checkBlockCert G cert = true) :
    le (evalTarget G M.h cert.targetOrbCoeffs) zero := by
  unfold checkBlockCert at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨hDpos, hfdAll⟩, hchAll⟩, hmatch⟩
  cases hub : applyBlockUbList cert (Array.replicate cert.canonMasks.size 0) cert.ubTerms with
  | none => rw [hub] at hmatch; cases hmatch
  | some acc1 =>
    rw [hub] at hmatch; dsimp only at hmatch
    cases heq : applyBlockEqList cert acc1 cert.eqTerms with
    | none => rw [heq] at hmatch; cases hmatch
    | some acc2 =>
      rw [heq] at hmatch; dsimp only at hmatch
      cases hbt : buildTargetAcc G cert with
      | none => rw [hbt] at hmatch; cases hmatch
      | some expAcc =>
        rw [hbt] at hmatch; dsimp only at hmatch
        rcases arrayIntEq_sound hmatch with ⟨haccSz, haccGet⟩
        rcases applyBlockUbList_sound M hfdAll hchAll Array.size_replicate hub with ⟨hs1, hle1⟩
        rcases applyBlockEqList_sound M hfdAll hchAll hs1 heq with ⟨_, heq2⟩
        have hzero : evalArr (fun c => M.h (cert.canonMasks.getD c 0))
            (Array.replicate cert.canonMasks.size 0) = zero := evalArr_zero_array _ _
        rw [hzero] at hle1
        have hbtEq := buildTargetAcc_sound M hfdAll hchAll hbt
        have haccEvalEq : evalArr (fun c => M.h (cert.canonMasks.getD c 0)) acc2 =
            evalArr (fun c => M.h (cert.canonMasks.getD c 0)) expAcc :=
          evalArr_ext _ acc2 expAcc haccSz haccGet
        have hleFinal : le (nsmul cert.scaleD (evalTarget G M.h cert.targetOrbCoeffs)) zero := by
          rw [← hbtEq, ← haccEvalEq, heq2]
          exact hle1
        rw [← nsmul_zero_arg cert.scaleD] at hleFinal
        exact zsmul_cancel_pos cert.scaleD _ _ hDpos hleFinal

-- ============================================================================
-- MASTER FARKAS CERTIFICATE CHECKER & SOUNDNESS (NON-SHANNON + INGLETON)
-- ============================================================================

inductive MasterUbTag where
  | mono (i : Nat)
  | sub (i j s : Nat)
  | unit (v : Nat)
  | lemmaIdx (idx : Nat)
  | ingleton (a b c d : Nat)

inductive MasterEqTag where
  | empty
  | sight (v : Nat)

structure MasterUbTerm where
  w : Nat
  rhs : Nat
  tag : MasterUbTag

structure MasterEqTerm where
  w : Int
  tag : MasterEqTag

structure MasterSlackTerm where
  w : Nat
  orb : Nat

structure MasterCert where
  boundNum : Nat
  boundDen : Nat
  ubTerms : List MasterUbTerm
  eqTerms : List MasterEqTerm
  slackTerms : List MasterSlackTerm

structure MasterModel (α : Type) [OrderedAddCommGroup α] (G : GraphSpec) (U : α)
    extends Polymatroid α 10 where
  h_orbit : ∀ m, m < 1024 → h m = h (G.orbRep.getD (G.orbitId.getD m 0) 0)
  h_unit : ∀ v, v < 10 → le (h (1 <<< v)) U
  h_sight : ∀ v, v < 10 → h (G.inMasks.getD v 0 ||| (1 <<< v)) = h (G.inMasks.getD v 0)

/-- Helper: fold `accAdd` with constant delta `d` over a list of indices. -/
def accAddList (acc : Array Int) (idxs : List Nat) (d : Int) : Array Int :=
  idxs.foldl (fun a o => accAdd a o d) acc

theorem accAddList_sound {α : Type} [OrderedAddCommGroup α] (v : Nat → α)
    (acc : Array Int) (idxs : List Nat) (d : Int)
    (hb : idxs.all (fun o => o < acc.size) = true) :
    (accAddList acc idxs d).size = acc.size ∧
    evalArr v (accAddList acc idxs d) =
    add (evalArr v acc) (zsmul d (idxs.foldl (fun a o => add a (v o)) zero)) := by
  unfold accAddList
  induction idxs generalizing acc with
  | nil => simp [zsmul_zero_arg, add_zero]
  | cons o rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with ⟨ho, hrest⟩
    simp only [List.foldl_cons, zero_add]
    have hsz1 : (accAdd acc o d).size = acc.size := accAdd_size acc o d
    have hrest' : rest.all (fun o' => o' < (accAdd acc o d).size) = true := by rw [hsz1]; exact hrest
    rcases ih (accAdd acc o d) hrest' with ⟨hsz2, hev2⟩
    refine ⟨by rw [hsz2, hsz1], ?_⟩
    rw [hev2, evalArr_accAdd v acc o d ho, add_assoc]
    apply congrArg (add (evalArr v acc))
    rw [← zsmul_add_arg]
    apply congrArg (zsmul d)
    suffices ∀ (ts : List Nat) (init : α),
        ts.foldl (fun a o' => add a (v o')) init = add init (ts.foldl (fun a o' => add a (v o')) zero) by
      exact (this rest (v o)).symm
    intro ts
    induction ts with
    | nil => intro init; simp [add_zero]
    | cons q qs ih2 =>
      intro init
      simp only [List.foldl_cons, zero_add]
      rw [ih2 (add init (v q)), ih2 (v q), add_assoc]

def applyIngletonTerm (G : GraphSpec) (allowIngleton : Bool) (acc : Array Int) (rhsAcc : Nat)
    (w rhs a b c d : Nat) : Option (Array Int × Nat) :=
  let oid := fun m => G.orbitId.getD m 0
  if allowIngleton && (rhs == 0) && (a < 1024) && (b < 1024) && (c < 1024) && (d < 1024) then
    let pos := [oid a, oid b, oid (c ||| d), oid (a ||| b ||| c), oid (a ||| b ||| d)]
    let negL := [oid (a ||| b), oid (a ||| c), oid (a ||| d), oid (b ||| c), oid (b ||| d)]
    if (pos.all (fun o => o < acc.size)) && (negL.all (fun o => o < acc.size)) then
      some (accAddList (accAddList acc pos (w : Int)) negL (-(w : Int)), rhsAcc)
    else none
  else none

def applyMasterUbTerm (G : GraphSpec) (lemmas : Array (List (Nat × Int)))
    (allowIngleton : Bool) (acc : Array Int) (rhsAcc : Nat) (t : MasterUbTerm) :
    Option (Array Int × Nat) :=
  if t.w == 0 then none
  else
    let wI : Int := (t.w : Int)
    let oid := fun m => G.orbitId.getD m 0
    match t.tag with
    | .mono i =>
      if (t.rhs == 0) && (i < 10) then
        let o1 := oid (1023 ^^^ (1 <<< i))
        let o2 := oid 1023
        if (o1 < acc.size) && (o2 < acc.size) then
          some (accAdd (accAdd acc o1 wI) o2 (-wI), rhsAcc)
        else none
      else none
    | .sub i j s =>
      if (t.rhs == 0) && (i < j) && (j < 10) && (s < 1024) &&
         ((s &&& ((1 <<< i) ||| (1 <<< j))) == 0) then
        let bi := 1 <<< i; let bj := 1 <<< j
        let o11 := oid (s ||| bi ||| bj)
        let o00 := oid s
        let o10 := oid (s ||| bi)
        let o01 := oid (s ||| bj)
        if (o11 < acc.size) && (o00 < acc.size) && (o10 < acc.size) && (o01 < acc.size) then
          some (accAdd (accAdd (accAdd (accAdd acc o11 wI) o00 wI) o10 (-wI)) o01 (-wI), rhsAcc)
        else none
      else none
    | .unit v =>
      if (t.rhs == 1) && (v < 10) then
        let ov := oid (1 <<< v)
        if ov < acc.size then
          some (accAdd acc ov wI, rhsAcc + t.w)
        else none
      else none
    | .lemmaIdx k =>
      if (t.rhs == 0) && (k < lemmas.size) then
        let lterms := lemmas.getD k []
        if lterms.all (fun (o, _) => o < acc.size) then
          let acc' := lterms.foldl (fun a (o, c) => accAdd a o (wI * c)) acc
          some (acc', rhsAcc)
        else none
      else none
    | .ingleton a b c d =>
      applyIngletonTerm G allowIngleton acc rhsAcc t.w t.rhs a b c d

def applyMasterUbList (G : GraphSpec) (lemmas : Array (List (Nat × Int)))
    (allowIngleton : Bool) (acc : Array Int) (rhsAcc : Nat) :
    List MasterUbTerm → Option (Array Int × Nat)
  | [] => some (acc, rhsAcc)
  | t :: rest =>
    match applyMasterUbTerm G lemmas allowIngleton acc rhsAcc t with
    | some (acc', rhs') => applyMasterUbList G lemmas allowIngleton acc' rhs' rest
    | none => none

def applyMasterEqTerm (G : GraphSpec) (acc : Array Int) (t : MasterEqTerm) : Option (Array Int) :=
  let oid := fun m => G.orbitId.getD m 0
  match t.tag with
  | .empty =>
    let o0 := oid 0
    if o0 < acc.size then some (accAdd acc o0 t.w) else none
  | .sight v =>
    if v < 10 then
      let mIn := G.inMasks.getD v 0
      let o1 := oid (mIn ||| (1 <<< v))
      let o2 := oid mIn
      if (mIn < 1024) && (o1 < acc.size) && (o2 < acc.size) then
        some (accAdd (accAdd acc o1 t.w) o2 (-t.w))
      else none
    else none

def applyMasterEqList (G : GraphSpec) (acc : Array Int) : List MasterEqTerm → Option (Array Int)
  | [] => some acc
  | t :: rest =>
    match applyMasterEqTerm G acc t with
    | some acc' => applyMasterEqList G acc' rest
    | none => none

def applyMasterSlackList (acc : Array Int) : List MasterSlackTerm → Option (Array Int)
  | [] => some acc
  | t :: rest =>
    if (t.w > 0) && (t.orb < acc.size) then
      applyMasterSlackList (accAdd acc t.orb (-(t.w : Int))) rest
    else none

def checkMasterCert (G : GraphSpec) (lemmas : Array (List (Nat × Int)))
    (allowIngleton : Bool) (cert : MasterCert) : Bool :=
  let nOrbs := G.orbRep.size
  let oFull := G.orbitId.getD 1023 0
  (cert.boundDen > 0) && (oFull < nOrbs) &&
  (G.orbRep.toList.all (fun m => m < 1024)) &&
  match applyMasterUbList G lemmas allowIngleton (Array.replicate nOrbs 0) 0 cert.ubTerms with
  | none => false
  | some (acc1, rhsSum) =>
    if rhsSum == cert.boundNum then
      match applyMasterEqList G acc1 cert.eqTerms with
      | none => false
      | some acc2 =>
        match applyMasterSlackList acc2 cert.slackTerms with
        | none => false
        | some acc3 =>
          (List.range nOrbs).all (fun o =>
            intEq (acc3.getD o 0) (if o == oFull then (cert.boundDen : Int) else 0))
    else false

theorem foldl_accAdd_lemma_sound {α : Type} [OrderedAddCommGroup α]
    (v : Nat → α) (w : Nat) (lterms : List (Nat × Int)) (acc : Array Int)
    (hbounds : lterms.all (fun (o, _) => o < acc.size) = true) :
    (lterms.foldl (fun a (o, c) => accAdd a o ((w : Int) * c)) acc).size = acc.size ∧
    evalArr v (lterms.foldl (fun a (o, c) => accAdd a o ((w : Int) * c)) acc) =
    add (evalArr v acc) (nsmul w (lterms.foldl (fun a (o, c) => add a (zsmul c (v o))) zero)) := by
  induction lterms generalizing acc with
  | nil => simp [nsmul_zero_arg, add_zero]
  | cons p rest ih =>
    rcases p with ⟨o, c⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hbounds
    rcases hbounds with ⟨ho, hrest⟩
    simp only [List.foldl_cons, zero_add]
    have hsz1 : (accAdd acc o ((w : Int) * c)).size = acc.size := accAdd_size acc o _
    have hrest' : rest.all (fun (o', _) => o' < (accAdd acc o ((w : Int) * c)).size) = true := by
      rw [hsz1]; exact hrest
    rcases ih (accAdd acc o ((w : Int) * c)) hrest' with ⟨hsz2, hev2⟩
    refine ⟨by rw [hsz2, hsz1], ?_⟩
    rw [hev2, evalArr_accAdd v acc o ((w : Int) * c) ho, zsmul_mul_nat, add_assoc]
    apply congrArg (add (evalArr v acc))
    rw [← nsmul_add_arg]
    apply congrArg (nsmul w)
    suffices ∀ (ts : List (Nat × Int)) (init : α),
        ts.foldl (fun a (o', c') => add a (zsmul c' (v o'))) init =
        add init (ts.foldl (fun a (o', c') => add a (zsmul c' (v o'))) zero) by
      exact (this rest (zsmul c (v o))).symm
    intro ts
    induction ts with
    | nil => intro init; simp [add_zero]
    | cons q qs ih2 =>
      intro init; rcases q with ⟨o', c'⟩
      simp only [List.foldl_cons, zero_add]
      rw [ih2 (add init (zsmul c' (v o'))), ih2 (zsmul c' (v o')), add_assoc]

def SatisfiesIngleton {α : Type} [OrderedAddCommGroup α] (h : Nat → α) : Prop :=
  ∀ a b c d, a < 1024 → b < 1024 → c < 1024 → d < 1024 →
    le (add (add (add (add (h a) (h b)) (h (c ||| d))) (h (a ||| b ||| c))) (h (a ||| b ||| d)))
       (add (add (add (add (h (a ||| b)) (h (a ||| c))) (h (a ||| d))) (h (b ||| c))) (h (b ||| d)))

theorem applyIngletonTerm_sound {α : Type} [OrderedAddCommGroup α] {G : GraphSpec} {U : α}
    {allowIngleton : Bool} (M : MasterModel α G U)
    (hing : allowIngleton = true → SatisfiesIngleton M.h)
    {acc acc' : Array Int} {rhsAcc rhs' w tRhs a b c d : Nat}
    (hsz : acc.size = G.orbRep.size)
    (happ : applyIngletonTerm G allowIngleton acc rhsAcc w tRhs a b c d = some (acc', rhs')) :
    acc'.size = G.orbRep.size ∧
    le (add (evalArr (fun o => M.h (G.orbRep.getD o 0)) acc') (neg (nsmul rhs' U)))
       (add (evalArr (fun o => M.h (G.orbRep.getD o 0)) acc) (neg (nsmul rhsAcc U))) := by
  let v : Nat → α := fun o => M.h (G.orbRep.getD o 0)
  unfold applyIngletonTerm at happ
  dsimp only at happ
  split at happ
  · rename_i hc1
    simp only [Bool.and_eq_true, decide_eq_true_eq, nat_beq_iff] at hc1
    rcases hc1 with ⟨⟨⟨⟨⟨hallIng, _⟩, ha⟩, hb⟩, hc⟩, hd⟩
    split at happ
    · rename_i hc2
      simp only [Bool.and_eq_true] at hc2
      have hpair := Option.some.inj happ
      have haccEq : acc' = accAddList (accAddList acc
          [G.orbitId.getD a 0, G.orbitId.getD b 0, G.orbitId.getD (c ||| d) 0,
           G.orbitId.getD (a ||| b ||| c) 0, G.orbitId.getD (a ||| b ||| d) 0] (w : Int))
          [G.orbitId.getD (a ||| b) 0, G.orbitId.getD (a ||| c) 0, G.orbitId.getD (a ||| d) 0,
           G.orbitId.getD (b ||| c) 0, G.orbitId.getD (b ||| d) 0] (-(w : Int)) := (Prod.mk.inj hpair).1.symm
      have hrhsEq : rhs' = rhsAcc := (Prod.mk.inj hpair).2.symm
      rw [haccEq, hrhsEq]
      let oid := fun m => G.orbitId.getD m 0
      let pos := [oid a, oid b, oid (c ||| d), oid (a ||| b ||| c), oid (a ||| b ||| d)]
      let negL := [oid (a ||| b), oid (a ||| c), oid (a ||| d), oid (b ||| c), oid (b ||| d)]
      rcases accAddList_sound v acc pos (w : Int) hc2.1 with ⟨hsp, hevp⟩
      have hnegB : negL.all (fun o => o < (accAddList acc pos (w : Int)).size) = true := by
        rw [hsp]; exact hc2.2
      rcases accAddList_sound v (accAddList acc pos (w : Int)) negL (-(w : Int)) hnegB with ⟨hsn, hevn⟩
      refine ⟨by rw [hsn, hsp, hsz], ?_⟩
      have hevAll : evalArr v (accAddList (accAddList acc pos (w : Int)) negL (-(w : Int))) =
          add (evalArr v acc)
              (add (nsmul w (pos.foldl (fun ac o => add ac (v o)) zero))
                   (neg (nsmul w (negL.foldl (fun ac o => add ac (v o)) zero)))) := by
        rw [hevn, hevp, add_assoc, zsmul_neg_coeff, zsmul_natCast, zsmul_natCast]
      have hIng := hing hallIng a b c d ha hb hc hd
      have or10 : ∀ {x y : Nat}, x < 1024 → y < 1024 → (x ||| y) < 1024 :=
        fun hx hy => Nat.or_lt_two_pow (n := 10) hx hy
      have hab := or10 ha hb; have hac := or10 ha hc; have had := or10 ha hd
      have hbc := or10 hb hc; have hbd := or10 hb hd; have hcd := or10 hc hd
      have habc := or10 hab hc; have habd := or10 hab hd
      rw [M.h_orbit _ ha, M.h_orbit _ hb, M.h_orbit _ hcd, M.h_orbit _ habc, M.h_orbit _ habd,
          M.h_orbit _ hab, M.h_orbit _ hac, M.h_orbit _ had, M.h_orbit _ hbc, M.h_orbit _ hbd] at hIng
      have hposEq : pos.foldl (fun ac o => add ac (v o)) zero =
          add (add (add (add (v (oid a)) (v (oid b))) (v (oid (c ||| d)))) (v (oid (a ||| b ||| c)))) (v (oid (a ||| b ||| d))) := by
        simp only [pos, List.foldl_cons, List.foldl_nil, zero_add]
      have hnegEq : negL.foldl (fun ac o => add ac (v o)) zero =
          add (add (add (add (v (oid (a ||| b))) (v (oid (a ||| c)))) (v (oid (a ||| d)))) (v (oid (b ||| c)))) (v (oid (b ||| d))) := by
        simp only [negL, List.foldl_cons, List.foldl_nil, zero_add]
      have hIngFold : le (pos.foldl (fun ac o => add ac (v o)) zero) (negL.foldl (fun ac o => add ac (v o)) zero) := by
        rw [hposEq, hnegEq]; exact hIng
      have hle := sub_le_zero_of_le (nsmul_le_nsmul w hIngFold)
      have hstep := add_le_add_left _ _ (evalArr v acc) hle
      rw [add_zero, ← hevAll] at hstep
      exact add_le_add_right (neg (nsmul rhsAcc U)) hstep
    · cases happ
  · cases happ

theorem applyMasterUbTerm_sound {α : Type} [OrderedAddCommGroup α] {G : GraphSpec} {U : α}
    {lemmas : Array (List (Nat × Int))} {allowIngleton : Bool}
    (M : MasterModel α G U)
    (hlemmas : ∀ k, k < lemmas.size → le (evalTarget G M.h (lemmas.getD k [])) zero)
    (hing : allowIngleton = true → SatisfiesIngleton M.h)
    {acc acc' : Array Int} {rhs rhs' : Nat} {t : MasterUbTerm}
    (hsz : acc.size = G.orbRep.size)
    (happ : applyMasterUbTerm G lemmas allowIngleton acc rhs t = some (acc', rhs')) :
    acc'.size = G.orbRep.size ∧
    le (add (evalArr (fun o => M.h (G.orbRep.getD o 0)) acc') (neg (nsmul rhs' U)))
       (add (evalArr (fun o => M.h (G.orbRep.getD o 0)) acc) (neg (nsmul rhs U))) := by
  let v : Nat → α := fun o => M.h (G.orbRep.getD o 0)
  unfold applyMasterUbTerm at happ
  split at happ
  · cases happ
  · cases htag : t.tag with
    | mono i =>
      rw [htag] at happ; dsimp only at happ
      split at happ
      · rename_i hc1
        simp only [Bool.and_eq_true, decide_eq_true_eq, nat_beq_iff] at hc1
        split at happ
        · rename_i hc2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
          cases happ
          have hs1 : (accAdd acc (G.orbitId.getD (1023 ^^^ (1 <<< i)) 0) (t.w : Int)).size = G.orbRep.size := by
            rw [accAdd_size, hsz]
          refine ⟨by rw [accAdd_size, hs1], ?_⟩
          rw [evalArr_accAdd v _ _ (-(t.w : Int)) (by rw [hs1, ← hsz]; exact hc2.2),
              evalArr_accAdd v _ _ (t.w : Int) hc2.1, add_assoc, zsmul_neg_coeff, zsmul_natCast, zsmul_natCast]
          have hmono := elem_mono_le M.toPolymatroid hc1.2
          have hm1 : (1023 ^^^ (1 <<< i)) < 1024 := Nat.xor_lt_two_pow (by omega) (shift_lt_two_pow hc1.2)
          have h1 := M.h_orbit (1023 ^^^ (1 <<< i)) hm1
          have h2 := M.h_orbit 1023 (by omega)
          change le (M.h (1023 ^^^ (1 <<< i))) (M.h 1023) at hmono
          rw [h1, h2] at hmono
          have hle := sub_le_zero_of_le (nsmul_le_nsmul t.w hmono)
          have hstep := add_le_add_left _ _ (evalArr v acc) hle
          rw [add_zero] at hstep
          rw [← add_assoc (add (evalArr v acc) _), add_assoc (evalArr v acc)]
          exact add_le_add_right (neg (nsmul rhs U)) hstep
        · cases happ
      · cases happ
    | sub i j s =>
      rw [htag] at happ; dsimp only at happ
      split at happ
      · rename_i hc1
        simp only [Bool.and_eq_true, decide_eq_true_eq, nat_beq_iff] at hc1
        rcases hc1 with ⟨⟨⟨⟨_, hij⟩, hj10⟩, hs1024⟩, hdisj⟩
        split at happ
        · rename_i hc2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
          rcases hc2 with ⟨⟨⟨ho11, ho00⟩, ho10⟩, ho01⟩
          cases happ
          have hi10 : i < 10 := Nat.lt_trans hij hj10
          let o11 := G.orbitId.getD (s ||| (1 <<< i) ||| (1 <<< j)) 0
          let o00 := G.orbitId.getD s 0
          let o10 := G.orbitId.getD (s ||| (1 <<< i)) 0
          have hs1 : (accAdd acc o11 (t.w : Int)).size = G.orbRep.size := by rw [accAdd_size, hsz]
          have hs2 : (accAdd (accAdd acc o11 (t.w : Int)) o00 (t.w : Int)).size = G.orbRep.size := by rw [accAdd_size, hs1]
          have hs3 : (accAdd (accAdd (accAdd acc o11 (t.w : Int)) o00 (t.w : Int)) o10 (-(t.w : Int))).size = G.orbRep.size := by rw [accAdd_size, hs2]
          refine ⟨by rw [accAdd_size, hs3], ?_⟩
          rw [evalArr_accAdd v _ _ (-(t.w : Int)) (by rw [hs3, ← hsz]; exact ho01),
              evalArr_accAdd v _ _ (-(t.w : Int)) (by rw [hs2, ← hsz]; exact ho10),
              evalArr_accAdd v _ _ (t.w : Int) (by rw [hs1, ← hsz]; exact ho00),
              evalArr_accAdd v _ _ (t.w : Int) ho11]
          have hsm := elem_sub_le M.toPolymatroid hi10 hj10 hij hs1024 hdisj
          have hbi : (1 <<< i) < 1024 := shift_lt_two_pow hi10
          have hbj : (1 <<< j) < 1024 := shift_lt_two_pow hj10
          have hsi : (s ||| (1 <<< i)) < 1024 := Nat.or_lt_two_pow (n := 10) hs1024 hbi
          have hsj : (s ||| (1 <<< j)) < 1024 := Nat.or_lt_two_pow (n := 10) hs1024 hbj
          have hsij : (s ||| (1 <<< i) ||| (1 <<< j)) < 1024 := Nat.or_lt_two_pow (n := 10) hsi hbj
          rw [M.h_orbit _ hsij, M.h_orbit _ hs1024, M.h_orbit _ hsi, M.h_orbit _ hsj] at hsm
          have hnsm := nsmul_le_nsmul t.w hsm
          rw [nsmul_add_arg, nsmul_add_arg] at hnsm
          have hle := sub_le_zero_of_le hnsm
          rw [neg_add_eq] at hle
          have hrearr :
              add (add (add (add (evalArr v acc) (zsmul (t.w : Int) (v (G.orbitId.getD (s ||| (1 <<< i) ||| (1 <<< j)) 0))))
                            (zsmul (t.w : Int) (v (G.orbitId.getD s 0))))
                       (zsmul (-(t.w : Int)) (v (G.orbitId.getD (s ||| (1 <<< i)) 0))))
                  (zsmul (-(t.w : Int)) (v (G.orbitId.getD (s ||| (1 <<< j)) 0))) =
              add (evalArr v acc)
                  (add (add (nsmul t.w (v (G.orbitId.getD (s ||| (1 <<< i) ||| (1 <<< j)) 0)))
                            (nsmul t.w (v (G.orbitId.getD s 0))))
                       (add (neg (nsmul t.w (v (G.orbitId.getD (s ||| (1 <<< i)) 0))))
                            (neg (nsmul t.w (v (G.orbitId.getD (s ||| (1 <<< j)) 0)))))) := by
            simp only [zsmul_neg_coeff, zsmul_natCast, add_assoc]
          rw [hrearr]
          have hstep := add_le_add_left _ _ (evalArr v acc) hle
          rw [add_zero] at hstep
          exact add_le_add_right (neg (nsmul rhs U)) hstep
        · cases happ
      · cases happ
    | unit vert =>
      rw [htag] at happ; dsimp only at happ
      split at happ
      · rename_i hc1
        simp only [Bool.and_eq_true, decide_eq_true_eq, nat_beq_iff] at hc1
        split at happ
        · rename_i hov
          cases happ
          refine ⟨by rw [accAdd_size, hsz], ?_⟩
          rw [evalArr_accAdd v _ _ (t.w : Int) hov, zsmul_natCast, nsmul_add, neg_add_eq]
          have hu := M.h_unit vert hc1.2
          rw [M.h_orbit (1 <<< vert) (shift_lt_two_pow hc1.2)] at hu
          have hle := sub_le_zero_of_le (nsmul_le_nsmul t.w hu)
          have hrearr :
              add (add (evalArr v acc) (nsmul t.w (v (G.orbitId.getD (1 <<< vert) 0))))
                  (add (neg (nsmul rhs U)) (neg (nsmul t.w U))) =
              add (add (evalArr v acc) (neg (nsmul rhs U)))
                  (add (nsmul t.w (v (G.orbitId.getD (1 <<< vert) 0))) (neg (nsmul t.w U))) := by
            rw [add_assoc, add_assoc]
            apply congrArg (add (evalArr v acc))
            rw [← add_assoc (nsmul t.w _), add_comm (nsmul t.w _) (neg (nsmul rhs U)), add_assoc]
          rw [hrearr]
          have hstep := add_le_add_left _ _ (add (evalArr v acc) (neg (nsmul rhs U))) hle
          rw [add_zero] at hstep
          exact hstep
        · cases happ
      · cases happ
    | lemmaIdx k =>
      rw [htag] at happ; dsimp only at happ
      split at happ
      · rename_i hc1
        simp only [Bool.and_eq_true, decide_eq_true_eq, nat_beq_iff] at hc1
        split at happ
        · rename_i hbounds
          cases happ
          rcases foldl_accAdd_lemma_sound v t.w (lemmas.getD k []) acc hbounds with ⟨hsz', hev'⟩
          refine ⟨by rw [hsz', hsz], ?_⟩
          rw [hev']
          have hl := hlemmas k hc1.2
          unfold evalTarget at hl
          have hle := nsmul_le_zero t.w hl
          have hstep := add_le_add_left _ _ (evalArr v acc) hle
          rw [add_zero] at hstep
          exact add_le_add_right (neg (nsmul rhs U)) hstep
        · cases happ
      · cases happ
    | ingleton a b c d =>
      rw [htag] at happ; dsimp only at happ
      exact applyIngletonTerm_sound M hing hsz happ

theorem applyMasterUbList_sound {α : Type} [OrderedAddCommGroup α] {G : GraphSpec} {U : α}
    {lemmas : Array (List (Nat × Int))} {allowIngleton : Bool}
    (M : MasterModel α G U)
    (hlemmas : ∀ k, k < lemmas.size → le (evalTarget G M.h (lemmas.getD k [])) zero)
    (hing : allowIngleton = true → SatisfiesIngleton M.h)
    {acc acc' : Array Int} {rhs rhs' : Nat} {ts : List MasterUbTerm}
    (hsz : acc.size = G.orbRep.size)
    (happ : applyMasterUbList G lemmas allowIngleton acc rhs ts = some (acc', rhs')) :
    acc'.size = G.orbRep.size ∧
    le (add (evalArr (fun o => M.h (G.orbRep.getD o 0)) acc') (neg (nsmul rhs' U)))
       (add (evalArr (fun o => M.h (G.orbRep.getD o 0)) acc) (neg (nsmul rhs U))) := by
  induction ts generalizing acc rhs with
  | nil => unfold applyMasterUbList at happ; cases happ; exact ⟨hsz, le_refl _⟩
  | cons t rest ih =>
    unfold applyMasterUbList at happ
    cases h1 : applyMasterUbTerm G lemmas allowIngleton acc rhs t with
    | none => rw [h1] at happ; cases happ
    | some p =>
      rcases p with ⟨acc1, rhs1⟩
      rw [h1] at happ; dsimp only at happ
      rcases applyMasterUbTerm_sound M hlemmas hing hsz h1 with ⟨hs1, hle1⟩
      rcases ih hs1 happ with ⟨hs2, hle2⟩
      exact ⟨hs2, le_trans _ _ _ hle2 hle1⟩

theorem applyMasterEqList_sound {α : Type} [OrderedAddCommGroup α] {G : GraphSpec} {U : α}
    (M : MasterModel α G U)
    {acc acc' : Array Int} {ts : List MasterEqTerm}
    (hsz : acc.size = G.orbRep.size)
    (happ : applyMasterEqList G acc ts = some acc') :
    acc'.size = G.orbRep.size ∧
    evalArr (fun o => M.h (G.orbRep.getD o 0)) acc' =
    evalArr (fun o => M.h (G.orbRep.getD o 0)) acc := by
  let v : Nat → α := fun o => M.h (G.orbRep.getD o 0)
  induction ts generalizing acc with
  | nil => unfold applyMasterEqList at happ; cases happ; exact ⟨hsz, rfl⟩
  | cons t rest ih =>
    unfold applyMasterEqList at happ
    cases h1 : applyMasterEqTerm G acc t with
    | none => rw [h1] at happ; cases happ
    | some acc1 =>
      rw [h1] at happ; dsimp only at happ
      have ⟨hs1, he1⟩ : acc1.size = G.orbRep.size ∧ evalArr v acc1 = evalArr v acc := by
        unfold applyMasterEqTerm at h1
        cases htag : t.tag with
        | empty =>
          rw [htag] at h1; dsimp only at h1
          split at h1
          · rename_i ho0
            cases h1
            refine ⟨by rw [accAdd_size, hsz], ?_⟩
            rw [evalArr_accAdd v acc _ t.w ho0]
            have h0 : v (G.orbitId.getD 0 0) = zero := by
              change M.h (G.orbRep.getD (G.orbitId.getD 0 0) 0) = zero
              rw [← M.h_orbit 0 (by omega)]; exact M.h_empty
            rw [h0, zsmul_zero_arg, add_zero]
          · cases h1
        | sight vert =>
          rw [htag] at h1; dsimp only at h1
          split at h1
          · rename_i hv10
            split at h1
            · rename_i hc
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              cases h1
              have hsA : (accAdd acc (G.orbitId.getD (G.inMasks.getD vert 0 ||| (1 <<< vert)) 0) t.w).size = G.orbRep.size := by rw [accAdd_size, hsz]
              refine ⟨by rw [accAdd_size, hsA], ?_⟩
              rw [evalArr_accAdd v _ _ (-t.w) (by rw [hsA, ← hsz]; exact hc.2),
                  evalArr_accAdd v _ _ t.w hc.1.2, add_assoc]
              have hsight := M.h_sight vert hv10
              have hmInLt : G.inMasks.getD vert 0 < 1024 := hc.1.1
              have hmOrLt : (G.inMasks.getD vert 0 ||| (1 <<< vert)) < 1024 :=
                Nat.or_lt_two_pow hmInLt (shift_lt_two_pow hv10)
              rw [M.h_orbit _ hmOrLt, M.h_orbit _ hmInLt] at hsight
              change v (G.orbitId.getD (G.inMasks.getD vert 0 ||| (1 <<< vert)) 0) =
                     v (G.orbitId.getD (G.inMasks.getD vert 0) 0) at hsight
              rw [hsight, zsmul_neg_coeff, add_right_neg, add_zero]
            · cases h1
          · cases h1
      rcases ih hs1 happ with ⟨hs2, he2⟩
      exact ⟨hs2, he2.trans he1⟩

theorem applyMasterSlackList_sound {α : Type} [OrderedAddCommGroup α] {G : GraphSpec} {U : α}
    (M : MasterModel α G U)
    (horbLt : G.orbRep.toList.all (fun m => m < 1024) = true)
    {acc acc' : Array Int} {ts : List MasterSlackTerm}
    (hsz : acc.size = G.orbRep.size)
    (happ : applyMasterSlackList acc ts = some acc') :
    acc'.size = G.orbRep.size ∧
    le (evalArr (fun o => M.h (G.orbRep.getD o 0)) acc')
       (evalArr (fun o => M.h (G.orbRep.getD o 0)) acc) := by
  let v : Nat → α := fun o => M.h (G.orbRep.getD o 0)
  induction ts generalizing acc with
  | nil => unfold applyMasterSlackList at happ; cases happ; exact ⟨hsz, le_refl _⟩
  | cons t rest ih =>
    unfold applyMasterSlackList at happ
    split at happ
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hs1 : (accAdd acc t.orb (-(t.w : Int))).size = G.orbRep.size := by rw [accAdd_size, hsz]
      rcases ih hs1 happ with ⟨hs2, hle2⟩
      refine ⟨hs2, le_trans _ _ _ hle2 ?_⟩
      rw [evalArr_accAdd v acc t.orb (-(t.w : Int)) hc.2, zsmul_neg_coeff, zsmul_natCast]
      have hmLt : G.orbRep.getD t.orb 0 < 1024 := by
        have hmem : G.orbRep[t.orb]'(by omega) ∈ G.orbRep.toList := Array.getElem_mem_toList (by omega)
        have h1 := List.all_eq_true.mp horbLt _ hmem
        simp only [decide_eq_true_eq] at h1
        have hget : G.orbRep.getD t.orb 0 = G.orbRep[t.orb]'(by omega) := by
          simp [Array.getD, show t.orb < G.orbRep.size by omega]
        rw [hget]; exact h1
      have hnn := M.h_nonneg _ hmLt
      have hle : le (neg (nsmul t.w (v t.orb))) zero := by
        have h1 := neg_le_neg (nsmul_le_nsmul t.w hnn)
        rw [nsmul_zero_arg, neg_zero_eq] at h1
        exact h1
      have hstep := add_le_add_left _ _ (evalArr v acc) hle
      rw [add_zero] at hstep
      exact hstep
    · cases happ

theorem checkMasterCert_sound {α : Type} [OrderedAddCommGroup α] {G : GraphSpec} {U : α}
    {lemmas : Array (List (Nat × Int))} {allowIngleton : Bool} {cert : MasterCert}
    (M : MasterModel α G U)
    (hlemmas : ∀ k, k < lemmas.size → le (evalTarget G M.h (lemmas.getD k [])) zero)
    (hing : allowIngleton = true → SatisfiesIngleton M.h)
    (hcheck : checkMasterCert G lemmas allowIngleton cert = true) :
    le (nsmul cert.boundDen (M.h 1023)) (nsmul cert.boundNum U) := by
  let v : Nat → α := fun o => M.h (G.orbRep.getD o 0)
  unfold checkMasterCert at hcheck
  dsimp only at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨_, hoFullLt⟩, horbLt⟩, hmatch⟩
  cases hub : applyMasterUbList G lemmas allowIngleton (Array.replicate G.orbRep.size 0) 0 cert.ubTerms with
  | none => rw [hub] at hmatch; cases hmatch
  | some p =>
    rcases p with ⟨acc1, rhsSum⟩
    rw [hub] at hmatch; dsimp only at hmatch
    split at hmatch
    · rename_i hrhsBeq
      have hrhsEq : rhsSum = cert.boundNum := Nat.eq_of_beq_eq_true hrhsBeq
      cases heq : applyMasterEqList G acc1 cert.eqTerms with
      | none => rw [heq] at hmatch; cases hmatch
      | some acc2 =>
        rw [heq] at hmatch; dsimp only at hmatch
        cases hsl : applyMasterSlackList acc2 cert.slackTerms with
        | none => rw [hsl] at hmatch; cases hmatch
        | some acc3 =>
          rw [hsl] at hmatch; dsimp only at hmatch
          rcases applyMasterUbList_sound M hlemmas hing Array.size_replicate hub with ⟨hs1, hle1⟩
          rcases applyMasterEqList_sound M hs1 heq with ⟨hs2, heq2⟩
          rcases applyMasterSlackList_sound M horbLt hs2 hsl with ⟨hs3, hle3⟩
          have hinit0 : add (evalArr v (Array.replicate G.orbRep.size 0)) (neg (nsmul 0 U)) = zero := by
            rw [evalArr_zero_array, nsmul_zero, neg_zero_eq, add_zero]
          rw [hinit0, hrhsEq] at hle1
          have hleComb : le (add (evalArr v acc3) (neg (nsmul cert.boundNum U))) zero := by
            apply le_trans _ _ _ (add_le_add_right (neg (nsmul cert.boundNum U)) hle3)
            rw [heq2]
            exact hle1
          have hacc3Val : evalArr v acc3 = nsmul cert.boundDen (M.h 1023) := by
            have hall := List.all_eq_true.mp hmatch
            have hsingle := evalArr_single v acc3 (G.orbitId.getD 1023 0) (by rw [hs3]; exact hoFullLt)
              (fun i hi hne => by
                have hmem : i ∈ List.range G.orbRep.size := List.mem_range.mpr (by omega)
                have hci := hall i hmem
                have hneq : (i == G.orbitId.getD 1023 0) = false := nat_beq_false_of_ne hne
                have hci' := (intEq_eq_true _ _).mp hci
                simp only [hneq, Bool.false_eq_true, ↓reduceIte] at hci'
                exact hci')
            have hdiag : acc3.getD (G.orbitId.getD 1023 0) 0 = (cert.boundDen : Int) := by
              have hmem : G.orbitId.getD 1023 0 ∈ List.range G.orbRep.size := List.mem_range.mpr hoFullLt
              have hci := (intEq_eq_true _ _).mp (hall _ hmem)
              simp only [nat_beq_self, ↓reduceIte] at hci
              exact hci
            rw [hsingle, hdiag, zsmul_natCast]
            exact congrArg (nsmul cert.boundDen) (M.h_orbit 1023 (by omega)).symm
          rw [hacc3Val] at hleComb
          exact le_of_sub_le_zero hleComb
    · cases hmatch

theorem cancel_common_factor {α : Type} [OrderedAddCommGroup α]
    {k d n : Nat} {a b : α} (hk : k > 0)
    (h : le (nsmul (k * d) a) (nsmul (k * n) b)) :
    le (nsmul d a) (nsmul n b) := by
  rw [nsmul_mul, nsmul_mul] at h
  exact zsmul_cancel_pos k _ _ hk h

end RiisGuessing

