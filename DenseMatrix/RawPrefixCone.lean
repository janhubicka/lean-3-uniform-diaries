import DenseMatrix.RawBranchGraph
import Mathlib.Order.OrderIsoNat

/-!
# Length-first enumeration of the actual raw prefix cone

Each finite raw-history level has a finite ordinal. Put these in
disjoint consecutive natural-number intervals, and enumerate the
occupied codes increasingly. Unlike the archived enumeration of
canonical hypergraphs, this enumerates all raw histories, including
those whose entries are not the canonical histories of their decoded
graph. The construction uses no Ramsey input.
-/

namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph

namespace RawBranchNode

/-- Agreement with every available initial cut of the fixed prefix.
This is equivalent to being a nonempty prefix of the prescribed
history or a history extending it. -/
def Compatible (base : (k : Nat) → OneHistory k) (n : Nat)
    (a : RawBranchNode) : Prop :=
  ∀ k (hk : k ≤ a.last+1), k ≤ n →
    restrictEnum k (a.last+1) hk a.history = branchPrefix base k

def prefixAt (a : RawBranchNode) (k : Nat) (hk : k ≤ a.last) :
    RawBranchNode :=
  ⟨k,restrictEnum (k+1) (a.last+1) (Nat.succ_le_succ hk) a.history⟩

theorem prefixAt_compatible {base : (k : Nat) → OneHistory k}
    {n : Nat} {a : RawBranchNode} (ha : a.Compatible base n)
    (k : Nat) (hk : k ≤ a.last) :
    (a.prefixAt k hk).Compatible base n := by
  intro i hi hn
  change restrictEnum i (k+1) hi
    (restrictEnum (k+1) (a.last+1) (Nat.succ_le_succ hk) a.history) = _
  have hi' : i ≤ k+1 := hi
  exact (restrictEnum_trans hi' (Nat.succ_le_succ hk) a.history).trans
    (ha i (hi'.trans (Nat.succ_le_succ hk)) hn)

theorem compatible_branch (base b : (k : Nat) → OneHistory k)
    (n : Nat) (h : branchPrefix b n = branchPrefix base n) (i : Nat) :
    (rawBranchNode b i).Compatible base n := by
  intro k hk hkn
  change restrictEnum k (i+1) hk (branchPrefix b (i+1)) = _
  have hk' : k ≤ i+1 := hk
  calc
    restrictEnum k (i+1) hk' (branchPrefix b (i+1)) = branchPrefix b k :=
      branchPrefix_restrict b hk'
    _ = restrictEnum k n hkn (branchPrefix b n) :=
      (branchPrefix_restrict b hkn).symm
    _ = restrictEnum k n hkn (branchPrefix base n) := congrArg _ h
    _ = branchPrefix base k := branchPrefix_restrict base hkn

theorem compatible_unique_initial {base : (k : Nat) → OneHistory k}
    {n : Nat} {a : RawBranchNode} (h : a.Compatible base n)
    (ha : a.last < n) :
    a = rawBranchNode base a.last := by
  cases a with
  | mk j p =>
    change j < n at ha
    have he := h (j+1) (le_refl _) (Nat.succ_le_of_lt ha)
    change restrictEnum (j+1) (j+1) (le_refl _) p = branchPrefix base (j+1) at he
    rw [restrictEnum_self] at he
    exact congrArg (RawBranchNode.mk j) he

theorem prefixAt_branch (b : (k : Nat) → OneHistory k)
    {i j : Nat} (h : i ≤ j) :
    (rawBranchNode b j).prefixAt i h = rawBranchNode b i := by
  exact congrArg (RawBranchNode.mk i)
    (branchPrefix_restrict b (Nat.succ_le_succ h))

/-- The raw history prefix of length n is uniquely determined by
its restrictions. The compatible-cone definition includes no
extra realizability restrictions on its raw nodes. -/
theorem compatible_iff_at_min (base : (k : Nat) → OneHistory k)
    (n : Nat) (a : RawBranchNode) :
    a.Compatible base n ↔
      restrictEnum (min n (a.last+1)) (a.last+1) (min_le_right _ _) a.history =
        branchPrefix base (min n (a.last+1)) := by
  constructor
  · intro h
    exact h _ (min_le_right _ _) (min_le_left _ _)
  · intro h k hk hkn
    have hh : k ≤ min n (a.last+1) := le_min hkn hk
    rw [← restrictEnum_trans hh (min_le_right n (a.last+1)),h,branchPrefix_restrict]

end RawBranchNode

abbrev RawPrefixCone (base : (k : Nat) → OneHistory k) (n : Nat) :=
  {a : RawBranchNode // a.Compatible base n}

namespace RawPrefixCone

variable (base : (k : Nat) → OneHistory k) (n : Nat)

noncomputable def levelCapacity (k : Nat) : Nat :=
  Fintype.card (EnumHistory (k+1))

noncomputable def levelStart : Nat → Nat
  | 0 => 0
  | k+1 => levelStart k + levelCapacity k

theorem levelStart_mono : Monotone levelStart := by
  intro k l hkl
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    change levelStart k ≤ levelStart l + levelCapacity l
    omega

noncomputable def numericCode (a : RawBranchNode) : Nat :=
  levelStart a.last + ((Fintype.equivFin (EnumHistory (a.last+1))) a.history).val

theorem numericCode_lt {a b : RawBranchNode} (h : a.last < b.last) :
    numericCode a < numericCode b := by
  have hs : levelStart (a.last+1) ≤ levelStart b.last :=
    levelStart_mono (by omega)
  have ho : ((Fintype.equivFin (EnumHistory (a.last+1))) a.history).val <
      levelCapacity a.last :=
    ((Fintype.equivFin (EnumHistory (a.last+1))) a.history).isLt
  change levelStart (a.last) + levelCapacity a.last ≤ levelStart b.last at hs
  unfold numericCode
  omega

theorem numericCode_injective : Function.Injective numericCode := by
  intro a b h
  have he : a.last = b.last := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · have hh := numericCode_lt hl
      omega
    · have hh := numericCode_lt hl
      omega
  rcases a with ⟨j,p⟩
  rcases b with ⟨k,q⟩
  change j = k at he
  subst k
  have he' : (Fintype.equivFin (EnumHistory (j+1))) p =
      (Fintype.equivFin (EnumHistory (j+1))) q := by
    apply Fin.ext
    change levelStart j + ((Fintype.equivFin (EnumHistory (j+1))) p).val =
      levelStart j + ((Fintype.equivFin (EnumHistory (j+1))) q).val at h
    omega
  exact congrArg (RawBranchNode.mk j) ((Fintype.equivFin _).injective he')

noncomputable def coneCode (a : RawPrefixCone base n) : Nat :=
  numericCode a.val

theorem coneCode_injective : Function.Injective (coneCode base n) := by
  intro a b h
  apply Subtype.ext
  exact numericCode_injective h

def canonicalNode (i : Nat) : RawPrefixCone base n :=
  ⟨rawBranchNode base i,RawBranchNode.compatible_branch base base n rfl i⟩

theorem codeRange_infinite :
    Infinite {v : Nat // v ∈ Set.range (coneCode base n)} := by
  let f : Nat → {v : Nat // v ∈ Set.range (coneCode base n)} :=
    fun k => ⟨coneCode base n (canonicalNode base n k),
      ⟨canonicalNode base n k,rfl⟩⟩
  apply Infinite.of_injective f
  intro i j h
  have hc := congrArg Subtype.val h
  have hn := coneCode_injective base n hc
  exact congrArg (fun a : RawPrefixCone base n => a.val.last) hn

noncomputable def codeEquivRange :
    RawPrefixCone base n ≃ {v : Nat // v ∈ Set.range (coneCode base n)} := by
  classical
  let f : RawPrefixCone base n → {v : Nat // v ∈ Set.range (coneCode base n)} :=
    fun a => ⟨coneCode base n a,⟨a,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    exact coneCode_injective base n (congrArg Subtype.val h)
  · intro v
    obtain ⟨a,ha⟩ := v.property
    exact ⟨a,Subtype.ext ha⟩

noncomputable def rangeOrderIso :
    Nat ≃o {v : Nat // v ∈ Set.range (coneCode base n)} := by
  letI := codeRange_infinite base n
  exact Nat.Subtype.orderIsoOfNat (Set.range (coneCode base n))

noncomputable def enumeration : Nat ≃ RawPrefixCone base n :=
  (rangeOrderIso base n).toEquiv.trans (codeEquivRange base n).symm

theorem enumeration_code (i : Nat) :
    coneCode base n (enumeration base n i) = ((rangeOrderIso base n) i).val := by
  have h := (codeEquivRange base n).apply_symm_apply ((rangeOrderIso base n) i)
  exact congrArg Subtype.val h

theorem enumeration_length_mono :
    Monotone (fun i => (enumeration base n i).val.last) := by
  intro i j hij
  by_contra hn
  have hrev := numericCode_lt (Nat.lt_of_not_ge hn :
    (enumeration base n j).val.last < (enumeration base n i).val.last)
  have hfor : coneCode base n (enumeration base n i) ≤
      coneCode base n (enumeration base n j) := by
    rw [enumeration_code,enumeration_code]
    exact (rangeOrderIso base n).monotone hij
  change numericCode (enumeration base n i).val ≤
    numericCode (enumeration base n j).val at hfor
  omega

noncomputable def index : RawBranchIndex where
  code := fun i => (enumeration base n i).val
  injective := by
    intro i j h
    exact (enumeration base n).injective (Subtype.ext h)
  length_mono := enumeration_length_mono base n

/-- Every nonempty raw prefix of any compatible branch occurs in
this single enumeration, with no dependence on the later branch. -/
def branchNode (b : (k : Nat) → OneHistory k)
    (h : branchPrefix b n = branchPrefix base n) (i : Nat) :
    RawPrefixCone base n :=
  ⟨rawBranchNode b i,RawBranchNode.compatible_branch base b n h i⟩

noncomputable def branchIndex (b : (k : Nat) → OneHistory k)
    (h : branchPrefix b n = branchPrefix base n) (i : Nat) : Nat :=
  (enumeration base n).symm (branchNode base n b h i)

theorem code_branchIndex (b : (k : Nat) → OneHistory k)
    (h : branchPrefix b n = branchPrefix base n) (i : Nat) :
    (index base n).code (branchIndex base n b h i) = rawBranchNode b i := by
  change ((enumeration base n) ((enumeration base n).symm
    (branchNode base n b h i))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem branchIndex_strictMono (b : (k : Nat) → OneHistory k)
    (h : branchPrefix b n = branchPrefix base n) :
    StrictMono (branchIndex base n b h) :=
  (index base n).branch_strictMono b (branchIndex base n b h) (code_branchIndex base n b h)

/-- At each length strictly below n there is precisely one node.
It must occupy its literal index, not just some increasing index. -/
theorem enumeration_initial (i : Nat) (hi : i < n) :
    enumeration base n i = canonicalNode base n i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let j := (enumeration base n).symm (canonicalNode base n i)
    have hj : enumeration base n j = canonicalNode base n i :=
      (enumeration base n).apply_symm_apply _
    have hij : i ≤ j := by
      by_contra hn
      have hji : j < i := by omega
      have hp := ih j hji (hji.trans hi)
      have he := congrArg (fun a : RawPrefixCone base n => a.val.last) (hp.symm.trans hj)
      change j = i at he
      omega
    have hlo : (enumeration base n i).val.last ≤ (enumeration base n j).val.last :=
      enumeration_length_mono base n hij
    rw [hj] at hlo
    change (enumeration base n i).val.last ≤ i at hlo
    have hge : i ≤ (enumeration base n i).val.last := by
      by_contra hn
      let k := (enumeration base n i).val.last
      have hki : k < i := by omega
      have hp := ih k hki (hki.trans hi)
      have he : enumeration base n i = canonicalNode base n k := by
        apply Subtype.ext
        exact RawBranchNode.compatible_unique_initial (enumeration base n i).property (hki.trans hi)
      have hik := (enumeration base n).injective (he.trans hp.symm)
      omega
    have he := RawBranchNode.compatible_unique_initial (enumeration base n i).property (by omega)
    apply Subtype.ext
    have hr : (enumeration base n i).val.last = i := by omega
    simpa only [canonicalNode,hr] using he

theorem branchIndex_fixed (b : (k : Nat) → OneHistory k)
    (h : branchPrefix b n = branchPrefix base n) (i : Nat) (hi : i < n) :
    branchIndex base n b h i = i := by
  apply (enumeration base n).injective
  rw [enumeration_initial base n i hi]
  change enumeration base n ((enumeration base n).symm (branchNode base n b h i)) = _
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact RawBranchNode.compatible_unique_initial (branchNode base n b h i).property hi

theorem positive_length (hn : 0 < n) (j : Nat) (hj : 0 < j) :
    0 < (enumeration base n j).val.last := by
  by_contra hh
  have hz : (enumeration base n j).val.last = 0 := by omega
  have he : enumeration base n j = canonicalNode base n 0 := by
    apply Subtype.ext
    have hc := RawBranchNode.compatible_unique_initial (enumeration base n j).property (by omega)
    simpa only [hz,canonicalNode] using hc
  have hf := enumeration_initial base n 0 hn
  have h0 := (enumeration base n).injective (he.trans hf.symm)
  omega

def parentNode (a : RawPrefixCone base n) : RawPrefixCone base n :=
  ⟨a.val.prefixAt (a.val.last-1) (Nat.sub_le _ _),
    RawBranchNode.prefixAt_compatible a.property _ _⟩

theorem parentIndex_lt (hn : 0 < n) (j : Nat) (hj : 0 < j) :
    (enumeration base n).symm (parentNode base n (enumeration base n j)) < j := by
  by_contra hh
  have hle := Nat.le_of_not_gt hh
  have hm : (enumeration base n j).val.last ≤
      (enumeration base n ((enumeration base n).symm
        (parentNode base n (enumeration base n j)))).val.last :=
    enumeration_length_mono base n hle
  rw [Equiv.apply_symm_apply] at hm
  change (enumeration base n j).val.last ≤ (enumeration base n j).val.last-1 at hm
  have hpos := positive_length base n hn j hj
  omega

noncomputable def parentSchedule (hn : 0 < n) : (t : Nat) → Fin (n+t) :=
  fun t => ⟨(enumeration base n).symm (parentNode base n (enumeration base n (n+t))),
    parentIndex_lt base n hn (n+t) (by omega)⟩

theorem parentNode_branch (b : (k : Nat) → OneHistory k)
    (h : branchPrefix b n = branchPrefix base n) (i : Nat) :
    parentNode base n (branchNode base n b h (i+1)) = branchNode base n b h i := by
  apply Subtype.ext
  change (rawBranchNode b (i+1)).prefixAt ((i+1)-1) (Nat.sub_le _ _) =
    rawBranchNode b i
  exact RawBranchNode.prefixAt_branch b (Nat.le_succ i)

theorem branchIndex_follows (hn : 0 < n) (b : (k : Nat) → OneHistory k)
    (h : branchPrefix b n = branchPrefix base n) :
    StrictMono (branchIndex base n b h) ∧
      ∀ i, n ≤ branchIndex base n b h (i+1) →
        (parentSchedule base n hn (branchIndex base n b h (i+1)-n)).val =
          branchIndex base n b h i := by
  refine ⟨branchIndex_strictMono base n b h,?_⟩
  intro i hi
  let j := branchIndex base n b h (i+1)
  change (enumeration base n).symm
    (parentNode base n (enumeration base n (n+(j-n)))) =
      (enumeration base n).symm (branchNode base n b h i)
  have he : n+(j-n) = j := by omega
  rw [he]
  change (enumeration base n).symm
    (parentNode base n (enumeration base n ((enumeration base n).symm
      (branchNode base n b h (i+1))))) = _
  rw [Equiv.apply_symm_apply,parentNode_branch]

end RawPrefixCone
end ThreeUniformDiaries.DenseMatrix
