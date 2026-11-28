import DenseMatrix.UniversalPrefix
import DenseMatrix.TRAlgebra

/-!
# Prefix equivalence and generic TR universality

The canonical finite-history initial segment depends only on
increasing triples. This provides the fixed-prefix universal
TR embedding independently of the finite Milliken proof.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph

/-- Equality of the canonical initial history of two graphs follows
from equality of increasing triples on the prescribed prefix. -/
theorem pairHistory_prefix_agree (H K : Ordered3Graph Nat) (n : Nat)
    (he : ∀ i x y, i < x → x < y → y < n → (H.edge i x y ↔ K.edge i x y))
    (i x y : Nat) (hi : i ≤ x) (hxy : x < y) (hy : y < n) :
    pairHistory H i x y = pairHistory K i x y := by
  induction i generalizing x y with
  | zero => rfl
  | succ i ih =>
    have hix : i < x := by omega
    have hiy : i < y := hix.trans hxy
    have hb : edgeBit H i x y = edgeBit K i x y := by
      classical
      simp [edgeBit,he i x y hix hxy hy]
    change (pairHistory H i x y,pairHistory H i i x,pairHistory H i i y,edgeBit H i x y) =
      (pairHistory K i x y,pairHistory K i i x,pairHistory K i i y,edgeBit K i x y)
    rw [ih x y hix.le hxy hy,ih i x (le_refl _) hix (hxy.trans hy),
      ih i y (le_refl _) hiy hy,hb]

theorem oneHistory_prefix_agree (H K : Ordered3Graph Nat) (n : Nat)
    (he : ∀ i x y, i < x → x < y → y < n → (H.edge i x y ↔ K.edge i x y))
    (i x : Nat) (hi : i ≤ x) (hx : x < n) :
    oneHistory H i x = oneHistory K i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hix : i < x := by omega
    change (oneHistory H i x,pairHistory H i i x) =
      (oneHistory K i x,pairHistory K i i x)
    rw [ih hix.le,pairHistory_prefix_agree H K n he i i x (le_refl _) hix hx]

theorem enumHistory_prefix_agree (H K : Ordered3Graph Nat) (n : Nat)
    (he : ∀ i x y, i < x → x < y → y < n → (H.edge i x y ↔ K.edge i x y)) :
    enumHistory H n = enumHistory K n := by
  have h : ∀ i ≤ n, enumHistory H i = enumHistory K i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      change (enumHistory H i,oneHistory H i i) = (enumHistory K i,oneHistory K i i)
      rw [ih (by omega),oneHistory_prefix_agree H K n he i i (le_refl _) (by omega)]
  exact h n (le_refl _)


/-- The generic extension property supplies a full TR embedding
of any enumerated countable source with the same finite prefix.
No Ramsey conclusion is used here. -/
theorem generic_exactTR (G : GenericEnumerated3Graph)
    (H : Ordered3Graph Nat) (n : Nat)
    (he : SamePrefix H G.graph n) :
    ∃ f : Nat → Nat, ExactTR H G.graph n f := by
  let m := max n 1
  let b : (k : Nat) → OneHistory k := fun k => oneHistory H k k
  have hm : 0 < m := by dsimp [m]; omega
  have hb : branchPrefix b m = branchPrefix (RawPrefixCone.genericBase G) m := by
    by_cases hn : n = 0
    · have hh : m = 1 := by simp [m,hn]
      rw [hh]
      exact RawPrefixCone.firstPrefix_unique _ _
    · have hh : m = n := by dsimp [m]; omega
      rw [hh]
      exact (branchPrefix_canonical H n).trans
        ((enumHistory_prefix_agree H G.graph n he).trans
          (branchPrefix_canonical G.graph n).symm)
  let f := RawPrefixCone.universalBranch G m hm b hb
  have hf := RawPrefixCone.universalBranch_exact G m hm b hb
  have hprefix (k : Nat) : SamePrefix H (decodeBranch b) k :=
    fun i x y hix hxy _ => (decode_canonical H i x y hix hxy).symm
  refine ⟨f,hf.1,?_,?_,?_,?_⟩
  · intro i hi
    exact hf.2.1 i (hi.trans_le (le_max_left _ _))
  · intro i x y hix hxy
    exact (decode_canonical H i x y hix hxy).symm.trans (hf.2.2.1 i x y hix hxy)
  · intro x y
    have hmeet := oneMeet_prefix (hprefix (max x y+1))
      (Nat.lt_succ_of_le (le_max_left x y)) (Nat.lt_succ_of_le (le_max_right x y))
    exact (hf.2.2.2.1 x y).trans (congrArg f hmeet.symm)
  · intro x y z w hxy hzw
    have hy : y < max y w+1 := Nat.lt_succ_of_le (le_max_left _ _)
    have hw : w < max y w+1 := Nat.lt_succ_of_le (le_max_right _ _)
    have hmeet := twoMeet_prefix (hprefix (max y w+1))
      (hxy.trans hy) hy (hzw.trans hw) hw hxy hzw
    exact (hf.2.2.2.2 x y z w hxy hzw).trans (congrArg f hmeet.symm)

end ThreeUniformDiaries.DenseMatrix
