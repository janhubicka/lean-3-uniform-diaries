import DenseMatrix.AbsorptionLabels
import DenseMatrix.MarkerOrientation

/-! A flip is exactly a diary on the same enumeration for which
the identity is a pre-embedding. Its role and partition equality
are consequences, not additional hypotheses. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority
open AbsorptionLabels

namespace FlipPartitions

variable {H K : Ordered3Graph Nat}

def Flip (H K : Ordered3Graph Nat) : Prop := RoleDiary K ∧ MarkerOrientation.Preembedding H K id

theorem leaf_iff (D : RoleDiary H) (P : MarkerOrientation.Preembedding H K id)
    (x : Nat) : IsLeaf H x ↔ IsLeaf K x := by
  refine ⟨P.leaf_role x,?_⟩
  intro hx
  rcases D.role_valid x hx.1 with h | h | h
  · exact h
  · exact (hx.2.1 (P.one_role x h).2.1).elim
  · exact (hx.2.2 (P.two_role x h).2.2).elim

theorem one_iff (D : RoleDiary H) (P : MarkerOrientation.Preembedding H K id)
    (x : Nat) : IsOneSplit H x ↔ IsOneSplit K x := by
  refine ⟨P.one_role x,?_⟩
  intro hx
  rcases D.role_valid x hx.1 with h | h | h
  · exact ((P.leaf_role x h).2.1 hx.2.1).elim
  · exact h
  · exact (hx.2.2 (P.two_role x h).2.2).elim

theorem two_iff (D : RoleDiary H) (P : MarkerOrientation.Preembedding H K id)
    (x : Nat) : IsTwoSplit H x ↔ IsTwoSplit K x := by
  refine ⟨P.two_role x,?_⟩
  intro hx
  rcases D.role_valid x hx.1 with h | h | h
  · exact ((P.leaf_role x h).2.2 hx.2.2).elim
  · exact (hx.2.1 (P.one_role x h).2.1).elim
  · exact h

theorem sameOne (P : MarkerOrientation.Preembedding H K id)
    (n x y : Nat) (h : n ≤ min x y) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    H.SameOneTypeBelow n x y ↔ K.SameOneTypeBelow n x y := by
  have hm : K.oneMeetLevel x y = H.oneMeetLevel x y := P.one_meet x y hx hy
  rw [oneAgreement_iff_le_meet H _ _ _ h,oneAgreement_iff_le_meet K _ _ _ h,hm]

theorem sameTwo (P : MarkerOrientation.Preembedding H K id)
    (n x y z w : Nat) (h : n ≤ min x z) (hxy : x < y) (hzw : z < w)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) (hw : IsLeaf H w) :
    H.SameTwoTypeBelow n x y z w ↔ K.SameTwoTypeBelow n x y z w := by
  have hm : K.twoMeetLevel x y z w = H.twoMeetLevel x y z w :=
    P.two_meet x y z w hxy hzw hx hy hz hw
  rw [twoAgreement_iff_le_meet H _ _ _ _ _ h,twoAgreement_iff_le_meet K _ _ _ _ _ h,hm]

theorem edgeBit_true (H : Ordered3Graph Nat) (x y z : Nat) :
    edgeBit H x y z = true ↔ H.edge x y z := by
  classical
  simp [edgeBit]

theorem bool_eq_iff (a b : Bool) : (a=b) ↔ (a=true ↔ b=true) := by
  cases a <;> cases b <;> simp

theorem orient_at_anchor (e a b c d : Bool)
    (h : (a=b ↔ c=d)) (hd : d = orient e b) : c = orient e a := by
  cases e <;> cases a <;> cases b <;> cases c <;> cases d <;> simp_all [orient]

theorem orientation_exists {X : Type*} (s t : X → Bool)
    (h : ∀ x y, (s x = s y) ↔ (t x = t y)) :
    ∃ e : Bool, ∀ x, t x = orient e (s x) := by
  classical
  by_cases hn : Nonempty X
  · let a : X := Classical.choice hn
    let e : Bool := if s a = t a then false else true
    have he : t a = orient e (s a) := by
      unfold e
      cases hs : s a <;> cases ht : t a <;> simp [hs,ht,orient]
    exact ⟨e,fun x => orient_at_anchor e (s x) (s a) (t x) (t a) (h x a) he⟩
  · exact ⟨false,fun x => (hn ⟨x⟩).elim⟩

/-- The two sign classes at marker cut 3 are retained or
reversed globally, even if there are no leaf pairs. -/
theorem common_sign (D : RoleDiary H) (E : RoleDiary K)
    (P : MarkerOrientation.Preembedding H K id) :
    ∃ e : Bool, ∀ x y, x < y → IsLeaf H x → IsLeaf H y →
      edgeBit K 1 x y = orient e (edgeBit H 1 x y) := by
  let X := MarkerOrientation.LeafPair H
  let s : X → Bool := fun p => edgeBit H 1 p.left p.right
  let t : X → Bool := fun p => edgeBit K 1 p.left p.right
  have hh : ∀ p q : X, (s p = s q) ↔ (t p = t q) := by
    intro p q
    have hs := MarkerOrientation.leaf_sameTwoTypeBelow_three_iff_lex D
      p.left p.right q.left q.right p.ordered q.ordered
      p.left_leaf p.right_leaf q.left_leaf q.right_leaf
    have ht := MarkerOrientation.leaf_sameTwoTypeBelow_three_iff_lex E
      p.left p.right q.left q.right p.ordered q.ordered
      (P.leaf_role _ p.left_leaf) (P.leaf_role _ p.right_leaf)
      (P.leaf_role _ q.left_leaf) (P.leaf_role _ q.right_leaf)
    have hclass := sameTwo P 3 p.left p.right q.left q.right
      (le_min p.left_leaf.1 q.left_leaf.1) p.ordered q.ordered
      p.left_leaf p.right_leaf q.left_leaf q.right_leaf
    have hsign := hs.symm.trans (hclass.trans ht)
    change (edgeBit H 1 p.left p.right = edgeBit H 1 q.left q.right) ↔
      (edgeBit K 1 p.left p.right = edgeBit K 1 q.left q.right)
    rw [edgeBit_eq_iff,edgeBit_eq_iff]
    constructor
    · intro h
      have h' := hsign.mp ((D.leaf_marker_one _ _ p.ordered p.left_leaf p.right_leaf).symm.trans
        (h.trans (D.leaf_marker_one _ _ q.ordered q.left_leaf q.right_leaf)))
      exact (E.leaf_marker_one _ _ p.ordered (P.leaf_role _ p.left_leaf) (P.leaf_role _ p.right_leaf)).trans
        (h'.trans (E.leaf_marker_one _ _ q.ordered (P.leaf_role _ q.left_leaf) (P.leaf_role _ q.right_leaf)).symm)
    · intro h
      have h' := hsign.mpr ((E.leaf_marker_one _ _ p.ordered (P.leaf_role _ p.left_leaf) (P.leaf_role _ p.right_leaf)).symm.trans
        (h.trans (E.leaf_marker_one _ _ q.ordered (P.leaf_role _ q.left_leaf) (P.leaf_role _ q.right_leaf))))
      exact (D.leaf_marker_one _ _ p.ordered p.left_leaf p.right_leaf).trans
        (h'.trans (D.leaf_marker_one _ _ q.ordered q.left_leaf q.right_leaf).symm)
  obtain ⟨e,he⟩ := orientation_exists s t hh
  exact ⟨e,fun x y hxy hx hy => he ⟨x,y,hxy,hx,hy⟩⟩

theorem one_bit_partition (D : RoleDiary H) (E : RoleDiary K)
    (P : MarkerOrientation.Preembedding H K id)
    (n x y : Nat) (hn : IsOneSplit H n) (hx : IsLeaf H x) (hy : IsLeaf H y)
    (hix : n < x) (hiy : n < y) (hs : H.SameOneTypeBelow n x y) :
    (edgeBit H 0 n x = edgeBit H 0 n y) ↔
      (edgeBit K 0 n x = edgeBit K 0 n y) := by
  have hK := (sameOne P n x y (le_min hix.le hiy.le) hx hy).mp hs
  rw [edgeBit_eq_iff,edgeBit_eq_iff]
  exact ⟨fun h =>
    ((E.sameOneTypeBelow_succ_iff_of_oneSplit n x y (P.one_role n hn)
      (P.leaf_role x hx) (P.leaf_role y hy)).mp
      ((sameOne P (n+1) x y (le_min hix hiy) hx hy).mp
        ((D.sameOneTypeBelow_succ_iff_of_oneSplit n x y hn hx hy).mpr ⟨hs,h⟩))).2,
    fun h =>
      ((D.sameOneTypeBelow_succ_iff_of_oneSplit n x y hn hx hy).mp
        ((sameOne P (n+1) x y (le_min hix hiy) hx hy).mpr
          ((E.sameOneTypeBelow_succ_iff_of_oneSplit n x y (P.one_role n hn)
            (P.leaf_role x hx) (P.leaf_role y hy)).mpr ⟨hK,h⟩))).2⟩

theorem pair_bit_partition (D : RoleDiary H) (E : RoleDiary K)
    (P : MarkerOrientation.Preembedding H K id)
    (n x y z w : Nat) (hn : IsTwoSplit H n)
    (hxy : x < y) (hzw : z < w) (hx : IsLeaf H x) (hy : IsLeaf H y)
    (hz : IsLeaf H z) (hw : IsLeaf H w)
    (hix : n < x) (hiz : n < z) (hs : H.SameTwoTypeBelow n x y z w) :
    (edgeBit H n x y = edgeBit H n z w) ↔
      (edgeBit K n x y = edgeBit K n z w) := by
  have hK := (sameTwo P n x y z w (le_min hix.le hiz.le) hxy hzw hx hy hz hw).mp hs
  rw [edgeBit_eq_iff,edgeBit_eq_iff]
  exact ⟨fun h =>
    ((E.sameTwoTypeBelow_succ_iff_of_twoSplit n x y z w (P.two_role n hn)).mp
      ((sameTwo P (n+1) x y z w (le_min hix hiz) hxy hzw hx hy hz hw).mp
        ((D.sameTwoTypeBelow_succ_iff_of_twoSplit n x y z w hn).mpr ⟨hs,h⟩))).2,
    fun h =>
      ((D.sameTwoTypeBelow_succ_iff_of_twoSplit n x y z w hn).mp
        ((sameTwo P (n+1) x y z w (le_min hix hiz) hxy hzw hx hy hz hw).mpr
          ((E.sameTwoTypeBelow_succ_iff_of_twoSplit n x y z w (P.two_role n hn)).mpr ⟨hK,h⟩))).2⟩

end FlipPartitions
end ThreeUniformDiaries.DenseMatrix
