import DenseMatrixAppendix.ProjectionReadout
import DenseMatrix.FlipOrientations
import DenseMatrix.AbsorptionRealization

/-!
# Faithfulness of the projected active types

The raw projection is not injective on all histories, nor is this
needed. At a fixed cut it is faithful on realized source leaf types:
an early distinction is read in the initial frontier, and a later
distinction is read in the first selected incidence bit.

Keep this lemma separate from the construction of the actual
split vertices in the target block diary.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority BlockLabels

namespace Projection

variable {c n : Nat} (B : Base c n) (H : Ordered3Graph Nat)

noncomputable def initialTable (x : Nat) : Table n := B.table (oneHistory H c x)
noncomputable def initialWord (x y : Nat) : Fin n → Bool := B.word (pairHistory H c x y)

/-- Exact faithfulness of the initial projection on realized
future leaf and pair types, together with the lexicographic
comparison of distinct initial label prefixes. -/
structure BaseFaithful : Prop where
  one : ∀ x y, c ≤ x → c ≤ y → IsLeaf H x → IsLeaf H y →
    initialTable B H x = initialTable B H y → H.SameOneTypeBelow c x y
  two : ∀ x y z w, c ≤ x → c ≤ z → x < y → z < w →
    IsLeaf H x → IsLeaf H y → IsLeaf H z → IsLeaf H w →
    initialTable B H x = initialTable B H z →
    initialTable B H y = initialTable B H w →
    initialWord B H x y = initialWord B H z w →
    H.SameTwoTypeBelow c x y z w
  lex : ∀ x y, c ≤ x → x < y → IsLeaf H x → IsLeaf H y →
    initialTable B H x ≠ initialTable B H y →
    (tableLex n (initialTable B H x) (initialTable B H y) ↔ H.edge 1 x y)

theorem markerBase_faithful (D : RoleDiary H) : BaseFaithful markerBase H := by
  constructor
  · intro x y _ _ hx hy _
    exact MarkerOrientation.leaf_sameOneTypeBelow_three D x y hx hy
  · intro x y z w _ _ hxy hzw hx hy hz hw _ _ he
    have hh := congrFun he (1 : Fin 3)
    change markerWord (pairHistory H 3 x y) 1 =
      markerWord (pairHistory H 3 z w) 1 at hh
    change pairBit 3 (pairHistory H 3 x y) 1 = pairBit 3 (pairHistory H 3 z w) 1 at hh
    rw [pairBit_pairHistory H 3 1 x y (by decide),
      pairBit_pairHistory H 3 1 z w (by decide)] at hh
    apply (MarkerOrientation.leaf_sameTwoTypeBelow_three_iff_lex D
      x y z w hxy hzw hx hy hz hw).mpr
    exact (D.leaf_marker_one x y hxy hx hy).symm.trans
      (((edgeBit_eq_iff H 1 x y 1 z w).mp hh).trans
        (D.leaf_marker_one z w hzw hz hw))
  · intro x y _ _ _ _ hn
    exact (hn rfl).elim

theorem blockBase_faithful (k : Nat) : BaseFaithful (blockBase k) blockGraph := by
  constructor
  · intro x y hx hy hl hl' he
    obtain ⟨a,rfl⟩ := every_leaf_label x hl
    obtain ⟨b,rfl⟩ := every_leaf_label y hl'
    let p : Active (k+3) := ⟨a,(BlockBoundary.active_iff k a).mp hx⟩
    let q : Active (k+3) := ⟨b,(BlockBoundary.active_iff k b).mp hy⟩
    change BlockBoundary.tableBase k (oneHistory blockGraph (BlockBoundary.start k) (leafVertex p.val)) =
      BlockBoundary.tableBase k (oneHistory blockGraph (BlockBoundary.start k) (leafVertex q.val)) at he
    rw [BlockBoundary.tableBase_realized,BlockBoundary.tableBase_realized] at he
    exact (BlockBoundary.one_types k p q).mpr he
  · intro x y z w hx hz hxy hzw hl hl' hl'' hl''' hleft hright hword
    obtain ⟨a,rfl⟩ := every_leaf_label x hl
    obtain ⟨b,rfl⟩ := every_leaf_label y hl'
    obtain ⟨d,rfl⟩ := every_leaf_label z hl''
    obtain ⟨e,rfl⟩ := every_leaf_label w hl'''
    let p := activePairOf (k+3) a b ((BlockBoundary.active_iff k a).mp hx)
      ((leafVertex_lt_iff a b).mp hxy)
    let q := activePairOf (k+3) d e ((BlockBoundary.active_iff k d).mp hz)
      ((leafVertex_lt_iff d e).mp hzw)
    change BlockBoundary.tableBase k (oneHistory blockGraph (BlockBoundary.start k) (leafVertex p.left.val)) =
      BlockBoundary.tableBase k (oneHistory blockGraph (BlockBoundary.start k) (leafVertex q.left.val)) at hleft
    change BlockBoundary.tableBase k (oneHistory blockGraph (BlockBoundary.start k) (leafVertex p.right.val)) =
      BlockBoundary.tableBase k (oneHistory blockGraph (BlockBoundary.start k) (leafVertex q.right.val)) at hright
    change BlockBoundary.wordBase k
      (pairHistory blockGraph (BlockBoundary.start k) (leafVertex p.left.val) (leafVertex p.right.val)) =
      BlockBoundary.wordBase k
      (pairHistory blockGraph (BlockBoundary.start k) (leafVertex q.left.val) (leafVertex q.right.val)) at hword
    rw [BlockBoundary.tableBase_realized,BlockBoundary.tableBase_realized] at hleft hright
    rw [BlockBoundary.wordBase_realized,BlockBoundary.wordBase_realized] at hword
    exact (BlockBoundary.pair_types k p q).mpr (Prod.ext hleft (Prod.ext hright hword))
  · intro x y hx hxy hl hl' hn
    obtain ⟨a,rfl⟩ := every_leaf_label x hl
    obtain ⟨b,rfl⟩ := every_leaf_label y hl'
    let p : Active (k+3) := ⟨a,(BlockBoundary.active_iff k a).mp hx⟩
    let q : Active (k+3) := ⟨b,(BlockBoundary.active_iff k b).mp (hx.trans hxy.le)⟩
    change BlockBoundary.tableBase k (oneHistory blockGraph (BlockBoundary.start k) (leafVertex p.val)) ≠
      BlockBoundary.tableBase k (oneHistory blockGraph (BlockBoundary.start k) (leafVertex q.val)) at hn
    change tableLex (k+3)
      (BlockBoundary.tableBase k (oneHistory blockGraph (BlockBoundary.start k) (leafVertex p.val)))
      (BlockBoundary.tableBase k (oneHistory blockGraph (BlockBoundary.start k) (leafVertex q.val))) ↔ _
    rw [BlockBoundary.tableBase_realized,BlockBoundary.tableBase_realized] at hn ⊢
    exact (labelLex_of_distinct_cut a b (k+3) p.property q.property hn).symm.trans
      (BlockLabels.marker_edge_iff a b ((leafVertex_lt_iff a b).mp hxy)).symm

variable (S : HistorySelection) (hs : S.Extends)
variable (hf : ∀ j < c, S.level j = j) (D : RoleDiary H) (C : BaseFaithful B H)

include hs hf D C in
theorem selectedTable_reflect (i x y : Nat) (hi : c ≤ i) (hx : i ≤ x) (hy : i ≤ y)
    (hl : IsLeaf H x) (hl' : IsLeaf H y)
    (he : selectedTable B S H i x hi = selectedTable B S H i y hi) :
    H.SameOneTypeBelow i x y := by
  by_contra hn
  let m := H.oneMeetLevel x y
  have hmi : m < i := by
    by_contra hh
    exact hn ((oneAgreement_iff_le_meet H i x y (le_min hx hy)).mpr (by omega))
  by_cases hm : m < c
  · have hbase := congrArg (restrictTable n (mu (c := c) (n := n) S i)
      (by unfold mu translate; omega)) he
    rw [selectedTable_initial B S H hs hf,selectedTable_initial B S H hs hf] at hbase
    have h := C.one x y (hi.trans hx) (hi.trans hy) hl hl' hbase
    have h' := (oneAgreement_iff_le_meet H c x y (le_min (hi.trans hx) (hi.trans hy))).mp h
    omega
  · have hne : x ≠ y := by
      intro hh
      subst y
      exact hn (fun _ _ _ _ => Iff.rfl)
    have hrole := D.singleton_meets x y hl hl' hne
    have hm' : c ≤ m := by omega
    have hd := D.oneSplit_witness_opposite_marker m x y hrole hl hl'
      (hmi.trans_le hx) (hmi.trans_le hy) rfl
    have h0 := hf 0 (by have h := B.c_ge; omega)
    have hbit := congrArg (fun t => columnBit (mu (c := c) (n := n) S i) t
      (mu (c := c) (n := n) S m) 0) he
    have hpos : 0 < mu (c := c) (n := n) S m := by
      unfold mu translate
      have h := B.n_ge
      omega
    change columnBit (mu (c := c) (n := n) S i) (selectedTable B S H i x hi)
      (mu (c := c) (n := n) S m) 0 =
      columnBit (mu (c := c) (n := n) S i) (selectedTable B S H i y hi)
        (mu (c := c) (n := n) S m) 0 at hbit
    rw [selectedColumn B S H hs i m x hm' hmi 0 hpos,
      selectedColumn B S H hs i m y hm' hmi 0 hpos,
      selectedWord_zero B S H hs h0,selectedWord_zero B S H hs h0] at hbit
    exact hd ((edgeBit_eq_iff H 0 m x 0 m y).mp hbit)

include hs hf D C in
theorem selectedState_reflect (i x y z w : Nat) (hi : c ≤ i)
    (hx : i ≤ x) (hz : i ≤ z) (hxy : x < y) (hzw : z < w)
    (hl : IsLeaf H x) (hl' : IsLeaf H y) (hl'' : IsLeaf H z) (hl''' : IsLeaf H w)
    (hleft : selectedTable B S H i x hi = selectedTable B S H i z hi)
    (hright : selectedTable B S H i y hi = selectedTable B S H i w hi)
    (hword : selectedWord B S H i x y hi = selectedWord B S H i z w hi) :
    H.SameTwoTypeBelow i x y z w := by
  by_contra hn
  let m := H.twoMeetLevel x y z w
  have hmi : m < i := by
    by_contra hh
    exact hn ((twoAgreement_iff_le_meet H i x y z w (le_min hx hz)).mpr (by omega))
  by_cases hm : m < c
  · have hbase1 := congrArg (restrictTable n (mu (c := c) (n := n) S i)
      (by unfold mu translate; omega)) hleft
    have hbase2 := congrArg (restrictTable n (mu (c := c) (n := n) S i)
      (by unfold mu translate; omega)) hright
    rw [selectedTable_initial B S H hs hf,selectedTable_initial B S H hs hf] at hbase1 hbase2
    have hbase3 : initialWord B H x y = initialWord B H z w := by
      funext j
      have hj := congrFun hword (⟨j.val,by unfold mu translate; have h := j.isLt; omega⟩ :
        Fin (mu (c := c) (n := n) S i))
      rw [selectedWord_initial B S H hs hf i x y hi j.val j.isLt,
        selectedWord_initial B S H hs hf i z w hi j.val j.isLt] at hj
      exact hj
    have h := C.two x y z w (hi.trans hx) (hi.trans hz) hxy hzw
      hl hl' hl'' hl''' hbase1 hbase2 hbase3
    have h' := (twoAgreement_iff_le_meet H c x y z w
      (le_min (hi.trans hx) (hi.trans hz))).mp h
    omega
  · have hm' : c ≤ m := by omega
    have hrole : IsTwoSplit H m := by
      rcases D.pair_meets x y z w hxy hzw hl hl' hl'' hl''' with h | h | h
      · change m = min x z at h
        omega
      · change m = 1 at h
        have hc := B.c_ge
        omega
      · exact h
    have hd := FlipPartitions.pair_bits_differ D m x y z w hrole
      (hmi.trans_le hx) (hmi.trans_le hz) rfl
    have hbit := congrFun hword (⟨mu (c := c) (n := n) S m,mu_strict S hm' hmi⟩ :
      Fin (mu (c := c) (n := n) S i))
    rw [selectedWord_bit B S H hs i m x y hm' hmi,
      selectedWord_bit B S H hs i m z w hm' hmi] at hbit
    exact hd ((edgeBit_eq_iff H m x y m z w).mp hbit)

end Projection
end ThreeUniformDiaries.DenseMatrix.Appendix
