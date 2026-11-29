import DenseMatrixAppendix.ProjectedLabels
import DenseMatrix.AbsorptionSelectedSplits
import DenseMatrix.DesignatedSplits

/-! Actual active states and designated split events of the
relative history embedding. The existing block diary supplies
the finite events; the projection only selects their old states. -/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority BlockLabels BinaryRefinement

namespace Projection

variable {c n : Nat} (B : Base c n) (H : Ordered3Graph Nat)
variable (S : HistorySelection)

noncomputable def activeLabel (i x : Nat) (hi : c ≤ i) (hix : i ≤ x) :
    Active (mu (c := c) (n := n) S i) :=
  ⟨label B H S x (hi.trans hix),mu_mono S hix⟩

noncomputable def activePair (i x y : Nat) (hi : c ≤ i) (hix : i ≤ x) (hxy : x < y) :
    ActivePair (mu (c := c) (n := n) S i) :=
  ⟨activeLabel B H S i x hi hix,
    activeLabel B H S i y hi (hix.trans hxy.le),
    label_earlier B H S x y (hi.trans hix) hxy⟩

theorem active_oldClass (hs : S.Extends) (i x : Nat) (hi : c ≤ i) (hix : i ≤ x) :
    oldClass _ (activeLabel B H S i x hi hix) = selectedTable B S H i x hi :=
  label_prefix B H S hs i x hi hix

noncomputable def selectedState (i x y : Nat) (hi : c ≤ i) :
    PairState (mu (c := c) (n := n) S i) :=
  (selectedTable B S H i x hi,selectedTable B S H i y hi,selectedWord B S H i x y hi)

theorem active_oldPair (hs : S.Extends) (hf : ∀ j < c, S.level j = j)
    (D : RoleDiary H) (C : BaseFaithful B H) (M : BaseMarkers B H)
    (i x y : Nat) (hi : c ≤ i) (hix : i ≤ x) (hxy : x < y)
    (hl : IsLeaf H x) (hl' : IsLeaf H y) :
    oldPair _ (activePair B H S i x y hi hix hxy) = selectedState B H S i x y hi :=
  Prod.ext (active_oldClass B H S hs i x hi hix)
    (Prod.ext (active_oldClass B H S hs i y hi (hix.trans hxy.le))
      (label_word_at_cut B H S hs hf D C M i x y hi hix hxy hl hl'))

theorem active_one_iff (hs : S.Extends) (hf : ∀ j < c, S.level j = j)
    (D : RoleDiary H) (C : BaseFaithful B H)
    (i x y : Nat) (hi : c ≤ i) (hix : i ≤ x) (hiy : i ≤ y)
    (hl : IsLeaf H x) (hl' : IsLeaf H y) :
    oldClass _ (activeLabel B H S i x hi hix) =
      oldClass _ (activeLabel B H S i y hi hiy) ↔ H.SameOneTypeBelow i x y := by
  rw [active_oldClass B H S hs,active_oldClass B H S hs]
  exact ⟨selectedTable_reflect B H S hs hf D C i x y hi hix hiy hl hl',
    selectedTable_same B S H i x y hi⟩

theorem active_pair_iff (hs : S.Extends) (hf : ∀ j < c, S.level j = j)
    (D : RoleDiary H) (C : BaseFaithful B H) (M : BaseMarkers B H)
    (i x y z w : Nat) (hi : c ≤ i) (hix : i ≤ x) (hiz : i ≤ z)
    (hxy : x < y) (hzw : z < w)
    (hl : IsLeaf H x) (hl' : IsLeaf H y) (hl'' : IsLeaf H z) (hl''' : IsLeaf H w) :
    oldPair _ (activePair B H S i x y hi hix hxy) =
      oldPair _ (activePair B H S i z w hi hiz hzw) ↔ H.SameTwoTypeBelow i x y z w := by
  rw [active_oldPair B H S hs hf D C M i x y hi hix hxy hl hl',
    active_oldPair B H S hs hf D C M i z w hi hiz hzw hl'' hl''']
  constructor
  · intro he
    exact selectedState_reflect B H S hs hf D C i x y z w hi hix hiz hxy hzw hl hl' hl'' hl'''
      (congrArg Prod.fst he) (congrArg (fun t => t.2.1) he) (congrArg (fun t => t.2.2) he)
  · intro ht
    exact Prod.ext (selectedTable_same B S H i x z hi ht.1)
      (Prod.ext (selectedTable_same B S H i y w hi ht.2.1)
        (selectedWord_same B S H i x y z w hi ht))

theorem active_end_zero (hs : S.Extends) (hf : ∀ j < c, S.level j = j)
    (i x : Nat) (hi : c ≤ i) (hix : i < x) :
    endBits (mu (c := c) (n := n) S i)
      (activeLabel B H S i x hi hix.le).val ⟨0,by have h := B.n_ge; unfold mu translate; omega⟩ = edgeBit H 0 i x := by
  have hlt := mu_strict (n := n) S hi hix
  have h0 : 0 < mu (c := c) (n := n) S i := by
    have hn := B.n_ge
    unfold mu translate
    omega
  exact (endBits_column _ _ hlt ⟨0,h0⟩).trans
    (label_column_zero B H S hs hf i x hi hix)

theorem active_end_eq (hs : S.Extends) (i x y : Nat) (hi : c ≤ i)
    (hix : i < x) (hiy : i < y)
    (he : selectedWord B S H i i x hi = selectedWord B S H i i y hi) :
    endBits (mu (c := c) (n := n) S i) (activeLabel B H S i x hi hix.le).val =
      endBits (mu (c := c) (n := n) S i) (activeLabel B H S i y hi hiy.le).val := by
  let m := mu (c := c) (n := n) S i
  have hx : m < (activeLabel B H S i x hi hix.le).val.length := mu_strict S hi hix
  have hy : m < (activeLabel B H S i y hi hiy.le).val.length := mu_strict S hi hiy
  funext j
  by_cases hj : j.val < m
  · let a : Fin m := ⟨j.val,hj⟩
    have h1 := (endBits_column m _ hx a).trans (label_column B H S hs i x hi hix j.val hj)
    have h2 := (endBits_column m _ hy a).trans (label_column B H S hs i y hi hiy j.val hj)
    exact h1.trans ((congrFun he a).trans h2.symm)
  · have hlt : j.val < m+1 := j.isLt
    have hge : m ≤ j.val := Nat.le_of_not_gt hj
    have hj' : j = ⟨m,Nat.lt_succ_self m⟩ :=
      Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hge)
    rw [hj']
    exact ((endBits_flag m _).trans (if_neg (ne_of_gt hx))).trans
      (((endBits_flag m _).trans (if_neg (ne_of_gt hy))).symm)

/-- Choose the designated first-bit singleton split at the selected
block, with exact membership and incidence on every active leaf. -/
theorem select_one (hs : S.Extends) (hf : ∀ j < c, S.level j = j)
    (D : RoleDiary H) (C : BaseFaithful B H)
    (i : Nat) (hi : c ≤ i) (hr : IsOneSplit H i) :
    ∃ e : OneEvent (mu (c := c) (n := n) S i),
      e.val.atBit.val = 0 ∧
      (∀ x (hix : i < x), IsLeaf H x →
        (oldClass _ (activeLabel B H S i x hi hix.le) = e.val.cls ↔ AbsorptionLabels.inOneClass H i x)) ∧
      (∀ x (hix : i < x), IsLeaf H x →
        (Positive (oldClass (mu (c := c) (n := n) S i)) (mu (c := c) (n := n) S i + 1) (oneFeature _) e.val
          (activeLabel B H S i x hi hix.le) ↔ H.edge 0 i x)) := by
  obtain ⟨v,hv,hiv,he⟩ := AbsorptionLabels.exists_positive_one D i hr
  let m := mu (c := c) (n := n) S i
  let a := activeLabel B H S i v hi hiv.le
  let s := oldClass m a
  have hm : 3 ≤ m := by
    have hn := B.n_ge
    unfold m mu translate
    omega
  let e : OneEvent m := ⟨designatedOneKey m s,
    designatedOne_present m hm s (active_prefix_permitted m a)⟩
  have hclass (x : Nat) (hx : i < x) (hl : IsLeaf H x) :
      oldClass m (activeLabel B H S i x hi hx.le) = s ↔ AbsorptionLabels.inOneClass H i x :=
    (active_one_iff B H S hs hf D C i x v hi hx.le hiv.le hl hv).trans
      (AbsorptionLabels.oneClass_of_positive D i x v hr hv he).symm
  refine ⟨e,rfl,hclass,?_⟩
  intro x hx hl
  change Positive (oldClass m) (m+1) (oneFeature m) (designatedOneKey m s)
    (activeLabel B H S i x hi hx.le) ↔ _
  rw [designatedOne_positive,hclass x hx hl,active_end_zero B H S hs hf i x hi hx,
    FlipPartitions.edgeBit_true]
  exact ⟨And.right,fun h => ⟨AbsorptionLabels.positive_one_member hl h,h⟩⟩

/-- Choose the designated first-bit pair split from its actual
realized state, not from an assumed availability axiom. -/
theorem select_pair (hs : S.Extends) (hf : ∀ j < c, S.level j = j)
    (D : RoleDiary H) (C : BaseFaithful B H) (M : BaseMarkers B H)
    (i : Nat) (hi : c ≤ i) (hr : IsTwoSplit H i) :
    ∃ e : PairEvent (mu (c := c) (n := n) S i),
      e.val = designatedKey _ e.val.cls ∧
      (∀ x y (hix : i < x) (hxy : x < y), IsLeaf H x → IsLeaf H y →
        (oldPair _ (activePair B H S i x y hi hix.le hxy) = e.val.cls ↔ AbsorptionLabels.inPairClass H i x y)) ∧
      (∀ x y (hix : i < x) (hxy : x < y), IsLeaf H x → IsLeaf H y →
        (Positive (oldPair _) (pairWidth _) (pairFeature _) e.val
          (activePair B H S i x y hi hix.le hxy) ↔ H.edge i x y)) := by
  obtain ⟨v,w,hvw,hiv,hv,hw,he⟩ := AbsorptionLabels.exists_positive_pair D i hr
  let m := mu (c := c) (n := n) S i
  let p := activePair B H S i v w hi hiv.le hvw
  let R := oldPair m p
  have hm : 3 ≤ m := by
    have hn := B.n_ge
    unfold m mu translate
    omega
  let e : PairEvent m := ⟨designatedKey m R,designatedPair_present_of_active m hm p⟩
  have hclass (x y : Nat) (hx : i < x) (hxy : x < y) (hl : IsLeaf H x) (hl' : IsLeaf H y) :
      oldPair m (activePair B H S i x y hi hx.le hxy) = R ↔ AbsorptionLabels.inPairClass H i x y :=
    (active_pair_iff B H S hs hf D C M i x y v w hi hx.le hiv.le hxy hvw hl hl' hv hw).trans
      (AbsorptionLabels.pairClass_of_positive D i x y v w hr hvw hv hw he).symm
  refine ⟨e,rfl,hclass,?_⟩
  intro x y hx hxy hl hl'
  change Positive (oldPair m) (pairWidth m) (pairFeature m) (designatedKey m R)
    (activePair B H S i x y hi hx.le hxy) ↔ _
  rw [designatedPair_positive,hclass x y hx hxy hl hl']
  have hh := label_continuation B H S hs hf D C M i x y hi hx hxy hl hl'
  change continuationBit m (activePair B H S i x y hi hx.le hxy).left.val
    (activePair B H S i x y hi hx.le hxy).right.val = edgeBit H i x y at hh
  rw [hh,FlipPartitions.edgeBit_true]
  exact ⟨And.right,fun h => ⟨AbsorptionLabels.positive_pair_member hxy hl hl' h,h⟩⟩

/-- The full end state at a common first terminal is equal.
The cap therefore survives the extra pair and singleton
refinements in that block. -/
theorem capped_end_state (hs : S.Extends) (hf : ∀ j < c, S.level j = j)
    (D : RoleDiary H) (C : BaseFaithful B H) (M : BaseMarkers B H)
    (i y w : Nat) (hi : c ≤ i) (hiy : i < y) (hiw : i < w)
    (hl : IsLeaf H i) (hly : IsLeaf H y) (hlw : IsLeaf H w)
    (he : H.SameTwoTypeBelow i i y i w) :
    endPair _ (activePair B H S i i y hi le_rfl hiy) =
      endPair _ (activePair B H S i i w hi le_rfl hiw) := by
  let m := mu (c := c) (n := n) S i
  let p := activePair B H S i i y hi le_rfl hiy
  let q := activePair B H S i i w hi le_rfl hiw
  have hold : oldPair m p = oldPair m q :=
    (active_pair_iff B H S hs hf D C M i i y i w hi le_rfl le_rfl hiy hiw hl hly hl hlw).mpr he
  have hbit : continuationBit m p.left.val p.right.val = continuationBit m q.left.val q.right.val := by
    have hp : p.left.val.length = m := rfl
    have hq : q.left.val.length = m := rfl
    simp [continuationBit,hp,hq]
  have hcol := selectedWord_same B S H i i y i w hi he
  have hend := active_end_eq B H S hs i y w hi hiy hiw hcol
  exact Prod.ext hold (Prod.ext hbit (Prod.ext rfl hend))

end Projection
end ThreeUniformDiaries.DenseMatrix.Appendix
