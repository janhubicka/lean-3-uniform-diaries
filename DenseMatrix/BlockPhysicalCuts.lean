import DenseMatrix.BlockGraph
import DenseMatrix.BlockFrontiers
import DenseMatrix.ScheduleSignatures

/-! The physical cut of an actual vertex decomposes into all
earlier blocks and the earlier events of the current block.
Use the actual natural-number vertex ordering, not a hypothetical
block index in place of the source cut. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority BinaryRefinement

namespace BlockLabels

theorem every_one_event (i : Nat) (hi : IsOneSplit blockGraph i) :
    ∃ n, ∃ e : OneEvent (n+3), i = vertex ⟨n,.one e⟩ := by
  have hr := ((blockTable.one_iff i).mp hi).2
  have he := vertex_eventAt i hi.1
  rcases hat : eventAt i with ⟨n,e⟩
  rw [hat] at he
  change eventRole (eventAt i).2 = .one at hr
  rw [hat] at hr
  cases e with
  | one e => exact ⟨n,e,he.symm⟩
  | pair e => cases hr
  | leaf e => cases hr

theorem every_pair_event (i : Nat) (hi : IsTwoSplit blockGraph i) :
    ∃ n, ∃ e : PairEvent (n+3), i = vertex ⟨n,.pair e⟩ := by
  have hr := ((blockTable.two_iff i).mp hi).2
  have he := vertex_eventAt i hi.1
  rcases hat : eventAt i with ⟨n,e⟩
  rw [hat] at he
  change eventRole (eventAt i).2 = .two at hr
  rw [hat] at hr
  cases e with
  | pair e => exact ⟨n,e,he.symm⟩
  | one e => cases hr
  | leaf e => cases hr

theorem active_at_cut (n : Nat) (e : Event (n+3)) (a : Label)
    (ha : vertex ⟨n,e⟩ ≤ leafVertex a) : n+3 ≤ a.length := by
  have h := vertex_grade_le ha
  have he := leafEvent_grade a
  change n ≤ (leafEvent a).1 at h
  omega

theorem physical_lt_of_old_or_same {n j : Nat}
    (e : Event (n+3)) (p : Event (j+3)) :
    vertex ⟨j,p⟩ < vertex ⟨n,e⟩ →
    j < n ∨ j = n := by
  intro h
  exact lt_or_eq_of_le (vertex_grade_le h.le)

def partialOne (n : Nat) (e : Event (n+3)) (a b : Active (n+3)) : Prop :=
  oldClass (n+3) a = oldClass (n+3) b ∧
  ∀ k : OneEvent (n+3), eventCode (n+3) (.one k) < eventCode (n+3) e →
    (Positive (oldClass (n+3)) (n+4) (oneFeature (n+3)) k.val a ↔
      Positive (oldClass (n+3)) (n+4) (oneFeature (n+3)) k.val b)

def partialPair (n : Nat) (e : Event (n+3)) (p q : ActivePair (n+3)) : Prop :=
  oldPair (n+3) p = oldPair (n+3) q ∧
  ∀ k : PairEvent (n+3), eventCode (n+3) (.pair k) < eventCode (n+3) e →
    (Positive (oldPair (n+3)) (pairWidth (n+3)) (pairFeature (n+3)) k.val p ↔
      Positive (oldPair (n+3)) (pairWidth (n+3)) (pairFeature (n+3)) k.val q)

theorem physical_one_iff (n : Nat) (e : Event (n+3)) (a b : Active (n+3)) :
    ScheduleSignatures.one blockGraph (vertex ⟨n,e⟩) (leafVertex a.val) (leafVertex b.val) ↔
      partialOne n e a b := by
  constructor
  · intro h
    have hp : PastOne n a.val b.val := by
      intro j hj ha hb p
      have hh := h (vertex ⟨j,.one p⟩) (vertex_grade_lt hj) (one_role j p)
      exact (one_edge_iff j p ⟨a.val,ha⟩).symm.trans
        (hh.trans (one_edge_iff j p ⟨b.val,hb⟩))
    refine ⟨(pastOne_iff n a.val b.val a.property b.property).mp hp,?_⟩
    intro k hk
    have hh := h (vertex ⟨n,.one k⟩) ((vertex_same_block _ _).mpr hk) (one_role n k)
    exact (one_edge_iff n k a).symm.trans (hh.trans (one_edge_iff n k b))
  · rintro ⟨hp,hcur⟩ i hi hrole
    obtain ⟨j,k,rfl⟩ := every_one_event i hrole
    rcases physical_lt_of_old_or_same e (.one k) hi with hj | he
    · have ha : j+3 ≤ a.val.length := by have h := a.property; omega
      have hb : j+3 ≤ b.val.length := by have h := b.property; omega
      have hh := (pastOne_iff n a.val b.val a.property b.property).mpr hp j hj ha hb k
      exact (one_edge_iff j k ⟨a.val,ha⟩).trans (hh.trans (one_edge_iff j k ⟨b.val,hb⟩).symm)
    · subst j
      exact (one_edge_iff n k a).trans
        ((hcur k ((vertex_same_block _ _).mp hi)).trans (one_edge_iff n k b).symm)

theorem sign_eq_iff (a b c d : Label) :
    a.sign b = c.sign d ↔ (a.lex b ↔ c.lex d) := by
  classical
  unfold Label.sign
  by_cases h : a.lex b <;> by_cases h' : c.lex d <;> simp [h,h']

theorem physical_pair_iff (n : Nat) (e : Event (n+3)) (p q : ActivePair (n+3)) :
    ScheduleSignatures.pair blockGraph (vertex ⟨n,e⟩)
      (leafVertex p.left.val) (leafVertex p.right.val)
      (leafVertex q.left.val) (leafVertex q.right.val) ↔ partialPair n e p q := by
  let a := p.left.val
  let b := p.right.val
  let c := q.left.val
  let d := q.right.val
  have hab : Earlier a b := p.ordered
  have hcd : Earlier c d := q.ordered
  have ha : n+3 ≤ a.length := p.left.property
  have hc : n+3 ≤ c.length := q.left.property
  have hp' : activePairOf (n+3) a b ha hab = p := by cases p; rfl
  have hq' : activePairOf (n+3) c d hc hcd = q := by cases q; rfl
  have hs : (blockGraph.edge 1 (leafVertex a) (leafVertex b) ↔
      blockGraph.edge 1 (leafVertex c) (leafVertex d)) ↔ a.sign b = c.sign d := by
    rw [marker_edge_iff a b hab,marker_edge_iff c d hcd,sign_eq_iff]
  constructor
  · intro h
    have hp : PastPair n a b c d hab hcd := by
      refine ⟨hs.mp h.1,?_⟩
      intro j hj hja hjc k
      have hh := h.2 (vertex ⟨j,.pair k⟩) (vertex_grade_lt hj) (pair_role j k)
      exact (pair_edge_iff j k (activePairOf (j+3) a b hja hab)).symm.trans
        (hh.trans (pair_edge_iff j k (activePairOf (j+3) c d hjc hcd)))
    have hold := (pastPair_iff n a b c d hab hcd ha hc).mp hp
    rw [hp',hq'] at hold
    refine ⟨hold,?_⟩
    intro k hk
    have hh := h.2 (vertex ⟨n,.pair k⟩) ((vertex_same_block _ _).mpr hk) (pair_role n k)
    exact (pair_edge_iff n k p).symm.trans (hh.trans (pair_edge_iff n k q))
  · rintro ⟨hold,hcur⟩
    have hstate : oldPair (n+3) (activePairOf (n+3) a b ha hab) =
        oldPair (n+3) (activePairOf (n+3) c d hc hcd) := by rw [hp',hq']; exact hold
    have hp := (pastPair_iff n a b c d hab hcd ha hc).mpr hstate
    refine ⟨hs.mpr hp.1,?_⟩
    intro i hi hrole
    obtain ⟨j,k,rfl⟩ := every_pair_event i hrole
    rcases physical_lt_of_old_or_same e (.pair k) hi with hj | he
    · have hja : j+3 ≤ a.length := by omega
      have hjc : j+3 ≤ c.length := by omega
      have hh := hp.2 j hj hja hjc k
      exact (pair_edge_iff j k (activePairOf (j+3) a b hja hab)).trans
        (hh.trans (pair_edge_iff j k (activePairOf (j+3) c d hjc hcd)).symm)
    · subst j
      exact (pair_edge_iff n k p).trans
        ((hcur k ((vertex_same_block _ _).mp hi)).trans (pair_edge_iff n k q).symm)

theorem partialOne_at_pair (n : Nat) (e : PairEvent (n+3)) (a b : Active (n+3)) :
    partialOne n (.pair e) a b ↔ oldClass (n+3) a = oldClass (n+3) b := by
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  intro k hk
  exact ((not_lt_of_ge (eventCode_pair_before_one _ e k).le) hk).elim

theorem partialOne_at_leaf (n : Nat) (e : Terminal (n+3)) (a b : Active (n+3)) :
    partialOne n (.leaf e) a b ↔ endClass (n+3) a = endClass (n+3) b := by
  constructor
  · rintro ⟨hold,h⟩
    exact (fullOne_iff_end _ _ _ hold).mpr (fun k => h k (eventCode_one_before_leaf _ k e))
  · intro he
    have hold : oldClass (n+3) a = oldClass (n+3) b :=
      congrArg (fun z : Table (n+3) × (Fin (n+4) → Bool) => z.1) he
    exact ⟨hold,fun k _ => (fullOne_iff_end _ _ _ hold).mp he k⟩

theorem partialPair_at_one (n : Nat) (e : OneEvent (n+3)) (p q : ActivePair (n+3)) :
    partialPair n (.one e) p q ↔ endPair (n+3) p = endPair (n+3) q := by
  constructor
  · rintro ⟨hold,h⟩
    exact (fullPair_iff_end _ _ _ hold).mpr (fun k => h k (eventCode_pair_before_one _ k e))
  · intro he
    have hold := ((endPair_eq_iff _ _ _).mp he).1
    exact ⟨hold,fun k _ => (fullPair_iff_end _ _ _ hold).mp he k⟩

theorem partialPair_at_leaf (n : Nat) (e : Terminal (n+3)) (p q : ActivePair (n+3)) :
    partialPair n (.leaf e) p q ↔ endPair (n+3) p = endPair (n+3) q := by
  constructor
  · rintro ⟨hold,h⟩
    exact (fullPair_iff_end _ _ _ hold).mpr (fun k => h k (eventCode_pair_before_leaf _ k e))
  · intro he
    have hold := ((endPair_eq_iff _ _ _).mp he).1
    exact ⟨hold,fun k _ => (fullPair_iff_end _ _ _ hold).mp he k⟩

theorem endClass_partialOne (n : Nat) (e : Event (n+3)) (a b : Active (n+3))
    (he : endClass (n+3) a = endClass (n+3) b) : partialOne n e a b := by
  have hold : oldClass (n+3) a = oldClass (n+3) b :=
    congrArg (fun z : Table (n+3) × (Fin (n+4) → Bool) => z.1) he
  exact ⟨hold,fun k _ => (fullOne_iff_end _ _ _ hold).mp he k⟩

/-- At a pair split the old state determines both coordinates.
At a singleton split or coding event all pair refinements are
already complete, so the end pair state determines both entire
end classes. This is the coordinate compatibility at EVERY
physical cut, not just at block boundaries. -/
theorem partial_coordinates (n : Nat) (e : Event (n+3)) (p q : ActivePair (n+3))
    (h : partialPair n e p q) :
    partialOne n e p.left q.left ∧ partialOne n e p.right q.right := by
  cases e with
  | pair k =>
    have hl : oldClass (n+3) p.left = oldClass (n+3) q.left :=
      congrArg (fun z : PairState (n+3) => z.1) h.1
    have hr : oldClass (n+3) p.right = oldClass (n+3) q.right :=
      congrArg (fun z : PairState (n+3) => z.2.1) h.1
    exact ⟨(partialOne_at_pair n k _ _).mpr hl,(partialOne_at_pair n k _ _).mpr hr⟩
  | one k =>
    have he := (partialPair_at_one n k p q).mp h
    have hc := endPair_coordinates _ _ _ he
    exact ⟨endClass_partialOne n (.one k) _ _ hc.1,endClass_partialOne n (.one k) _ _ hc.2⟩
  | leaf k =>
    have he := (partialPair_at_leaf n k p q).mp h
    have hc := endPair_coordinates _ _ _ he
    exact ⟨endClass_partialOne n (.leaf k) _ _ hc.1,endClass_partialOne n (.leaf k) _ _ hc.2⟩

/-- Decode the actual vertices in the coordinate compatibility
condition into active labels and apply the physical-cut theorem. -/
theorem block_coordinates (i x y z w : Nat) (hi : 3 ≤ i)
    (hix : i ≤ x) (hiz : i ≤ z) (hxy : x < y) (hzw : z < w)
    (hx : IsLeaf blockGraph x) (hy : IsLeaf blockGraph y)
    (hz : IsLeaf blockGraph z) (hw : IsLeaf blockGraph w)
    (hs : ScheduleSignatures.pair blockGraph i x y z w) :
    ScheduleSignatures.one blockGraph i x z ∧ ScheduleSignatures.one blockGraph i y w := by
  obtain ⟨a,rfl⟩ := every_leaf_label x hx
  obtain ⟨b,rfl⟩ := every_leaf_label y hy
  obtain ⟨c,rfl⟩ := every_leaf_label z hz
  obtain ⟨d,rfl⟩ := every_leaf_label w hw
  have he := vertex_eventAt i hi
  rcases hat : eventAt i with ⟨n,e⟩
  rw [hat] at he
  subst i
  let p := activePairOf (n+3) a b (active_at_cut n e a hix) ((leafVertex_lt_iff a b).mp hxy)
  let q := activePairOf (n+3) c d (active_at_cut n e c hiz) ((leafVertex_lt_iff c d).mp hzw)
  have hp := (physical_pair_iff n e p q).mp hs
  have hc := partial_coordinates n e p q hp
  exact ⟨(physical_one_iff n e p.left q.left).mpr hc.1,
    (physical_one_iff n e p.right q.right).mpr hc.2⟩

end BlockLabels
end ThreeUniformDiaries.DenseMatrix
