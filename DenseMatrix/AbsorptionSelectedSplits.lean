import DenseMatrix.AbsorptionActiveStates

/-! Choose a designated split in the real finite block for
each source split. Its state is that of a positive witness.
The verified partition invariant identifies membership in that
state with membership in the source split class. The output
incidence is exactly the bit prescribed by the recursion. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority BlockLabels BinaryRefinement

namespace AbsorptionLabels

variable {H : Ordered3Graph Nat} (D : RoleDiary H)
variable (epsilon : Bool) (delta : ∀ n, PairState n → Bool)
include D

theorem exists_positive_one (n : Nat) (hm : IsOneSplit H n) :
    ∃ x, IsLeaf H x ∧ n < x ∧ H.edge 0 n x := by
  obtain ⟨x,y,hx,hy,hx',hy',he⟩ := D.one_split_witness n hm
  have hn := D.oneSplit_witness_opposite_marker n x y hm hx hy hx' hy' he
  by_cases h : H.edge 0 n x
  · exact ⟨x,hx,hx',h⟩
  · have h' : H.edge 0 n y := by
      by_contra h'
      exact hn (iff_of_false h h')
    exact ⟨y,hy,hy',h'⟩

theorem exists_positive_pair (n : Nat) (hm : IsTwoSplit H n) :
    ∃ x y, x < y ∧ n < x ∧ IsLeaf H x ∧ IsLeaf H y ∧ H.edge n x y := by
  obtain ⟨x,y,z,w,hxy,hzw,hx,hy,hz,hw,hx',hz',he⟩ := D.two_split_witness n hm
  have hs : H.SameTwoTypeBelow n x y z w := by
    rw [← he]
    exact H.twoMeetLevel_agree x y z w
  have hn : ¬ (H.edge n x y ↔ H.edge n z w) := by
    intro h
    have hnext := (D.sameTwoTypeBelow_succ_iff_of_twoSplit n x y z w hm).mpr ⟨hs,h⟩
    have hbad := (twoAgreement_iff_le_meet H (n+1) x y z w (le_min hx' hz')).mp hnext
    omega
  by_cases h : H.edge n x y
  · exact ⟨x,y,hxy,hx',hx,hy,h⟩
  · have h' : H.edge n z w := by
      by_contra h'
      exact hn (iff_of_false h h')
    exact ⟨z,w,hzw,hz',hz,hw,h'⟩

theorem oneClass_of_positive (n x v : Nat) (hm : IsOneSplit H n)
    (hv : IsLeaf H v) (he : H.edge 0 n v) :
    inOneClass H n x ↔ H.SameOneTypeBelow n x v := by
  constructor
  · rintro ⟨y,hy,hb,hs⟩
    have hh := D.one_split_coherent n y v hm hy hv hb he
    exact fun _ _ hab hlt => (hs hab hlt).trans (hh hab hlt)
  · intro h
    exact ⟨v,hv,he,h⟩

theorem pairClass_of_positive (n x y v w : Nat) (hm : IsTwoSplit H n)
    (hvw : v < w) (hv : IsLeaf H v) (hw : IsLeaf H w) (he : H.edge n v w) :
    inPairClass H n x y ↔ H.SameTwoTypeBelow n x y v w := by
  constructor
  · rintro ⟨a,b,hab,ha,hb,hbit,hs⟩
    have hh := D.two_split_coherent n a b v w hm hab hvw ha hb hv hw hbit he
    exact ⟨fun _ _ hij hj => (hs.1 hij hj).trans (hh.1 hij hj),
      fun _ _ hij hj => (hs.2.1 hij hj).trans (hh.2.1 hij hj),
      fun _ hj => (hs.2.2 hj).trans (hh.2.2 hj)⟩
  · intro h
    exact ⟨v,w,hvw,hv,hw,he,h⟩

/-- A first-bit singleton event with exact membership and
incidence on all completed active source leaf labels. -/
theorem select_one (k : Nat) (hm : IsOneSplit H (k+3)) :
    ∃ e : OneEvent (k+3),
      e.val.atBit.val = 0 ∧
      (∀ x (hx : k+3 < x), IsLeaf H x →
        (oldClass (k+3) (activeLabel H epsilon delta k x hx.le) = e.val.cls ↔
          inOneClass H (k+3) x)) ∧
      (∀ x (hx : k+3 < x) (hl : IsLeaf H x),
        Positive (oldClass (k+3)) (k+4) (oneFeature (k+3)) e.val
          (activeLabel H epsilon delta k x hx.le) ↔
          inOneClass H (k+3) x ∧ orient epsilon (edgeBit H 0 (k+3) x) = true) := by
  obtain ⟨v,hv,hv',he⟩ := exists_positive_one D (k+3) hm
  let S := stages H epsilon delta k
  let s := S.tableAt v
  let e : OneEvent (k+3) := ⟨designatedOneKey (k+3) s,
    designatedOne_present (k+3) (by omega) s (stages_permitted H epsilon delta k v)⟩
  have hc (x : Nat) (hx : k+3 < x) (hl : IsLeaf H x) :
      oldClass (k+3) (activeLabel H epsilon delta k x hx.le) = s ↔
        inOneClass H (k+3) x := by
    rw [active_oldClass]
    exact ((stages_correct D epsilon delta k).1 x v hx.le hv'.le hl hv).trans
      (oneClass_of_positive D (k+3) x v hm hv he).symm
  refine ⟨e,rfl,hc,?_⟩
  intro x hx hl
  change Positive (oldClass (k+3)) (k+4) (oneFeature (k+3))
    (designatedOneKey (k+3) s) (activeLabel H epsilon delta k x hx.le) ↔ _
  rw [designatedOne_positive,hc x hx hl]
  constructor
  · rintro ⟨h,hb⟩
    have hh := active_endBit H epsilon delta k x hx hl ⟨0,by omega⟩
    rw [one_column_first H epsilon (k+3) S x hm h] at hh
    exact ⟨h,hh.symm.trans hb⟩
  · rintro ⟨h,hb⟩
    have hh := active_endBit H epsilon delta k x hx hl ⟨0,by omega⟩
    rw [one_column_first H epsilon (k+3) S x hm h] at hh
    exact ⟨h,hh.trans hb⟩

/-- The first-bit pair event exists for the actual full state,
and has the correct incidence on every completed active pair. -/
theorem select_pair (k : Nat) (hm : IsTwoSplit H (k+3)) :
    ∃ e : PairEvent (k+3),
      e.val = designatedKey (k+3) e.val.cls ∧
      (∀ x y (hx : k+3 < x) (hxy : x < y) (hlx : IsLeaf H x) (hly : IsLeaf H y),
        (oldPair (k+3) (activePair H epsilon delta k x y hx.le hxy hlx hly) = e.val.cls ↔
          inPairClass H (k+3) x y)) ∧
      (∀ x y (hx : k+3 < x) (hxy : x < y) (hlx : IsLeaf H x) (hly : IsLeaf H y),
        Positive (oldPair (k+3)) (pairWidth (k+3)) (pairFeature (k+3)) e.val
          (activePair H epsilon delta k x y hx.le hxy hlx hly) ↔
          inPairClass H (k+3) x y ∧
            orient (delta (k+3) e.val.cls) (edgeBit H (k+3) x y) = true) := by
  classical
  obtain ⟨v,w,hvw,hv',hv,hw,he⟩ := exists_positive_pair D (k+3) hm
  let S := stages H epsilon delta k
  let p := activePair H epsilon delta k v w hv'.le hvw hv hw
  let R := oldPair (k+3) p
  let e : PairEvent (k+3) := ⟨designatedKey (k+3) R,
    designatedPair_present_of_active (k+3) (by omega) p⟩
  have hR : R = S.pairState v w :=
    active_oldPair H epsilon delta D k v w hv'.le hvw hv hw
  have hc (x y : Nat) (hx : k+3 < x) (hxy : x < y) (hlx : IsLeaf H x) (hly : IsLeaf H y) :
      oldPair (k+3) (activePair H epsilon delta k x y hx.le hxy hlx hly) = R ↔
        inPairClass H (k+3) x y := by
    rw [active_oldPair H epsilon delta D,hR]
    exact ((stages_correct D epsilon delta k).2 x y v w hx.le hv'.le hxy hvw hlx hly hv hw).trans
      (pairClass_of_positive D (k+3) x y v w hm hvw hv hw he).symm
  refine ⟨e,rfl,hc,?_⟩
  intro x y hx hxy hlx hly
  let q := activePair H epsilon delta k x y hx.le hxy hlx hly
  change Positive (oldPair (k+3)) (pairWidth (k+3)) (pairFeature (k+3))
    (designatedKey (k+3) R) q ↔
    inPairClass H (k+3) x y ∧ orient (delta (k+3) R) (edgeBit H (k+3) x y) = true
  rw [designatedPair_positive]
  have hstate : oldPair (k+3) q = R ↔ inPairClass H (k+3) x y := hc x y hx hxy hlx hly
  have hbit : continuationBit (k+3) q.left.val q.right.val =
      nextBit H delta (k+3) S x y :=
    active_nextBit H epsilon delta D k x y hx hxy hlx hly
  rw [hstate,hbit]
  constructor
  · rintro ⟨h,hb⟩
    have hs := (active_oldPair H epsilon delta D k x y hx.le hxy hlx hly).symm.trans
      (hstate.mpr h)
    have hs' : S.pairState x y = R := hs
    exact ⟨h,by simpa [nextBit,hm,h,hs'] using hb⟩
  · rintro ⟨h,hb⟩
    have hs := (active_oldPair H epsilon delta D k x y hx.le hxy hlx hly).symm.trans
      (hstate.mpr h)
    have hs' : S.pairState x y = R := hs
    exact ⟨h,by simpa [nextBit,hm,h,hs'] using hb⟩

end AbsorptionLabels
end ThreeUniformDiaries.DenseMatrix
