import DenseMatrix.AbsorptionMap

/-! Exact leaf meets for the recursively selected map, before
any pullback or choice of a target flip. This is stronger than
preservation of the selected edge tests: the actual first
difference in the complete ambient block diary is identified. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority BlockLabels BinaryRefinement

namespace AbsorptionLabels

variable {H : Ordered3Graph Nat} (D : RoleDiary H)
variable (epsilon : Bool) (delta : ∀ n, PairState n → Bool)

/-- At a designated first-bit event, all earlier current-block
events have the same bit index and disjoint class. Thus equality
of old state and membership in this event suffice for agreement. -/
theorem singleton_meet_at_image (k x y : Nat)
    (hm : IsOneSplit H (k+3)) (hx : IsLeaf H x) (hy : IsLeaf H y)
    (hix : k+3 < x) (hiy : k+3 < y) (hmeet : H.oneMeetLevel x y = k+3) :
    blockGraph.oneMeetLevel (image D epsilon delta x) (image D epsilon delta y) =
      image D epsilon delta (k+3) := by
  obtain ⟨e,he,hzero,hclass,hbit⟩ := image_one D epsilon delta k hm
  let a := activeLabel H epsilon delta k x hix.le
  let b := activeLabel H epsilon delta k y hiy.le
  have hs : H.SameOneTypeBelow (k+3) x y := by rw [← hmeet]; exact H.oneMeetLevel_agree x y
  have hdiff := D.oneSplit_witness_opposite_marker (k+3) x y hm hx hy hix hiy hmeet
  have hmem : inOneClass H (k+3) x ∧ inOneClass H (k+3) y := by
    by_cases h : H.edge 0 (k+3) x
    · have h' := positive_one_member hx h
      exact ⟨h',(one_member_congr hs).mp h'⟩
    · have h' : H.edge 0 (k+3) y := by by_contra hn; exact hdiff (iff_of_false h hn)
      have hm' := positive_one_member hy h'
      exact ⟨(one_member_congr hs).mpr hm',hm'⟩
  have ha : InClass (oldClass (k+3)) (k+4) (oneFeature (k+3)) e.val a := by
    refine ⟨(hclass x hix hx).mpr hmem.1,?_⟩
    intro j hj
    have hh : j.val < e.val.atBit.val := hj
    omega
  have hb : InClass (oldClass (k+3)) (k+4) (oneFeature (k+3)) e.val b := by
    refine ⟨(hclass y hiy hy).mpr hmem.2,?_⟩
    intro j hj
    have hh : j.val < e.val.atBit.val := hj
    omega
  have hbefore := same_class_before (oldClass (k+3)) (k+4) (oneFeature (k+3)) keyCode
    (fun _ _ h => keyCode_bit_lt h) e.val e.property a b ha hb
  have htype := (block_one_types k (.one e) a b
    (split_one_before_active k e a).le (split_one_before_active k e b).le).mpr
      ((partialOne_at_split k e a b).mpr hbefore)
  have hneq : ¬ (Positive (oldClass (k+3)) (k+4) (oneFeature (k+3)) e.val a ↔
      Positive (oldClass (k+3)) (k+4) (oneFeature (k+3)) e.val b) := by
    intro hh
    have h1 := hbit x hix hx
    have h2 := hbit y hiy hy
    have h1' : Positive (oldClass (k+3)) (k+4) (oneFeature (k+3)) e.val a ↔
        orient epsilon (edgeBit H 0 (k+3) x) = true := by simpa [hmem.1] using h1
    have h2' : Positive (oldClass (k+3)) (k+4) (oneFeature (k+3)) e.val b ↔
        orient epsilon (edgeBit H 0 (k+3) y) = true := by simpa [hmem.2] using h2
    have hiff := h1'.symm.trans (hh.trans h2')
    have heq : orient epsilon (edgeBit H 0 (k+3) x) =
        orient epsilon (edgeBit H 0 (k+3) y) := by
      cases h1 : orient epsilon (edgeBit H 0 (k+3) x) <;>
        cases h2 : orient epsilon (edgeBit H 0 (k+3) y) <;> simp_all
    exact hdiff ((edgeBit_eq_iff H 0 (k+3) x 0 (k+3) y).mp (orient_injective epsilon heq))
  have hnext : ¬ blockGraph.SameOneTypeBelow (vertex ⟨k,.one e⟩+1)
      (leafVertex a.val) (leafVertex b.val) := by
    intro hh
    have ht := hh (a := 0) (b := vertex ⟨k,.one e⟩)
      (by have h := vertex_ge_three ⟨k,.one e⟩; omega) (Nat.lt_succ_self _)
    exact hneq ((one_edge_iff k e a).symm.trans (ht.trans (one_edge_iff k e b)))
  rw [image_leaf D epsilon delta x hx,image_leaf D epsilon delta y hy,he]
  exact one_first_difference blockGraph _ _ _
    (le_min (split_one_before_active k e a).le (split_one_before_active k e b).le) htype hnext

theorem image_one_meets (x y : Nat) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    blockGraph.oneMeetLevel (image D epsilon delta x) (image D epsilon delta y) =
      image D epsilon delta (H.oneMeetLevel x y) := by
  by_cases h : x = y
  · subst y
    rw [SplitImages.self_oneMeet,SplitImages.self_oneMeet]
  have hm := D.singleton_meets x y hx hy h
  have hex : ∃ k, H.oneMeetLevel x y = k+3 :=
    ⟨H.oneMeetLevel x y-3,by have h := hm.1; omega⟩
  obtain ⟨k,hk⟩ := hex
  have hb := SplitImages.one_split_before hm hx hy rfl
  rw [hk] at hm hb ⊢
  exact singleton_meet_at_image D epsilon delta k x y hm hx hy hb.1 hb.2 hk

theorem pair_meet_at_image (k x y z w : Nat)
    (hm : IsTwoSplit H (k+3)) (hxy : x < y) (hzw : z < w)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) (hw : IsLeaf H w)
    (hix : k+3 < x) (hiz : k+3 < z) (hmeet : H.twoMeetLevel x y z w = k+3) :
    blockGraph.twoMeetLevel (image D epsilon delta x) (image D epsilon delta y)
      (image D epsilon delta z) (image D epsilon delta w) =
      image D epsilon delta (k+3) := by
  obtain ⟨e,he,hkey,hclass,hbit⟩ := image_two D epsilon delta k hm
  let p := activePair H epsilon delta k x y hix.le hxy hx hy
  let q := activePair H epsilon delta k z w hiz.le hzw hz hw
  have hs : H.SameTwoTypeBelow (k+3) x y z w := by rw [← hmeet]; exact H.twoMeetLevel_agree x y z w
  have hdiff : ¬ (H.edge (k+3) x y ↔ H.edge (k+3) z w) := by
    intro h
    have hn := (D.sameTwoTypeBelow_succ_iff_of_twoSplit (k+3) x y z w hm).mpr ⟨hs,h⟩
    have hb := (twoAgreement_iff_le_meet H (k+3+1) x y z w (le_min hix hiz)).mp hn
    omega
  have hmem : inPairClass H (k+3) x y ∧ inPairClass H (k+3) z w := by
    by_cases h : H.edge (k+3) x y
    · have hp := positive_pair_member hxy hx hy h
      exact ⟨hp,(pair_member_congr hs).mp hp⟩
    · have h' : H.edge (k+3) z w := by by_contra hn; exact hdiff (iff_of_false h hn)
      have hq := positive_pair_member hzw hz hw h'
      exact ⟨(pair_member_congr hs).mpr hq,hq⟩
  have hzero : e.val.atBit.val = 0 := by rw [hkey]; rfl
  have hp : InClass (oldPair (k+3)) (pairWidth (k+3)) (pairFeature (k+3)) e.val p := by
    refine ⟨(hclass x y hix hxy hx hy).mpr hmem.1,?_⟩
    intro j hj
    have hh : j.val < e.val.atBit.val := hj
    omega
  have hq : InClass (oldPair (k+3)) (pairWidth (k+3)) (pairFeature (k+3)) e.val q := by
    refine ⟨(hclass z w hiz hzw hz hw).mpr hmem.2,?_⟩
    intro j hj
    have hh : j.val < e.val.atBit.val := hj
    omega
  have hbefore := same_class_before (oldPair (k+3)) (pairWidth (k+3))
    (pairFeature (k+3)) keyCode (fun _ _ h => keyCode_bit_lt h) e.val e.property p q hp hq
  have htype := (block_pair_types k (.pair e) p q
    (split_pair_before_active k e p.left).le (split_pair_before_active k e q.left).le).mpr
      ((partialPair_at_split k e p q).mpr hbefore)
  have hneq : ¬ (Positive (oldPair (k+3)) (pairWidth (k+3)) (pairFeature (k+3)) e.val p ↔
      Positive (oldPair (k+3)) (pairWidth (k+3)) (pairFeature (k+3)) e.val q) := by
    intro hh
    have h1 := hbit x y hix hxy hx hy
    have h2 := hbit z w hiz hzw hz hw
    rw [show inPairClass H (k+3) x y = True from propext (iff_true_intro hmem.1),
      true_and] at h1
    rw [show inPairClass H (k+3) z w = True from propext (iff_true_intro hmem.2),
      true_and] at h2
    have hiff := h1.symm.trans (hh.trans h2)
    have heq : orient (delta (k+3) e.val.cls) (edgeBit H (k+3) x y) =
        orient (delta (k+3) e.val.cls) (edgeBit H (k+3) z w) := by
      cases h1 : orient (delta (k+3) e.val.cls) (edgeBit H (k+3) x y) <;>
        cases h2 : orient (delta (k+3) e.val.cls) (edgeBit H (k+3) z w) <;> simp_all
    exact hdiff ((edgeBit_eq_iff H (k+3) x y (k+3) z w).mp (orient_injective _ heq))
  have hnext : ¬ blockGraph.SameTwoTypeBelow (vertex ⟨k,.pair e⟩+1)
      (leafVertex p.left.val) (leafVertex p.right.val)
      (leafVertex q.left.val) (leafVertex q.right.val) := by
    intro hh
    have haux : blockGraph.SameAuxTypeBelow (vertex ⟨k,.pair e⟩+1)
      (leafVertex p.left.val) (leafVertex p.right.val) (leafVertex q.left.val) (leafVertex q.right.val) := hh.2.2
    have ht := haux (a := vertex ⟨k,.pair e⟩) (Nat.lt_succ_self _)
    exact hneq ((pair_edge_iff k e p).symm.trans (ht.trans (pair_edge_iff k e q)))
  rw [image_leaf D epsilon delta x hx,image_leaf D epsilon delta y hy,
    image_leaf D epsilon delta z hz,image_leaf D epsilon delta w hw,he]
  exact two_first_difference blockGraph _ _ _ _ _
    (le_min (split_pair_before_active k e p.left).le (split_pair_before_active k e q.left).le)
      htype hnext

/-- Marker-one meets are exactly the disagreement of signs.
Both original and oriented signs have the same partition. -/
theorem image_marker_meet (x y z w : Nat) (hxy : x < y) (hzw : z < w)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) (hw : IsLeaf H w)
    (hmeet : H.twoMeetLevel x y z w = 1) :
    blockGraph.twoMeetLevel (image D epsilon delta x) (image D epsilon delta y)
      (image D epsilon delta z) (image D epsilon delta w) = 1 := by
  have hdiff : ¬ (H.edge 1 x y ↔ H.edge 1 z w) := by
    intro he
    have h1 := D.leaf_marker_one x y hxy hx hy
    have h2 := D.leaf_marker_one z w hzw hz hw
    have hs := (MarkerOrientation.leaf_sameTwoTypeBelow_three_iff_lex D x y z w
      hxy hzw hx hy hz hw).mpr (h1.symm.trans (he.trans h2))
    have hle := (twoAgreement_iff_le_meet H 3 x y z w (le_min hx.1 hz.1)).mp hs
    omega
  let a := image D epsilon delta x
  let b := image D epsilon delta y
  let c := image D epsilon delta z
  let d := image D epsilon delta w
  have ha := image_leaf_role D epsilon delta x hx
  have hb := image_leaf_role D epsilon delta y hy
  have hc := image_leaf_role D epsilon delta z hz
  have hd := image_leaf_role D epsilon delta w hw
  have hbase : blockGraph.SameTwoTypeBelow 1 a b c d := by
    refine ⟨?_,?_,?_⟩
    · intro i j hij hj; omega
    · intro i j hij hj; omega
    · intro i hi
      have h0 : i=0 := by omega
      subst i
      exact iff_of_false (blockSchedule.marker_zero a b ha) (blockSchedule.marker_zero c d hc)
  have hnext : ¬ blockGraph.SameTwoTypeBelow 2 a b c d := by
    intro h
    have haux : blockGraph.SameAuxTypeBelow 2 a b c d := h.2.2
    have he := haux (a := 1) (by decide)
    have hiff := (image_sign D epsilon delta x y hxy hx hy).symm.trans
      (he.trans (image_sign D epsilon delta z w hzw hz hw))
    have hbit : orient epsilon (edgeBit H 1 x y) = orient epsilon (edgeBit H 1 z w) := by
      cases h1 : orient epsilon (edgeBit H 1 x y) <;>
        cases h2 : orient epsilon (edgeBit H 1 z w) <;> simp_all
    exact hdiff ((edgeBit_eq_iff H 1 x y 1 z w).mp (orient_injective epsilon hbit))
  exact two_first_difference blockGraph 1 a b c d
    (le_min (by have h := ha.1; omega) (by have h := hc.1; omega)) hbase hnext

theorem image_capped_meet (k y w : Nat) (hxy : k+3 < y) (hxw : k+3 < w)
    (hx : IsLeaf H (k+3)) (hy : IsLeaf H y) (hw : IsLeaf H w)
    (hmeet : H.twoMeetLevel (k+3) y (k+3) w = k+3) :
    blockGraph.twoMeetLevel (image D epsilon delta (k+3)) (image D epsilon delta y)
      (image D epsilon delta (k+3)) (image D epsilon delta w) =
      image D epsilon delta (k+3) := by
  obtain ⟨t,ht,he⟩ := (selected D epsilon delta k).leaf hx
  let s := activeLabel H epsilon delta k (k+3) (le_refl _)
  let a := activeLabel H epsilon delta k y hxy.le
  let b := activeLabel H epsilon delta k w hxw.le
  let p := activePair H epsilon delta k (k+3) y (le_refl _) hxy hx hy
  let q := activePair H epsilon delta k (k+3) w (le_refl _) hxw hx hw
  have hs : H.SameTwoTypeBelow (k+3) (k+3) y (k+3) w := by
    rw [← hmeet]; exact H.twoMeetLevel_agree _ _ _ _
  have hstate := ((stages_correct D epsilon delta k).2 (k+3) y (k+3) w
    (le_refl _) (le_refl _) hxy hxw hx hy hx hw).mpr hs
  have hold : oldPair (k+3) p = oldPair (k+3) q :=
    (active_oldPair H epsilon delta D k _ _ (le_refl _) hxy hx hy).trans
      (hstate.trans (active_oldPair H epsilon delta D k _ _ (le_refl _) hxw hx hw).symm)
  have hnot : ¬ IsOneSplit H (k+3) := fun h => hx.2.1 h.2.1
  have hwEq : (stages H epsilon delta k).wordAt (k+3) y =
      (stages H epsilon delta k).wordAt (k+3) w := congrArg (fun R : PairState (k+3) => R.2.2) hstate
  have hcol : column H epsilon (k+3) (stages H epsilon delta k) y =
      column H epsilon (k+3) (stages H epsilon delta k) w := by simp [column,hnot,hx,hwEq]
  have hc : endBits (k+3) a.val = endBits (k+3) b.val := by
    have hay : k+3 < a.val.length := by
      change k+3 < (completedLabel H epsilon delta y).length
      rw [completedLabel_length H epsilon delta y hy]; exact hxy
    have hbw : k+3 < b.val.length := by
      change k+3 < (completedLabel H epsilon delta w).length
      rw [completedLabel_length H epsilon delta w hw]; exact hxw
    funext j
    by_cases hj : j.val < k+3
    · let l : Fin (k+3) := ⟨j.val,hj⟩
      exact (active_endBit H epsilon delta k y hxy hy l).trans
        ((congrFun hcol l).trans (active_endBit H epsilon delta k w hxw hw l).symm)
    · have hje : j = ⟨k+3,Nat.lt_succ_self (k+3)⟩ :=
        Fin.ext (show j.val = k+3 from by have h := j.isLt; omega)
      rw [hje,endBits_flag,endBits_flag,if_neg (ne_of_gt hay),if_neg (ne_of_gt hbw)]
  have hlen : s.val.length = k+3 := completedLabel_length H epsilon delta _ hx
  have hbit : continuationBit (k+3) s.val a.val = continuationBit (k+3) s.val b.val := by
    simp [continuationBit,hlen]
  have hend : endPair (k+3) p = endPair (k+3) q :=
    Prod.ext hold (Prod.ext hbit (Prod.ext rfl hc))
  have hcut : vertex ⟨k,.leaf t⟩ = leafVertex s.val := by
    change vertex ⟨k,.leaf t⟩ = leafVertex (completedLabel H epsilon delta (k+3))
    rw [← he]
    exact (codingVertex k t).symm
  have hlo := (block_pair_types k (.leaf t) p q
    (by change vertex ⟨k,.leaf t⟩ ≤ leafVertex s.val; rw [hcut])
    (by change vertex ⟨k,.leaf t⟩ ≤ leafVertex s.val; rw [hcut])).mpr
      ((partialPair_at_leaf k t p q).mpr hend)
  have hbound : vertex ⟨k,.leaf t⟩ ≤ min (leafVertex s.val) (leafVertex s.val) := by rw [hcut,min_self]
  have hge := (twoAgreement_iff_le_meet blockGraph _ _ _ _ _ hbound).mp hlo
  have hle := blockGraph.twoMeetLevel_le_min (leafVertex s.val) (leafVertex a.val)
    (leafVertex s.val) (leafVertex b.val)
  rw [min_self] at hle
  rw [hcut] at hge
  rw [image_leaf D epsilon delta _ hx,image_leaf D epsilon delta y hy,image_leaf D epsilon delta w hw]
  exact le_antisymm hle hge

theorem image_pair_meets (x y z w : Nat) (hxy : x < y) (hzw : z < w)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) (hw : IsLeaf H w) :
    blockGraph.twoMeetLevel (image D epsilon delta x) (image D epsilon delta y)
      (image D epsilon delta z) (image D epsilon delta w) =
      image D epsilon delta (H.twoMeetLevel x y z w) := by
  rcases diary_pair_cases D hxy hzw hx hy hz hw with hm | ⟨he,hm⟩ | hm
  · rw [hm,image_marker D epsilon delta 1 (by decide)]
    exact image_marker_meet D epsilon delta x y z w hxy hzw hx hy hz hw hm
  · subst z
    have hex : ∃ k, x = k+3 := ⟨x-3,by have h := hx.1; omega⟩
    obtain ⟨k,rfl⟩ := hex
    rw [hm]
    exact image_capped_meet D epsilon delta k y w hxy hzw hx hy hw hm
  · have hex : ∃ k, H.twoMeetLevel x y z w = k+3 :=
      ⟨H.twoMeetLevel x y z w-3,by have h := hm.1; omega⟩
    obtain ⟨k,hk⟩ := hex
    have hb := SplitImages.two_split_before hm hx hz rfl
    rw [hk] at hm hb ⊢
    exact pair_meet_at_image D epsilon delta k x y z w hm hxy hzw hx hy hz hw hb.1 hb.2 hk

/-- Every choice of the recursive orientations gives an actual
pre-embedding into the unflipped universal diary. The incidence
correction is the additional step for a specified flipped target. -/
theorem image_preembedding :
    MarkerOrientation.Preembedding H blockGraph (image D epsilon delta) :=
  ⟨image_mono D epsilon delta,image_marker D epsilon delta,
    image_leaf_role D epsilon delta,image_one_role D epsilon delta,image_two_role D epsilon delta,
    image_leaf_edges D epsilon delta,image_one_meets D epsilon delta,image_pair_meets D epsilon delta⟩

end AbsorptionLabels
end ThreeUniformDiaries.DenseMatrix
