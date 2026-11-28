import DenseMatrix.DiaryCutData
import DenseMatrix.PreembeddingCore
import ThreeUniformDiaries.DiaryOneSplitI2WitnessTransfer
import ThreeUniformDiaries.DiaryTwoSplitI3WitnessTransfer
import ThreeUniformDiaries.DiaryPreembeddingTwoSplitPlacement

/-!
# Construct the pre-embedding on every genuine split and leaf

Use exactly the stabilized cuts J1--J3, not the old stabilization
construction. The previously checked local witness-class lemmas
are independent of the Ramsey theorem. Choose the image of each
split by a witness and prove its independence from that choice.
The only leaf-meet case left to the orientation module is marker 1.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

namespace SplitImages

variable {H K : Ordered3Graph Nat} (D : RoleDiary H) (E : RoleDiary K)
variable (a : H.Embedding K) (L : Nat → Nat) (C : DiaryCutData H K a L)
variable (hLeaf : ∀ i, IsLeaf K (a i))

theorem self_oneMeet (H : Ordered3Graph Nat) (x : Nat) :
    H.oneMeetLevel x x = x := by
  apply le_antisymm
  · simpa only [min_self] using H.oneMeetLevel_le_min x x
  · apply (oneAgreement_iff_le_meet H x x x (by simp)).mp
    intro p q hpq hq
    rfl

theorem one_split_before {m x y : Nat} (hm : IsOneSplit H m)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (he : H.oneMeetLevel x y = m) :
    m < x ∧ m < y := by
  have hb := H.oneMeetLevel_le_min x y
  rw [he] at hb
  have hxle := hb.trans (min_le_left _ _)
  have hyle := hb.trans (min_le_right _ _)
  refine ⟨lt_of_le_of_ne hxle ?_,lt_of_le_of_ne hyle ?_⟩
  · intro hh
    have hs : IsOneSplit H x := hh ▸ hm
    exact hx.2.1 hs.2.1
  · intro hh
    have hs : IsOneSplit H y := hh ▸ hm
    exact hy.2.1 hs.2.1

theorem two_split_before {m x y z w : Nat} (hm : IsTwoSplit H m)
    (hx : IsLeaf H x) (hz : IsLeaf H z) (he : H.twoMeetLevel x y z w = m) :
    m < x ∧ m < z := by
  have hb := H.twoMeetLevel_le_min x y z w
  rw [he] at hb
  have hxle := hb.trans (min_le_left _ _)
  have hzle := hb.trans (min_le_right _ _)
  refine ⟨lt_of_le_of_ne hxle ?_,lt_of_le_of_ne hzle ?_⟩
  · intro hh
    have hs : IsTwoSplit H x := hh ▸ hm
    exact hx.2.2 hs.2.2
  · intro hh
    have hs : IsTwoSplit H z := hh ▸ hm
    exact hz.2.2 hs.2.2

include C in
theorem one_placement (m x y : Nat) (hm : IsOneSplit H m)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (he : H.oneMeetLevel x y = m) :
    L m ≤ K.oneMeetLevel (a x) (a y) ∧ K.oneMeetLevel (a x) (a y) ≤ a m := by
  have hb := one_split_before hm hx hy he
  have hSame : H.SameOneTypeBelow m x y := by
    simpa only [he] using H.oneMeetLevel_agree x y
  have htarget := C.one m x y hm.1 hb.1.le hb.2.le hx hy hSame
  have hl : L m ≤ min (a x) (a y) :=
    le_min ((C.upper m hm.1).trans (a.strictMono.monotone hb.1.le))
      ((C.upper m hm.1).trans (a.strictMono.monotone hb.2.le))
  have hpred : a (m-1)+1 ≤ L m := by
    have h := C.separation (m-1) m (by have hh := hm.1; omega) hm.1
    omega
  exact ⟨(oneAgreement_iff_le_meet K _ _ _ hl).mp htarget,
    (oneSplit_target_placement a m x y (by have hh := hm.1; omega) hb.1 hb.2 he
      (one_agreement_down hpred htarget)).2⟩

include C in
theorem two_placement (m x y z w : Nat) (hm : IsTwoSplit H m)
    (hxy : x < y) (hzw : z < w)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) (hw : IsLeaf H w)
    (he : H.twoMeetLevel x y z w = m) :
    L m ≤ K.twoMeetLevel (a x) (a y) (a z) (a w) ∧
      K.twoMeetLevel (a x) (a y) (a z) (a w) ≤ a m := by
  have hb := two_split_before hm hx hz he
  have hSame : H.SameTwoTypeBelow m x y z w := by
    simpa only [he] using H.twoMeetLevel_agree x y z w
  have htarget := C.two m x y z w hm.1 hb.1.le hxy hb.2.le hzw hx hy hz hw hSame
  have hl : L m ≤ min (a x) (a z) :=
    le_min ((C.upper m hm.1).trans (a.strictMono.monotone hb.1.le))
      ((C.upper m hm.1).trans (a.strictMono.monotone hb.2.le))
  have hpred : a (m-1)+1 ≤ L m := by
    have h := C.separation (m-1) m (by have hh := hm.1; omega) hm.1
    omega
  exact ⟨(twoAgreement_iff_le_meet K _ _ _ _ _ hl).mp htarget,
    (twoSplit_target_placement a m x y z w (by have hh := hm.1; omega)
      hb.1 hxy hb.2 hzw he (two_agreement_down hpred htarget)).2⟩

include D C in
theorem one_witness_independent (m x y x' y' : Nat) (hm : IsOneSplit H m)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hx' : IsLeaf H x') (hy' : IsLeaf H y')
    (he : H.oneMeetLevel x y = m) (he' : H.oneMeetLevel x' y' = m) :
    K.oneMeetLevel (a x') (a y') = K.oneMeetLevel (a x) (a y) := by
  have hb := one_split_before hm hx hy he
  have hb' := one_split_before hm hx' hy' he'
  have hI2 : ∀ u v : Nat, m < u → m < v → IsLeaf H u → IsLeaf H v →
      H.SameOneTypeBelow (m+1) u v → K.SameOneTypeBelow (a m+1) (a u) (a v) := by
    intro u v hu hv hlu hlv hh
    have hsep := C.separation m (m+1) (Nat.lt_succ_self m) (by have hh := hm.1; omega)
    exact one_agreement_down (Nat.succ_le_of_lt hsep)
      (C.one (m+1) u v (by have hh := hm.1; omega) hu hv hlu hlv hh)
  exact D.oneSplit_target_witness_independent_of_I2 a m x y x' y' hm hx hy hx' hy'
    hb.1 hb.2 hb'.1 hb'.2 he he' hI2 (one_placement a L C m x y hm hx hy he).2

include D C in
theorem two_witness_independent (m x y z w x' y' z' w' : Nat)
    (hm : IsTwoSplit H m)
    (hxy : x < y) (hzw : z < w) (hxy' : x' < y') (hzw' : z' < w')
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) (hw : IsLeaf H w)
    (hx' : IsLeaf H x') (hy' : IsLeaf H y') (hz' : IsLeaf H z') (hw' : IsLeaf H w')
    (he : H.twoMeetLevel x y z w = m) (he' : H.twoMeetLevel x' y' z' w' = m) :
    K.twoMeetLevel (a x') (a y') (a z') (a w') = K.twoMeetLevel (a x) (a y) (a z) (a w) := by
  have hb := two_split_before hm hx hz he
  have hb' := two_split_before hm hx' hz' he'
  have hI3 : ∀ u v p q : Nat, m < u → u < v → m < p → p < q →
      IsLeaf H u → IsLeaf H v → IsLeaf H p → IsLeaf H q →
      H.SameTwoTypeBelow (m+1) u v p q →
      K.SameTwoTypeBelow (a m+1) (a u) (a v) (a p) (a q) := by
    intro u v p q hu huv hp hpq hlu hlv hlp hlq hh
    have hsep := C.separation m (m+1) (Nat.lt_succ_self m) (by have hh := hm.1; omega)
    exact two_agreement_down (Nat.succ_le_of_lt hsep)
      (C.two (m+1) u v p q (by have hh := hm.1; omega)
        hu huv hp hpq hlu hlv hlp hlq hh)
  exact D.twoSplit_target_witness_independent_of_I3 a m x y z w x' y' z' w' hm
    hb.1 hb.2 hb'.1 hb'.2 hxy hzw hxy' hzw' hx hy hz hw hx' hy' hz' hw' he he'
    hI3 (two_placement a L C m x y z w hm hxy hzw hx hy hz hw he).2

include E hLeaf in
/-- The actual target roles of the chosen split images. The
interval bound excludes the cap and marker in the 2-split case. -/
theorem one_image_role (m x y : Nat) (hm : IsOneSplit H m)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (he : H.oneMeetLevel x y = m) :
    IsOneSplit K (K.oneMeetLevel (a x) (a y)) := by
  have hne : x ≠ y := by
    intro hh
    subst y
    have hself := self_oneMeet H x
    have hbefore := one_split_before hm hx hx he
    omega
  exact E.singleton_meets _ _ (hLeaf x) (hLeaf y) (fun hh => hne (a.strictMono.injective hh))

include E C hLeaf in
theorem two_image_role (m x y z w : Nat) (hm : IsTwoSplit H m)
    (hxy : x < y) (hzw : z < w)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) (hw : IsLeaf H w)
    (he : H.twoMeetLevel x y z w = m) :
    IsTwoSplit K (K.twoMeetLevel (a x) (a y) (a z) (a w)) := by
  have hb := two_split_before hm hx hz he
  have hp := two_placement a L C m x y z w hm hxy hzw hx hy hz hw he
  have hl := C.marker_bound m hm.1
  have hax := a.strictMono hb.1
  have haz := a.strictMono hb.2
  rcases E.pair_meets (a x) (a y) (a z) (a w)
    (a.strictMono hxy) (a.strictMono hzw) (hLeaf x) (hLeaf y) (hLeaf z) (hLeaf w)
    with hcap | hone | htwo
  · have hmin := lt_min hax haz
    omega
  · omega
  · exact htwo

/-- All split and leaf constraints for a single source vertex.
The full marker-one case is intentionally not a field. -/
structure ImageAt (i t : Nat) : Prop where
  marker : i < 3 → t = i
  inside : 3 ≤ i → L i ≤ t ∧ t ≤ a i
  leaf : IsLeaf H i → t = a i
  one : IsOneSplit H i → IsOneSplit K t ∧
    ∀ x y, IsLeaf H x → IsLeaf H y → H.oneMeetLevel x y = i →
      K.oneMeetLevel (a x) (a y) = t
  two : IsTwoSplit H i → IsTwoSplit K t ∧
    ∀ x y z w, x < y → z < w → IsLeaf H x → IsLeaf H y → IsLeaf H z → IsLeaf H w →
      H.twoMeetLevel x y z w = i → K.twoMeetLevel (a x) (a y) (a z) (a w) = t

include D E C hLeaf in
theorem exists_imageAt (i : Nat) : ∃ t, ImageAt a L i t := by
  by_cases hi : i < 3
  · refine ⟨i,⟨fun _ => rfl,?_,?_,?_,?_⟩⟩
    · intro hh; omega
    · intro hh; have hb := hh.1; omega
    · intro hh; have hb := hh.1; omega
    · intro hh; have hb := hh.1; omega
  have hi3 : 3 ≤ i := Nat.le_of_not_gt hi
  rcases D.role_valid i hi3 with hl | ho | ht
  · refine ⟨a i,⟨fun hh => (hi hh).elim,
      fun hh => ⟨C.upper i hh,le_refl _⟩,fun _ => rfl,?_,?_⟩⟩
    · intro hh
      exact (hl.2.1 hh.2.1).elim
    · intro hh
      exact (hl.2.2 hh.2.2).elim
  · obtain ⟨x,y,hx,hy,hix,hiy,he⟩ := D.one_split_witness i ho
    let t := K.oneMeetLevel (a x) (a y)
    refine ⟨t,⟨fun hh => (hi hh).elim,
      fun _ => one_placement a L C i x y ho hx hy he,?_,?_,?_⟩⟩
    · intro hh
      exact (hh.2.1 ho.2.1).elim
    · intro _
      exact ⟨one_image_role E a hLeaf i x y ho hx hy he,
        fun u v hu hv hm => one_witness_independent D a L C i x y u v ho hx hy hu hv he hm⟩
    · intro hh
      exact (hh.2.1 ho.2.1).elim
  · obtain ⟨x,y,z,w,hxy,hzw,hx,hy,hz,hw,hix,hiz,he⟩ := D.two_split_witness i ht
    let t := K.twoMeetLevel (a x) (a y) (a z) (a w)
    refine ⟨t,⟨fun hh => (hi hh).elim,
      fun _ => two_placement a L C i x y z w ht hxy hzw hx hy hz hw he,?_,?_,?_⟩⟩
    · intro hh
      exact (hh.2.2 ht.2.2).elim
    · intro hh
      exact (ht.2.1 hh.2.1).elim
    · intro _
      exact ⟨two_image_role E a L C hLeaf i x y z w ht hxy hzw hx hy hz hw he,
        fun u v p q huv hpq hu hv hp hq hm =>
          two_witness_independent D a L C i x y z w u v p q ht
            hxy hzw huv hpq hx hy hz hw hu hv hp hq he hm⟩

include D E C hLeaf in
/-- Choose the images simultaneously, then verify strict increase
using the separated cut intervals. -/
theorem exists_map :
    ∃ θ : Nat → Nat, StrictMono θ ∧ ∀ i, ImageAt a L i (θ i) := by
  classical
  have hex : ∀ i, ∃ t, ImageAt a L i t := exists_imageAt D E a L C hLeaf
  choose θ hθ using hex
  refine ⟨θ,?_,hθ⟩
  intro i j hij
  by_cases hj : j < 3
  · rw [(hθ i).marker (hij.trans hj),(hθ j).marker hj]
    exact hij
  · have hj3 : 3 ≤ j := Nat.le_of_not_gt hj
    have hlow := ((hθ j).inside hj3).1
    by_cases hi : i < 3
    · rw [(hθ i).marker hi]
      have hm := C.marker_bound j hj3
      omega
    · have hi3 := Nat.le_of_not_gt hi
      exact (((hθ i).inside hi3).2).trans_lt ((C.separation i j hij hj3).trans_le hlow)

include D in
theorem leaf_one_meet (θ : Nat → Nat) (hθ : ∀ i, ImageAt a L i (θ i))
    (x y : Nat) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    K.oneMeetLevel (θ x) (θ y) = θ (H.oneMeetLevel x y) := by
  rw [(hθ x).leaf hx,(hθ y).leaf hy]
  by_cases hxy : x = y
  · subst y
    rw [self_oneMeet,self_oneMeet,(hθ x).leaf hx]
  · have hs := D.singleton_meets x y hx hy hxy
    exact ((hθ (H.oneMeetLevel x y)).one hs).2 x y hx hy rfl

theorem leaf_two_meet_at_split (θ : Nat → Nat) (hθ : ∀ i, ImageAt a L i (θ i))
    (x y z w : Nat) (hxy : x < y) (hzw : z < w)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) (hw : IsLeaf H w)
    (hs : IsTwoSplit H (H.twoMeetLevel x y z w)) :
    K.twoMeetLevel (θ x) (θ y) (θ z) (θ w) = θ (H.twoMeetLevel x y z w) := by
  rw [(hθ x).leaf hx,(hθ y).leaf hy,(hθ z).leaf hz,(hθ w).leaf hw]
  exact ((hθ (H.twoMeetLevel x y z w)).two hs).2 x y z w hxy hzw hx hy hz hw rfl

include D C in
theorem leaf_two_meet_at_cap (θ : Nat → Nat) (hθ : ∀ i, ImageAt a L i (θ i))
    (x y z w : Nat) (hxy : x < y) (hzw : z < w)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) (hw : IsLeaf H w)
    (he : H.twoMeetLevel x y z w = min x z) :
    K.twoMeetLevel (θ x) (θ y) (θ z) (θ w) = θ (H.twoMeetLevel x y z w) := by
  have hsame := pair_cap_common_first D hxy hzw hx hz he
  subst z
  have he' : H.twoMeetLevel x y x w = x := by simpa only [min_self] using he
  have hsource : H.SameOneTypeBelow x y w := by
    have h := (H.twoMeetLevel_agree x y x w).2.1
    simpa only [he'] using h
  have hnext := singleton_stable_at_nonsplit D hy hw (le_min hxy.le hzw.le)
    (fun h => hx.2.1 h.2.1) hsource
  have hcut := C.one (x+1) y w (by have h := hx.1; omega) hxy hzw hy hw hnext
  have hsep := C.separation x (x+1) (Nat.lt_succ_self x) (by have h := hx.1; omega)
  have htarget := pair_cap_from_later_oneType K (a x) (a y) (a w)
    (a.strictMono hxy) (a.strictMono hzw) (one_agreement_down (Nat.succ_le_of_lt hsep) hcut)
  rw [(hθ x).leaf hx,(hθ y).leaf hy,(hθ w).leaf hw,he',(hθ x).leaf hx]
  exact htarget

end SplitImages
end ThreeUniformDiaries.DenseMatrix
