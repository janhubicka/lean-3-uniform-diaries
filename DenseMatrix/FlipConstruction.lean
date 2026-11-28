import DenseMatrix.FlipOrientations
import DenseMatrix.RoleEdgeTable

/-! Converse of the orientation characterization: arbitrary
orientations produce a genuine flip on the same enumerated carrier.
The original actual partitions are the schedule for the new table.
No Ramsey or absorption theorem is needed. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority AbsorptionLabels
namespace FlipConstruction

noncomputable def table (H : Ordered3Graph Nat) (e : Bool) (d : Nat → Bool) :
    RoleEdgeTable := by
  classical
  exact {
    role := fun x => if IsOneSplit H x then .one else if IsTwoSplit H x then .two else .leaf
    oneBit := fun i x => inOneClass H i x ∧ orient e (edgeBit H 0 i x) = true
    pairBit := fun i x y => inPairClass H i x y ∧ orient (d i) (edgeBit H i x y) = true
    sign := fun x y => orient e (edgeBit H 1 x y) = true
    normal := H.edge }

variable {H : Ordered3Graph Nat} (D : RoleDiary H) (e : Bool) (d : Nat → Bool)

theorem raw_one (x : Nat) : (table H e d).one x ↔ IsOneSplit H x := by
  classical
  change (3 ≤ x ∧ (if IsOneSplit H x then EventRole.one else
    if IsTwoSplit H x then .two else .leaf) = .one) ↔ IsOneSplit H x
  by_cases h : IsOneSplit H x
  · simp [h,h.1]
  · by_cases ht : IsTwoSplit H x <;> simp [h,ht]

theorem raw_two (x : Nat) : (table H e d).two x ↔ IsTwoSplit H x := by
  classical
  change (3 ≤ x ∧ (if IsOneSplit H x then EventRole.one else
    if IsTwoSplit H x then .two else .leaf) = .two) ↔ IsTwoSplit H x
  by_cases h : IsOneSplit H x
  · have hn : ¬ IsTwoSplit H x := fun ht => ht.2.1 h.2.1
    simp [h,hn]
  · by_cases ht : IsTwoSplit H x
    · simp [h,ht,ht.1]
    · simp [h,ht]

include D in
theorem raw_leaf (x : Nat) : (table H e d).leaf x ↔ IsLeaf H x := by
  classical
  change (3 ≤ x ∧ (if IsOneSplit H x then EventRole.one else
    if IsTwoSplit H x then .two else .leaf) = .leaf) ↔ IsLeaf H x
  by_cases hi : 3 ≤ x
  · rcases D.role_valid x hi with hl | ho | ht
    · have h1 : ¬ IsOneSplit H x := fun h => hl.2.1 h.2.1
      have h2 : ¬ IsTwoSplit H x := fun h => hl.2.2 h.2.2
      simp [hl,h1,h2,hi]
    · have hn : ¬ IsLeaf H x := fun h => h.2.1 ho.2.1
      simp [ho,hn]
    · have hn : ¬ IsLeaf H x := fun h => h.2.2 ht.2.2
      have h1 : ¬ IsOneSplit H x := fun h => ht.2.1 h.2.1
      simp [ht,hn,h1]
  · have hn : ¬ IsLeaf H x := fun h => hi h.1
    simp [hi,hn]

include D in
theorem leaf_iff (x : Nat) : IsLeaf (table H e d).graph x ↔ IsLeaf H x :=
  ((table H e d).leaf_iff x).trans (raw_leaf D e d x)

theorem one_iff (x : Nat) : IsOneSplit (table H e d).graph x ↔ IsOneSplit H x :=
  ((table H e d).one_iff x).trans (raw_one e d x)

theorem two_iff (x : Nat) : IsTwoSplit (table H e d).graph x ↔ IsTwoSplit H x :=
  ((table H e d).two_iff x).trans (raw_two e d x)

include D in
theorem one_edge (i x : Nat) (hi : IsOneSplit H i) (hx : IsLeaf H x) (hix : i < x) :
    (table H e d).graph.edge 0 i x ↔
      inOneClass H i x ∧ orient e (edgeBit H 0 i x) = true :=
  (table H e d).one_incidence i x ((raw_one e d i).mpr hi) ((raw_leaf D e d x).mpr hx) hix

include D in
theorem two_edge (i x y : Nat) (hi : IsTwoSplit H i) (hx : IsLeaf H x)
    (hy : IsLeaf H y) (hix : i < x) (hxy : x < y) :
    (table H e d).graph.edge i x y ↔
      inPairClass H i x y ∧ orient (d i) (edgeBit H i x y) = true :=
  (table H e d).two_incidence i x y ((raw_two e d i).mpr hi)
    ((raw_leaf D e d x).mpr hx) ((raw_leaf D e d y).mpr hy) hix hxy

include D in
theorem sign_edge (x y : Nat) (hx : IsLeaf H x) (hy : IsLeaf H y) (hxy : x < y) :
    (table H e d).graph.edge 1 x y ↔ orient e (edgeBit H 1 x y) = true :=
  (table H e d).sign_one x y ((raw_leaf D e d x).mpr hx) ((raw_leaf D e d y).mpr hy) hxy

include D in
theorem normal_edge (x y z : Nat) (hx : IsLeaf H x) (hy : IsLeaf H y)
    (hz : IsLeaf H z) (hxy : x < y) (hyz : y < z) :
    (table H e d).graph.edge x y z ↔ H.edge x y z :=
  (table H e d).normal_incidence x y z ((raw_leaf D e d x).mpr hx)
    ((raw_leaf D e d y).mpr hy) ((raw_leaf D e d z).mpr hz) hxy hyz

theorem orient_equal (e a b : Bool) :
    (orient e a = true ↔ orient e b = true) ↔ (a = true ↔ b = true) := by
  exact (FlipPartitions.bool_eq_iff _ _).symm.trans
    ((orient_injective e).eq_iff.trans (FlipPartitions.bool_eq_iff _ _))

include D in
theorem one_compare (i x y : Nat) (hi : IsOneSplit H i) (hx : IsLeaf H x)
    (hy : IsLeaf H y) (hix : i < x) (hiy : i < y) (h : H.SameOneTypeBelow i x y) :
    ((table H e d).graph.edge 0 i x ↔ (table H e d).graph.edge 0 i y) ↔
      (H.edge 0 i x ↔ H.edge 0 i y) := by
  rw [one_edge D e d i x hi hx hix,one_edge D e d i y hi hy hiy]
  by_cases hc : inOneClass H i x
  · have hc' := (one_member_congr h).mp hc
    rw [show (inOneClass H i x ∧ orient e (edgeBit H 0 i x) = true) ↔
        orient e (edgeBit H 0 i x) = true from ⟨And.right,fun hh => ⟨hc,hh⟩⟩,
      show (inOneClass H i y ∧ orient e (edgeBit H 0 i y) = true) ↔
        orient e (edgeBit H 0 i y) = true from ⟨And.right,fun hh => ⟨hc',hh⟩⟩,
      orient_equal]
    exact iff_congr (FlipPartitions.edgeBit_true H 0 i x) (FlipPartitions.edgeBit_true H 0 i y)
  · have hc' : ¬ inOneClass H i y := fun hh => hc ((one_member_congr h).mpr hh)
    have h0 : ¬ H.edge 0 i x := fun hh => hc (positive_one_member hx hh)
    have h1 : ¬ H.edge 0 i y := fun hh => hc' (positive_one_member hy hh)
    simp [hc,hc',h0,h1]

include D in
theorem two_compare (i x y z w : Nat) (hi : IsTwoSplit H i)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) (hw : IsLeaf H w)
    (hix : i < x) (hiz : i < z) (hxy : x < y) (hzw : z < w)
    (h : H.SameTwoTypeBelow i x y z w) :
    ((table H e d).graph.edge i x y ↔ (table H e d).graph.edge i z w) ↔
      (H.edge i x y ↔ H.edge i z w) := by
  rw [two_edge D e d i x y hi hx hy hix hxy,two_edge D e d i z w hi hz hw hiz hzw]
  by_cases hc : inPairClass H i x y
  · have hc' := (pair_member_congr h).mp hc
    simp only [hc,hc',true_and,orient_equal,FlipPartitions.edgeBit_true]
  · have hc' : ¬ inPairClass H i z w := fun hh => hc ((pair_member_congr h).mpr hh)
    have h0 : ¬ H.edge i x y := fun hh => hc (positive_pair_member hxy hx hy hh)
    have h1 : ¬ H.edge i z w := fun hh => hc' (positive_pair_member hzw hz hw hh)
    simp [hc,hc',h0,h1]

include D in
theorem sign_compare (x y z w : Nat) (hx : IsLeaf H x) (hy : IsLeaf H y)
    (hz : IsLeaf H z) (hw : IsLeaf H w) (hxy : x < y) (hzw : z < w) :
    ((table H e d).graph.edge 1 x y ↔ (table H e d).graph.edge 1 z w) ↔
      (H.edge 1 x y ↔ H.edge 1 z w) := by
  rw [sign_edge D e d x y hx hy hxy,sign_edge D e d z w hz hw hzw,
    orient_equal,FlipPartitions.edgeBit_true,FlipPartitions.edgeBit_true]

include D in
/-- The original actual types supply the schedule of the
reoriented edge table; no partitions are modified. -/
noncomputable def schedule : PartitionSchedule (table H e d).graph := by
  let R := table H e d
  let K := R.graph
  have hl := leaf_iff D e d
  have ho := one_iff (H := H) e d
  have ht := two_iff (H := H) e d
  refine {
    one := H.SameOneTypeBelow
    pair := H.SameTwoTypeBelow
    role_valid := R.role_valid
    ordered := R.ordered
    permitted := R.permitted
    complement := R.complement
    initial_one := ?_
    initial_pair := ?_
    coordinates := ?_
    one_next := ?_
    pair_next := ?_
    leaf_isolated := ?_
    leaf_columns := ?_
    leaf_bits := ?_
    one_positive := ?_
    one_witness := ?_
    pair_positive := ?_
    pair_witness := ?_
    orientation := ?_ }
  · intro x y hx hy
    exact MarkerOrientation.leaf_sameOneTypeBelow_three D x y ((hl x).mp hx) ((hl y).mp hy)
  · intro x y z w hxy hzw hx hy hz hw
    have hx' := (hl x).mp hx
    have hy' := (hl y).mp hy
    have hz' := (hl z).mp hz
    have hw' := (hl w).mp hw
    have h := MarkerOrientation.leaf_sameTwoTypeBelow_three_iff_lex D x y z w hxy hzw hx' hy' hz' hw'
    exact h.trans ((iff_congr (D.leaf_marker_one x y hxy hx' hy')
      (D.leaf_marker_one z w hzw hz' hw')).symm.trans
      (sign_compare D e d x y z w hx' hy' hz' hw' hxy hzw).symm)
  · intro i x y z w _ _ _ _ _ _ _ _ _ h
    exact ⟨h.1,h.2.1⟩
  · intro i x y hi hix hiy hx hy
    have hx' := (hl x).mp hx
    have hy' := (hl y).mp hy
    by_cases hs : IsOneSplit H i
    · rw [D.sameOneTypeBelow_succ_iff_of_oneSplit i x y hs hx' hy']
      constructor
      · rintro ⟨h,hbit⟩
        exact ⟨h,fun _ => (one_compare D e d i x y hs hx' hy' hix hiy h).mpr hbit⟩
      · rintro ⟨h,hbit⟩
        exact ⟨h,(one_compare D e d i x y hs hx' hy' hix hiy h).mp (hbit ((ho i).mpr hs))⟩
    · constructor
      · intro h
        refine ⟨fun _ _ hab hb => h hab (hb.trans (Nat.lt_succ_self i)),?_⟩
        intro hh
        exact (hs ((ho i).mp hh)).elim
      · intro h
        exact singleton_stable_at_nonsplit D hx' hy' (le_min hix.le hiy.le) hs h.1
  · intro i x y z w hi hix hiz hxy hzw hx hy hz hw
    have hx' := (hl x).mp hx
    have hy' := (hl y).mp hy
    have hz' := (hl z).mp hz
    have hw' := (hl w).mp hw
    by_cases hs : IsTwoSplit H i
    · rw [D.sameTwoTypeBelow_succ_iff_of_twoSplit i x y z w hs]
      constructor
      · rintro ⟨h,hbit⟩
        exact ⟨h,fun _ => (two_compare D e d i x y z w hs hx' hy' hz' hw' hix hiz hxy hzw h).mpr hbit⟩
      · rintro ⟨h,hbit⟩
        exact ⟨h,(two_compare D e d i x y z w hs hx' hy' hz' hw' hix hiz hxy hzw h).mp
          (hbit ((ht i).mpr hs))⟩
    · constructor
      · intro h
        refine ⟨⟨fun _ _ hab hb => h.1 hab (hb.trans (Nat.lt_succ_self i)),
          fun _ _ hab hb => h.2.1 hab (hb.trans (Nat.lt_succ_self i)),
          fun _ hb => h.2.2 (hb.trans (Nat.lt_succ_self i))⟩,?_⟩
        intro hh
        exact (hs ((ht i).mp hh)).elim
      · intro h
        exact pair_stable_at_nonsplit D hxy hzw hx' hy' hz' hw' (lt_min hix hiz) (by omega) hs h.1
  · intro i x hi hx hix
    exact leaf_event_singleton D ((hl i).mp hi) ((hl x).mp hx) hix
  · intro i x y hi hx hy hix hiy h
    have hi' := (hl i).mp hi
    have hx' := (hl x).mp hx
    have hy' := (hl y).mp hy
    have hn : ¬ IsOneSplit H i := fun hh => hi'.2.1 hh.2.1
    have hnxt := singleton_stable_at_nonsplit D hx' hy' (le_min hix.le hiy.le) hn h
    exact ⟨fun _ _ _ _ => Iff.rfl,h,fun _ ha => hnxt ha (Nat.lt_succ_self i)⟩
  · intro i x y z w hi hix hiz hxy hzw hx hy hz hw h
    have hi' := (hl i).mp hi
    have hx' := (hl x).mp hx
    have hy' := (hl y).mp hy
    have hz' := (hl z).mp hz
    have hw' := (hl w).mp hw
    have hn : ¬ IsTwoSplit H i := fun hh => hi'.2.2 hh.2.2
    have hnxt := pair_stable_at_nonsplit D hxy hzw hx' hy' hz' hw' (lt_min hix hiz)
      (by have hh := hi'.1; omega) hn h
    exact (normal_edge D e d i x y hi' hx' hy' hix hxy).trans
      ((hnxt.2.2 (Nat.lt_succ_self i)).trans
        (normal_edge D e d i z w hi' hz' hw' hiz hzw).symm)
  · intro i x y hi hx hy h1 h2
    have hi' := (ho i).mp hi
    have hx' := (hl x).mp hx
    have hy' := (hl y).mp hy
    have hxord := R.ordered 0 i x h1
    have hyord := R.ordered 0 i y h2
    obtain ⟨a,ha,hab,hs⟩ := ((one_edge D e d i x hi' hx' hxord.2).mp h1).1
    obtain ⟨b,hb,hbb,ht'⟩ := ((one_edge D e d i y hi' hy' hyord.2).mp h2).1
    have h := D.one_split_coherent i a b hi' ha hb hab hbb
    intro u v huv hv
    exact (hs huv hv).trans ((h huv hv).trans (ht' huv hv).symm)
  · intro i hi
    have hi' := (ho i).mp hi
    obtain ⟨x,y,hx,hy,hix,hiy,hm⟩ := D.one_split_witness i hi'
    have h : H.SameOneTypeBelow i x y := by rw [← hm]; exact H.oneMeetLevel_agree _ _
    refine ⟨x,y,(hl x).mpr hx,(hl y).mpr hy,hix,hiy,h,?_⟩
    exact fun hh => D.oneSplit_witness_opposite_marker i x y hi' hx hy hix hiy hm
      ((one_compare D e d i x y hi' hx hy hix hiy h).mp hh)
  · intro i x y z w hi hxy hzw hx hy hz hw h1 h2
    have hi' := (ht i).mp hi
    have hx' := (hl x).mp hx
    have hy' := (hl y).mp hy
    have hz' := (hl z).mp hz
    have hw' := (hl w).mp hw
    obtain ⟨a,b,hab,ha,hb,he,hs⟩ :=
      ((two_edge D e d i x y hi' hx' hy' (R.ordered i x y h1).1 hxy).mp h1).1
    obtain ⟨c,t,hct,hc,ht',he',hs'⟩ :=
      ((two_edge D e d i z w hi' hz' hw' (R.ordered i z w h2).1 hzw).mp h2).1
    have h := D.two_split_coherent i a b c t hi' hab hct ha hb hc ht' he he'
    exact ⟨fun _ _ huv hv => (hs.1 huv hv).trans ((h.1 huv hv).trans (hs'.1 huv hv).symm),
      fun _ _ huv hv => (hs.2.1 huv hv).trans ((h.2.1 huv hv).trans (hs'.2.1 huv hv).symm),
      fun _ hv => (hs.2.2 hv).trans ((h.2.2 hv).trans (hs'.2.2 hv).symm)⟩
  · intro i hi
    have hi' := (ht i).mp hi
    obtain ⟨x,y,z,w,hxy,hzw,hx,hy,hz,hw,hix,hiz,hm⟩ := D.two_split_witness i hi'
    have h : H.SameTwoTypeBelow i x y z w := by rw [← hm]; exact H.twoMeetLevel_agree _ _ _ _
    refine ⟨x,y,z,w,hxy,hzw,(hl x).mpr hx,(hl y).mpr hy,(hl z).mpr hz,(hl w).mpr hw,hix,hiz,h,?_⟩
    exact fun hh => FlipPartitions.pair_bits_differ D i x y z w hi' hix hiz hm
      ((two_compare D e d i x y z w hi' hx hy hz hw hix hiz hxy hzw h).mp hh)
  · intro i x y hi hx hy hix hxy h hdiff
    have hi' := (ho i).mp hi
    have hx' := (hl x).mp hx
    have hy' := (hl y).mp hy
    have hiy := hix.trans hxy
    have hc := one_compare D e d i x y hi' hx' hy' hix hiy h
    have hn : ¬ (H.edge 0 i x ↔ H.edge 0 i y) := fun hh => hdiff (hc.mpr hh)
    have hm : H.oneMeetLevel x y = i := by
      apply one_first_difference _ i x y (le_min hix.le hiy.le) h
      intro hh
      exact hn ((D.sameOneTypeBelow_succ_iff_of_oneSplit i x y hi' hx' hy').mp hh).2
    have hmember : inOneClass H i y :=
      (FlipPartitions.oneClass_of_meet D i x y y hi' hx' hy' hix hiy hm).mpr (fun _ _ _ _ => Iff.rfl)
    have hb : edgeBit H 1 x y = edgeBit H 0 i y :=
      (edgeBit_eq_iff H 1 x y 0 i y).mpr ((D.leaf_marker_one x y hxy hx' hy').trans
        (D.lexEarlier_iff_right_split_marker i x y hi' hx' hy' hxy hix hm))
    rw [sign_edge D e d x y hx' hy' hxy,one_edge D e d i y hi' hy' hiy,hb]
    exact ⟨fun hh => ⟨hmember,hh⟩,And.right⟩

include D in
theorem roleDiary : RoleDiary (table H e d).graph := (schedule D e d).roleDiary

include D in
theorem exact_one (x y : Nat) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    (table H e d).graph.oneMeetLevel x y = H.oneMeetLevel x y := by
  let K := (table H e d).graph
  have hx' := (leaf_iff D e d x).mpr hx
  have hy' := (leaf_iff D e d y).mpr hy
  have hK := roleDiary D e d
  by_cases he : x = y
  · subst y
    rw [SplitImages.self_oneMeet,SplitImages.self_oneMeet]
  have h0 := (D.singleton_meets x y hx hy he).1
  have h1 := (hK.singleton_meets x y hx' hy' he).1
  have hcap0 := H.oneMeetLevel_le_min x y
  have hcap1 := K.oneMeetLevel_le_min x y
  apply le_antisymm
  · apply (oneAgreement_iff_le_meet H _ x y hcap1).mp
    exact (((schedule D e d).correct _ h1).1 x y (hcap1.trans (min_le_left _ _))
      (hcap1.trans (min_le_right _ _)) hx' hy').mpr (K.oneMeetLevel_agree _ _)
  · apply (oneAgreement_iff_le_meet K _ x y hcap0).mp
    exact (((schedule D e d).correct _ h0).1 x y (hcap0.trans (min_le_left _ _))
      (hcap0.trans (min_le_right _ _)) hx' hy').mp (H.oneMeetLevel_agree _ _)

include D in
theorem exact_two (x y z w : Nat) (hxy : x < y) (hzw : z < w)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) (hw : IsLeaf H w) :
    (table H e d).graph.twoMeetLevel x y z w = H.twoMeetLevel x y z w := by
  let K := (table H e d).graph
  have hx' := (leaf_iff D e d x).mpr hx
  have hy' := (leaf_iff D e d y).mpr hy
  have hz' := (leaf_iff D e d z).mpr hz
  have hw' := (leaf_iff D e d w).mpr hw
  have hK := roleDiary D e d
  have hcap0 := H.twoMeetLevel_le_min x y z w
  have hcap1 := K.twoMeetLevel_le_min x y z w
  have hcut (i : Nat) (hi : 3 ≤ i) (hcap : i ≤ min x z) :
      i ≤ H.twoMeetLevel x y z w ↔ i ≤ K.twoMeetLevel x y z w := by
    exact ((twoAgreement_iff_le_meet H i x y z w hcap).symm.trans
      (((schedule D e d).correct i hi).2 x y z w (hcap.trans (min_le_left _ _))
        (hcap.trans (min_le_right _ _)) hxy hzw hx' hy' hz' hw')).trans
      (twoAgreement_iff_le_meet K i x y z w hcap)
  by_cases h0 : 3 ≤ H.twoMeetLevel x y z w
  · have hle := (hcut _ h0 hcap0).mp le_rfl
    have h1 : 3 ≤ K.twoMeetLevel x y z w := h0.trans hle
    exact le_antisymm ((hcut _ h1 hcap1).mpr le_rfl) hle
  · have hcap3 : 3 ≤ min x z := le_min hx.1 hz.1
    have h1 : ¬ 3 ≤ K.twoMeetLevel x y z w := fun hh => h0 ((hcut 3 (by decide) hcap3).mpr hh)
    have hh0 := D.pair_meets x y z w hxy hzw hx hy hz hw
    have hh1 := hK.pair_meets x y z w hxy hzw hx' hy' hz' hw'
    have he0 : H.twoMeetLevel x y z w = 1 := by
      rcases hh0 with h | h | h
      · omega
      · exact h
      · exact (h0 h.1).elim
    have he1 : K.twoMeetLevel x y z w = 1 := by
      rcases hh1 with h | h | h
      · exfalso
        apply h1
        change K.twoMeetLevel x y z w = min x z at h
        rw [h]
        exact hcap3
      · exact h
      · exact (h1 h.1).elim
    exact he1.trans he0.symm

include D in
/-- Every global singleton orientation and every independent pair
orientation yields a genuine flip, with the prescribed edge table. -/
theorem flip : FlipPartitions.Flip H (table H e d).graph := by
  refine ⟨roleDiary D e d,⟨strictMono_id,fun _ _ => rfl,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x h
    exact (leaf_iff D e d x).mpr h
  · intro x h
    exact (one_iff e d x).mpr h
  · intro x h
    exact (two_iff e d x).mpr h
  · intro x y z hxy hyz hx hy hz
    exact (normal_edge D e d x y z hx hy hz hxy hyz).symm
  · exact exact_one D e d
  · exact exact_two D e d

end FlipConstruction
end ThreeUniformDiaries.DenseMatrix
