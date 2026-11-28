import DenseMatrix.FlipPartitions
import DenseMatrix.AbsorptionSelectedSplits

/-! Characterization of the actual incidences of an arbitrary
flip: the common marker orientation also orients every singleton
split, and each pair split has its own orientation. Outside the
affected class both incidence predicates are zero. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority AbsorptionLabels

namespace FlipPartitions

variable {H K : Ordered3Graph Nat}

theorem oneClass_of_meet (D : RoleDiary H) (n a b x : Nat)
    (hn : IsOneSplit H n) (ha : IsLeaf H a) (hb : IsLeaf H b)
    (hna : n < a) (hnb : n < b) (hm : H.oneMeetLevel a b = n) :
    inOneClass H n x ↔ H.SameOneTypeBelow n x b := by
  have hs : H.SameOneTypeBelow n a b := by rw [← hm]; exact H.oneMeetLevel_agree a b
  have hd := D.oneSplit_witness_opposite_marker n a b hn ha hb hna hnb hm
  by_cases h : H.edge 0 n b
  · exact oneClass_of_positive D n x b hn hb h
  · have h' : H.edge 0 n a := by
      by_contra h'
      exact hd (iff_of_false h' h)
    exact (oneClass_of_positive D n x a hn ha h').trans
      ⟨fun he _ _ hij hj => (he hij hj).trans (hs hij hj),
       fun he _ _ hij hj => (he hij hj).trans (hs hij hj).symm⟩

theorem ordered_one_witness (D : RoleDiary H) (n : Nat) (hn : IsOneSplit H n) :
    ∃ a b, a < b ∧ IsLeaf H a ∧ IsLeaf H b ∧ n < a ∧ n < b ∧ H.oneMeetLevel a b = n := by
  obtain ⟨a,b,ha,hb,hna,hnb,hm⟩ := D.one_split_witness n hn
  have hd : a ≠ b := by
    intro he
    subst b
    rw [SplitImages.self_oneMeet] at hm
    omega
  rcases lt_or_gt_of_ne hd with h | h
  · exact ⟨a,b,h,ha,hb,hna,hnb,hm⟩
  · exact ⟨b,a,h,hb,ha,hnb,hna,(H.oneMeetLevel_comm b a).trans hm⟩

theorem one_orientation (D : RoleDiary H) (E : RoleDiary K)
    (P : MarkerOrientation.Preembedding H K id) (epsilon : Bool)
    (hsign : ∀ a b, a < b → IsLeaf H a → IsLeaf H b →
      edgeBit K 1 a b = orient epsilon (edgeBit H 1 a b))
    (n x : Nat) (hn : IsOneSplit H n) (hx : IsLeaf H x) (hix : n < x) :
    K.edge 0 n x ↔ inOneClass H n x ∧ orient epsilon (edgeBit H 0 n x) = true := by
  obtain ⟨a,b,hab,ha,hb,hna,hnb,hm⟩ := ordered_one_witness D n hn
  have hKa := P.leaf_role a ha
  have hKb := P.leaf_role b hb
  have hKn := P.one_role n hn
  have hKm : K.oneMeetLevel a b = n := (P.one_meet a b ha hb).trans hm
  have hKx := P.leaf_role x hx
  have hcH := oneClass_of_meet D n a b x hn ha hb hna hnb hm
  have hcK := oneClass_of_meet E n a b x hKn hKa hKb hna hnb hKm
  have hequiv : inOneClass H n x ↔ inOneClass K n x :=
    hcH.trans ((sameOne P n x b (le_min hix.le hnb.le) hx hb).trans hcK.symm)
  have hHb : edgeBit H 1 a b = edgeBit H 0 n b :=
    (edgeBit_eq_iff H 1 a b 0 n b).mpr
      ((D.leaf_marker_one a b hab ha hb).trans
        (D.lexEarlier_iff_right_split_marker n a b hn ha hb hab hna hm))
  have hKb' : edgeBit K 1 a b = edgeBit K 0 n b :=
    (edgeBit_eq_iff K 1 a b 0 n b).mpr
      ((E.leaf_marker_one a b hab hKa hKb).trans
        (E.lexEarlier_iff_right_split_marker n a b hKn hKa hKb hab hna hKm))
  have hanchor : edgeBit K 0 n b = orient epsilon (edgeBit H 0 n b) :=
    hKb'.symm.trans ((hsign a b hab ha hb).trans (congrArg (orient epsilon) hHb))
  have hbit (hc : inOneClass H n x) :
      edgeBit K 0 n x = orient epsilon (edgeBit H 0 n x) :=
    orient_at_anchor epsilon _ _ _ _
      (one_bit_partition D E P n x b hn hx hb hix hnb (hcH.mp hc)) hanchor
  constructor
  · intro he
    have hc := hequiv.mpr (positive_one_member hKx he)
    exact ⟨hc,(hbit hc).symm.trans ((edgeBit_true K 0 n x).mpr he)⟩
  · rintro ⟨hc,hb'⟩
    exact (edgeBit_true K 0 n x).mp ((hbit hc).trans hb')

theorem pair_bits_differ (D : RoleDiary H) (n a b c d : Nat)
    (hn : IsTwoSplit H n) (hna : n < a) (hnc : n < c)
    (hm : H.twoMeetLevel a b c d = n) :
    ¬ (H.edge n a b ↔ H.edge n c d) := by
  intro he
  have hs : H.SameTwoTypeBelow n a b c d := by rw [← hm]; exact H.twoMeetLevel_agree _ _ _ _
  have ht := (D.sameTwoTypeBelow_succ_iff_of_twoSplit n a b c d hn).mpr ⟨hs,he⟩
  have hbad := (twoAgreement_iff_le_meet H (n+1) a b c d (le_min hna hnc)).mp ht
  omega

theorem pairClass_of_meet (D : RoleDiary H) (n a b c d x y : Nat)
    (hn : IsTwoSplit H n) (hab : a < b) (hcd : c < d)
    (ha : IsLeaf H a) (hb : IsLeaf H b) (hc : IsLeaf H c) (hd : IsLeaf H d)
    (hna : n < a) (hnc : n < c) (hm : H.twoMeetLevel a b c d = n) :
    inPairClass H n x y ↔ H.SameTwoTypeBelow n x y a b := by
  have hs : H.SameTwoTypeBelow n a b c d := by rw [← hm]; exact H.twoMeetLevel_agree a b c d
  have hdiff := pair_bits_differ D n a b c d hn hna hnc hm
  by_cases h : H.edge n a b
  · exact pairClass_of_positive D n x y a b hn hab ha hb h
  · have h' : H.edge n c d := by
      by_contra h'
      exact hdiff (iff_of_false h h')
    exact (pairClass_of_positive D n x y c d hn hcd hc hd h').trans
      ⟨fun he => ⟨fun _ _ hij hj => (he.1 hij hj).trans (hs.1 hij hj).symm,
        fun _ _ hij hj => (he.2.1 hij hj).trans (hs.2.1 hij hj).symm,
        fun _ hj => (he.2.2 hj).trans (hs.2.2 hj).symm⟩,
       fun he => ⟨fun _ _ hij hj => (he.1 hij hj).trans (hs.1 hij hj),
        fun _ _ hij hj => (he.2.1 hij hj).trans (hs.2.1 hij hj),
        fun _ hj => (he.2.2 hj).trans (hs.2.2 hj)⟩⟩

/-- Each actual 2-split has one independently selectable
orientation, valid simultaneously for all its active pairs. -/
theorem pair_orientation (D : RoleDiary H) (E : RoleDiary K)
    (P : MarkerOrientation.Preembedding H K id) (n : Nat) (hn : IsTwoSplit H n) :
    ∃ e : Bool, ∀ x y, n < x → x < y → IsLeaf H x → IsLeaf H y →
      (K.edge n x y ↔ inPairClass H n x y ∧ orient e (edgeBit H n x y) = true) := by
  classical
  obtain ⟨a,b,c,d,hab,hcd,ha,hb,hc,hd,hna,hnc,hm⟩ := D.two_split_witness n hn
  have hKn := P.two_role n hn
  have hKa := P.leaf_role a ha
  have hKb := P.leaf_role b hb
  have hKc := P.leaf_role c hc
  have hKd := P.leaf_role d hd
  have hKm : K.twoMeetLevel a b c d = n := (P.two_meet a b c d hab hcd ha hb hc hd).trans hm
  let e := if edgeBit H n a b = edgeBit K n a b then false else true
  have hanchor : edgeBit K n a b = orient e (edgeBit H n a b) := by
    unfold e
    cases hh : edgeBit H n a b <;> cases hk : edgeBit K n a b <;> simp [hh,hk,orient]
  refine ⟨e,?_⟩
  intro x y hix hxy hx hy
  have hKx := P.leaf_role x hx
  have hKy := P.leaf_role y hy
  have hcH := pairClass_of_meet D n a b c d x y hn hab hcd ha hb hc hd hna hnc hm
  have hcK := pairClass_of_meet E n a b c d x y hKn hab hcd hKa hKb hKc hKd hna hnc hKm
  have hequiv : inPairClass H n x y ↔ inPairClass K n x y :=
    hcH.trans ((sameTwo P n x y a b (le_min hix.le hna.le) hxy hab hx hy ha hb).trans hcK.symm)
  have hbit (hc' : inPairClass H n x y) :
      edgeBit K n x y = orient e (edgeBit H n x y) :=
    orient_at_anchor e _ _ _ _
      (pair_bit_partition D E P n x y a b hn hxy hab hx hy ha hb hix hna (hcH.mp hc')) hanchor
  constructor
  · intro he
    have hc' := hequiv.mpr (positive_pair_member hxy hKx hKy he)
    exact ⟨hc',(hbit hc').symm.trans ((edgeBit_true K n x y).mpr he)⟩
  · rintro ⟨hc',hb'⟩
    exact (edgeBit_true K n x y).mp ((hbit hc').trans hb')

/-- This certificate follows from the literal flip definition.
It is not a strengthening of the hypothesis of absorption. -/
structure Orientations (H K : Ordered3Graph Nat) where
  epsilon : Bool
  delta : Nat → Bool
  sign : ∀ a b, a < b → IsLeaf H a → IsLeaf H b →
    edgeBit K 1 a b = orient epsilon (edgeBit H 1 a b)
  one : ∀ n x, IsOneSplit H n → IsLeaf H x → n < x →
    (K.edge 0 n x ↔ inOneClass H n x ∧ orient epsilon (edgeBit H 0 n x) = true)
  two : ∀ n x y, IsTwoSplit H n → n < x → x < y → IsLeaf H x → IsLeaf H y →
    (K.edge n x y ↔ inPairClass H n x y ∧ orient (delta n) (edgeBit H n x y) = true)

theorem exists_orientations (D : RoleDiary H) (E : RoleDiary K)
    (P : MarkerOrientation.Preembedding H K id) :
    Nonempty (Orientations H K) := by
  classical
  obtain ⟨epsilon,hsign⟩ := common_sign D E P
  let delta : Nat → Bool := fun n =>
    if h : IsTwoSplit H n then Classical.choose (pair_orientation D E P n h) else false
  refine ⟨⟨epsilon,delta,hsign,one_orientation D E P epsilon hsign,?_⟩⟩
  intro n x y hn hix hxy hx hy
  have he := Classical.choose_spec (pair_orientation D E P n hn) x y hix hxy hx hy
  simpa [delta,hn] using he

end FlipPartitions
end ThreeUniformDiaries.DenseMatrix
