import DenseMatrix.MeetBridge
import DenseMatrix.DiarySupport

/-!
# Leaf meets suffice for full diary embeddings

This follows the forward-agreement criterion in the revised manuscript.
The only new comparisons are mixed singleton and pair types. They
reduce to the marker roles and the single possible mixed pair edge
with marker zero, avoiding separate case analyses of exact mixed meets.
-/

namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

theorem oneAgreement_iff_le_meet (H : Ordered3Graph Nat) (i x y : Nat)
    (hi : i ≤ min x y) :
    H.SameOneTypeBelow i x y ↔ i ≤ H.oneMeetLevel x y := by
  classical
  constructor
  · intro h
    exact Nat.le_findGreatest hi h
  · intro h a b hab hb
    exact H.oneMeetLevel_agree x y hab (hb.trans_le h)

theorem twoAgreement_iff_le_meet (H : Ordered3Graph Nat) (i x y z w : Nat)
    (hi : i ≤ min x z) :
    H.SameTwoTypeBelow i x y z w ↔ i ≤ H.twoMeetLevel x y z w := by
  classical
  constructor
  · intro h
    exact Nat.le_findGreatest hi h
  · intro h
    have hm := H.twoMeetLevel_agree x y z w
    exact ⟨fun _ _ hab hb => hm.1 hab (hb.trans_le h),
      fun _ _ hab hb => hm.2.1 hab (hb.trans_le h),
      fun _ ha => hm.2.2 (ha.trans_le h)⟩

theorem sameOne_leaf_iff {H : Ordered3Graph Nat} {i x y : Nat}
    (hi : 3 ≤ i) (hx : i ≤ x) (hy : i ≤ y)
    (h : H.SameOneTypeBelow i x y) : IsLeaf H x ↔ IsLeaf H y := by
  have h1 := h (a := 0) (b := 1) (by decide) (by omega)
  have h2 := h (a := 0) (b := 2) (by decide) (by omega)
  unfold IsLeaf
  rw [h1,h2]
  have hx' : 3 ≤ x := hi.trans hx
  have hy' : 3 ≤ y := hi.trans hy
  simp [hx',hy']

theorem marker_edge_iff {H K : Ordered3Graph Nat} (f : H.Embedding K)
    (hfix : ∀ i : Nat, i < 3 → f i = i) {a b x : Nat}
    (hab : a < b) (hb : b < 3) (hx : 3 ≤ x) :
    H.edge a b x ↔ K.edge a b (f x) := by
  have he := f.edge_iff hab (hb.trans_le hx)
  rw [hfix a (hab.trans hb), hfix b hb] at he
  exact he

theorem leaf_role_iff {H K : Ordered3Graph Nat} (f : H.Embedding K)
    (hfix : ∀ i : Nat, i < 3 → f i = i) {x : Nat} (hx : 3 ≤ x) :
    IsLeaf H x ↔ IsLeaf K (f x) := by
  have hx' : 3 ≤ f x := by
    have hh := f.strictMono (show 2 < x by omega)
    rw [hfix 2 (by decide)] at hh
    omega
  unfold IsLeaf
  rw [marker_edge_iff f hfix (a := 0) (b := 1) (by decide) (by decide) hx,
      marker_edge_iff f hfix (a := 0) (b := 2) (by decide) (by decide) hx]
  simp [hx,hx']

/-- All incoming edges of a non-leaf non-marker have role shape.
The conclusion is also valid when a or b are outside the cut. -/
theorem nonleaf_incoming {H : Ordered3Graph Nat} (D : RoleDiary H)
    (x : Nat) (hx : ¬ IsLeaf H x) (a b : Nat) :
    H.edge a b x ↔
      a = 0 ∧ ((b = 1 ∧ H.edge 0 1 x) ∨ (b = 2 ∧ H.edge 0 2 x)) := by
  constructor
  · intro he
    rcases D.permitted_edge a b x he with hr | hs | ht | hd | hn
    · rcases hr with ⟨rfl,hb,_⟩
      rcases hb with rfl | rfl
      · exact ⟨rfl,Or.inl ⟨rfl,he⟩⟩
      · exact ⟨rfl,Or.inr ⟨rfl,he⟩⟩
    · exact (hx hs.2.2).elim
    · exact (hx ht.2.2).elim
    · exact (hx hd.2.2).elim
    · exact (hx hn.2.2).elim
  · rintro ⟨rfl,h⟩
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact h
    · exact h

theorem mixed_pair_zero {H : Ordered3Graph Nat} (D : RoleDiary H)
    (a x y : Nat) (ha : 0 < a)
    (h : ¬ (IsLeaf H x ∧ IsLeaf H y)) : ¬ H.edge a x y := by
  intro he
  rcases D.permitted_edge a x y he with hr | hs | ht | hd | hn
  · exact (Nat.ne_of_gt ha) hr.1
  · exact (Nat.ne_of_gt ha) hs.1
  · exact h ht.2
  · exact h hd.2
  · exact h hn.2

/-- Agreement of singleton types is transported even on mixed
objects, as soon as the exact meets of leaves are preserved. -/
theorem diary_one_forward {H K : Ordered3Graph Nat} (D : RoleDiary H)
    (E : RoleDiary K) (f : H.Embedding K)
    (hfix : ∀ i : Nat, i < 3 → f i = i)
    (hone : ∀ x y, IsLeaf H x → IsLeaf H y →
      K.oneMeetLevel (f x) (f y) = f (H.oneMeetLevel x y))
    (i x y : Nat) (hix : i ≤ x) (hiy : i ≤ y)
    (h : H.SameOneTypeBelow i x y) :
    K.SameOneTypeBelow (f i) (f x) (f y) := by
  by_cases hi : i < 3
  · intro a b hab hb
    have hb' : b < i := by simpa only [hfix i hi] using hb
    have hfa := hfix a (hab.trans (hb'.trans hi))
    have hfb := hfix b (hb'.trans hi)
    have e1 := f.edge_iff hab (hb'.trans_le hix)
    have e2 := f.edge_iff hab (hb'.trans_le hiy)
    rw [hfa,hfb] at e1 e2
    exact e1.symm.trans ((h hab hb').trans e2)
  · have hi' : 3 ≤ i := by omega
    have hx := hi'.trans hix
    have hy := hi'.trans hiy
    have hl := sameOne_leaf_iff hi' hix hiy h
    by_cases hxL : IsLeaf H x
    · have hyL := hl.mp hxL
      apply (oneAgreement_iff_le_meet K (f i) (f x) (f y)
        (le_min (f.strictMono.monotone hix) (f.strictMono.monotone hiy))).mpr
      rw [hone x y hxL hyL]
      exact f.strictMono.monotone ((oneAgreement_iff_le_meet H i x y (le_min hix hiy)).mp h)
    · have hyL : ¬ IsLeaf H y := fun hyL => hxL (hl.mpr hyL)
      have hfx : ¬ IsLeaf K (f x) := fun hL => hxL ((leaf_role_iff f hfix hx).mpr hL)
      have hfy : ¬ IsLeaf K (f y) := fun hL => hyL ((leaf_role_iff f hfix hy).mpr hL)
      have h1 := (marker_edge_iff f hfix (a := 0) (b := 1) (by decide) (by decide) hx).symm.trans
        ((h (a := 0) (b := 1) (by decide) (by omega)).trans
          (marker_edge_iff f hfix (a := 0) (b := 1) (by decide) (by decide) hy))
      have h2 := (marker_edge_iff f hfix (a := 0) (b := 2) (by decide) (by decide) hx).symm.trans
        ((h (a := 0) (b := 2) (by decide) (by omega)).trans
          (marker_edge_iff f hfix (a := 0) (b := 2) (by decide) (by decide) hy))
      intro a b hab hb
      rw [nonleaf_incoming E (f x) hfx, nonleaf_incoming E (f y) hfy,h1,h2]

/-- Full pair agreement, including pairs containing markers or splits.
For the mixed case the only possible test is at marker zero. -/
theorem diary_two_forward {H K : Ordered3Graph Nat} (D : RoleDiary H)
    (E : RoleDiary K) (f : H.Embedding K)
    (hfix : ∀ i : Nat, i < 3 → f i = i)
    (hone : ∀ x y, IsLeaf H x → IsLeaf H y →
      K.oneMeetLevel (f x) (f y) = f (H.oneMeetLevel x y))
    (htwo : ∀ x y z w, x < y → z < w →
      IsLeaf H x → IsLeaf H y → IsLeaf H z → IsLeaf H w →
      K.twoMeetLevel (f x) (f y) (f z) (f w) = f (H.twoMeetLevel x y z w))
    (i x y z w : Nat) (hix : i ≤ x) (hxy : x < y)
    (hiz : i ≤ z) (hzw : z < w) (h : H.SameTwoTypeBelow i x y z w) :
    K.SameTwoTypeBelow (f i) (f x) (f y) (f z) (f w) := by
  have hiy := hix.trans hxy.le
  have hiw := hiz.trans hzw.le
  refine ⟨diary_one_forward D E f hfix hone i x z hix hiz h.1,
    diary_one_forward D E f hfix hone i y w hiy hiw h.2.1, ?_⟩
  intro a ha
  by_cases hi : i < 3
  · have ha' : a < i := by simpa only [hfix i hi] using ha
    have e1 := f.edge_iff (ha'.trans_le hix) hxy
    have e2 := f.edge_iff (ha'.trans_le hiz) hzw
    rw [hfix a (ha'.trans hi)] at e1 e2
    exact e1.symm.trans ((h.2.2 ha').trans e2)
  · have hi' : 3 ≤ i := by omega
    have hx := hi'.trans hix
    have hy := hi'.trans hiy
    have hz := hi'.trans hiz
    have hw := hi'.trans hiw
    have hl1 := sameOne_leaf_iff hi' hix hiz h.1
    have hl2 := sameOne_leaf_iff hi' hiy hiw h.2.1
    by_cases hall : IsLeaf H x ∧ IsLeaf H y
    · have hzL := hl1.mp hall.1
      have hwL := hl2.mp hall.2
      have hm := (twoAgreement_iff_le_meet H i x y z w (le_min hix hiz)).mp h
      have ht := (twoAgreement_iff_le_meet K (f i) (f x) (f y) (f z) (f w)
        (le_min (f.strictMono.monotone hix) (f.strictMono.monotone hiz))).mpr
        (by rw [htwo x y z w hxy hzw hall.1 hall.2 hzL hwL]; exact f.strictMono.monotone hm)
      exact ht.2.2 ha
    · have hfx : ¬ (IsLeaf K (f x) ∧ IsLeaf K (f y)) :=
        fun hp => hall ⟨(leaf_role_iff f hfix hx).mpr hp.1,(leaf_role_iff f hfix hy).mpr hp.2⟩
      have hfz : ¬ (IsLeaf K (f z) ∧ IsLeaf K (f w)) := by
        intro hp
        exact hall ⟨hl1.mpr ((leaf_role_iff f hfix hz).mpr hp.1),
          hl2.mpr ((leaf_role_iff f hfix hw).mpr hp.2)⟩
      by_cases ha0 : a = 0
      · subst a
        have e1 := f.edge_iff (show 0 < x by omega) hxy
        have e2 := f.edge_iff (show 0 < z by omega) hzw
        rw [hfix 0 (by decide)] at e1 e2
        exact e1.symm.trans ((h.2.2 (by omega)).trans e2)
      · exact iff_of_false (mixed_pair_zero E a (f x) (f y) (by omega) hfx)
          (mixed_pair_zero E a (f z) (f w) (by omega) hfz)

/-- The full mixed-meet conclusion of lem:leafdata. -/
theorem diary_embedding_of_leaf_meets {H K : Ordered3Graph Nat}
    (D : RoleDiary H) (E : RoleDiary K) (f : H.Embedding K)
    (hfix : ∀ i : Nat, i < 3 → f i = i)
    (hone : ∀ x y, IsLeaf H x → IsLeaf H y →
      K.oneMeetLevel (f x) (f y) = f (H.oneMeetLevel x y))
    (htwo : ∀ x y z w, x < y → z < w →
      IsLeaf H x → IsLeaf H y → IsLeaf H z → IsLeaf H w →
      K.twoMeetLevel (f x) (f y) (f z) (f w) = f (H.twoMeetLevel x y z w)) :
    (∀ x y, K.oneMeetLevel (f x) (f y) = f (H.oneMeetLevel x y)) ∧
    (∀ x y z w, x < y → z < w →
      K.twoMeetLevel (f x) (f y) (f z) (f w) = f (H.twoMeetLevel x y z w)) := by
  exact ⟨oneMeet_of_forward H K f (diary_one_forward D E f hfix hone),
    twoMeet_of_forward H K f (diary_two_forward D E f hfix hone htwo)⟩

/-- Full-meet maps fixing the markers are determined by their leaf
restriction, using the genuinely witnessed support terms. -/
theorem diary_embedding_unique {H K : Ordered3Graph Nat} (D : RoleDiary H)
    (f g : Nat → Nat)
    (hf : ∀ i < 3, f i = i) (hg : ∀ i < 3, g i = i)
    (hfo : ∀ x y, IsLeaf H x → IsLeaf H y →
      f (H.oneMeetLevel x y) = K.oneMeetLevel (f x) (f y))
    (hgo : ∀ x y, IsLeaf H x → IsLeaf H y →
      g (H.oneMeetLevel x y) = K.oneMeetLevel (g x) (g y))
    (hft : ∀ x y z w, x < y → z < w →
      IsLeaf H x → IsLeaf H y → IsLeaf H z → IsLeaf H w →
      f (H.twoMeetLevel x y z w) = K.twoMeetLevel (f x) (f y) (f z) (f w))
    (hgt : ∀ x y z w, x < y → z < w →
      IsLeaf H x → IsLeaf H y → IsLeaf H z → IsLeaf H w →
      g (H.twoMeetLevel x y z w) = K.twoMeetLevel (g x) (g y) (g z) (g w))
    (h : ∀ x, IsLeaf H x → f x = g x) : f = g := by
  funext v
  apply support_map_unique H {x | IsLeaf H x} f g _ (whole_diary_support D v)
  intro t ht hX
  cases t with
  | marker i => exact (hf i i.isLt).trans (hg i i.isLt).symm
  | leaf a => exact h a (hX a (by simp [SupportTerm.leaves]))
  | one a b =>
    have ha := hX a (by simp [SupportTerm.leaves])
    have hb := hX b (by simp [SupportTerm.leaves])
    change f (H.oneMeetLevel a b) = g (H.oneMeetLevel a b)
    rw [hfo a b ha hb,hgo a b ha hb,h a ha,h b hb]
  | two a b c d =>
    have ha := hX a (by simp [SupportTerm.leaves])
    have hb := hX b (by simp [SupportTerm.leaves])
    have hc := hX c (by simp [SupportTerm.leaves])
    have hd := hX d (by simp [SupportTerm.leaves])
    change f (H.twoMeetLevel a b c d) = g (H.twoMeetLevel a b c d)
    rw [hft a b c d ht.1 ht.2 ha hb hc hd,hgt a b c d ht.1 ht.2 ha hb hc hd,
      h a ha,h b hb,h c hc,h d hd]

end ThreeUniformDiaries.DenseMatrix
