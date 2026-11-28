import DenseMatrix.DiaryIncidenceEmbedding
import DenseMatrix.FlipOrientations
import DenseMatrix.TRAlgebra

/-!
# Pulling back an actual pre-embedding

The ambient leaf meets already lie at selected vertices. At a
proper split meet its distinguishing test is itself retained:
marker zero and the selected singleton split, or the selected
pair split. At marker one the sign test is retained. Thus no
new agreement is created by restricting to the image.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

namespace PreembeddingPullback
variable {H K : Ordered3Graph Nat} (D : RoleDiary H) (E : RoleDiary K)
variable (f : Nat → Nat) (P : MarkerOrientation.Preembedding H K f)

include P in
theorem ge_three (i : Nat) : 3 ≤ f i ↔ 3 ≤ i := by
  constructor
  · intro hi
    by_contra hn
    have he := P.markers i (by omega)
    omega
  · intro hi
    have he := P.strictMono (show 2 < i by omega)
    rw [P.markers 2 (by decide)] at he
    omega

include P in
theorem leaf_iff (i : Nat) : IsLeaf (K.pullback f) i ↔ IsLeaf K (f i) := by
  change (3 ≤ i ∧ ¬ K.edge (f 0) (f 1) (f i) ∧ ¬ K.edge (f 0) (f 2) (f i)) ↔ _
  rw [P.markers 0 (by decide),P.markers 1 (by decide),P.markers 2 (by decide)]
  exact ⟨fun h => ⟨(ge_three f P i).mpr h.1,h.2⟩,
    fun h => ⟨(ge_three f P i).mp h.1,h.2⟩⟩

include P in
theorem one_iff (i : Nat) : IsOneSplit (K.pullback f) i ↔ IsOneSplit K (f i) := by
  change (3 ≤ i ∧ K.edge (f 0) (f 1) (f i) ∧ ¬ K.edge (f 0) (f 2) (f i)) ↔ _
  rw [P.markers 0 (by decide),P.markers 1 (by decide),P.markers 2 (by decide)]
  exact ⟨fun h => ⟨(ge_three f P i).mpr h.1,h.2⟩,
    fun h => ⟨(ge_three f P i).mp h.1,h.2⟩⟩

include P in
theorem two_iff (i : Nat) : IsTwoSplit (K.pullback f) i ↔ IsTwoSplit K (f i) := by
  change (3 ≤ i ∧ ¬ K.edge (f 0) (f 1) (f i) ∧ K.edge (f 0) (f 2) (f i)) ↔ _
  rw [P.markers 0 (by decide),P.markers 1 (by decide),P.markers 2 (by decide)]
  exact ⟨fun h => ⟨(ge_three f P i).mpr h.1,h.2⟩,
    fun h => ⟨(ge_three f P i).mp h.1,h.2⟩⟩

include D P in
theorem source_roles :
    (∀ i, IsLeaf H i ↔ IsLeaf (K.pullback f) i) ∧
    (∀ i, IsOneSplit H i ↔ IsOneSplit (K.pullback f) i) ∧
    (∀ i, IsTwoSplit H i ↔ IsTwoSplit (K.pullback f) i) := by
  obtain ⟨hl,ho,ht⟩ := DiaryIncidenceEmbedding.role_iff_of_forward D f
    P.strictMono P.markers P.leaf_role P.one_role P.two_role
  exact ⟨fun i => (hl i).trans (leaf_iff f P i).symm,
    fun i => (ho i).trans (one_iff f P i).symm,
    fun i => (ht i).trans (two_iff f P i).symm⟩

include P in
theorem one_reflect (i x y : Nat)
    (h : K.SameOneTypeBelow (f i) (f x) (f y)) :
    (K.pullback f).SameOneTypeBelow i x y := by
  intro a b hab hb
  exact h (P.strictMono hab) (P.strictMono hb)

include P in
theorem two_reflect (i x y z w : Nat)
    (h : K.SameTwoTypeBelow (f i) (f x) (f y) (f z) (f w)) :
    (K.pullback f).SameTwoTypeBelow i x y z w :=
  ⟨one_reflect f P i x z h.1,one_reflect f P i y w h.2.1,
    fun a ha => h.2.2 (P.strictMono ha)⟩

include D E P in
theorem one_meet (x y : Nat) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    (K.pullback f).oneMeetLevel x y = H.oneMeetLevel x y := by
  by_cases he : x = y
  · subst y
    rw [SplitImages.self_oneMeet,SplitImages.self_oneMeet]
  let m := H.oneMeetLevel x y
  have hm : IsOneSplit H m := D.singleton_meets x y hx hy he
  have hb := SplitImages.one_split_before hm hx hy (show H.oneMeetLevel x y = m from rfl)
  have htarget : K.oneMeetLevel (f x) (f y) = f m := P.one_meet x y hx hy
  have ha : K.SameOneTypeBelow (f m) (f x) (f y) := by
    rw [← htarget]
    exact K.oneMeetLevel_agree _ _
  have hdiff := E.oneSplit_witness_opposite_marker (f m) (f x) (f y)
    (P.one_role m hm) (P.leaf_role x hx) (P.leaf_role y hy)
    (P.strictMono hb.1) (P.strictMono hb.2) htarget
  apply one_first_difference _ m x y (le_min hb.1.le hb.2.le) (one_reflect f P m x y ha)
  intro h
  have hh := h (a := 0) (b := m) (by have h := hm.1; omega) (Nat.lt_succ_self m)
  change (K.edge (f 0) (f m) (f x) ↔ K.edge (f 0) (f m) (f y)) at hh
  rw [P.markers 0 (by decide)] at hh
  exact hdiff hh

include D E P in
theorem two_meet (x y z w : Nat) (hxy : x < y) (hzw : z < w)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) (hw : IsLeaf H w) :
    (K.pullback f).twoMeetLevel x y z w = H.twoMeetLevel x y z w := by
  let m := H.twoMeetLevel x y z w
  have htarget : K.twoMeetLevel (f x) (f y) (f z) (f w) = f m :=
    P.two_meet x y z w hxy hzw hx hy hz hw
  have ht : K.SameTwoTypeBelow (f m) (f x) (f y) (f z) (f w) := by
    rw [← htarget]
    exact K.twoMeetLevel_agree _ _ _ _
  have hs := two_reflect f P m x y z w ht
  have hcap : m ≤ min x z := H.twoMeetLevel_le_min x y z w
  rcases D.pair_meets x y z w hxy hzw hx hy hz hw with he | he | hm
  · have hl := (twoAgreement_iff_le_meet (K.pullback f) m x y z w hcap).mp hs
    have hu := (K.pullback f).twoMeetLevel_le_min x y z w
    change m = min x z at he
    change (K.pullback f).twoMeetLevel x y z w = m
    omega
  · have hm : m = 1 := he
    have hK : K.twoMeetLevel (f x) (f y) (f z) (f w) = 1 := by
      rw [htarget,hm,P.markers 1 (by decide)]
    have hdiff : ¬ (K.edge 1 (f x) (f y) ↔ K.edge 1 (f z) (f w)) := by
      intro h
      have hlx := P.leaf_role x hx
      have hly := P.leaf_role y hy
      have hlz := P.leaf_role z hz
      have hlw := P.leaf_role w hw
      have hlex := (E.leaf_marker_one _ _ (P.strictMono hxy) hlx hly).symm.trans
        (h.trans (E.leaf_marker_one _ _ (P.strictMono hzw) hlz hlw))
      have h3 := (MarkerOrientation.leaf_sameTwoTypeBelow_three_iff_lex E _ _ _ _
        (P.strictMono hxy) (P.strictMono hzw) hlx hly hlz hlw).mpr hlex
      have hbad := (twoAgreement_iff_le_meet K 3 _ _ _ _ (le_min hlx.1 hlz.1)).mp h3
      omega
    apply two_first_difference _ m x y z w hcap hs
    intro h
    have haux : (K.pullback f).SameAuxTypeBelow (m+1) x y z w := h.2.2
    have hh := haux (a := 1) (by omega)
    change (K.edge (f 1) (f x) (f y) ↔ K.edge (f 1) (f z) (f w)) at hh
    rw [P.markers 1 (by decide)] at hh
    exact hdiff hh
  · have hb := SplitImages.two_split_before hm hx hz (show H.twoMeetLevel x y z w = m from rfl)
    have hdiff := FlipPartitions.pair_bits_differ E (f m) (f x) (f y) (f z) (f w)
      (P.two_role m hm) (P.strictMono hb.1) (P.strictMono hb.2) htarget
    apply two_first_difference _ m x y z w hcap hs
    intro h
    have haux : (K.pullback f).SameAuxTypeBelow (m+1) x y z w := h.2.2
    exact hdiff (haux (a := m) (Nat.lt_succ_self m))

include D E P in
theorem lex_marker (x y : Nat) (hxy : x < y) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    LexEarlier (K.pullback f) x y ↔ (K.pullback f).edge 0 (H.oneMeetLevel x y) y := by
  let m := H.oneMeetLevel x y
  have hm : IsOneSplit H m := D.singleton_meets x y hx hy (ne_of_lt hxy)
  have hb := SplitImages.one_split_before hm hx hy (show H.oneMeetLevel x y = m from rfl)
  have htarget : K.oneMeetLevel (f x) (f y) = f m := P.one_meet x y hx hy
  have hdiff := E.oneSplit_witness_opposite_marker (f m) (f x) (f y)
    (P.one_role m hm) (P.leaf_role x hx) (P.leaf_role y hy)
    (P.strictMono hb.1) (P.strictMono hb.2) htarget
  have hp : ¬ ((K.pullback f).edge 0 m x ↔ (K.pullback f).edge 0 m y) := by
    intro h
    change (K.edge (f 0) (f m) (f x) ↔ K.edge (f 0) (f m) (f y)) at h
    rw [P.markers 0 (by decide)] at h
    exact hdiff h
  have hz : (K.pullback f).twoMeetLevel m x m y = 0 := by
    apply two_first_difference _ 0 m x m y (Nat.zero_le _)
    · exact ⟨fun _ _ _ h => (Nat.not_lt_zero _ h).elim,
        fun _ _ _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    · intro h
      have haux : (K.pullback f).SameAuxTypeBelow 1 m x m y := h.2.2
      exact hp (haux (a := 0) (by decide))
  have hone : (K.pullback f).oneMeetLevel x y = m := one_meet D E f P x y hx hy
  unfold LexEarlier
  rw [hone]
  change (x < y ∧ m = x) ∨ (m < min x y ∧
    (K.pullback f).edge ((K.pullback f).twoMeetLevel m x m y) m y) ↔ _
  rw [hz]
  change ((x < y ∧ m = x) ∨ (m < min x y ∧ (K.pullback f).edge 0 m y)) ↔
    (K.pullback f).edge 0 m y
  simp [ne_of_lt hb.1,lt_min hb.1 hb.2]

include E P in
theorem permitted (x y z : Nat) (h : (K.pullback f).edge x y z) :
    PermittedDiaryEdge (K.pullback f) x y z := by
  have mark (i j : Nat) (hj : j < 3) (he : f i = j) : i = j :=
    P.strictMono.injective (he.trans (P.markers j hj).symm)
  rcases E.permitted_edge (f x) (f y) (f z) h with hr | ho | ht | hs | hn
  · have h0 := mark x 0 (by decide) hr.1
    have hb : y=1 ∨ y=2 := hr.2.1.elim
      (fun h => Or.inl (mark y 1 (by decide) h)) (fun h => Or.inr (mark y 2 (by decide) h))
    exact Or.inl ⟨h0,hb,(ge_three f P z).mp hr.2.2⟩
  · exact Or.inr (Or.inl ⟨mark x 0 (by decide) ho.1,(one_iff f P y).mpr ho.2.1,
      (leaf_iff f P z).mpr ho.2.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(two_iff f P x).mpr ht.1,
      (leaf_iff f P y).mpr ht.2.1,(leaf_iff f P z).mpr ht.2.2⟩))
  · have ha : x=1 ∨ x=2 := hs.1.elim
      (fun h => Or.inl (mark x 1 (by decide) h)) (fun h => Or.inr (mark x 2 (by decide) h))
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha,(leaf_iff f P y).mpr hs.2.1,
      (leaf_iff f P z).mpr hs.2.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(leaf_iff f P x).mpr hn.1,
      (leaf_iff f P y).mpr hn.2.1,(leaf_iff f P z).mpr hn.2.2⟩)))

include D E P in
theorem roleDiary : RoleDiary (K.pullback f) := by
  let G := K.pullback f
  obtain ⟨hl,ho,ht⟩ := source_roles D f P
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,permitted E f P,?_,?_⟩
  · intro i hi
    rcases D.role_valid i hi with h | h | h
    · exact Or.inl ((hl i).mp h)
    · exact Or.inr (Or.inl ((ho i).mp h))
    · exact Or.inr (Or.inr ((ht i).mp h))
  · intro m x y hm hx hy he hf
    have h1 : K.edge 0 (f m) (f x) := by
      change K.edge (f 0) (f m) (f x) at he
      rw [P.markers 0 (by decide)] at he
      exact he
    have h2 : K.edge 0 (f m) (f y) := by
      change K.edge (f 0) (f m) (f y) at hf
      rw [P.markers 0 (by decide)] at hf
      exact hf
    exact one_reflect f P m x y (E.one_split_coherent _ _ _
      ((one_iff f P m).mp hm) ((leaf_iff f P x).mp hx) ((leaf_iff f P y).mp hy) h1 h2)
  · intro m hm
    obtain ⟨x,y,hx,hy,hmx,hmy,he⟩ := D.one_split_witness m ((ho m).mpr hm)
    exact ⟨x,y,(hl x).mp hx,(hl y).mp hy,hmx,hmy,(one_meet D E f P x y hx hy).trans he⟩
  · intro m x y z w hm hxy hzw hx hy hz hw he hf
    exact two_reflect f P m x y z w (E.two_split_coherent _ _ _ _ _
      ((two_iff f P m).mp hm) (P.strictMono hxy) (P.strictMono hzw)
      ((leaf_iff f P x).mp hx) ((leaf_iff f P y).mp hy)
      ((leaf_iff f P z).mp hz) ((leaf_iff f P w).mp hw) he hf)
  · intro m hm
    obtain ⟨x,y,z,w,hxy,hzw,hx,hy,hz,hw,hmx,hmz,he⟩ := D.two_split_witness m ((ht m).mpr hm)
    exact ⟨x,y,z,w,hxy,hzw,(hl x).mp hx,(hl y).mp hy,(hl z).mp hz,(hl w).mp hw,
      hmx,hmz,(two_meet D E f P x y z w hxy hzw hx hy hz hw).trans he⟩
  · intro x y hxy hx hy
    have hx' := (hl x).mpr hx
    have hy' := (hl y).mpr hy
    let m := H.oneMeetLevel x y
    have hm : IsOneSplit H m := D.singleton_meets x y hx' hy' (ne_of_lt hxy)
    have hb := SplitImages.one_split_before hm hx' hy' (show H.oneMeetLevel x y = m from rfl)
    have hlex := E.lexEarlier_iff_right_split_marker (f m) (f x) (f y)
      (P.one_role m hm) (P.leaf_role x hx') (P.leaf_role y hy')
      (P.strictMono hxy) (P.strictMono hb.1) (P.one_meet x y hx' hy')
    have he := (E.leaf_marker_one _ _ (P.strictMono hxy) (P.leaf_role x hx') (P.leaf_role y hy')).trans hlex
    have hs := lex_marker D E f P x y hxy hx' hy'
    change LexEarlier G x y ↔ K.edge (f 0) (f m) (f y) at hs
    change K.edge (f 1) (f x) (f y) ↔ LexEarlier G x y
    rw [P.markers 0 (by decide)] at hs
    rw [P.markers 1 (by decide)]
    exact he.trans hs.symm
  · intro x y hxy hx hy
    have hx' := (hl x).mpr hx
    have hy' := (hl y).mpr hy
    let m := H.oneMeetLevel x y
    have hm : IsOneSplit H m := D.singleton_meets x y hx' hy' (ne_of_lt hxy)
    have hb := SplitImages.one_split_before hm hx' hy' (show H.oneMeetLevel x y = m from rfl)
    have hlex := E.lexEarlier_iff_right_split_marker (f m) (f x) (f y)
      (P.one_role m hm) (P.leaf_role x hx') (P.leaf_role y hy')
      (P.strictMono hxy) (P.strictMono hb.1) (P.one_meet x y hx' hy')
    have he := (E.leaf_marker_two _ _ (P.strictMono hxy) (P.leaf_role x hx') (P.leaf_role y hy')).trans (not_congr hlex)
    have hs := lex_marker D E f P x y hxy hx' hy'
    change LexEarlier G x y ↔ K.edge (f 0) (f m) (f y) at hs
    change K.edge (f 2) (f x) (f y) ↔ ¬ LexEarlier G x y
    rw [P.markers 0 (by decide)] at hs
    rw [P.markers 2 (by decide)]
    exact he.trans (not_congr hs).symm
  · intro x y z he
    have h := E.edge_ordered (f x) (f y) (f z) he
    exact ⟨P.strictMono.lt_iff_lt.mp h.1,P.strictMono.lt_iff_lt.mp h.2⟩
  · intro x y hx hy hn
    have hx' := (hl x).mpr hx
    have hy' := (hl y).mpr hy
    rw [one_meet D E f P x y hx' hy']
    exact (ho _).mp (D.singleton_meets x y hx' hy' hn)
  · intro x y z w hxy hzw hx hy hz hw
    have hx' := (hl x).mpr hx
    have hy' := (hl y).mpr hy
    have hz' := (hl z).mpr hz
    have hw' := (hl w).mpr hw
    rw [two_meet D E f P x y z w hxy hzw hx' hy' hz' hw']
    rcases D.pair_meets x y z w hxy hzw hx' hy' hz' hw' with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((ht _).mp h))

include D E P in
theorem is_flip : FlipPartitions.Flip H (K.pullback f) := by
  obtain ⟨hl,ho,ht⟩ := source_roles D f P
  exact ⟨roleDiary D E f P,⟨strictMono_id,fun _ _ => rfl,
    fun i => (hl i).mp,fun i => (ho i).mp,fun i => (ht i).mp,
    P.leaf_edge,one_meet D E f P,two_meet D E f P⟩⟩

include D E P in
theorem exactTR : ExactTR (K.pullback f) K 3 f := by
  let emb : (K.pullback f).Embedding K := ⟨f,P.strictMono,by intro x y z hxy hyz; rfl⟩
  obtain ⟨hl,_,_⟩ := source_roles D f P
  have hone (x y : Nat) (hx : IsLeaf (K.pullback f) x) (hy : IsLeaf (K.pullback f) y) :
      K.oneMeetLevel (f x) (f y) = f ((K.pullback f).oneMeetLevel x y) := by
    rw [one_meet D E f P x y ((hl x).mpr hx) ((hl y).mpr hy)]
    exact P.one_meet x y ((hl x).mpr hx) ((hl y).mpr hy)
  have htwo (x y z w : Nat) (hxy : x < y) (hzw : z < w)
      (hx : IsLeaf (K.pullback f) x) (hy : IsLeaf (K.pullback f) y)
      (hz : IsLeaf (K.pullback f) z) (hw : IsLeaf (K.pullback f) w) :
      K.twoMeetLevel (f x) (f y) (f z) (f w) = f ((K.pullback f).twoMeetLevel x y z w) := by
    rw [two_meet D E f P x y z w hxy hzw ((hl x).mpr hx) ((hl y).mpr hy) ((hl z).mpr hz) ((hl w).mpr hw)]
    exact P.two_meet x y z w hxy hzw ((hl x).mpr hx) ((hl y).mpr hy) ((hl z).mpr hz) ((hl w).mpr hw)
  obtain ⟨h1,h2⟩ := diary_embedding_of_leaf_meets (roleDiary D E f P) E emb P.markers hone htwo
  exact ⟨P.strictMono,P.markers,fun _ _ _ _ _ => Iff.rfl,h1,h2⟩

end PreembeddingPullback
end ThreeUniformDiaries.DenseMatrix
