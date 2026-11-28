import DenseMatrix.CountableSupportCore
import DenseMatrix.CountableUnavoidability
import DenseMatrix.FiniteSupportShapes

/-! Full countable support closure, including both split witnesses.
Together with the already checked finite extraction this proves the
exact leaf-reduct existence theorem from the new universal block
diary, rather than merely ordinary universality of its leaf reduct. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority
namespace CountableSupport

theorem one_witness_in {K : Ordered3Graph Nat} (D : RoleDiary K) (X : Set Nat)
    (hX : ∀ x ∈ X, IsLeaf K x) (m : Nat)
    (hm : IsOneSplit K m) (hs : m ∈ leafSupport K X) :
    ∃ a b : Nat, a ∈ X ∧ b ∈ X ∧ K.oneMeetLevel a b = m := by
  obtain ⟨t,ht,hL,he⟩ := hs
  cases t with
  | marker i =>
    change i.val = m at he
    have hi := i.isLt
    have h := hm.1
    omega
  | leaf a =>
    change a = m at he
    have h := hX a (hL a (by simp [SupportTerm.leaves]))
    rw [he] at h
    exact (h.2.1 hm.2.1).elim
  | one a b =>
    exact ⟨a,b,hL a (by simp [SupportTerm.leaves]),hL b (by simp [SupportTerm.leaves]),he⟩
  | two a b c d =>
    have ha := hX a (hL a (by simp [SupportTerm.leaves]))
    have hb := hX b (hL b (by simp [SupportTerm.leaves]))
    have hc := hX c (hL c (by simp [SupportTerm.leaves]))
    have hd := hX d (hL d (by simp [SupportTerm.leaves]))
    change K.twoMeetLevel a b c d = m at he
    rcases D.pair_meets a b c d ht.1 ht.2 ha hb hc hd with h | h | h
    · have hh := he.symm.trans h
      rcases le_total a c with hac | hca
      · rw [min_eq_left hac] at hh
        rw [← hh] at ha
        exact (ha.2.1 hm.2.1).elim
      · rw [min_eq_right hca] at hh
        rw [← hh] at hc
        exact (hc.2.1 hm.2.1).elim
    · have hh := he.symm.trans h
      have h3 := hm.1
      omega
    · rw [he] at h
      exact (h.2.1 hm.2.1).elim

theorem two_witness_in {K : Ordered3Graph Nat} (D : RoleDiary K) (X : Set Nat)
    (hX : ∀ x ∈ X, IsLeaf K x) (m : Nat)
    (hm : IsTwoSplit K m) (hs : m ∈ leafSupport K X) :
    ∃ a b c d : Nat, a < b ∧ c < d ∧
      a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ d ∈ X ∧ K.twoMeetLevel a b c d = m := by
  obtain ⟨t,ht,hL,he⟩ := hs
  cases t with
  | marker i =>
    change i.val = m at he
    have hi := i.isLt
    have h := hm.1
    omega
  | leaf a =>
    change a = m at he
    have h := hX a (hL a (by simp [SupportTerm.leaves]))
    rw [he] at h
    exact (h.2.2 hm.2.2).elim
  | one a b =>
    have ha := hX a (hL a (by simp [SupportTerm.leaves]))
    have hb := hX b (hL b (by simp [SupportTerm.leaves]))
    change K.oneMeetLevel a b = m at he
    by_cases hab : a = b
    · subst b
      rw [SplitImages.self_oneMeet] at he
      rw [he] at ha
      exact (ha.2.2 hm.2.2).elim
    · have h := D.singleton_meets a b ha hb hab
      rw [he] at h
      exact (hm.2.1 h.2.1).elim
  | two a b c d =>
    exact ⟨a,b,c,d,ht.1,ht.2,hL a (by simp [SupportTerm.leaves]),
      hL b (by simp [SupportTerm.leaves]),hL c (by simp [SupportTerm.leaves]),
      hL d (by simp [SupportTerm.leaves]),he⟩

variable {K : Ordered3Graph Nat} {X : Set Nat} {f : Nat → Nat}
variable (P : Enumeration K X f) (D : RoleDiary K) (hX : ∀ x ∈ X, IsLeaf K x)

include P D hX in
theorem leaf_preimage (x : Nat) (hx : x ∈ X) :
    ∃ a : Nat, IsLeaf (K.pullback f) a ∧ f a = x := by
  have hm := leaf_mem K X x hx
  rw [← P.image] at hm
  obtain ⟨a,ha⟩ := hm
  exact ⟨a,(image_leaf_iff P D hX a).mpr (by rwa [ha]),ha⟩

include P D hX in
theorem one_witness_pullback (m : Nat) (hm : IsOneSplit (K.pullback f) m) :
    ∃ a b : Nat, IsLeaf (K.pullback f) a ∧ IsLeaf (K.pullback f) b ∧
      m < a ∧ m < b ∧ (K.pullback f).oneMeetLevel a b = m := by
  have hm' := (one_iff P m).mp hm
  have hmS : f m ∈ leafSupport K X := by rw [← P.image]; exact ⟨m,rfl⟩
  obtain ⟨a,b,ha,hb,he⟩ := one_witness_in D X hX _ hm' hmS
  obtain ⟨u,hu,rfl⟩ := leaf_preimage P D hX a ha
  obtain ⟨v,hv,rfl⟩ := leaf_preimage P D hX b hb
  have hbefore := SplitImages.one_split_before hm' ((leaf_iff P u).mp hu) ((leaf_iff P v).mp hv) he
  exact ⟨u,v,hu,hv,P.mono.lt_iff_lt.mp hbefore.1,P.mono.lt_iff_lt.mp hbefore.2,
    P.mono.injective ((exact_one P D hX u v hu hv).symm.trans he)⟩

include P D hX in
theorem two_witness_pullback (m : Nat) (hm : IsTwoSplit (K.pullback f) m) :
    ∃ a b c d : Nat, a < b ∧ c < d ∧
      IsLeaf (K.pullback f) a ∧ IsLeaf (K.pullback f) b ∧
      IsLeaf (K.pullback f) c ∧ IsLeaf (K.pullback f) d ∧
      m < a ∧ m < c ∧ (K.pullback f).twoMeetLevel a b c d = m := by
  have hm' := (two_iff P m).mp hm
  have hmS : f m ∈ leafSupport K X := by rw [← P.image]; exact ⟨m,rfl⟩
  obtain ⟨a,b,c,d,hab,hcd,ha,hb,hc,hd,he⟩ := two_witness_in D X hX _ hm' hmS
  obtain ⟨u,hu,rfl⟩ := leaf_preimage P D hX a ha
  obtain ⟨v,hv,rfl⟩ := leaf_preimage P D hX b hb
  obtain ⟨w,hw,rfl⟩ := leaf_preimage P D hX c hc
  obtain ⟨z,hz,rfl⟩ := leaf_preimage P D hX d hd
  have huv := P.mono.lt_iff_lt.mp hab
  have hwz := P.mono.lt_iff_lt.mp hcd
  have hbefore := SplitImages.two_split_before hm' ((leaf_iff P u).mp hu) ((leaf_iff P w).mp hw) he
  exact ⟨u,v,w,z,huv,hwz,hu,hv,hw,hz,P.mono.lt_iff_lt.mp hbefore.1,P.mono.lt_iff_lt.mp hbefore.2,
    P.mono.injective ((exact_two P D hX u v w z huv hwz hu hv hw hz).symm.trans he)⟩

include P D hX in
theorem lex_pullback (a b : Nat) (hab : a < b)
    (ha : IsLeaf (K.pullback f) a) (hb : IsLeaf (K.pullback f) b) :
    LexEarlier (K.pullback f) a b ↔ LexEarlier K (f a) (f b) := by
  let G := K.pullback f
  let m := G.oneMeetLevel a b
  have ha' := (leaf_iff P a).mp ha
  have hb' := (leaf_iff P b).mp hb
  have hm := exact_one P D hX a b ha hb
  have hsplit := D.singleton_meets (f a) (f b) ha' hb' (ne_of_lt (P.mono hab))
  rw [hm] at hsplit
  have hbefore := SplitImages.one_split_before hsplit ha' hb' hm
  have hma : m < a := P.mono.lt_iff_lt.mp hbefore.1
  have hmb : m < b := P.mono.lt_iff_lt.mp hbefore.2
  have hdiff := D.oneSplit_witness_opposite_marker (f m) (f a) (f b) hsplit ha' hb'
    hbefore.1 hbefore.2 hm
  have hzero : G.twoMeetLevel m a m b = 0 := by
    apply two_first_difference _ 0 m a m b (Nat.zero_le _)
    · refine ⟨?_,?_,?_⟩
      · intro u v huv hv; omega
      · intro u v huv hv; omega
      · intro u hu; omega
    · intro h
      have haux : G.SameAuxTypeBelow 1 m a m b := h.2.2
      have hh := haux (a := 0) (by decide)
      change (K.edge (f 0) (f m) (f a) ↔ K.edge (f 0) (f m) (f b)) at hh
      rw [P.markers 0 (by decide)] at hh
      exact hdiff hh
  have hlex : LexEarlier G a b ↔ G.edge 0 m b := by
    unfold LexEarlier
    change ((a < b ∧ m = a) ∨ (m < min a b ∧ G.edge (G.twoMeetLevel m a m b) m b)) ↔ _
    rw [hzero]
    constructor
    · rintro (⟨_,he⟩ | ⟨_,he⟩)
      · exact (ne_of_lt hma he).elim
      · exact he
    · intro he
      exact Or.inr ⟨lt_min hma hmb,he⟩
  have hlex' := D.lexEarlier_iff_right_split_marker (f m) (f a) (f b) hsplit ha' hb'
    (P.mono hab) hbefore.1 hm
  have hE : G.edge 0 m b ↔ K.edge 0 (f m) (f b) := by
    change K.edge (f 0) (f m) (f b) ↔ _
    rw [P.markers 0 (by decide)]
  exact hlex.trans (hE.trans hlex'.symm)

include P D in
theorem permitted_pullback (x y z : Nat) (he : (K.pullback f).edge x y z) :
    PermittedDiaryEdge (K.pullback f) x y z := by
  have mark (i j : Nat) (hj : j < 3) (hh : f i = j) : i = j :=
    P.mono.injective (hh.trans (P.markers j hj).symm)
  rcases D.permitted_edge (f x) (f y) (f z) he with hr | ho | ht | hs | hn
  · have hx := mark x 0 (by decide) hr.1
    have hy : y = 1 ∨ y = 2 := hr.2.1.elim
      (fun h => Or.inl (mark y 1 (by decide) h)) (fun h => Or.inr (mark y 2 (by decide) h))
    exact Or.inl ⟨hx,hy,(ge_three P z).mp hr.2.2⟩
  · exact Or.inr (Or.inl ⟨mark x 0 (by decide) ho.1,(one_iff P y).mpr ho.2.1,
      (leaf_iff P z).mpr ho.2.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(two_iff P x).mpr ht.1,(leaf_iff P y).mpr ht.2.1,
      (leaf_iff P z).mpr ht.2.2⟩))
  · have hx : x = 1 ∨ x = 2 := hs.1.elim
      (fun h => Or.inl (mark x 1 (by decide) h)) (fun h => Or.inr (mark x 2 (by decide) h))
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,(leaf_iff P y).mpr hs.2.1,
      (leaf_iff P z).mpr hs.2.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(leaf_iff P x).mpr hn.1,
      (leaf_iff P y).mpr hn.2.1,(leaf_iff P z).mpr hn.2.2⟩)))

include P D hX in
theorem roleDiary : RoleDiary (K.pullback f) := by
  let G := K.pullback f
  refine ⟨?_,?_,one_witness_pullback P D hX,?_,two_witness_pullback P D hX,?_,?_,?_,
    permitted_pullback P D,?_,?_⟩
  · intro i hi
    rcases D.role_valid (f i) ((ge_three P i).mpr hi) with h | h | h
    · exact Or.inl ((leaf_iff P i).mpr h)
    · exact Or.inr (Or.inl ((one_iff P i).mpr h))
    · exact Or.inr (Or.inr ((two_iff P i).mpr h))
  · intro m a b hm ha hb he hf
    change K.edge (f 0) (f m) (f a) at he
    change K.edge (f 0) (f m) (f b) at hf
    rw [P.markers 0 (by decide)] at he hf
    exact one_reflect P m a b (D.one_split_coherent _ _ _ ((one_iff P m).mp hm)
      ((leaf_iff P a).mp ha) ((leaf_iff P b).mp hb) he hf)
  · intro m a b c d hm hab hcd ha hb hc hd he hf
    exact two_reflect P m a b c d (D.two_split_coherent _ _ _ _ _ ((two_iff P m).mp hm)
      (P.mono hab) (P.mono hcd) ((leaf_iff P a).mp ha) ((leaf_iff P b).mp hb)
      ((leaf_iff P c).mp hc) ((leaf_iff P d).mp hd) he hf)
  · intro a b hab ha hb
    change K.edge (f 1) (f a) (f b) ↔ LexEarlier G a b
    rw [P.markers 1 (by decide)]
    exact (D.leaf_marker_one _ _ (P.mono hab) ((leaf_iff P a).mp ha) ((leaf_iff P b).mp hb)).trans
      (lex_pullback P D hX a b hab ha hb).symm
  · intro a b hab ha hb
    change K.edge (f 2) (f a) (f b) ↔ ¬ LexEarlier G a b
    rw [P.markers 2 (by decide)]
    exact (D.leaf_marker_two _ _ (P.mono hab) ((leaf_iff P a).mp ha) ((leaf_iff P b).mp hb)).trans
      (not_congr (lex_pullback P D hX a b hab ha hb)).symm
  · intro a b c he
    have hh := D.edge_ordered _ _ _ he
    exact ⟨P.mono.lt_iff_lt.mp hh.1,P.mono.lt_iff_lt.mp hh.2⟩
  · intro a b ha hb hne
    apply (one_iff P _).mpr
    rw [← exact_one P D hX a b ha hb]
    exact D.singleton_meets _ _ ((leaf_iff P a).mp ha) ((leaf_iff P b).mp hb)
      (fun h => hne (P.mono.injective h))
  · intro a b c d hab hcd ha hb hc hd
    have hm := exact_two P D hX a b c d hab hcd ha hb hc hd
    rcases D.pair_meets _ _ _ _ (P.mono hab) (P.mono hcd)
      ((leaf_iff P a).mp ha) ((leaf_iff P b).mp hb) ((leaf_iff P c).mp hc) ((leaf_iff P d).mp hd)
      with h | h | h
    · apply Or.inl
      apply P.mono.injective
      rw [← hm,h]
      rcases le_total a c with hac | hca
      · rw [min_eq_left hac,min_eq_left (P.mono.monotone hac)]
      · rw [min_eq_right hca,min_eq_right (P.mono.monotone hca)]
    · exact Or.inr (Or.inl (P.mono.injective (hm.symm.trans (h.trans (P.markers 1 (by decide)).symm))))
    · apply Or.inr
      apply Or.inr
      apply (two_iff P _).mpr
      rwa [hm] at h

include P D hX in
theorem exactTR : ExactTR (K.pullback f) K 3 f := by
  let emb : (K.pullback f).Embedding K := ⟨f,P.mono,by intro a b c hab hbc; rfl⟩
  obtain ⟨h1,h2⟩ := diary_embedding_of_leaf_meets (roleDiary P D hX) D emb
    P.markers (exact_one P D hX) (exact_two P D hX)
  exact ⟨P.mono,P.markers,fun _ _ _ _ _ => Iff.rfl,h1,h2⟩

/-- The precise countable part of the leaf-support lemma. -/
theorem countable_support {K : Ordered3Graph Nat} (D : RoleDiary K) (X : Set Nat)
    (hX : ∀ x ∈ X, IsLeaf K x) (hinf : X.Infinite) :
    ∃ f : Nat → Nat, RoleDiary (K.pullback f) ∧ ExactTR (K.pullback f) K 3 f ∧
      Set.range f = leafSupport K X ∧ (∀ i, IsLeaf (K.pullback f) i ↔ f i ∈ X) := by
  obtain ⟨f,P⟩ := exists_enumeration K X hinf
  exact ⟨f,roleDiary P D hX,exactTR P D hX,P.image,image_leaf_iff P D hX⟩

/-- Exact countable leaf-reduct existence, now by the new block
construction followed by countable support extraction. -/
theorem exists_countable_diary (H : Ordered3Graph Nat) :
    ∃ G : Ordered3Graph Nat, RoleDiary G ∧ ∃ e : H.Embedding G,
      (∀ i, IsLeaf G (e i)) ∧ (∀ v, IsLeaf G v → ∃ i, e i = v) := by
  classical
  obtain ⟨e,he⟩ := BlockLabels.universalLeaf_embedding H
  let X : Set Nat := Set.range e.toFun
  have hX : ∀ x ∈ X, IsLeaf BlockLabels.blockGraph x := by
    rintro _ ⟨i,rfl⟩
    exact he i
  have hi : X.Infinite := Set.infinite_range_of_injective e.strictMono.injective
  obtain ⟨f,D,hf,hr,hl⟩ := countable_support BlockLabels.blockDiary X hX hi
  have hex (i : Nat) : ∃ j, f j = e i := by
    have hm := leaf_mem BlockLabels.blockGraph X (e i) ⟨i,rfl⟩
    rw [← hr] at hm
    exact hm
  let a : Nat → Nat := fun i => Classical.choose (hex i)
  have ha (i : Nat) : f (a i) = e i := Classical.choose_spec (hex i)
  have ham : StrictMono a := by
    intro i j hij
    apply hf.1.lt_iff_lt.mp
    rw [ha,ha]
    exact e.strictMono hij
  let E : H.Embedding (BlockLabels.blockGraph.pullback f) :=
    ⟨a,ham,by
      intro i j k hij hjk
      change H.edge i j k ↔ BlockLabels.blockGraph.edge (f (a i)) (f (a j)) (f (a k))
      rw [ha,ha,ha]
      exact e.edge_iff hij hjk⟩
  refine ⟨_,D,E,?_,?_⟩
  · intro i
    apply (hl (a i)).mpr
    rw [ha]
    exact ⟨i,rfl⟩
  · intro v hv
    obtain ⟨i,hi⟩ := (hl v).mp hv
    exact ⟨i,hf.1.injective ((ha i).trans hi)⟩

end CountableSupport
end ThreeUniformDiaries.DenseMatrix
