import DenseMatrix.FiniteLocalSupport
import ThreeUniformDiaries.DiaryFiniteLeafMeetOnlySelectedLeaves
import DenseMatrix.PreembeddingPullback
import Mathlib.Data.Nat.Nth

/-! Leaf-support closure for arbitrary infinite selected leaf sets.
The ambient graph is a genuine diary; the increasing enumeration
of the term-generated support is an induced diary and is exact TR.
The countable argument is independent of a choice of finite
approximations and preserves the actual numerical meets. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority
namespace CountableSupport

theorem marker_mem (K : Ordered3Graph Nat) (X : Set Nat) (i : Nat) (hi : i < 3) :
    i ∈ leafSupport K X := by
  refine ⟨.marker ⟨i,hi⟩,trivial,?_,rfl⟩
  simp [SupportTerm.leaves]

theorem leaf_mem (K : Ordered3Graph Nat) (X : Set Nat) (x : Nat) (hx : x ∈ X) :
    x ∈ leafSupport K X := by
  refine ⟨.leaf x,trivial,?_,rfl⟩
  intro a ha
  have h : a = x := by simpa [SupportTerm.leaves] using ha
  simpa [h] using hx

theorem finset_support_iff (K : Ordered3Graph Nat) (L : Finset Nat) (v : Nat) :
    v ∈ leafSupport K (↑L : Set Nat) ↔ v ∈ finiteLeafMeetSupport K L := by
  constructor
  · rintro ⟨t,ht,hL,he⟩
    rw [← he]
    exact FiniteLocalSupport.eval_mem K L t ⟨ht,hL⟩
  · intro hv
    obtain ⟨t,ht,he⟩ := FiniteLocalSupport.exists_term K L v hv
    exact ⟨t,ht.1,ht.2,he⟩

theorem leaf_mem_iff {K : Ordered3Graph Nat} (D : RoleDiary K)
    (X : Set Nat) (hX : ∀ x ∈ X, IsLeaf K x) (v : Nat) (hv : IsLeaf K v) :
    v ∈ leafSupport K X ↔ v ∈ X := by
  constructor
  · intro hs
    obtain ⟨Y,_,hY,hvY⟩ := support_finite_witness K X hs
    have h := (finset_support_iff K Y v).mp hvY
    exact hY (finiteLeafMeetSupport_leaf_mem_L D (fun u hu => hX u (hY hu)) h hv)
  · exact leaf_mem K X v

theorem one_mem (K : Ordered3Graph Nat) (X : Set Nat) {a b : Nat}
    (ha : a ∈ X) (hb : b ∈ X) : K.oneMeetLevel a b ∈ leafSupport K X := by
  refine ⟨.one a b,trivial,?_,rfl⟩
  intro x hx
  simp [SupportTerm.leaves] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

theorem two_mem (K : Ordered3Graph Nat) (X : Set Nat) {a b c d : Nat}
    (hab : a < b) (hcd : c < d) (ha : a ∈ X) (hb : b ∈ X)
    (hc : c ∈ X) (hd : d ∈ X) :
    K.twoMeetLevel a b c d ∈ leafSupport K X := by
  refine ⟨.two a b c d,⟨hab,hcd⟩,?_,rfl⟩
  intro x hx
  simp [SupportTerm.leaves] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd

structure Enumeration (K : Ordered3Graph Nat) (X : Set Nat) (f : Nat → Nat) : Prop where
  mono : StrictMono f
  markers : ∀ i < 3, f i = i
  image : Set.range f = leafSupport K X

theorem exists_enumeration (K : Ordered3Graph Nat) (X : Set Nat) (hX : X.Infinite) :
    ∃ f : Nat → Nat, Enumeration K X f := by
  have hS : (leafSupport K X).Infinite := hX.mono (fun x hx => leaf_mem K X x hx)
  let f := Nat.nth (fun x => x ∈ leafSupport K X)
  have hm : StrictMono f := Nat.nth_strictMono hS
  have hr : Set.range f = leafSupport K X := Nat.range_nth_of_infinite hS
  refine ⟨f,hm,?_,hr⟩
  intro i hi
  have hfi : f i = i := by
    have h0 : f 0 = 0 := by
      have h := marker_mem K X 0 (by decide)
      rw [← hr] at h
      obtain ⟨k,hk⟩ := h
      have hle := hm.monotone (Nat.zero_le k)
      omega
    have h1 : f 1 = 1 := by
      have h := marker_mem K X 1 (by decide)
      rw [← hr] at h
      obtain ⟨k,hk⟩ := h
      have hle := hm.id_le k
      change k ≤ f k at hle
      rw [hk] at hle
      have he : k = 1 := by
        by_contra hn
        have hk0 : k = 0 := by omega
        rw [hk0,h0] at hk
        omega
      simpa [he] using hk
    have h2 : f 2 = 2 := by
      have h := marker_mem K X 2 (by decide)
      rw [← hr] at h
      obtain ⟨k,hk⟩ := h
      have hle := hm.id_le k
      change k ≤ f k at hle
      rw [hk] at hle
      have he : k = 2 := by
        by_contra hn
        have hk' : k = 0 ∨ k = 1 := by omega
        rcases hk' with rfl | rfl
        · rw [h0] at hk
          omega
        · rw [h1] at hk
          omega
      simpa [he] using hk
    have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases he with rfl | rfl | rfl <;> assumption
  exact hfi

variable {K : Ordered3Graph Nat} {X : Set Nat} {f : Nat → Nat}
variable (P : Enumeration K X f)

include P in
theorem ge_three (i : Nat) : 3 ≤ f i ↔ 3 ≤ i := by
  constructor
  · intro h
    by_contra hn
    have h' := P.markers i (by omega)
    omega
  · intro h
    have h' := P.mono (show 2 < i by omega)
    rw [P.markers 2 (by decide)] at h'
    omega

include P in
theorem leaf_iff (i : Nat) : IsLeaf (K.pullback f) i ↔ IsLeaf K (f i) := by
  change (3 ≤ i ∧ ¬ K.edge (f 0) (f 1) (f i) ∧ ¬ K.edge (f 0) (f 2) (f i)) ↔ _
  rw [P.markers 0 (by decide),P.markers 1 (by decide),P.markers 2 (by decide)]
  exact and_congr (ge_three P i).symm Iff.rfl

include P in
theorem one_iff (i : Nat) : IsOneSplit (K.pullback f) i ↔ IsOneSplit K (f i) := by
  change (3 ≤ i ∧ K.edge (f 0) (f 1) (f i) ∧ ¬ K.edge (f 0) (f 2) (f i)) ↔ _
  rw [P.markers 0 (by decide),P.markers 1 (by decide),P.markers 2 (by decide)]
  exact and_congr (ge_three P i).symm Iff.rfl

include P in
theorem two_iff (i : Nat) : IsTwoSplit (K.pullback f) i ↔ IsTwoSplit K (f i) := by
  change (3 ≤ i ∧ ¬ K.edge (f 0) (f 1) (f i) ∧ K.edge (f 0) (f 2) (f i)) ↔ _
  rw [P.markers 0 (by decide),P.markers 1 (by decide),P.markers 2 (by decide)]
  exact and_congr (ge_three P i).symm Iff.rfl

include P in
theorem image_leaf_iff (D : RoleDiary K) (hX : ∀ x ∈ X, IsLeaf K x) (i : Nat) :
    IsLeaf (K.pullback f) i ↔ f i ∈ X := by
  rw [leaf_iff P]
  refine ⟨fun h => (leaf_mem_iff D X hX _ h).mp ?_,fun h => hX _ h⟩
  rw [← P.image]
  exact ⟨i,rfl⟩

include P in
theorem one_reflect (i a b : Nat) (h : K.SameOneTypeBelow (f i) (f a) (f b)) :
    (K.pullback f).SameOneTypeBelow i a b := by
  intro x y hxy hy
  exact h (P.mono hxy) (P.mono hy)

include P in
theorem two_reflect (i a b c d : Nat)
    (h : K.SameTwoTypeBelow (f i) (f a) (f b) (f c) (f d)) :
    (K.pullback f).SameTwoTypeBelow i a b c d :=
  ⟨one_reflect P i a c h.1,one_reflect P i b d h.2.1,fun x hx => h.2.2 (P.mono hx)⟩

include P in
theorem exact_one (D : RoleDiary K) (hX : ∀ x ∈ X, IsLeaf K x)
    (a b : Nat) (ha : IsLeaf (K.pullback f) a) (hb : IsLeaf (K.pullback f) b) :
    K.oneMeetLevel (f a) (f b) = f ((K.pullback f).oneMeetLevel a b) := by
  by_cases he : a = b
  · subst b
    rw [SplitImages.self_oneMeet,SplitImages.self_oneMeet]
  have ha' := (leaf_iff P a).mp ha
  have hb' := (leaf_iff P b).mp hb
  have hm := one_mem K X ((image_leaf_iff P D hX a).mp ha) ((image_leaf_iff P D hX b).mp hb)
  rw [← P.image] at hm
  obtain ⟨m,hm⟩ := hm
  have hsplit := D.singleton_meets (f a) (f b) ha' hb' (fun h => he (P.mono.injective h))
  rw [← hm] at hsplit
  have hbefore := SplitImages.one_split_before hsplit ha' hb' hm.symm
  have hma := P.mono.lt_iff_lt.mp hbefore.1
  have hmb := P.mono.lt_iff_lt.mp hbefore.2
  have hs : K.SameOneTypeBelow (f m) (f a) (f b) := by
    rw [hm]
    exact K.oneMeetLevel_agree _ _
  have hdiff := D.oneSplit_witness_opposite_marker (f m) (f a) (f b)
    hsplit ha' hb' hbefore.1 hbefore.2 hm.symm
  have hmeet : (K.pullback f).oneMeetLevel a b = m := by
    apply one_first_difference _ m a b (le_min hma.le hmb.le) (one_reflect P m a b hs)
    intro h
    have hm3 := (ge_three P m).mp hsplit.1
    have he := h (a := 0) (b := m) (by omega) (Nat.lt_succ_self m)
    change (K.edge (f 0) (f m) (f a) ↔ K.edge (f 0) (f m) (f b)) at he
    rw [P.markers 0 (by decide)] at he
    exact hdiff he
  rw [hmeet,hm]

include P in
theorem exact_two (D : RoleDiary K) (hX : ∀ x ∈ X, IsLeaf K x)
    (a b c d : Nat) (hab : a < b) (hcd : c < d)
    (ha : IsLeaf (K.pullback f) a) (hb : IsLeaf (K.pullback f) b)
    (hc : IsLeaf (K.pullback f) c) (hd : IsLeaf (K.pullback f) d) :
    K.twoMeetLevel (f a) (f b) (f c) (f d) =
      f ((K.pullback f).twoMeetLevel a b c d) := by
  have ha' := (leaf_iff P a).mp ha
  have hb' := (leaf_iff P b).mp hb
  have hc' := (leaf_iff P c).mp hc
  have hd' := (leaf_iff P d).mp hd
  have hm := two_mem K X (P.mono hab) (P.mono hcd)
    ((image_leaf_iff P D hX a).mp ha) ((image_leaf_iff P D hX b).mp hb)
    ((image_leaf_iff P D hX c).mp hc) ((image_leaf_iff P D hX d).mp hd)
  rw [← P.image] at hm
  obtain ⟨m,hm⟩ := hm
  have hcap := K.twoMeetLevel_le_min (f a) (f b) (f c) (f d)
  rw [← hm] at hcap
  have hma := P.mono.le_iff_le.mp (hcap.trans (min_le_left _ _))
  have hmc := P.mono.le_iff_le.mp (hcap.trans (min_le_right _ _))
  have hs : K.SameTwoTypeBelow (f m) (f a) (f b) (f c) (f d) := by
    rw [hm]
    exact K.twoMeetLevel_agree _ _ _ _
  have hs' := two_reflect P m a b c d hs
  have hmeet : (K.pullback f).twoMeetLevel a b c d = m := by
    rcases D.pair_meets _ _ _ _ (P.mono hab) (P.mono hcd) ha' hb' hc' hd' with he | he | hsplit
    · have hh : m = min a c := by
        rcases le_total a c with h | h
        · rw [min_eq_left h]
          rw [min_eq_left (P.mono.monotone h)] at he
          exact P.mono.injective (hm.trans he)
        · rw [min_eq_right h]
          rw [min_eq_right (P.mono.monotone h)] at he
          exact P.mono.injective (hm.trans he)
      have hlo := (twoAgreement_iff_le_meet (K.pullback f) m a b c d (le_min hma hmc)).mp hs'
      have hhi := (K.pullback f).twoMeetLevel_le_min a b c d
      omega
    · have hm1 : m = 1 := P.mono.injective ((hm.trans he).trans (P.markers 1 (by decide)).symm)
      have hdiff : ¬ (K.edge 1 (f a) (f b) ↔ K.edge 1 (f c) (f d)) := by
        intro hh
        have hlex := (D.leaf_marker_one _ _ (P.mono hab) ha' hb').symm.trans
          (hh.trans (D.leaf_marker_one _ _ (P.mono hcd) hc' hd'))
        have h3 := (MarkerOrientation.leaf_sameTwoTypeBelow_three_iff_lex D _ _ _ _
          (P.mono hab) (P.mono hcd) ha' hb' hc' hd').mpr hlex
        have hbad := (twoAgreement_iff_le_meet K 3 _ _ _ _ (le_min ha'.1 hc'.1)).mp h3
        omega
      apply two_first_difference _ m a b c d (le_min hma hmc) hs'
      intro h
      have haux : (K.pullback f).SameAuxTypeBelow (m+1) a b c d := h.2.2
      have hh := haux (a := 1) (by omega)
      change (K.edge (f 1) (f a) (f b) ↔ K.edge (f 1) (f c) (f d)) at hh
      rw [P.markers 1 (by decide)] at hh
      exact hdiff hh
    · rw [← hm] at hsplit
      have hbefore := SplitImages.two_split_before hsplit ha' hc' hm.symm
      have hdiff := FlipPartitions.pair_bits_differ D (f m) (f a) (f b) (f c) (f d)
        hsplit hbefore.1 hbefore.2 hm.symm
      apply two_first_difference _ m a b c d (le_min hma hmc) hs'
      intro h
      have haux : (K.pullback f).SameAuxTypeBelow (m+1) a b c d := h.2.2
      exact hdiff (haux (a := m) (Nat.lt_succ_self m))
  rw [hmeet,hm]

end CountableSupport
end ThreeUniformDiaries.DenseMatrix
