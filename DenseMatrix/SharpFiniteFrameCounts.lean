import DenseMatrix.SharpSplitCounts

/-! The sharp finite-frame counting corollary.
A finite diary embeds into a genuine countable diary. Its entire
image is the selected leaf support, and its split roles are reflected.
Consequently the singleton and pair event counts on that support
are exactly the counts of split vertices in the finite source. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority
namespace SharpSplitCounts

noncomputable def frameOneSplits (H : Ordered3Graph Nat) (n : Nat) : Finset Nat := by
  classical
  exact (Finset.Ico 3 n).filter (IsOneSplit H)

noncomputable def frameTwoSplits (H : Ordered3Graph Nat) (n : Nat) : Finset Nat := by
  classical
  exact (Finset.Ico 3 n).filter (IsTwoSplit H)

theorem mem_frameOneSplits (H : Ordered3Graph Nat) (n i : Nat) :
    i ∈ frameOneSplits H n ↔ 3 ≤ i ∧ i < n ∧ IsOneSplit H i := by
  classical
  simp only [frameOneSplits,Finset.mem_filter,Finset.mem_Ico,and_assoc]

theorem mem_frameTwoSplits (H : Ordered3Graph Nat) (n i : Nat) :
    i ∈ frameTwoSplits H n ↔ 3 ≤ i ∧ i < n ∧ IsTwoSplit H i := by
  classical
  simp only [frameTwoSplits,Finset.mem_filter,Finset.mem_Ico,and_assoc]

theorem finite_event_images {H K : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n) (E : RoleDiary K)
    {f : Nat → Nat} (F : FiniteMeetEmbedding H K n f) :
    let L := (frameLeaves H n).image f
    (frameOneSplits H n).image f = finiteOneMeetSupport K L ∧
      (frameTwoSplits H n).image f = twoEvents K L := by
  classical
  let L := (frameLeaves H n).image f
  have hL (x : Nat) (hx : x ∈ L) : IsLeaf K x := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    have hh := (mem_frameLeaves H n u).mp hu
    exact (F.leaf_iff u hh.1 hh.2.1).mpr hh.2.2
  have hleaf (u : Nat) (hu : u < n) (h : IsLeaf H u) : f u ∈ L :=
    Finset.mem_image.mpr ⟨u,(mem_frameLeaves H n u).mpr ⟨h.1,hu,h⟩,rfl⟩
  have hr : (Finset.range n).image f = finiteLeafMeetSupport K L :=
    F.range_eq_image_leafMeetSupport D hn (frameLeaves H n) (mem_frameLeaves H n)
  have hTR := finiteMeet_fullTR D hn E F
  have hin (v : Nat) (hv : v ∈ finiteLeafMeetSupport K L) (hv3 : 3 ≤ v) :
      ∃ i, 3 ≤ i ∧ i < n ∧ f i = v := by
    rw [← hr] at hv
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hv
    have hi3 : 3 ≤ i := by
      by_contra h
      rw [hTR.2.1 i (by omega)] at he
      omega
    exact ⟨i,hi3,Finset.mem_range.mp hi,he⟩
  constructor
  · ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hi3,hin',hr'⟩ := (mem_frameOneSplits H n i).mp hi
      obtain ⟨a,b,ha,hb,haL,hbL,hia,hib,hm⟩ :=
        D.prediary.one_split_witness i hr' hin'
      have hne : a ≠ b := by
        intro h
        subst b
        rw [SplitImages.self_oneMeet] at hm
        omega
      have he := F.oneMeet a b haL.1 ha hbL.1 hb
      rw [hm] at he
      exact (mem_oneEvents K L (f i)).mpr
        ⟨f a,hleaf a ha haL,f b,hleaf b hb hbL,fun h => hne (F.strictMono.injective h),he⟩
    · intro hv
      have hrole := oneEvent_role E L hL v hv
      have hmem : v ∈ finiteLeafMeetSupport K L := by
        unfold finiteLeafMeetSupport
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hv)))
      obtain ⟨i,hi3,hi,he⟩ := hin v hmem hrole.1
      have hrole' : IsOneSplit K (f i) := by rwa [he]
      exact Finset.mem_image.mpr ⟨i,(mem_frameOneSplits H n i).mpr
        ⟨hi3,hi,(F.oneSplit_iff i hi3 hi).mp hrole'⟩,he⟩
  · ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hi3,hin',hr'⟩ := (mem_frameTwoSplits H n i).mp hi
      obtain ⟨a,b,c,d,hab,hcd,ha,hb,hc,hd,haL,hbL,hcL,hdL,hia,hic,hm⟩ :=
        D.prediary.two_split_witness i hr' hin'
      have he := F.twoMeet a b c d hab hcd haL.1 ha hbL.1 hb hcL.1 hc hdL.1 hd
      rw [hm] at he
      exact (mem_twoEvents K L (f i)).mpr ⟨(F.twoSplit_iff i hi3 hin').mpr hr',
        (f a,f b),(mem_pairs L (f a,f b)).mpr ⟨hleaf a ha haL,hleaf b hb hbL,F.strictMono hab⟩,
        (f c,f d),(mem_pairs L (f c,f d)).mpr ⟨hleaf c hc hcL,hleaf d hd hdL,F.strictMono hcd⟩,he⟩
    · intro hv
      have hrole := ((mem_twoEvents K L v).mp hv).1
      have hmem : v ∈ finiteLeafMeetSupport K L := by
        have hh : v ∈ finiteTwoMeetSupport K L := (Finset.mem_filter.mp hv).1
        unfold finiteLeafMeetSupport
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hh)))
      obtain ⟨i,hi3,hi,he⟩ := hin v hmem hrole.1
      have hrole' : IsTwoSplit K (f i) := by rwa [he]
      exact Finset.mem_image.mpr ⟨i,(mem_frameTwoSplits H n i).mpr
        ⟨hi3,hi,(F.twoSplit_iff i hi3 hi).mp hrole'⟩,he⟩

/-- Exactly m-1 singleton splits (including the empty case via
truncated subtraction), at most binomial(m,2) pair splits. -/
theorem finite_sharp_split_counts {H : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n) :
    (frameOneSplits H n).card = (frameLeaves H n).card - 1 ∧
      (frameTwoSplits H n).card ≤ (frameLeaves H n).card.choose 2 := by
  classical
  obtain ⟨K,E,f,F⟩ := finite_countable_completion D
  let L := (frameLeaves H n).image f
  have hL (x : Nat) (hx : x ∈ L) : IsLeaf K x := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    have hh := (mem_frameLeaves H n u).mp hu
    exact (F.leaf_iff u hh.1 hh.2.1).mpr hh.2.2
  have hcard : L.card = (frameLeaves H n).card :=
    Finset.card_image_of_injective _ F.strictMono.injective
  obtain ⟨h1,h2⟩ := finite_event_images D hn E F
  have hc1 := singleton_split_count E L hL
  have hc2 := pair_split_bound E L hL
  rw [← h1,Finset.card_image_of_injective _ F.strictMono.injective,hcard] at hc1
  rw [← h2,Finset.card_image_of_injective _ F.strictMono.injective,hcard] at hc2
  exact ⟨hc1,hc2⟩

/-- Account for every vertex by its marker or one of the three
finite role sets. This bound is shared by both size estimates. -/
theorem finite_role_count_le {H : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n) :
    n ≤ 3 + (frameLeaves H n).card + (frameOneSplits H n).card +
      (frameTwoSplits H n).card := by
  classical
  have he : Finset.range n =
      ((Finset.range 3 ∪ frameLeaves H n) ∪ frameOneSplits H n) ∪ frameTwoSplits H n := by
    ext x
    simp only [Finset.mem_range,Finset.mem_union,mem_frameLeaves,mem_frameOneSplits,mem_frameTwoSplits]
    constructor
    · intro hx
      by_cases h : x < 3
      · exact Or.inl (Or.inl (Or.inl h))
      · rcases D.prediary.role_valid x (by omega) hx with hL | h1 | h2
        · exact Or.inl (Or.inl (Or.inr ⟨hL.1,hx,hL⟩))
        · exact Or.inl (Or.inr ⟨h1.1,hx,h1⟩)
        · exact Or.inr ⟨h2.1,hx,h2⟩
    · rintro (((h | h) | h) | h)
      · omega
      · exact h.2.1
      · exact h.2.1
      · exact h.2.1
  have h1 := Finset.card_union_le (Finset.range 3) (frameLeaves H n)
  have h2 := Finset.card_union_le (Finset.range 3 ∪ frameLeaves H n) (frameOneSplits H n)
  have h3 := Finset.card_union_le ((Finset.range 3 ∪ frameLeaves H n) ∪ frameOneSplits H n)
    (frameTwoSplits H n)
  rw [← he,Finset.card_range] at h3
  rw [Finset.card_range] at h1
  omega

theorem finite_sharp_size_bound {H : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n) :
    n ≤ 3 + (frameLeaves H n).card + ((frameLeaves H n).card - 1) +
      (frameLeaves H n).card.choose 2 := by
  have h := finite_role_count_le D hn
  obtain ⟨hc1,hc2⟩ := finite_sharp_split_counts D hn
  omega

/-- The initial pair partition already has at least one class
whenever there is a pair, so one may subtract one from the
general binomial bound (truncated at zero). -/
theorem finite_pair_split_bound_strong {H : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n) :
    (frameTwoSplits H n).card ≤ (frameLeaves H n).card.choose 2 - 1 := by
  classical
  obtain ⟨K,E,f,F⟩ := finite_countable_completion D
  let L := (frameLeaves H n).image f
  have hL (x : Nat) (hx : x ∈ L) : IsLeaf K x := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    have hh := (mem_frameLeaves H n u).mp hu
    exact (F.leaf_iff u hh.1 hh.2.1).mpr hh.2.2
  have hcard : L.card = (frameLeaves H n).card :=
    Finset.card_image_of_injective _ F.strictMono.injective
  have h2 := (finite_event_images D hn E F).2
  have hc := pair_split_bound_strong E L hL
  rw [← h2,Finset.card_image_of_injective _ F.strictMono.injective,hcard] at hc
  exact hc

/-- Sharp size bound used for the compact numerical enumeration. -/
theorem finite_sharp_size_bound_strong {H : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n) :
    n ≤ 3 + (frameLeaves H n).card + ((frameLeaves H n).card - 1) +
      ((frameLeaves H n).card.choose 2 - 1) := by
  have h := finite_role_count_le D hn
  have h1 := (finite_sharp_split_counts D hn).1
  have h2 := finite_pair_split_bound_strong D hn
  omega

end SharpSplitCounts
end ThreeUniformDiaries.DenseMatrix
