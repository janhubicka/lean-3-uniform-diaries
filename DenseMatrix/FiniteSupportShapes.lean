import DenseMatrix.FiniteDiaryBridge
import ThreeUniformDiaries.DiaryFiniteExactImageSupport
import ThreeUniformDiaries.DiaryUpperBoundSupportFunctoriality

/-!
# Finite support shapes and their unique increasing enumeration

Use literal padded finite Boolean edge tables instead of the
old marked ATR shape universe. Padding beyond the genuine
finite bound is identically zero. Exact support image equality
and uniqueness of increasing enumeration give invariance under
the new full-TR maps. No Ramsey assertion is used here.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

def supportBound (m : Nat) : Nat := 3+m+m*m+(m*m)*(m*m)

abbrev BoundedShape (M : Nat) := Fin (M+1) × ShapeCode M

def boundedShapeGraph {M : Nat} (c : BoundedShape M) : Ordered3Graph Nat :=
  shapeGraph M c.2

noncomputable def frameLeaves (H : Ordered3Graph Nat) (n : Nat) : Finset Nat := by
  classical
  exact (Finset.range n).filter (fun i => IsLeaf H i)

theorem mem_frameLeaves (H : Ordered3Graph Nat) (n i : Nat) :
    i ∈ frameLeaves H n ↔ 3 ≤ i ∧ i < n ∧ IsLeaf H i := by
  classical
  unfold frameLeaves
  rw [Finset.mem_filter,Finset.mem_range]
  exact ⟨fun h => ⟨h.2.1,h.1,h.2⟩,fun h => ⟨h.2.1,h.2.2⟩⟩

theorem support_size_bound (H : Ordered3Graph Nat) (L : Finset Nat) :
    (finiteLeafMeetSupport H L).card ≤ supportBound L.card :=
  finiteLeafMeetSupport_card_le H L

noncomputable def supportShape (H : Ordered3Graph Nat) (L : Finset Nat)
    (M : Nat) (hM : (finiteLeafMeetSupport H L).card ≤ M) : BoundedShape M :=
  (⟨(finiteLeafMeetSupport H L).card,by omega⟩,
    shapeCode (finiteSupportGraph H (finiteLeafMeetSupport H L)) M)

theorem graph_eq_of_edges {H K : Ordered3Graph Nat}
    (h : ∀ x y z, H.edge x y z ↔ K.edge x y z) : H = K := by
  cases H with
  | mk e =>
    cases K with
    | mk e' =>
      congr
      funext x y z
      exact propext (h x y z)

theorem shapeGraph_support (H : Ordered3Graph Nat) (L : Finset Nat)
    (M : Nat) (hM : (finiteLeafMeetSupport H L).card ≤ M) :
    boundedShapeGraph (supportShape H L M hM) =
      finiteSupportGraph H (finiteLeafMeetSupport H L) := by
  classical
  let S := finiteLeafMeetSupport H L
  let G := finiteSupportGraph H S
  have he (i j k : Nat) : (boundedShapeGraph (supportShape H L M hM)).edge i j k ↔ G.edge i j k := by
    change (∃ hi : i < M, ∃ hj : j < M, ∃ hk : k < M,
      shapeCode G M ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ = true) ↔ G.edge i j k
    constructor
    · rintro ⟨hi,hj,hk,h⟩
      simpa [shapeCode,edgeBit] using h
    · intro h
      have hb := finiteSupportGraph_edge_ordered H S i j k h
      have hSM : S.card ≤ M := hM
      have hk : k < M := hb.2.2.trans_le hSM
      exact ⟨hb.1.trans (hb.2.1.trans hk),hb.2.1.trans hk,hk,
        by simp [shapeCode,edgeBit,h]⟩
  exact graph_eq_of_edges he

theorem frameLeaves_image_support {H : Ordered3Graph Nat} (D : RoleDiary H)
    (L : Finset Nat) (hL : ∀ u ∈ L, IsLeaf H u) :
    (frameLeaves (finiteSupportGraph H (finiteLeafMeetSupport H L))
      (finiteLeafMeetSupport H L).card).image
      (finiteSupportIndexTotal (finiteLeafMeetSupport H L)) = L := by
  classical
  let S := finiteLeafMeetSupport H L
  let G := finiteSupportGraph H S
  have h0 := mem_finiteLeafMeetSupport_marker H L 0 (by decide)
  have h1 := mem_finiteLeafMeetSupport_marker H L 1 (by decide)
  have h2 := mem_finiteLeafMeetSupport_marker H L 2 (by decide)
  ext v
  constructor
  · intro hv
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hv
    have hi' := (mem_frameLeaves G S.card i).mp hi
    rw [finiteSupportIndexTotal_inside S i hi'.2.1] at he
    rw [← he]
    exact finiteLeafMeetSupport_reindexed_leaf_mem_L D hL i hi'.1 hi'.2.1 hi'.2.2
  · intro hv
    obtain ⟨i,hi,he⟩ := finiteSupportIndex_surjective_on S v
      (mem_finiteLeafMeetSupport_leaf H L v hv)
    have h3 : 3 ≤ finiteSupportIndex S i := by rw [he]; exact (hL v hv).1
    obtain ⟨_,hz,ho,ht⟩ := finiteSupportIndex_initial_markers S h0 h1 h2
    have hi3 : 3 ≤ i := by
      by_contra hn
      have hh : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases hh with rfl | rfl | rfl <;> omega
    have hr : IsLeaf G i := (finiteSupportGraph_leaf_iff (G := H) h0 h1 h2 i hi3 hi).mpr
      (by rw [he]; exact hL v hv)
    exact Finset.mem_image.mpr ⟨i,(mem_frameLeaves G S.card i).mpr ⟨hi3,hi,hr⟩,
      (finiteSupportIndexTotal_inside S i hi).trans he⟩

/-- Strictly increasing finite enumerations with the same
range agree pointwise. The proof uses only finite surjectivity,
so no choice of an order isomorphism affects the resulting code. -/
theorem increasing_enum_unique (S : Finset Nat) (n : Nat) (f g : Nat → Nat)
    (hf : ∀ i j, i < j → j < n → f i < f j)
    (hg : ∀ i j, i < j → j < n → g i < g j)
    (hfr : (Finset.range n).image f = S) (hgr : (Finset.range n).image g = S) :
    ∀ i < n, f i = g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    rcases lt_trichotomy (f i) (g i) with h | h | h
    · have hm : f i ∈ (Finset.range n).image g := by
        rw [hgr,← hfr]
        exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
      have hjn := Finset.mem_range.mp hj
      have hji : j < i := by
        by_contra hn
        rcases lt_or_eq_of_le (Nat.le_of_not_gt hn) with hlt | heq
        · have hh := hg i j hlt hjn
          omega
        · subst j
          omega
      have hj' := ih j hji hjn
      have hh := hf j i hji hi
      omega
    · exact h
    · have hm : g i ∈ (Finset.range n).image f := by
        rw [hfr,← hgr]
        exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
      have hjn := Finset.mem_range.mp hj
      have hji : j < i := by
        by_contra hn
        rcases lt_or_eq_of_le (Nat.le_of_not_gt hn) with hlt | heq
        · have hh := hf i j hlt hjn
          omega
        · subst j
          omega
      have hj' := ih j hji hjn
      have hh := hg j i hji hi
      omega

theorem support_index_range (S : Finset Nat) :
    (Finset.range S.card).image (finiteSupportIndex S) = S := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    exact finiteSupportIndex_mem S i (Finset.mem_range.mp hi)
  · intro hu
    obtain ⟨i,hi,he⟩ := finiteSupportIndex_surjective_on S u hu
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,he⟩

theorem support_enum_of_range (S : Finset Nat) (n : Nat) (f : Nat → Nat)
    (hf : StrictMono f) (hS : (Finset.range n).image f = S) :
    S.card = n ∧ ∀ i < n, finiteSupportIndex S i = f i := by
  have hc : S.card = n := by
    rw [← hS,Finset.card_image_of_injective _ hf.injective,Finset.card_range]
  refine ⟨hc,increasing_enum_unique S n (finiteSupportIndex S) f ?_ (fun i j h _ => hf h) ?_ hS⟩
  · intro i j hij hj
    exact finiteSupportIndex_strictMono S i j hij (by omega)
  · rw [← hc]
    exact support_index_range S

/-- A finite induced frame is completely recovered by its
increasing edge table; compare only genuine increasing triples. -/
theorem finite_graph_eq_of_prefix {H K : Ordered3Graph Nat} {n : Nat}
    (hH : ∀ x y z, H.edge x y z → x < y ∧ y < z ∧ z < n)
    (hK : ∀ x y z, K.edge x y z → x < y ∧ y < z ∧ z < n)
    (h : SamePrefix H K n) : H = K := by
  cases H with
  | mk e =>
    cases K with
    | mk e' =>
      congr
      funext x y z
      apply propext
      exact ⟨fun he => let ht := hH x y z he; (h x y z ht.1 ht.2.1 ht.2.2).mp he,
        fun he => let ht := hK x y z he; (h x y z ht.1 ht.2.1 ht.2.2).mpr he⟩

/-- If a finite genuine diary is embedded with exactly these
leaf images, its actual support enumeration recovers the
source graph, not just its cardinality or its leaf reduct. -/
theorem finite_support_recovers_source {H K : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n)
    {f : Nat → Nat} (E : FiniteMeetEmbedding H K n f) :
    let L := (frameLeaves H n).image f
    let S := finiteLeafMeetSupport K L
    S.card = n ∧ finiteSupportGraph K S = H := by
  let L := (frameLeaves H n).image f
  let S := finiteLeafMeetSupport K L
  have hr : (Finset.range n).image f = S :=
    E.range_eq_image_leafMeetSupport D hn (frameLeaves H n) (mem_frameLeaves H n)
  obtain ⟨hc,he⟩ := support_enum_of_range S n f E.strictMono hr
  refine ⟨hc,finite_graph_eq_of_prefix (n := n) ?_ ?_ ?_⟩
  · intro x y z hh
    have ht := finiteSupportGraph_edge_ordered K S x y z hh
    exact ⟨ht.1,ht.2.1,by omega⟩
  · intro x y z hh
    have ht := D.prediary.frame.edge_support x y z hh
    exact ⟨ht.1,ht.2.1,ht.2.2.2⟩
  · intro x y z hxy hyz hz
    have hx : x < n := by omega
    have hy : y < n := by omega
    have hh := finiteSupportGraph_edge_iff K S x y z hxy hyz (by omega)
    rw [he x hx,he y hy,he z hz] at hh
    exact hh.trans (E.edge_iff x y z hxy hyz hz)

/-- Full-TR self-maps preserve literal finite support shapes. -/
theorem supportShape_image {H K : Ordered3Graph Nat} {f : Nat → Nat}
    (E : ExactTR H K 3 f) (L : Finset Nat) :
    let S := finiteLeafMeetSupport H L
    let T := finiteLeafMeetSupport K (L.image f)
    S.card = T.card ∧ finiteSupportGraph H S = finiteSupportGraph K T := by
  let S := finiteLeafMeetSupport H L
  let T := finiteLeafMeetSupport K (L.image f)
  have hST : S.image f = T :=
    finiteLeafMeetSupport_image_of_typeRespecting E.embedding E.typeRespecting E.2.1 L
  have hcard : T.card = S.card := by rw [← hST,Finset.card_image_of_injective _ E.1.injective]
  have hRange : (Finset.range S.card).image (f ∘ finiteSupportIndex S) = T := by
    rw [← Finset.image_image,support_index_range S,hST]
  have hEnum := increasing_enum_unique T S.card (finiteSupportIndex T) (f ∘ finiteSupportIndex S)
    (fun i j hij hj => finiteSupportIndex_strictMono T i j hij (by omega))
    (fun i j hij hj => E.1 (finiteSupportIndex_strictMono S i j hij hj))
    (by rw [← hcard,support_index_range]) hRange
  refine ⟨hcard.symm,finite_graph_eq_of_prefix (n := S.card) ?_ ?_ ?_⟩
  · exact finiteSupportGraph_edge_ordered H S
  · intro x y z hh
    have ht := finiteSupportGraph_edge_ordered K T x y z hh
    exact ⟨ht.1,ht.2.1,by omega⟩
  · intro x y z hxy hyz hz
    have h1 := finiteSupportGraph_edge_iff H S x y z hxy hyz hz
    have h2 := finiteSupportGraph_edge_iff K T x y z hxy hyz (by omega)
    rw [hEnum x (by omega),hEnum y (by omega),hEnum z hz] at h2
    exact h1.trans ((E.2.2.1 _ _ _
      (finiteSupportIndex_strictMono S x y hxy (by omega))
      (finiteSupportIndex_strictMono S y z hyz hz)).trans h2.symm)

end ThreeUniformDiaries.DenseMatrix
