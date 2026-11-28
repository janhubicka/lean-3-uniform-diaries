import DenseMatrix.GenuineDiaryShapes

/-!
# Identify the coded finite leaf presentation with the actual leaf set.

The finite support has precisely its selected leaves. Enumerating
those leaves inside the support and then applying the support
inclusion is an increasing enumeration of the original leaf set.
Uniqueness of increasing enumeration therefore identifies the
two ordinary unordered ternary tables, including repeated indices.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority FiniteMarkingTorsor

theorem symmetricEdge_of_ordered_tests {H K : Ordered3Graph Nat}
    (f : Nat → Nat) (a b c : Nat)
    (horder : ∀ x y, x ∈ ({a,b,c} : Set Nat) → y ∈ ({a,b,c} : Set Nat) →
      (f x < f y ↔ x < y))
    (hedge : ∀ x y z, x ∈ ({a,b,c} : Set Nat) → y ∈ ({a,b,c} : Set Nat) →
      z ∈ ({a,b,c} : Set Nat) → x < y → y < z →
      (H.edge x y z ↔ K.edge (f x) (f y) (f z))) :
    symmetricEdge H a b c ↔ symmetricEdge K (f a) (f b) (f c) := by
  have ha : a ∈ ({a,b,c} : Set Nat) := by simp
  have hb : b ∈ ({a,b,c} : Set Nat) := by simp
  have hc : c ∈ ({a,b,c} : Set Nat) := by simp
  have step (x y z : Nat) (hx : x ∈ ({a,b,c} : Set Nat))
      (hy : y ∈ ({a,b,c} : Set Nat)) (hz : z ∈ ({a,b,c} : Set Nat)) :
      (x < y ∧ y < z ∧ H.edge x y z) ↔
      (f x < f y ∧ f y < f z ∧ K.edge (f x) (f y) (f z)) := by
    constructor
    · rintro ⟨hxy,hyz,he⟩
      exact ⟨(horder x y hx hy).mpr hxy,(horder y z hy hz).mpr hyz,
        (hedge x y z hx hy hz hxy hyz).mp he⟩
    · rintro ⟨hxy,hyz,he⟩
      have hx' := (horder x y hx hy).mp hxy
      have hy' := (horder y z hy hz).mp hyz
      exact ⟨hx',hy',(hedge x y z hx hy hz hx' hy').mpr he⟩
  unfold symmetricEdge
  exact or_congr (step a b c ha hb hc)
    (or_congr (step a c b ha hc hb)
      (or_congr (step b a c hb ha hc)
        (or_congr (step b c a hb hc ha)
          (or_congr (step c a b hc ha hb) (step c b a hc hb ha)))))

theorem symmetricEdge_support (H : Ordered3Graph Nat) (S : Finset Nat)
    (a b c : Nat) (ha : a < S.card) (hb : b < S.card) (hc : c < S.card) :
    symmetricEdge (finiteSupportGraph H S) a b c ↔
      symmetricEdge H (finiteSupportIndexTotal S a) (finiteSupportIndexTotal S b)
        (finiteSupportIndexTotal S c) := by
  have hmem (x : Nat) (hx : x ∈ ({a,b,c} : Set Nat)) : x < S.card := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  apply symmetricEdge_of_ordered_tests (finiteSupportIndexTotal S)
  · intro x y hx hy
    exact (finiteSupportIndexTotal_strictMono S).lt_iff_lt
  · intro x y z hx hy hz hxy hyz
    rw [finiteSupportIndexTotal_inside S x (hmem x hx),
      finiteSupportIndexTotal_inside S y (hmem y hy),
      finiteSupportIndexTotal_inside S z (hmem z hz)]
    exact finiteSupportGraph_edge_iff H S x y z hxy hyz (hmem z hz)

theorem total_index_range (S : Finset Nat) :
    (Finset.range S.card).image (finiteSupportIndexTotal S) = S := by
  classical
  calc
    (Finset.range S.card).image (finiteSupportIndexTotal S) =
        (Finset.range S.card).image (finiteSupportIndex S) := by
      apply Finset.image_congr
      intro i hi
      exact finiteSupportIndexTotal_inside S i (Finset.mem_range.mp hi)
    _ = S := support_index_range S

noncomputable def actualPresentation {K : Ordered3Graph Nat} {m : Nat}
    (L : LeafSets K m) : Presentation m := by
  classical
  exact fun i j k => decide (symmetricEdge K (finiteSupportIndex L.val i.val)
    (finiteSupportIndex L.val j.val) (finiteSupportIndex L.val k.val))

/-- The increasing enumeration of the frame leaves followed by
the support inclusion is exactly the original leaf enumeration. -/
theorem support_leaf_index {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (L : LeafSets K m) :
    let S := finiteLeafMeetSupport K L.val
    let A := frameLeaves (finiteSupportGraph K S) S.card
    ∀ i : Fin m, finiteSupportIndex A i.val < S.card ∧
      finiteSupportIndexTotal S (finiteSupportIndex A i.val) = finiteSupportIndex L.val i.val := by
  classical
  let S := finiteLeafMeetSupport K L.val
  let G := finiteSupportGraph K S
  let A := frameLeaves G S.card
  have him : A.image (finiteSupportIndexTotal S) = L.val :=
    frameLeaves_image_support D L.val L.property.2
  have hcard : A.card = m := by
    rw [← Finset.card_image_of_injective A (finiteSupportIndexTotal_strictMono S).injective,him]
    exact L.property.1
  let f := finiteSupportIndexTotal S ∘ finiteSupportIndexTotal A
  have hf : StrictMono f :=
    (finiteSupportIndexTotal_strictMono S).comp (finiteSupportIndexTotal_strictMono A)
  have hfr : (Finset.range m).image f = L.val := by
    change (Finset.range m).image (finiteSupportIndexTotal S ∘ finiteSupportIndexTotal A) = _
    rw [show Finset.range m = Finset.range A.card from congrArg Finset.range hcard.symm,
      ← Finset.image_image,total_index_range,him]
  have henum := (support_enum_of_range L.val m f hf hfr).2
  have hi (i : Fin m) : finiteSupportIndex A i.val < S.card := by
    have hmem := finiteSupportIndex_mem A i.val (by rw [hcard]; exact i.isLt)
    exact ((mem_frameLeaves G S.card _).mp hmem).2.1
  have hindex (i : Fin m) :
      finiteSupportIndexTotal S (finiteSupportIndex A i.val) =
        finiteSupportIndex L.val i.val := by
    have he := henum i.val i.isLt
    change finiteSupportIndex L.val i.val =
      finiteSupportIndexTotal S (finiteSupportIndexTotal A i.val) at he
    rw [finiteSupportIndexTotal_inside A i.val (by rw [hcard]; exact i.isLt)] at he
    exact he.symm
  exact fun i => ⟨hi i,hindex i⟩

theorem shapePresentation_actual {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (L : LeafSets K m) :
    shapePresentation m (leafShape K m L) = actualPresentation L := by
  classical
  let S := finiteLeafMeetSupport K L.val
  let G := finiteSupportGraph K S
  let A := frameLeaves G S.card
  have hG : boundedShapeGraph (leafShape K m L) = G := shapeGraph_support K L.val _ _
  have hi (i : Fin m) : finiteSupportIndex A i.val < S.card :=
    (support_leaf_index D m L i).1
  have hindex (i : Fin m) :
      finiteSupportIndexTotal S (finiteSupportIndex A i.val) =
        finiteSupportIndex L.val i.val :=
    (support_leaf_index D m L i).2
  funext i j k
  unfold shapePresentation actualPresentation
  have hs : (leafShape K m L).1.val = S.card := rfl
  rw [hG,hs]
  change decide (symmetricEdge G (finiteSupportIndex A i.val)
      (finiteSupportIndex A j.val) (finiteSupportIndex A k.val)) =
    decide (symmetricEdge K (finiteSupportIndex L.val i.val)
      (finiteSupportIndex L.val j.val) (finiteSupportIndex L.val k.val))
  have he := symmetricEdge_support K S _ _ _ (hi i) (hi j) (hi k)
  rw [hindex i,hindex j,hindex k] at he
  exact (FlipPartitions.bool_eq_iff _ _).mpr (by simpa only [decide_eq_true_eq] using he)

theorem actual_copyPredicate {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (A : Presentation m) (L : LeafSets K m) :
    copyPredicate m A (leafShape K m L) ↔ Nonempty (Markings A (actualPresentation L)) := by
  unfold copyPredicate
  rw [shapePresentation_actual D m L]

/-- The ordered-presentation sum is taken over ALL genuine
diaries, not all padded codes or only those realized in one
particular diary. -/
noncomputable def genuineShapes (m : Nat) : Finset (BoundedShape (supportBound m)) := by
  classical
  exact Finset.univ.filter (GenuineShape m)

noncomputable def orderedPresentations (m : Nat) (A : Presentation m) :
    Finset (Presentation m) := by
  classical
  exact Finset.univ.filter (fun B => Nonempty (Markings A B))

noncomputable def orderedDiaryCount (m : Nat) (B : Presentation m) : Nat := by
  classical
  exact ((genuineShapes m).filter (fun c => shapePresentation m c = B)).card

theorem genuineDiaryTypes_ordered_sum (m : Nat) (A : Presentation m) :
    (genuineDiaryTypes m A).card =
      ∑ B ∈ orderedPresentations m A, orderedDiaryCount m B := by
  classical
  let S := genuineDiaryTypes m A
  let P := orderedPresentations m A
  have hm : (↑S : Set (BoundedShape (supportBound m))).MapsTo (shapePresentation m) ↑P := by
    intro c hc
    have hh := (mem_genuineDiaryTypes m A c).mp hc
    simpa [P,orderedPresentations,copyPredicate] using hh.2
  rw [Finset.card_eq_sum_card_fiberwise (f := shapePresentation m) (s := S) (t := P) hm]
  apply Finset.sum_congr rfl
  intro B hB
  have hmark : Nonempty (Markings A B) := by simpa [P,orderedPresentations] using hB
  unfold orderedDiaryCount
  congr 1
  ext c
  simp only [S,genuineDiaryTypes,genuineShapes,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨hg,_⟩,he⟩
    exact ⟨hg,he⟩
  · rintro ⟨hg,he⟩
    exact ⟨⟨hg,by unfold copyPredicate; rw [he]; exact hmark⟩,he⟩

end ThreeUniformDiaries.DenseMatrix
