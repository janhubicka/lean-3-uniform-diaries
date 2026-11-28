import DenseMatrix.ReductTransfer

/-! The generic relation-copy domains are equivalent to the actual
diary-specific domains already used for the exact degree theorem.
Conjugation of self-maps preserves the whole set of induced copies,
not just the image of a particular chosen labelling. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority FiniteMarkingTorsor
namespace ReductTransfer

def leafValEmbedding (K : Ordered3Graph Nat) : Leaves K ↪ Nat :=
  ⟨Subtype.val,fun _ _ h => Subtype.ext h⟩

noncomputable def copyAdapter (K : Ordered3Graph Nat) (m : Nat) (A : Presentation m) :
    LabelledCopies K m A ≃ Copies (leafRel K) m A := by
  classical
  refine {
    toFun := fun a => ⟨fun i => ⟨a.val i,a.property.2.1 i⟩,
      fun i j h => a.property.1 (congrArg Subtype.val h),by
        intro i j k
        have he := (FlipPartitions.bool_eq_iff _ _).mp (a.property.2.2 i j k)
        simpa only [decide_eq_true_eq] using he⟩
    invFun := fun a => ⟨fun i => (a.val i).val,
      fun i j h => a.property.1 (Subtype.ext h),fun i => (a.val i).property,by
        intro i j k
        apply (FlipPartitions.bool_eq_iff _ _).mpr
        simpa only [decide_eq_true_eq] using a.property.2 i j k⟩
    left_inv := fun a => Subtype.ext rfl
    right_inv := fun a => Subtype.ext (funext (fun i => Subtype.ext rfl))
  }

theorem copyAdapter_vertices {K : Ordered3Graph Nat} {m : Nat} {A : Presentation m}
    (a : LabelledCopies K m A) :
    (vertices (copyAdapter K m A a)).map (leafValEmbedding K) = labelledVertices a := by
  classical
  -- vertices is defined uniformly in an arbitrary carrier, using
  -- classical decidable equality, rather than the subtype instance.
  letI : DecidableEq (Leaves K) := fun x y => Classical.propDecidable (x = y)
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_map.mpr ⟨(copyAdapter K m A a).val i,?_,rfl⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

abbrev UnmarkedCopies (K : Ordered3Graph Nat) (m : Nat) (A : Presentation m) :=
  UnmarkedDegrees.Copies (K := K) m (copyPredicate m A)

noncomputable def forgetLabel {K : Ordered3Graph Nat} (D : RoleDiary K)
    {m : Nat} {A : Presentation m} (a : LabelledCopies K m A) : UnmarkedCopies K m A :=
  ((actualMarkedEquiv D m A).symm a).val.1

theorem forgetLabel_vertices {K : Ordered3Graph Nat} (D : RoleDiary K)
    {m : Nat} {A : Presentation m} (a : LabelledCopies K m A) :
    (forgetLabel D a).val.val = labelledVertices a := by
  have h := decodeMarking_range D m A ((actualMarkedEquiv D m A).symm a)
  change labelledVertices (actualMarkedEquiv D m A ((actualMarkedEquiv D m A).symm a)) =
    (forgetLabel D a).val.val at h
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem forgetLabel_surjective {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (A : Presentation m) :
    Function.Surjective (forgetLabel (m := m) (A := A) D) := by
  intro L
  obtain ⟨p⟩ := L.property
  let b : MarkedCopies K m A := ⟨(L,p.val),p.property⟩
  refine ⟨actualMarkedEquiv D m A b,?_⟩
  unfold forgetLabel
  rw [Equiv.symm_apply_apply]

noncomputable def toUnmarked {K : Ordered3Graph Nat} (D : RoleDiary K)
    {m : Nat} {A : Presentation m} (L : ImageCopies (leafRel K) m A) :
    UnmarkedCopies K m A :=
  forgetLabel D ((copyAdapter K m A).symm (Classical.choose L.property))

theorem toUnmarked_vertices {K : Ordered3Graph Nat} (D : RoleDiary K)
    {m : Nat} {A : Presentation m} (L : ImageCopies (leafRel K) m A) :
    (toUnmarked D L).val.val = L.val.map (leafValEmbedding K) := by
  let a := Classical.choose L.property
  have ha : vertices a = L.val := Classical.choose_spec L.property
  change (forgetLabel D ((copyAdapter K m A).symm a)).val.val = _
  rw [forgetLabel_vertices,← copyAdapter_vertices,Equiv.apply_symm_apply,ha]

noncomputable def imageAdapter {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (A : Presentation m) :
    UnmarkedCopies K m A ≃ ImageCopies (leafRel K) m A := by
  classical
  apply Equiv.symm
  apply Equiv.ofBijective (toUnmarked D)
  constructor
  · intro L M he
    apply Subtype.ext
    have hh := congrArg (fun x : UnmarkedCopies K m A => x.val.val) he
    rw [toUnmarked_vertices D L,toUnmarked_vertices D M] at hh
    exact Finset.map_injective _ hh
  · intro L
    obtain ⟨a,rfl⟩ := forgetLabel_surjective D m A L
    let b := copyAdapter K m A a
    let M : ImageCopies (leafRel K) m A := ⟨vertices b,⟨b,rfl⟩⟩
    refine ⟨M,Subtype.ext (Subtype.ext ?_)⟩
    rw [toUnmarked_vertices,forgetLabel_vertices]
    exact copyAdapter_vertices a

theorem imageAdapter_vertices {K : Ordered3Graph Nat} (D : RoleDiary K)
    {m : Nat} {A : Presentation m} (L : UnmarkedCopies K m A) :
    (imageAdapter D m A L).val.map (leafValEmbedding K) = L.val.val := by
  let M := imageAdapter D m A L
  have he : toUnmarked D M = L := (imageAdapter D m A).symm_apply_apply L
  rw [← toUnmarked_vertices D M,he]

def relSelfOfLeaf {K : Ordered3Graph Nat} (f : LeafSelfEmbedding K) : RelSelf (leafRel K) :=
  ⟨f.toFun,f.injective,f.edge_iff⟩

def leafSelfOfRel {K : Ordered3Graph Nat} (f : RelSelf (leafRel K)) : LeafSelfEmbedding K :=
  ⟨f.toFun,f.injective,f.edge_iff⟩

theorem range_leaf_projection {K : Ordered3Graph Nat} (f : LeafSelfEmbedding K)
    (x : Leaves K) :
    x ∈ Set.range (relSelfOfLeaf f).toFun ↔ x.val ∈ f.range := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,congrArg Subtype.val hy⟩
  · rintro ⟨y,hy⟩
    exact ⟨y,Subtype.ext hy⟩

theorem projected_membership {K : Ordered3Graph Nat} (f : LeafSelfEmbedding K)
    (S : Finset (Leaves K)) :
    (∀ x ∈ S.map (leafValEmbedding K), x ∈ f.range) ↔
      ∀ x ∈ S, x ∈ Set.range (relSelfOfLeaf f).toFun := by
  constructor
  · intro h x hx
    exact (range_leaf_projection f x).mpr (h x.val (Finset.mem_map.mpr ⟨x,hx,rfl⟩))
  · intro h x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact (range_leaf_projection f y).mp (h y hy)

theorem good_projected {K : Ordered3Graph Nat} {X Y : Type*}
    (e : X ≃ Y) (V : X → Finset Nat) (W : Y → Finset (Leaves K))
    (hV : ∀ x, (W (e x)).map (leafValEmbedding K) = V x) (Z : Set X) :
    selfGood (K := K) V Z ↔ good (leafRel K) W (e '' Z) := by
  constructor
  · rintro ⟨f,rfl⟩
    refine ⟨relSelfOfLeaf f,?_⟩
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      apply (projected_membership f (W (e x))).mp
      rwa [hV]
    · intro hy
      refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
      change ∀ w ∈ W y, w ∈ Set.range (relSelfOfLeaf f).toFun at hy
      have hh := (projected_membership f (W y)).mpr hy
      have hv := hV (e.symm y)
      rw [Equiv.apply_symm_apply] at hv
      rwa [hv] at hh
  · rintro ⟨g,hg⟩
    let f := leafSelfOfRel g
    refine ⟨f,?_⟩
    ext x
    have he : x ∈ Z ↔ e x ∈ e '' Z := by
      constructor
      · exact fun h => ⟨x,h,rfl⟩
      · rintro ⟨y,hy,he⟩
        exact e.injective he ▸ hy
    rw [he,hg]
    change (∀ y ∈ W (e x), y ∈ Set.range g.toFun) ↔ ∀ v ∈ V x, v ∈ f.range
    rw [← hV x]
    exact (projected_membership f (W (e x))).symm

theorem leaf_labelled_bound {K : Ordered3Graph Nat} (D : RoleDiary K)
    (hu : UniversalRange K {x | IsLeaf K x}) (m : Nat) (A : Presentation m) (d : Nat) :
    ExactTypeDegrees.IsBound (good (leafRel K) (vertices (R := leafRel K) (A := A))) d ↔
      (genuineDiaryTypes m A).card * Fintype.card (Aut A) ≤ d := by
  have h := bound_equiv (copyAdapter K m A) _ _
    (good_projected (copyAdapter K m A) labelledVertices vertices copyAdapter_vertices) d
  exact h.symm.trans (actual_labelled_degree D m A hu d)

theorem leaf_unlabelled_bound {K : Ordered3Graph Nat} (D : RoleDiary K)
    (hu : UniversalRange K {x | IsLeaf K x}) (m : Nat) (A : Presentation m) (d : Nat) :
    ExactTypeDegrees.IsBound (good (leafRel K) (fun L : ImageCopies (leafRel K) m A => L.val)) d ↔
      (genuineDiaryTypes m A).card ≤ d := by
  have h := bound_equiv (imageAdapter D m A) _ _
    (good_projected (imageAdapter D m A) (fun L => L.val.val) (fun L => L.val)
      (imageAdapter_vertices D)) d
  exact h.symm.trans (actual_unlabelled_degree D m A hu d)

theorem leaf_universal_of_iso {H K : Ordered3Graph Nat}
    (e : RelIso (symmetricEdge H) (leafRel K)) (hu : Nonempty (UnorderedMap markerGeneric.graph H)) :
    UniversalRange K {x | IsLeaf K x} := by
  obtain ⟨p⟩ := hu
  refine ⟨⟨fun i => (e.equiv (p i)).val,?_,?_⟩,?_⟩
  · intro i j h
    exact p.inj (e.equiv.injective (Subtype.ext h))
  · intro i j k hij hjk
    exact (p.edge_iff i j k hij hjk).trans (e.edge_iff _ _ _)
  · intro i
    exact (e.equiv (p i)).property

/-- The exact degree formula in the manuscript, literally on
any countable universal unordered hypergraph and its ordinary
induced labelled copies and unlabelled image copies. -/
theorem universal_hypergraph_degrees (H : Ordered3Graph Nat)
    (hu : Nonempty (UnorderedMap markerGeneric.graph H))
    (m : Nat) (A : Presentation m) (d : Nat) :
    (ExactTypeDegrees.IsBound (good (symmetricEdge H) (vertices (R := symmetricEdge H) (A := A))) d ↔
      (genuineDiaryTypes m A).card * Fintype.card (Aut A) ≤ d) ∧
    (ExactTypeDegrees.IsBound (good (symmetricEdge H)
      (fun L : ImageCopies (symmetricEdge H) m A => L.val)) d ↔
      (genuineDiaryTypes m A).card ≤ d) := by
  obtain ⟨K,D,⟨e⟩⟩ := exists_leaf_iso H
  have huK := leaf_universal_of_iso e hu
  exact ⟨(labelled_bound_invariant e m A d).trans (leaf_labelled_bound D huK m A d),
    (unlabelled_bound_invariant e m A d).trans (leaf_unlabelled_bound D huK m A d)⟩

end ReductTransfer
end ThreeUniformDiaries.DenseMatrix
