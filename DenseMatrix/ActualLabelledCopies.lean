import DenseMatrix.ActualLeafPresentations

/-!
# Actual labelled copies are the marking fibres

The increasing enumeration is a bijection onto the actual finite
leaf set. An arbitrary induced labelled copy, without a numerical
order requirement, therefore corresponds to a unique permutation
of that enumeration preserving the source ternary relation.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority FiniteMarkingTorsor

noncomputable def leafEnum {K : Ordered3Graph Nat} {m : Nat} (L : LeafSets K m) :
    Fin m → Nat := fun i => finiteSupportIndex L.val i.val

theorem leafEnum_mem {K : Ordered3Graph Nat} {m : Nat} (L : LeafSets K m) (i : Fin m) :
    leafEnum L i ∈ L.val :=
  finiteSupportIndex_mem L.val i.val (by rw [L.property.1]; exact i.isLt)

theorem leafEnum_injective {K : Ordered3Graph Nat} {m : Nat} (L : LeafSets K m) :
    Function.Injective (leafEnum L) := by
  intro i j h
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hlt | he | hgt
  · have hh := finiteSupportIndex_strictMono L.val i.val j.val hlt
      (by rw [L.property.1]; exact j.isLt)
    exact (ne_of_lt hh h).elim
  · exact he
  · have hh := finiteSupportIndex_strictMono L.val j.val i.val hgt
      (by rw [L.property.1]; exact i.isLt)
    exact (ne_of_gt hh h).elim

theorem leafEnum_surjective_on {K : Ordered3Graph Nat} {m : Nat}
    (L : LeafSets K m) (x : Nat) (hx : x ∈ L.val) :
    ∃ i : Fin m, leafEnum L i = x := by
  obtain ⟨i,hi,he⟩ := finiteSupportIndex_surjective_on L.val x hx
  exact ⟨⟨i,by rw [← L.property.1]; exact hi⟩,he⟩

noncomputable def leafEnumEquiv {K : Ordered3Graph Nat} {m : Nat} (L : LeafSets K m) :
    Fin m ≃ ↥L.val :=
  Equiv.ofBijective (fun i => ⟨leafEnum L i,leafEnum_mem L i⟩)
    ⟨fun i j h => leafEnum_injective L (congrArg Subtype.val h),by
      intro x
      obtain ⟨i,hi⟩ := leafEnum_surjective_on L x.val x.property
      exact ⟨i,Subtype.ext hi⟩⟩

def LabelledCopies (K : Ordered3Graph Nat) (m : Nat) (A : Presentation m) : Type :=
  {v : Fin m → Nat // Function.Injective v ∧ (∀ i, IsLeaf K (v i)) ∧
    ∀ i j k, A i j k = @decide (symmetricEdge K (v i) (v j) (v k)) (Classical.propDecidable _)}

abbrev MarkedCopies (K : Ordered3Graph Nat) (m : Nat) (A : Presentation m) :=
  MarkedTypeTransfer.Marked (UnmarkedDegrees.typeOf (K := K) m (copyPredicate m A))
    (markingPredicate m A)

noncomputable def decodeMarking {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (A : Presentation m) (p : MarkedCopies K m A) : LabelledCopies K m A := by
  classical
  let L : LeafSets K m := p.val.1.val
  let σ := p.val.2
  have hm : IsMarking A (actualPresentation L) σ := by
    have hh : IsMarking A (shapePresentation m (leafShape K m L)) σ := p.property
    rw [shapePresentation_actual D m L] at hh
    exact hh
  refine ⟨fun i => leafEnum L (σ i), (leafEnum_injective L).comp σ.injective,?_ ,?_⟩
  · intro i
    exact L.property.2 _ (leafEnum_mem L (σ i))
  · intro i j k
    exact hm i j k

theorem decodeMarking_range {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (A : Presentation m) (p : MarkedCopies K m A) :
    Finset.univ.image (decodeMarking D m A p).val = p.val.1.val.val := by
  classical
  let L : LeafSets K m := p.val.1.val
  let σ := p.val.2
  change Finset.univ.image (fun i => leafEnum L (σ i)) = L.val
  ext x
  constructor
  · rintro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact leafEnum_mem L (σ i)
  · intro hx
    obtain ⟨i,hi⟩ := leafEnum_surjective_on L x hx
    exact Finset.mem_image.mpr ⟨σ.symm i,Finset.mem_univ _,by simpa only [Equiv.apply_symm_apply] using hi⟩

theorem decodeMarking_injective {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (A : Presentation m) : Function.Injective (decodeMarking D m A) := by
  classical
  intro p q he
  have hL : p.val.1.val.val = q.val.1.val.val :=
    (decodeMarking_range D m A p).symm.trans
      ((congrArg (fun v : LabelledCopies K m A => Finset.univ.image v.val) he).trans
        (decodeMarking_range D m A q))
  have hL' : p.val.1 = q.val.1 := Subtype.ext (Subtype.ext hL)
  apply Subtype.ext
  apply Prod.ext hL'
  ext i
  have hv := congrFun (congrArg Subtype.val he) i
  change leafEnum p.val.1.val (p.val.2 i) = leafEnum q.val.1.val (q.val.2 i) at hv
  rw [hL'] at hv
  exact congrArg Fin.val (leafEnum_injective q.val.1.val hv)

theorem decodeMarking_surjective {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (A : Presentation m) : Function.Surjective (decodeMarking D m A) := by
  classical
  intro v
  let S : Finset Nat := Finset.univ.image v.val
  have hcard : S.card = m := by
    simp [S,Finset.card_image_of_injective _ v.property.1]
  let L : LeafSets K m := ⟨S,hcard,by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact v.property.2.1 i⟩
  let e : Fin m ≃ ↥S := Equiv.ofBijective
    (fun i => ⟨v.val i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun i j h => v.property.1 (congrArg Subtype.val h),by
      intro x
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i,Subtype.ext hi⟩⟩
  let σ : Equiv.Perm (Fin m) := e.trans (leafEnumEquiv L).symm
  have hσ (i : Fin m) : leafEnum L (σ i) = v.val i := by
    have he := (leafEnumEquiv L).apply_symm_apply (e i)
    exact congrArg Subtype.val he
  have hm : IsMarking A (actualPresentation L) σ := by
    intro i j k
    change A i j k = decide (symmetricEdge K (leafEnum L (σ i))
      (leafEnum L (σ j)) (leafEnum L (σ k)))
    rw [hσ i,hσ j,hσ k]
    exact v.property.2.2 i j k
  have hm' : IsMarking A (shapePresentation m (leafShape K m L)) σ := by
    rw [shapePresentation_actual D m L]
    exact hm
  let p : MarkedCopies K m A := ⟨(⟨L,⟨⟨σ,hm'⟩⟩⟩,σ),hm'⟩
  refine ⟨p,Subtype.ext ?_⟩
  funext i
  exact hσ i

noncomputable def actualMarkedEquiv {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (A : Presentation m) : MarkedCopies K m A ≃ LabelledCopies K m A :=
  Equiv.ofBijective (decodeMarking D m A)
    ⟨decodeMarking_injective D m A,decodeMarking_surjective D m A⟩

/-- The marked equivalence respects membership of the entire
image in every prescribed set of ambient vertices. -/
theorem decodeMarking_in_range {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (A : Presentation m) (p : MarkedCopies K m A) (R : Set Nat) :
    (∀ i, (decodeMarking D m A p).val i ∈ R) ↔
      (∀ x ∈ p.val.1.val.val, x ∈ R) := by
  classical
  have he := decodeMarking_range D m A p
  constructor
  · intro h x hx
    rw [← he] at hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact h i
  · intro h i
    apply h
    rw [← he]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

end ThreeUniformDiaries.DenseMatrix
