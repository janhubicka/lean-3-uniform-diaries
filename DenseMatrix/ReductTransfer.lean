import DenseMatrix.ActualDegreeRanges
import DenseMatrix.FiniteLeafReductExistence

/-! Isomorphism invariance of the actual labelled and unlabelled
palette problems. This makes the passage from an arbitrary enumerated
universal hypergraph to its isomorphic diary leaf reduct explicit.
No homogeneity or order preservation of the reduct self-maps is used. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority FiniteMarkingTorsor
namespace ReductTransfer

abbrev Relation3 (α : Type*) := α → α → α → Prop

structure RelIso {α β : Type*} (R : Relation3 α) (S : Relation3 β) where
  equiv : α ≃ β
  edge_iff : ∀ x y z, R x y z ↔ S (equiv x) (equiv y) (equiv z)

def RelIso.symm {α β : Type*} {R : Relation3 α} {S : Relation3 β}
    (e : RelIso R S) : RelIso S R :=
  ⟨e.equiv.symm,fun x y z => by
    simpa only [Equiv.apply_symm_apply] using
      (e.edge_iff (e.equiv.symm x) (e.equiv.symm y) (e.equiv.symm z)).symm⟩

structure RelSelf {α : Type*} (R : Relation3 α) where
  toFun : α → α
  injective : Function.Injective toFun
  edge_iff : ∀ x y z, R x y z ↔ R (toFun x) (toFun y) (toFun z)

def RelIso.conjugate {α β : Type*} {R : Relation3 α} {S : Relation3 β}
    (e : RelIso R S) (f : RelSelf R) : RelSelf S :=
  ⟨fun y => e.equiv (f.toFun (e.equiv.symm y)),
    e.equiv.injective.comp (f.injective.comp e.equiv.symm.injective),
    fun x y z =>
      (e.symm.edge_iff x y z).trans
        ((f.edge_iff _ _ _).trans (e.edge_iff _ _ _))⟩

theorem RelIso.conjugate_range {α β : Type*} {R : Relation3 α} {S : Relation3 β}
    (e : RelIso R S) (f : RelSelf R) (x : α) :
    e.equiv x ∈ Set.range (e.conjugate f).toFun ↔ x ∈ Set.range f.toFun := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨e.equiv.symm y,e.equiv.injective hy⟩
  · rintro ⟨y,rfl⟩
    exact ⟨e.equiv y,by simp [RelIso.conjugate]⟩

def Copies {α : Type*} (R : Relation3 α) (m : Nat) (A : Presentation m) :=
  {v : Fin m → α // Function.Injective v ∧
    ∀ i j k, A i j k = true ↔ R (v i) (v j) (v k)}

noncomputable def RelIso.mapCopy {α β : Type*} {R : Relation3 α} {S : Relation3 β}
    (e : RelIso R S) {m : Nat} {A : Presentation m} (a : Copies R m A) : Copies S m A :=
  ⟨e.equiv ∘ a.val,e.equiv.injective.comp a.property.1,
    fun i j k => (a.property.2 i j k).trans (e.edge_iff _ _ _)⟩

noncomputable def RelIso.copyEquiv {α β : Type*} {R : Relation3 α} {S : Relation3 β}
    (e : RelIso R S) (m : Nat) (A : Presentation m) : Copies R m A ≃ Copies S m A where
  toFun := e.mapCopy
  invFun := e.symm.mapCopy
  left_inv := fun a => Subtype.ext (funext (fun i => e.equiv.symm_apply_apply (a.val i)))
  right_inv := fun a => Subtype.ext (funext (fun i => e.equiv.apply_symm_apply (a.val i)))

noncomputable def vertices {α : Type*} {R : Relation3 α} {m : Nat} {A : Presentation m}
    (a : Copies R m A) : Finset α := by
  classical
  exact Finset.univ.image a.val

/-- The unlabelled domain consists of exactly the images of induced
labelled embeddings, not arbitrary sets with a prescribed size. -/
abbrev ImageCopies {α : Type*} (R : Relation3 α) (m : Nat) (A : Presentation m) :=
  ↥(Set.range (vertices (R := R) (A := A)))

noncomputable def RelIso.mapImage {α β : Type*} {R : Relation3 α} {S : Relation3 β}
    (e : RelIso R S) {m : Nat} {A : Presentation m}
    (L : ImageCopies R m A) : ImageCopies S m A := by
  classical
  refine ⟨L.val.image e.equiv,?_⟩
  obtain ⟨a,ha⟩ := L.property
  refine ⟨e.mapCopy a,?_⟩
  rw [← ha]
  simp [vertices,RelIso.mapCopy,Finset.image_image,Function.comp_def]

noncomputable def RelIso.imageEquiv {α β : Type*} {R : Relation3 α} {S : Relation3 β}
    (e : RelIso R S) (m : Nat) (A : Presentation m) : ImageCopies R m A ≃ ImageCopies S m A where
  toFun := e.mapImage
  invFun := e.symm.mapImage
  left_inv := by
    classical
    intro L
    apply Subtype.ext
    change (L.val.image e.equiv).image e.equiv.symm = L.val
    rw [Finset.image_image]
    simp
  right_inv := by
    classical
    intro L
    apply Subtype.ext
    change (L.val.image e.equiv.symm).image e.equiv = L.val
    rw [Finset.image_image]
    simp

def good {α X : Type*} (R : Relation3 α) (V : X → Finset α) (Y : Set X) : Prop :=
  ∃ f : RelSelf R, Y = {x | ∀ v ∈ V x, v ∈ Set.range f.toFun}

theorem good_conjugate {α β X Y : Type*} {R : Relation3 α} {S : Relation3 β}
    (e : RelIso R S) (j : X ≃ Y) (V : X → Finset α) (W : Y → Finset β)
    (hV : ∀ x, W (j x) = (V x).map e.equiv.toEmbedding)
    (Z : Set X) :
    good R V Z ↔ good S W (j '' Z) := by
  classical
  have hstep (f : RelSelf R) (x : X) :
      (∀ v ∈ V x, v ∈ Set.range f.toFun) ↔
      (∀ w ∈ W (j x), w ∈ Set.range (e.conjugate f).toFun) := by
    rw [hV]
    constructor
    · intro h w hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
      exact (e.conjugate_range f v).mpr (h v hv)
    · intro h v hv
      exact (e.conjugate_range f v).mp
        (h (e.equiv v) (Finset.mem_map.mpr ⟨v,hv,rfl⟩))
  constructor
  · rintro ⟨f,rfl⟩
    refine ⟨e.conjugate f,?_⟩
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (hstep f x).mp hx
    · intro hy
      refine ⟨j.symm y,?_,j.apply_symm_apply y⟩
      apply (hstep f (j.symm y)).mpr
      change ∀ w ∈ W y, w ∈ Set.range (e.conjugate f).toFun at hy
      simpa only [Equiv.apply_symm_apply] using hy
  · rintro ⟨g,hg⟩
    refine ⟨e.symm.conjugate g,?_⟩
    ext x
    have hx : x ∈ Z ↔ j x ∈ j '' Z := by
      constructor
      · intro h
        exact ⟨x,h,rfl⟩
      · rintro ⟨y,hy,he⟩
        exact j.injective he ▸ hy
    rw [hx,hg]
    change (∀ w ∈ W (j x), w ∈ Set.range g.toFun) ↔
      (∀ v ∈ V x, v ∈ Set.range (e.symm.conjugate g).toFun)
    rw [hV]
    constructor
    · intro h v hv
      have hh := (e.symm.conjugate_range g (e.equiv v)).mpr
        (h (e.equiv v) (Finset.mem_map.mpr ⟨v,hv,rfl⟩))
      simpa only [RelIso.symm,Equiv.symm_apply_apply] using hh
    · intro h w hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
      apply (e.symm.conjugate_range g (e.equiv v)).mp
      simpa only [RelIso.symm,Equiv.symm_apply_apply] using h v hv

theorem labelled_bound_invariant {α β : Type*} {R : Relation3 α} {S : Relation3 β}
    (e : RelIso R S) (m : Nat) (A : Presentation m) (d : Nat) :
    ExactTypeDegrees.IsBound (good R (vertices (R := R) (A := A))) d ↔
      ExactTypeDegrees.IsBound (good S (vertices (R := S) (A := A))) d := by
  classical
  apply bound_equiv (e.copyEquiv m A) _ _ _ d
  have hV (x : Copies R m A) :
      vertices (e.copyEquiv m A x) = (vertices x).map e.equiv.toEmbedding := by
    change Finset.univ.image (e.equiv ∘ x.val) = (Finset.univ.image x.val).map e.equiv.toEmbedding
    rw [Finset.map_eq_image,Finset.image_image] <;> rfl
  exact good_conjugate e (e.copyEquiv m A) vertices vertices hV

theorem unlabelled_bound_invariant {α β : Type*} {R : Relation3 α} {S : Relation3 β}
    (e : RelIso R S) (m : Nat) (A : Presentation m) (d : Nat) :
    ExactTypeDegrees.IsBound (good R (fun L : ImageCopies R m A => L.val)) d ↔
      ExactTypeDegrees.IsBound (good S (fun L : ImageCopies S m A => L.val)) d := by
  classical
  apply bound_equiv (e.imageEquiv m A) _ _ _ d
  have hV (L : ImageCopies R m A) :
      (e.imageEquiv m A L).val = L.val.map e.equiv.toEmbedding := by
    change L.val.image e.equiv = L.val.map e.equiv.toEmbedding
    rw [Finset.map_eq_image] <;> rfl
  exact good_conjugate e (e.imageEquiv m A) (fun L => L.val) (fun L => L.val) hV

abbrev leafRel (K : Ordered3Graph Nat) : Relation3 (Leaves K) :=
  fun x y z => symmetricEdge K x.val y.val z.val

/-- The new exact leaf-reduct existence endpoint gives a literal
isomorphism of the symmetric ternary relations. -/
theorem exists_leaf_iso (H : Ordered3Graph Nat) :
    ∃ K : Ordered3Graph Nat, RoleDiary K ∧ Nonempty (RelIso (symmetricEdge H) (leafRel K)) := by
  obtain ⟨K,D,f,hf,hs⟩ := CountableSupport.exists_countable_diary H
  let e : Nat ≃ Leaves K := Equiv.ofBijective (fun x => ⟨f x,hf x⟩)
    ⟨fun x y h => f.strictMono.injective (congrArg Subtype.val h),
      fun y => by
        obtain ⟨x,hx⟩ := hs y.val y.property
        exact ⟨x,Subtype.ext hx⟩⟩
  refine ⟨K,D,⟨⟨e,?_⟩⟩⟩
  intro x y z
  exact symmetricEdge_of_ordered_tests f.toFun x y z
    (fun _ _ _ _ => f.strictMono.lt_iff_lt)
    (fun _ _ _ _ _ _ hab hbc => f.edge_iff hab hbc)

end ReductTransfer
end ThreeUniformDiaries.DenseMatrix
