import DenseMatrix.WedgeRamsey
import RamseySpace.TwoSorted.Diagonal
import RamseySpace.TwoSorted.AbstractRamsey
import RamseySpace.AbstractEllentuck

/-!
# Full Ellentuck and Souslin closure, not only Borel pigeonhole

Use the pinned heterogeneous HDHL theorem to construct the actual
A.1--A.4 structure for arbitrary locally finite pruned rooted trees.
The diagonal Abstract Ramsey theorem supplies genuine Souslin closure.
We additionally identify its conclusion with the topological Baire
property, on literal nonempty basic neighbourhoods.

No assertion about the intrinsic diary-copy space is made here.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Milliken Milliken.GeneralTree
open RamseySpace
open scoped Classical

noncomputable def generalRamsey (U : AmbientTree) :
    AbstractRamseySpace (generalApproximationSystem U) :=
  abstractRamseySpace_of_pigeonhole U
    (generalPigeonhole_of_boundaryProductHL U
      (boundaryProductHL_of_all_heterogeneousHDHL U
        (fun d P hd => heterogeneousHDHL_unconditional d hd U P)))

section Abstract
variable {S : ApproximationSystem}

/-- The reverse direction of the topological Ellentuck assertion:
a Ramsey-null set has nowhere dense closure. No fusion axiom is
needed for this direction. -/
theorem nowhereDense_of_basicNull {X : Set S.Point}
    (h : IsRamseyNullOnBasicNeighborhoods X) :
    @IsNowhereDense S.Point S.ellentuckTopology X := by
  letI : TopologicalSpace S.Point := S.ellentuckTopology
  change interior (closure X) = ∅
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hopen : IsOpen (interior (closure X)) := isOpen_interior
  have hloc : S.IsEllentuckOpen (interior (closure X)) :=
    (S.isOpen_ellentuck_iff _).mp hopen
  obtain ⟨n,a,A,hxa,hsub⟩ := hloc hx
  obtain ⟨B,hBa,hdis⟩ := h a A ⟨x,hxa⟩
  have hBB : B ∈ S.neighborhood a B := ⟨S.le_refl B,hBa.2⟩
  have hBC : B ∈ closure X := interior_subset (hsub hBa)
  have ho : IsOpen (S.neighborhood a B) := S.isOpen_neighborhood a B
  have hh := (mem_closure_iff.mp hBC) (S.neighborhood a B) ho hBB
  obtain ⟨z,hz⟩ := hh
  exact (Set.disjoint_left.mp hdis) hz.1 hz.2

/-- A Ramsey set is open modulo a Ramsey-null set. This gives the
reverse implication of the literal Baire-property equivalence. -/
theorem baire_of_basicRamsey {X : Set S.Point}
    (h : IsRamseyOnBasicNeighborhoods X) :
    @BaireMeasurableSet S.Point S.ellentuckTopology X := by
  letI : TopologicalSpace S.Point := S.ellentuckTopology
  have hnull : IsRamseyNullOnBasicNeighborhoods (X \ interior X) := by
    intro n a A hne
    obtain ⟨B,hB,hhom⟩ := h a A hne
    refine ⟨B,hB,?_⟩
    rw [Set.disjoint_left]
    intro z hz hz'
    rcases hhom with hsub | hdis
    · have hinside : S.neighborhood a B ⊆ interior X :=
        interior_maximal hsub (S.isOpen_neighborhood a B)
      exact hz'.2 (hinside hz)
    · exact (Set.disjoint_left.mp hdis) hz hz'.1
  have hmeagre : IsMeagre (X \ interior X) :=
    (nowhereDense_of_basicNull hnull).isMeagre
  have he : X = interior X ∪ (X \ interior X) := by
    ext x
    constructor
    · intro hx
      by_cases hi : x ∈ interior X
      · exact Or.inl hi
      · exact Or.inr ⟨hx,hi⟩
    · rintro (hi | hx)
      · exact interior_subset hi
      · exact hx.1
  rw [he]
  exact isOpen_interior.baireMeasurableSet.union hmeagre.baireMeasurableSet

theorem full_baire_iff (R : AbstractRamseySpace S)
    (hc : S.IsMetricallyClosed) (X : Set S.Point) :
    @BaireMeasurableSet S.Point S.ellentuckTopology X ↔
      IsRamseyOnBasicNeighborhoods X :=
  ⟨(abstractEllentuck_onBasicNeighborhoods R hc).1 X,baire_of_basicRamsey⟩

theorem full_meagre_iff (R : AbstractRamseySpace S)
    (hc : S.IsMetricallyClosed) (X : Set S.Point) :
    @_root_.IsMeagre S.Point S.ellentuckTopology X ↔
      IsRamseyNullOnBasicNeighborhoods X := by
  letI : TopologicalSpace S.Point := S.ellentuckTopology
  exact ⟨(abstractEllentuck_onBasicNeighborhoods R hc).2 X,
    fun h => (nowhereDense_of_basicNull h).isMeagre⟩

/-- Arbitrary Souslin schemes of Ramsey sets, not merely schemes of
open or Borel sets. The two-sorted proof is used on the diagonal. -/
theorem basic_souslin (R : AbstractRamseySpace S)
    (hc : S.IsMetricallyClosed) (A : Souslin.Scheme S.Point)
    (hA : ∀ s, IsRamseyOnBasicNeighborhoods (A s)) :
    IsRamseyOnBasicNeighborhoods (Souslin.operation A) := by
  apply (isRamsey_iff_onBasicNeighborhoods R _).mp
  apply (TwoSorted.diagonal_isRamsey_iff R _).mp
  exact TwoSorted.abstractRamsey_souslin
    (TwoSorted.diagonalAbstractRamseySystem R) hc A
    (fun s => (TwoSorted.diagonal_isRamsey_iff R _).mpr
      ((isRamsey_iff_onBasicNeighborhoods R _).mpr (hA s)))

theorem basic_compl (R : AbstractRamseySpace S)
    {X : Set S.Point} (h : IsRamseyOnBasicNeighborhoods X) :
    IsRamseyOnBasicNeighborhoods Xᶜ := by
  have hr : IsRamsey R X := (isRamsey_iff_onBasicNeighborhoods R X).mpr h
  intro n a A hne
  exact (isRamsey_iff_onBasicNeighborhoods R Xᶜ).mp (IsRamsey.compl R hr) a A hne

theorem basic_iUnion (R : AbstractRamseySpace S)
    (hc : S.IsMetricallyClosed) (A : Nat → Set S.Point)
    (hA : ∀ i, IsRamseyOnBasicNeighborhoods (A i)) :
    IsRamseyOnBasicNeighborhoods (⋃ i, A i) := by
  apply (isRamsey_iff_onBasicNeighborhoods R _).mp
  apply (TwoSorted.diagonal_isRamsey_iff R _).mp
  exact TwoSorted.abstractRamsey_iUnion
    (TwoSorted.diagonalAbstractRamseySystem R) hc A
    (fun i => (TwoSorted.diagonal_isRamsey_iff R _).mpr
      ((isRamsey_iff_onBasicNeighborhoods R _).mpr (hA i)))

/-- Open sets in the approximation (metric) topology. This
finite-coordinate formulation is the cylinder basis, not the
Ellentuck topology. Every such open set is Ellentuck-open. -/
def PrefixOpen (X : Set S.Point) : Prop :=
  ∀ x ∈ X, ∃ n : Nat, ∀ y, S.approx n y = S.approx n x → y ∈ X

theorem prefixOpen_ellentuck {X : Set S.Point}
    (h : PrefixOpen (S := S) X) : S.IsEllentuckOpen X := by
  intro x hx
  obtain ⟨n,hn⟩ := h x hx
  exact ⟨n,S.approx n x,x, S.self_mem_levelNeighborhood n x,
    fun y hy => hn y hy.2⟩

theorem prefixOpen_ramsey (R : AbstractRamseySpace S)
    (hc : S.IsMetricallyClosed) {X : Set S.Point}
    (h : PrefixOpen (S := S) X) : IsRamseyOnBasicNeighborhoods X := by
  letI : TopologicalSpace S.Point := S.ellentuckTopology
  intro n a A hne
  exact (full_baire_iff R hc X).mp
    (((S.isOpen_ellentuck_iff X).mpr (prefixOpen_ellentuck h)).baireMeasurableSet) a A hne

/-- Simultaneously decide a finite family in a *nonempty* literal
basic neighbourhood, retaining the same approximation. -/
theorem decide_family {I : Type*} [DecidableEq I]
    (sets : I → Set S.Point) (F : Finset I)
    (h : ∀ i ∈ F, IsRamseyOnBasicNeighborhoods (sets i))
    {n : Nat} (a : S.Approx n) (A : S.Point)
    (hne : (S.neighborhood a A).Nonempty) :
    ∃ B ∈ S.neighborhood a A, ∀ i ∈ F,
      S.neighborhood a B ⊆ sets i ∨ Disjoint (S.neighborhood a B) (sets i) := by
  induction F using Finset.induction_on generalizing A with
  | empty =>
    obtain ⟨B,hB⟩ := hne
    exact ⟨B,hB,by simp⟩
  | @insert i F hi ih =>
    have hi' : IsRamseyOnBasicNeighborhoods (sets i) := h i (Finset.mem_insert_self _ _)
    obtain ⟨B,hB,hBi⟩ := hi' a A hne
    have hneB : (S.neighborhood a B).Nonempty := ⟨B,S.le_refl B,hB.2⟩
    obtain ⟨C,hC,hCF⟩ := ih
      (fun j hj => h j (Finset.mem_insert_of_mem hj)) B hneB
    refine ⟨C,S.neighborhood_mono hB.1 hC,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rcases hBi with hsub | hd
      · exact Or.inl ((S.neighborhood_mono hC.1).trans hsub)
      · exact Or.inr (hd.mono_left (S.neighborhood_mono hC.1))
    · exact hCF j hj

theorem finite_colouring {colors : Nat} (χ : S.Point → Fin colors)
    (h : ∀ k, IsRamseyOnBasicNeighborhoods {x | χ x = k})
    {n : Nat} (a : S.Approx n) (A : S.Point)
    (hne : (S.neighborhood a A).Nonempty) :
    ∃ B ∈ S.neighborhood a A, ∃ k : Fin colors,
      ∀ x ∈ S.neighborhood a B, χ x = k := by
  obtain ⟨B,hB,hh⟩ := decide_family (fun k => {x | χ x = k})
    (Finset.univ : Finset (Fin colors)) (fun i _ => h i) a A hne
  refine ⟨B,hB,χ B,?_⟩
  have hBB : B ∈ S.neighborhood a B := ⟨S.le_refl B,hB.2⟩
  rcases hh (χ B) (Finset.mem_univ _) with hp | hn
  · exact hp
  · exact ((Set.disjoint_left.mp hn) hBB rfl).elim

end Abstract

/-- Main full topological statement for the actual scalar tree
space. Rooted vector reservoirs are the fixed-root wedge instance. -/
theorem general_full_ellentuck (U : AmbientTree) :
    (∀ X : Set (StrongSubtree U),
      @BaireMeasurableSet _ (generalApproximationSystem U).ellentuckTopology X ↔
        IsRamseyOnBasicNeighborhoods (S := generalApproximationSystem U) X) ∧
    (∀ X : Set (StrongSubtree U),
      @_root_.IsMeagre _ (generalApproximationSystem U).ellentuckTopology X ↔
        IsRamseyNullOnBasicNeighborhoods (S := generalApproximationSystem U) X) ∧
    (∀ A : Souslin.Scheme (StrongSubtree U),
      (∀ s, IsRamseyOnBasicNeighborhoods (S := generalApproximationSystem U) (A s)) →
        IsRamseyOnBasicNeighborhoods (S := generalApproximationSystem U) (Souslin.operation A)) :=
  ⟨full_baire_iff (generalRamsey U) (generalIsMetricallyClosed U),
    full_meagre_iff (generalRamsey U) (generalIsMetricallyClosed U),
    fun A h => basic_souslin (generalRamsey U) (generalIsMetricallyClosed U) A h⟩

end ThreeUniformDiaries.DenseMatrix.Appendix
