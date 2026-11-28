import DenseMatrix.OptimalArityCanonical

/-! The actual relational-language formulation of optimal arity.
All relation symbols are permitted, even infinitely many. Realized
finite diagrams are finite by the assumed big Ramsey property.
Locality includes repetitions and arity zero. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority FiniteMarkingTorsor BigRamseyStructure
namespace OptimalArity

abbrev CandidateDiagram (L : FirstOrder.Language) (m : Nat) :=
  ∀ n : Nat, L.Relations n → (Fin n → Fin m) → Prop

def candidateDiagram {K : Ordered3Graph Nat} {L : FirstOrder.Language}
    (M : L.Structure (Leaves K)) {m : Nat} (a : EmptyCopies K m) :
    CandidateDiagram L m :=
  fun n r u => M.RelMap r (fun i => ⟨a.val (u i),a.property.2.1 (u i)⟩)

abbrev CandidateColor {K : Ordered3Graph Nat} {L : FirstOrder.Language}
    (M : L.Structure (Leaves K)) (m : Nat) :=
  ↥(Set.range (candidateDiagram (m := m) M))

def candidateType {K : Ordered3Graph Nat} {L : FirstOrder.Language}
    (M : L.Structure (Leaves K)) {m : Nat} (a : EmptyCopies K m) :
    CandidateColor M m := ⟨candidateDiagram M a,⟨a,rfl⟩⟩

theorem candidate_surjective {K : Ordered3Graph Nat} {L : FirstOrder.Language}
    (M : L.Structure (Leaves K)) (m : Nat) :
    Function.Surjective (candidateType (m := m) M) := by
  rintro ⟨t,⟨a,rfl⟩⟩
  exact ⟨a,rfl⟩

/-- Every candidate relation on eight labelled vertices factors
through a proper subset of at most seven distinct vertices.
This uses the actual model's relation maps, not a hypothesis
that expansion colours are already local. -/
theorem candidate_locality {K : Ordered3Graph Nat} {L : FirstOrder.Language}
    (M : L.Structure (Leaves K)) (harity : ∀ n, L.Relations n → n ≤ 7)
    (a b : EmptyCopies K 8)
    (h : ∀ n ≤ 7, ∀ u : Fin n → Fin 8, ∀ hi : Function.Injective u,
      candidateType M (restrict a u hi) = candidateType M (restrict b u hi)) :
    candidateType M a = candidateType M b := by
  classical
  apply Subtype.ext
  funext n r w
  let S := Finset.univ.image w
  have hS : S.card ≤ 7 := by
    have hc := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := w)
    simp only [Finset.card_univ,Fintype.card_fin] at hc
    exact hc.trans (harity n r)
  let e : Fin S.card ≃ ↥S := Fintype.equivOfCardEq (by simp)
  let u : Fin S.card → Fin 8 := fun i => (e i).val
  let v : Fin n → Fin S.card := fun i =>
    e.symm ⟨w i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hu : Function.Injective u := fun _ _ he => e.injective (Subtype.ext he)
  have he (i : Fin n) : u (v i) = w i :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have hh := congrArg Subtype.val (h S.card hS u hu)
  have hv := congrFun (congrFun (congrFun hh n) r) v
  change M.RelMap r (fun i => ⟨a.val (u (v i)),a.property.2.1 _⟩) =
    M.RelMap r (fun i => ⟨b.val (u (v i)),b.property.2.1 _⟩) at hv
  change M.RelMap r (fun i => ⟨a.val (w i),a.property.2.1 _⟩) =
    M.RelMap r (fun i => ⟨b.val (w i),b.property.2.1 _⟩)
  simpa only [he] using hv

/-- No relational expansion of arity <= 7 can realize the exact
unavoidable labelled big Ramsey palette, even just on the finite
edgeless hypergraphs. The palette cardinal in the hypothesis is
the checked actual labelled degree formula, not a synthetic count. -/
theorem no_arity_seven_bigRamsey {K : Ordered3Graph Nat}
    (D : RoleDiary K) (hu : UniversalRange K {x | IsLeaf K x})
    {L : FirstOrder.Language} (M : L.Structure (Leaves K))
    (harity : ∀ n, L.Relations n → n ≤ 7)
    (hfinite : ∀ m, Finite (CandidateColor M m))
    (hcard : ∀ m, Nat.card (CandidateColor M m) =
      (genuineDiaryTypes m (emptyPresentation m)).card *
        Fintype.card (Aut (emptyPresentation m)))
    (hunav : ∀ m, ExactTypeDegrees.Unavoidable (candidateType (m := m) M)
      (selfGood (K := K) (labelledVertices (A := emptyPresentation m)))) :
    False := by
  classical
  letI : ∀ m, Finite (CandidateColor M m) := hfinite
  letI : ∀ m, Fintype (CandidateColor M m) := fun m => Fintype.ofFinite _
  apply no_local_sharp_palette D hu (CandidateColor M) (fun m => candidateType (m := m) M)
  · intro m
    have hr : ExactTypeDegrees.realized (candidateType (m := m) M) = Finset.univ := by
      ext t
      simp only [Finset.mem_univ,iff_true,ExactTypeDegrees.mem_realized]
      exact candidate_surjective M m t
    have hC : Nat.card (CandidateColor M m) = Fintype.card (CandidateColor M m) :=
      Nat.card_eq_fintype_card
    rw [hr,Finset.card_univ,(bigRamsey D m (emptyPresentation m) hu).1,← hC]
    exact (hcard m).symm
  · exact hunav
  · exact candidate_locality M harity

end OptimalArity
end ThreeUniformDiaries.DenseMatrix
