import DenseMatrixAppendix.InfiniteTR

/-!
# Relative Souslin colourings on actual embedding domains

A colouring need only be defined on the embeddings in question.
Every relative pointwise-open set is the trace of a total-function
open set; the trace lemma extends this to arbitrary iterated Souslin
operations. We homogenize the ambient extensions of all colour
classes simultaneously. No measurability of an arbitrary extension
of the colouring off its domain is assumed.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Milliken Milliken.GeneralTree RamseySpace Ordered3Graph

def FunctionOpenOn (Y : Set (Nat → Nat)) (A : Set Y) : Prop :=
  ∀ x ∈ A, ∃ n : Nat, ∀ y : Y, (∀ i < n, x.val i = y.val i) → y ∈ A

abbrev FunctionSouslinOn (Y : Set (Nat → Nat)) (A : Set Y) : Prop :=
  SouslinGenerated (FunctionOpenOn Y) A

theorem functionOpen_trace (Y : Set (Nat → Nat)) (A : Set Y)
    (hA : FunctionOpenOn Y A) :
    ∃ B, FunctionOpen B ∧ (Subtype.val : Y → (Nat → Nat)) ⁻¹' B = A := by
  let B : Set (Nat → Nat) :=
    {g | ∃ x : Y, x ∈ A ∧ ∃ n : Nat,
      (∀ y : Y, (∀ i < n, x.val i = y.val i) → y ∈ A) ∧
      (∀ i < n, x.val i = g i)}
  refine ⟨B,?_,?_⟩
  · rintro g ⟨x,hx,n,hn,hg⟩
    refine ⟨n,?_⟩
    intro t ht
    exact ⟨x,hx,n,hn,fun i hi => (hg i hi).trans (ht i hi)⟩
  · ext x
    constructor
    · rintro ⟨y,hy,n,hn,hx⟩
      exact hn x hx
    · intro hx
      obtain ⟨n,hn⟩ := hA x hx
      exact ⟨x,hx,n,hn,fun _ _ => rfl⟩

theorem functionSouslin_trace (Y : Set (Nat → Nat)) (A : Set Y)
    (hA : FunctionSouslinOn Y A) :
    ∃ B, FunctionSouslin B ∧ (Subtype.val : Y → (Nat → Nat)) ⁻¹' B = A :=
  generated_trace Y (functionOpen_trace Y) hA

abbrev TRDomain (H K : Ordered3Graph Nat) (n : Nat) : Set (Nat → Nat) :=
  {f | ExactTR H K n f}

/-- A rooted history reservoir with the prescribed stem acts by
an actual relative full-TR embedding. -/
theorem historyAction_exact_of_stem (G : GenericEnumerated3Graph)
    (H : Ordered3Graph Nat) (n : Nat) (he : SamePrefix H G.graph n)
    (U : Reservoir)
    (hU : r (n+1) U = r (n+1) (identityStrongSubtree (wedge3 historyFactors))) :
    ExactTR H G.graph n (historyAction G H n U) := by
  have hu := WedgeCoordinates.root_of_fixedStem historyFactors U n hU
  let R := HistoryRealization.ofWedge U hu
  rw [historyAction_root G H n U hu]
  exact R.S.action_exact R.extension G H n
    (HistoryRealization.wedge_selection_fixed U hu n hU) he

/-- Exact source-facing countable TR theorem for a colouring of
the subtype of genuine relative embeddings, with the full metric
Souslin field. This is the infinite part of cor:app-tr. -/
theorem countable_TR_relative_souslin (G : GenericEnumerated3Graph)
    (H : Ordered3Graph Nat) (n colors : Nat) (he : SamePrefix H G.graph n)
    (χ : TRDomain H G.graph n → Fin colors)
    (hχ : ∀ k, FunctionSouslinOn (TRDomain H G.graph n) {a | χ a = k}) :
    ∃ f : Nat → Nat, ∃ hf : ExactTR G.graph G.graph n f,
      ∃ k : Fin colors, ∀ a : TRDomain H G.graph n,
        χ ⟨f ∘ a.val,hf.comp a.property⟩ = k := by
  classical
  let Y := TRDomain H G.graph n
  choose B hB htrace using fun k : Fin colors =>
    functionSouslin_trace Y {a | χ a = k} (hχ k)
  let A := identityStrongSubtree (wedge3 historyFactors)
  let c := r (n+1) A
  let sets : Fin colors → Set Reservoir := fun k => historyAction G H n ⁻¹' B k
  have hram (k : Fin colors) :
      IsRamseyOnBasicNeighborhoods (S := reservoirSystem) (sets k) :=
    metric_souslin_ramsey (generalRamsey (wedge3 historyFactors))
      (generalIsMetricallyClosed (wedge3 historyFactors))
      (historyAction_preimage_souslin G H n _ (hB k))
  have hne : (reservoirSystem.neighborhood c A).Nonempty :=
    ⟨A,reservoirSystem.self_mem_levelNeighborhood (n+1) A⟩
  obtain ⟨U,hU,hmono⟩ := decide_family (S := reservoirSystem) sets
    (Finset.univ : Finset (Fin colors)) (fun k _ => hram k) c A hne
  have hstem : r (n+1) U = r (n+1) A := hU.2
  have hu := WedgeCoordinates.root_of_fixedStem historyFactors U n hstem
  let f := historyAction G G.graph n U
  have hf : ExactTR G.graph G.graph n f :=
    historyAction_exact_of_stem G G.graph n (fun _ _ _ _ _ _ => Iff.rfl) U hstem
  let a₀ : Y := ⟨historyAction G H n U,historyAction_exact_of_stem G H n he U hstem⟩
  let k := χ a₀
  have hmem : U ∈ sets k := by
    change a₀.val ∈ B k
    have h : a₀ ∈ (Subtype.val : Y → (Nat → Nat)) ⁻¹' B k := by
      rw [htrace k]
      rfl
    exact h
  have hsub : reservoirSystem.neighborhood c U ⊆ sets k := by
    rcases hmono k (Finset.mem_univ _) with h | h
    · exact h
    · exact ((Set.disjoint_left.mp h) ⟨reservoirSystem.le_refl U,hstem⟩ hmem).elim
  refine ⟨f,hf,k,?_⟩
  intro a
  obtain ⟨V,hv,hVU,hVstem,hfactor⟩ :=
    action_factorization_infinite G H n a.val a.property U hu hstem
  have hvB := hsub (show V ∈ reservoirSystem.neighborhood c U from ⟨hVU,hVstem⟩)
  change historyAction G H n V ∈ B k at hvB
  rw [hfactor] at hvB
  have ht : (⟨f ∘ a.val,hf.comp a.property⟩ : Y) ∈
      (Subtype.val : Y → (Nat → Nat)) ⁻¹' B k := hvB
  rw [htrace k] at ht
  exact ht

end ThreeUniformDiaries.DenseMatrix.Appendix
