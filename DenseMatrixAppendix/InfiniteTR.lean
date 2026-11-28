import DenseMatrixAppendix.SouslinField
import DenseMatrix.FullTRRamsey

/-!
# Countable full-type Ramsey theorem

The checked finite theorem already has infinite history realizations,
converse pictures, and composition. Use these maps on the whole Nat
carrier. The new input is the full Souslin field of the pointwise
topology, pulled back through the finite-stem dependence lemma.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Milliken Milliken.GeneralTree RamseySpace Ordered3Graph

abbrev Reservoir := StrongSubtree (wedge3 historyFactors)
noncomputable abbrev reservoirSystem := generalApproximationSystem (wedge3 historyFactors)

def FunctionOpen (X : Set (Nat → Nat)) : Prop :=
  ∀ f ∈ X, ∃ n : Nat, ∀ g, (∀ i < n, f i = g i) → g ∈ X

abbrev FunctionSouslin (X : Set (Nat → Nat)) : Prop :=
  SouslinGenerated FunctionOpen X

/-- The total extension is only used for pulling back the colour
class to the entire scalar space; on the root-fixed neighbourhood
it is exactly the actual history action. -/
noncomputable def historyAction (G : GenericEnumerated3Graph)
    (H : Ordered3Graph Nat) (n : Nat) (U : Reservoir) : Nat → Nat := by
  classical
  exact if h : U.root = ⊥ then (HistoryRealization.ofWedge U h).S.action G H n
    else id

theorem historyAction_root (G : GenericEnumerated3Graph)
    (H : Ordered3Graph Nat) (n : Nat) (U : Reservoir) (hu : U.root = ⊥) :
    historyAction G H n U = (HistoryRealization.ofWedge U hu).S.action G H n := by
  classical
  simp [historyAction,hu]

theorem root_eq_of_stem (U V : Reservoir) (m : Nat) (hm : 0 < m)
    (he : r m U = r m V) : U.root = V.root := by
  have hf := WedgeCoordinates.stem_sourceLevel_eq historyFactors V U 0 m he (by omega)
  rw [U.sourceLevel_zero_eq_singleton,V.sourceLevel_zero_eq_singleton] at hf
  exact Set.singleton_injective hf

/-- Pointwise continuity: the first h values depend on at most
h+1 scalar levels, uniformly over all infinite completions. -/
theorem historyAction_prefix (G : GenericEnumerated3Graph)
    (H : Ordered3Graph Nat) (n h : Nat) (U V : Reservoir)
    (he : r (h+1) U = r (h+1) V) :
    ∀ i < h, historyAction G H n U i = historyAction G H n V i := by
  have hroot := root_eq_of_stem U V (h+1) (by omega) he
  intro i hi
  by_cases hu : U.root = ⊥
  · have hv := hroot.symm.trans hu
    rw [historyAction_root G H n U hu,historyAction_root G H n V hv]
    apply HistorySelection.action_of_equal_hat
    exact HistoryRealization.finite_hat_independent U V hu hv h he i
      (enumHistory H (i+1)) hi
  · have hv : V.root ≠ ⊥ := fun h => hu (hroot.trans h)
    classical
    simp [historyAction,hu,hv]

theorem historyAction_preimage_open (G : GenericEnumerated3Graph)
    (H : Ordered3Graph Nat) (n : Nat) (X : Set (Nat → Nat))
    (hX : FunctionOpen X) :
    PrefixOpen (S := reservoirSystem) (historyAction G H n ⁻¹' X) := by
  intro U hU
  obtain ⟨h,hh⟩ := hX (historyAction G H n U) hU
  refine ⟨h+1,?_⟩
  intro V he
  exact hh (historyAction G H n V)
    (historyAction_prefix G H n h U V he.symm)

theorem historyAction_preimage_souslin (G : GenericEnumerated3Graph)
    (H : Ordered3Graph Nat) (n : Nat) (X : Set (Nat → Nat))
    (hX : FunctionSouslin X) :
    MetricSouslin (S := reservoirSystem) (historyAction G H n ⁻¹' X) :=
  hX.preimage (historyAction G H n)
    (fun A hA => .generator (historyAction_preimage_open G H n A hA))

/-- Full infinite converse and composition. No finite cut is
chosen or discarded from the source. -/
theorem action_factorization_infinite
    (G : GenericEnumerated3Graph) (H : Ordered3Graph Nat) (n : Nat)
    (a : Nat → Nat) (ha : ExactTR H G.graph n a)
    (U : Reservoir) (hu : U.root = ⊥)
    (hU : r (n+1) U = r (n+1) (identityStrongSubtree (wedge3 historyFactors))) :
    ∃ V : Reservoir, ∃ hv : V.root = ⊥,
      V.Refines U ∧ r (n+1) V = r (n+1) (identityStrongSubtree (wedge3 historyFactors)) ∧
      historyAction G H n V = historyAction G G.graph n U ∘ a := by
  let I : Set Nat := Set.univ
  have hd : ConversePicture.Downward I := fun _ _ _ _ => Set.mem_univ _
  obtain ⟨S,hs,hstem,hlev,hhat⟩ :=
    HistoryRealization.converse_factorization H G.graph a ha.1 I hd
      (fun i x y _ _ _ hix hxy => ha.2.2.1 i x y hix hxy)
      (fun x _ y _ => ha.2.2.2.1 x y)
      (fun x _ y _ z _ w _ => ha.2.2.2.2 x y z w)
      n ha.2.1
  obtain ⟨V,hv,hVU,hVstem,hcomp⟩ :=
    HistoryRealization.wedge_composition U S hu hs n hU hstem
  refine ⟨V,hv,hVU,hVstem,?_⟩
  rw [historyAction_root G H n V hv,historyAction_root G G.graph n U hu]
  funext i
  change (HistoryRealization.ofWedge V hv).S.action G H n i =
    (HistoryRealization.ofWedge U hu).S.action G G.graph n (a i)
  apply HistorySelection.action_of_equal_hat
  have hh := hhat i (Set.mem_univ i)
  have hc := hcomp i (enumHistory H (i+1))
  have hr : (HistoryRealization.ofWedge S hs).S.hatRaw
      (⟨i,enumHistory H (i+1)⟩ : RawBranchNode) =
        (⟨a i,enumHistory G.graph (a i+1)⟩ : RawBranchNode) :=
    RawBranchNode.asHistoryNode_injective hh
  exact hc.trans (congrArg RawBranchNode.asHistoryNode
    (congrArg (HistoryRealization.ofWedge U hu).S.hatRaw hr))

/-- The infinite full TR theorem, for the entire iterated Souslin
field generated by pointwise open sets. The colour is defined
on total functions; a relative colouring extension is provided
separately below. -/
theorem countable_TR_souslin (G : GenericEnumerated3Graph)
    (H : Ordered3Graph Nat) (n colors : Nat)
    (χ : (Nat → Nat) → Fin colors)
    (hχ : ∀ k, FunctionSouslin {f | χ f = k})
    (he : SamePrefix H G.graph n) :
    ∃ f : Nat → Nat, ExactTR G.graph G.graph n f ∧
      ∃ k : Fin colors, ∀ a : Nat → Nat, ExactTR H G.graph n a →
        χ (f ∘ a) = k := by
  let A := identityStrongSubtree (wedge3 historyFactors)
  let c := r (n+1) A
  let χ' := χ ∘ historyAction G H n
  have hram (k : Fin colors) :
      IsRamseyOnBasicNeighborhoods (S := reservoirSystem) {U | χ' U = k} :=
    metric_souslin_ramsey (generalRamsey (wedge3 historyFactors))
      (generalIsMetricallyClosed (wedge3 historyFactors))
      (historyAction_preimage_souslin G H n _ (hχ k))
  have hne : (reservoirSystem.neighborhood c A).Nonempty :=
    ⟨A, reservoirSystem.self_mem_levelNeighborhood (n+1) A⟩
  obtain ⟨U,hU,k,hmono⟩ := finite_colouring (S := reservoirSystem) χ' hram c A hne
  have hstem : r (n+1) U = r (n+1) A := hU.2
  have hu := WedgeCoordinates.root_of_fixedStem historyFactors U n hstem
  let R := HistoryRealization.ofWedge U hu
  let f := historyAction G G.graph n U
  have hf : ExactTR G.graph G.graph n f := by
    dsimp only [f]
    rw [historyAction_root G G.graph n U hu]
    exact R.S.action_exact R.extension G G.graph n
      (HistoryRealization.wedge_selection_fixed U hu n hstem)
      (fun _ _ _ _ _ _ => Iff.rfl)
  refine ⟨f,hf,k,?_⟩
  intro a ha
  obtain ⟨V,hv,hVU,hVstem,hfactor⟩ :=
    action_factorization_infinite G H n a ha U hu hstem
  have hV : V ∈ reservoirSystem.neighborhood c U := ⟨hVU,hVstem⟩
  have hcol := hmono V hV
  change χ (historyAction G H n V) = k at hcol
  rwa [hfactor] at hcol

end ThreeUniformDiaries.DenseMatrix.Appendix
