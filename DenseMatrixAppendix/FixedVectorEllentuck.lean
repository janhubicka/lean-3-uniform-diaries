import DenseMatrixAppendix.VectorWedge
import DenseMatrixAppendix.EllentuckWindow

/-!
# Fixed-stem vector Ellentuck theorem

The source is the actual vector space with its first k levels fixed.
At approximation height n retain k+n vector levels. The scalar
image has k+n+1 levels, the additional one being the common root.
This realizes the full theorem of the appendix, with arbitrary
Souslin schemes of Ramsey sets and the metric Souslin field.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Milliken Milliken.GeneralTree RamseySpace
namespace VectorWedge

variable (T : Fin 3 → AmbientTree) (k : Nat)

abbrev FixedPoint :=
  {V : StrongVectorSubtree T // vectorApprox k V =
    vectorApprox k (identityVectorStrongSubtree T (by decide))}

abbrev FixedApprox (n : Nat) :=
  {a : FiniteVectorApprox T (k+n) //
    ∃ V : FixedPoint T k, vectorApprox (k+n) V.val = a}

/-- The literal fixed-prefix approximation system. All nonzero
approximations include the fixed levels; the zero approximation
is the unique fixed stem, so it carries no variable data. -/
def fixedSystem : ApproximationSystem where
  Point := FixedPoint T k
  Approx := FixedApprox T k
  le := fun V W => V.val.Refines W.val
  le_refl := fun V => StrongVectorSubtree.refines_refl V.val
  le_trans := fun h₁ h₂ => StrongVectorSubtree.refines_trans h₁ h₂
  approx := fun n V => ⟨vectorApprox (k+n) V.val,⟨V,rfl⟩⟩
  approx_surjective := by
    intro n a
    obtain ⟨V,hV⟩ := a.property
    exact ⟨V,Subtype.ext hV⟩
  empty := ⟨vectorApprox k (identityVectorStrongSubtree T (by decide)),
    ⟨⟨identityVectorStrongSubtree T (by decide),rfl⟩,rfl⟩⟩
  approx_zero := fun V => Subtype.ext V.property
  separated := by
    intro V W he
    apply Subtype.ext
    apply vectorApprox_separated
    intro m
    have hm : vectorApprox (k+m) V.val = vectorApprox (k+m) W.val :=
      congrArg Subtype.val (he m)
    exact vectorApprox_coherent hm (by omega)
  coherent := by
    intro V W n he m hm
    apply Subtype.ext
    exact vectorApprox_coherent (congrArg Subtype.val he) (by omega)

theorem fixed_approx_iff (n : Nat) (V W : FixedPoint T k) :
    (fixedSystem T k).approx n V = (fixedSystem T k).approx n W ↔
      vectorApprox (k+n) V.val = vectorApprox (k+n) W.val :=
  by
    change (⟨vectorApprox (k+n) V.val,⟨V,rfl⟩⟩ : FixedApprox T k n) =
      ⟨vectorApprox (k+n) W.val,⟨W,rfl⟩⟩ ↔ _
    constructor
    · exact congrArg Subtype.val
    · intro h
      exact Subtype.ext h

/-- Matching the fixed scalar stem puts a scalar tree in the image
of the fixed vector space. This is the missing surjectivity for
transporting *all* refinements of a scalar neighborhood. -/
theorem fixed_range_of_approx (Y : StrongSubtree (wedge3 T)) (V : FixedPoint T k)
    (he : r (k+1) Y = r (k+1) (glue T V.val)) :
    Y ∈ Set.range (fun W : FixedPoint T k => glue T W.val) := by
  have h0 := WedgeCoordinates.stem_sourceLevel_eq T (glue T V.val) Y 0 (k+1) he
    (by omega)
  rw [Y.sourceLevel_zero_eq_singleton,(glue T V.val).sourceLevel_zero_eq_singleton] at h0
  have hr : Y.root = ⊥ := (Set.singleton_injective h0).trans (glue_root T V.val)
  let W := WedgeCoordinates.vector T Y hr
  have hg : glue T W = Y := glue_vector T Y hr
  have hw : vectorApprox k W = vectorApprox k V.val := by
    apply (glue_approx_iff T W V.val k).mp
    rw [hg]
    exact he
  exact ⟨⟨W,hw.trans V.property⟩,hg⟩

/-- The extra scalar root and the fixed vector stem account for
the exact shift k+1 in approximation indices. -/
noncomputable def fixedWindow :
    WindowEmbedding (fixedSystem T k) (generalApproximationSystem (wedge3 T)) (k+1) where
  map := fun V => glue T V.val
  injective := by
    intro V W h
    apply Subtype.ext
    apply (rootedEquiv T).injective
    exact Subtype.ext h
  order_iff := fun V W => glue_refines_iff T V.val W.val
  approx_iff := by
    intro n V W
    change r (k+1+n) (glue T V.val) = r (k+1+n) (glue T W.val) ↔ _
    rw [show k+1+n = k+n+1 by omega]
    exact (glue_approx_iff T V.val W.val (k+n)).trans (fixed_approx_iff T k n V W).symm
  range_of_approx := fun Y V h => fixed_range_of_approx T k Y V h

/-- Both full topological equivalences and arbitrary Souslin closure,
for the literal fixed-stem vector reservoir, including k=0. -/
theorem vector_full_ellentuck :
    (∀ X : Set (FixedPoint T k),
      @BaireMeasurableSet _ (fixedSystem T k).ellentuckTopology X ↔
        IsRamseyOnBasicNeighborhoods (S := fixedSystem T k) X) ∧
    (∀ X : Set (FixedPoint T k),
      @IsMeagre _ (fixedSystem T k).ellentuckTopology X ↔
        IsRamseyNullOnBasicNeighborhoods (S := fixedSystem T k) X) ∧
    (∀ F : Souslin.Scheme (FixedPoint T k),
      (∀ s, IsRamseyOnBasicNeighborhoods (S := fixedSystem T k) (F s)) →
        IsRamseyOnBasicNeighborhoods (S := fixedSystem T k) (Souslin.operation F)) :=
  ⟨(fixedWindow T k).window_baire_iff (generalRamsey _) (generalIsMetricallyClosed _),
    (fixedWindow T k).window_meagre_iff (generalRamsey _) (generalIsMetricallyClosed _),
    (fixedWindow T k).window_souslin (generalRamsey _) (generalIsMetricallyClosed _)⟩

theorem vector_metric_souslin {X : Set (FixedPoint T k)}
    (h : MetricSouslin (S := fixedSystem T k) X) :
    IsRamseyOnBasicNeighborhoods (S := fixedSystem T k) X :=
  (fixedWindow T k).window_metric_souslin (generalRamsey _) (generalIsMetricallyClosed _) h

end VectorWedge
end ThreeUniformDiaries.DenseMatrix.Appendix
