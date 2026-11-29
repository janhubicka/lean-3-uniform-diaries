import DenseMatrixAppendix.AnchoredRamsey
import DenseMatrixAppendix.AmbientObstruction

/-!
# Source-facing local theorem on arbitrary ambient neighborhoods

The checked anchored local theorem has a representative f in the
given neighborhood. This wrapper makes that restriction explicit,
and then transfers the conclusion back to the original coloring.
The full approximation includes the physical singleton and pair
frontiers, not merely the distinguished prefix.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority BlockLabels Frontier

theorem ambient_local_of_relative {H K : Ordered3Graph Nat} (c : Nat) (hc : 3 ≤ c)
    (hR : RelativeSelfRamsey H c) (a Y : Nat → Nat)
    (hne : (AmbientAt H K c a Y).Nonempty)
    (colors : Nat) (χ : AmbientAt H K c a Y → Fin colors)
    (hχ : ∀ j, FunctionSouslinOn (AmbientAt H K c a Y) {g | χ g = j}) :
    ∃ Z, ∃ hZ : Z ∈ AmbientAt H K c a Y, ∃ j : Fin colors,
      ∀ t : AmbientAt H K c a Y, Set.range t.val ⊆ Set.range Z → χ t = j := by
  obtain ⟨f,hf⟩ := hne
  let X := IntrinsicNeighborhood H K c f
  let V := AmbientAt H K c a Y
  have hfX : f ∈ X := ⟨hf.1,Set.Subset.rfl,fun _ _ => rfl⟩
  have hcpos : 0 < c := by omega
  have hcolors : 0 < colors := Nat.zero_lt_of_lt (χ ⟨f,hf⟩).isLt
  have hinc : X ⊆ V := by
    intro t ht
    obtain ⟨e,he,heq⟩ := factor_fixes_prefix hf.1 ht.1 c ht.2.1 ht.2.2
    have hA : SameApprox H K c f t :=
      (factor_same_approx hf.1 ht.1 c hc ht.2.1).mpr ⟨e,he,heq⟩
    exact ⟨ht.1,ht.2.1.trans hf.2.1,sameApprox_trans hcpos hf.2.2 hA⟩
  let p : X → V := fun g => ⟨g.val,hinc g.property⟩
  let χ' : X → Fin colors := χ ∘ p
  have hopen (A : Set V) (hA : FunctionOpenOn V A) :
      FunctionOpenOn X (p ⁻¹' A) := by
    intro x hx
    obtain ⟨n,hn⟩ := hA (p x) hx
    refine ⟨n,?_⟩
    intro y hy
    exact hn (p y) hy
  have hχ' (j : Fin colors) : FunctionSouslinOn X {g | χ' g = j} :=
    (hχ j).preimage p (fun A hA => .generator (hopen A hA))
  obtain ⟨Z,hZX,j,hmono⟩ := intrinsic_local_of_relative c hc hR f hf.1
    colors hcolors χ' hχ'
  refine ⟨Z,hinc hZX,j,?_⟩
  intro t ht
  have hfix (i : Nat) (hi : i < c) : t.val i = f i :=
    (t.property.2.2.1 i hi).symm.trans (hf.2.2.1 i hi)
  have htX : t.val ∈ X := ⟨t.property.1,ht.trans hZX.2.1,hfix⟩
  exact hmono ⟨t.val,htX⟩ ht

/-- Literal nonempty [a,Y] formulation at every complete block cut,
including the effective marker-only cut for the empty approximation. -/
theorem block_ambient_local_souslin {K : Ordered3Graph Nat} (k : Nat)
    (a Y : Nat → Nat) (hne : (AmbientAt blockGraph K (BlockBoundary.start k) a Y).Nonempty)
    (colors : Nat) (χ : AmbientAt blockGraph K (BlockBoundary.start k) a Y → Fin colors)
    (hχ : ∀ j, FunctionSouslinOn (AmbientAt blockGraph K (BlockBoundary.start k) a Y)
      {g | χ g = j}) :
    ∃ Z, ∃ hZ : Z ∈ AmbientAt blockGraph K (BlockBoundary.start k) a Y, ∃ j : Fin colors,
      ∀ t : AmbientAt blockGraph K (BlockBoundary.start k) a Y,
        Set.range t.val ⊆ Set.range Z → χ t = j :=
  ambient_local_of_relative (BlockBoundary.start k) (BlockBoundary.start_ge_three k)
    (block_relative_souslin k) a Y hne colors χ hχ

end ThreeUniformDiaries.DenseMatrix.Appendix
