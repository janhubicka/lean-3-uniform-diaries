import DenseMatrixAppendix.FixedVectorEllentuck

/-! Relative metric Souslin colorings of a literal basic neighborhood.
No assumption on a coloring extended outside its domain is needed. -/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open RamseySpace Milliken Milliken.GeneralTree

section Relative

variable {S : ApproximationSystem}

def PrefixOpenOn (Y : Set S.Point) (X : Set Y) : Prop :=
  ∀ x ∈ X, ∃ n : Nat, ∀ y : Y, S.approx n x.val = S.approx n y.val → y ∈ X

abbrev MetricSouslinOn (Y : Set S.Point) (X : Set Y) : Prop :=
  SouslinGenerated (PrefixOpenOn (S := S) Y) X

theorem prefixOpen_trace (Y : Set S.Point) (X : Set Y)
    (hX : PrefixOpenOn (S := S) Y X) :
    ∃ U, PrefixOpen (S := S) U ∧ (Subtype.val : Y → S.Point) ⁻¹' U = X := by
  let U : Set S.Point := {z | ∃ x : Y, x ∈ X ∧ ∃ n : Nat,
    (∀ y : Y, S.approx n x.val = S.approx n y.val → y ∈ X) ∧
    S.approx n x.val = S.approx n z}
  refine ⟨U,?_,?_⟩
  · rintro z ⟨x,hx,n,hn,hz⟩
    exact ⟨n,fun t ht => ⟨x,hx,n,hn,hz.trans ht.symm⟩⟩
  · ext x
    constructor
    · rintro ⟨y,hy,n,hn,h⟩
      exact hn x h
    · intro hx
      obtain ⟨n,hn⟩ := hX x hx
      exact ⟨x,hx,n,hn,rfl⟩

theorem metricSouslin_trace (Y : Set S.Point) (X : Set Y)
    (hX : MetricSouslinOn (S := S) Y X) :
    ∃ U, MetricSouslin (S := S) U ∧ (Subtype.val : Y → S.Point) ⁻¹' U = X :=
  generated_trace Y (prefixOpen_trace Y) hX

/-- Simultaneously decide ambient traces of the relative color
classes, then read the color of the chosen point of the neighborhood. -/
theorem relative_reservoir_colouring
    (hR : ∀ X : Set S.Point, MetricSouslin (S := S) X →
      IsRamseyOnBasicNeighborhoods (S := S) X)
    {n colors : Nat} (a : S.Approx n) (B : S.Point)
    (hne : (S.neighborhood a B).Nonempty)
    (χ : S.neighborhood a B → Fin colors)
    (hχ : ∀ k, MetricSouslinOn (S := S) (S.neighborhood a B) {x | χ x = k}) :
    ∃ Z, ∃ hZ : Z ∈ S.neighborhood a B, ∃ k : Fin colors,
      ∀ x : S.neighborhood a B, x.val ∈ S.neighborhood a Z → χ x = k := by
  classical
  let Y := S.neighborhood a B
  choose F hF htrace using fun k : Fin colors =>
    metricSouslin_trace Y {x | χ x = k} (hχ k)
  obtain ⟨Z,hZ,hdec⟩ := decide_family F (Finset.univ : Finset (Fin colors))
    (fun k _ => hR (F k) (hF k)) a B hne
  let z : Y := ⟨Z,hZ⟩
  let k := χ z
  have hzF : z ∈ (Subtype.val : Y → S.Point) ⁻¹' F k := by
    rw [htrace k]
    rfl
  have hz : Z ∈ F k := hzF
  have hsub : S.neighborhood a Z ⊆ F k := by
    rcases hdec k (Finset.mem_univ _) with hh | hh
    · exact hh
    · exact ((Set.disjoint_left.mp hh) ⟨S.le_refl Z,hZ.2⟩ hz).elim
  refine ⟨Z,hZ,k,?_⟩
  intro x hx
  have hmem : x ∈ (Subtype.val : Y → S.Point) ⁻¹' F k := hsub hx
  rw [htrace k] at hmem
  exact hmem

end Relative

namespace VectorWedge

/-- The local conclusion in the manuscript, for a coloring defined
only on [a,B] in the fixed-stem vector space. -/
theorem vector_relative_colouring (T : Fin 3 → AmbientTree) (k : Nat)
    {n colors : Nat} (a : (fixedSystem T k).Approx n) (B : FixedPoint T k)
    (hne : ((fixedSystem T k).neighborhood a B).Nonempty)
    (χ : (fixedSystem T k).neighborhood a B → Fin colors)
    (hχ : ∀ j, MetricSouslinOn (S := fixedSystem T k)
      ((fixedSystem T k).neighborhood a B) {x | χ x = j}) :
    ∃ Z, ∃ hZ : Z ∈ (fixedSystem T k).neighborhood a B, ∃ j : Fin colors,
      ∀ x : (fixedSystem T k).neighborhood a B,
        x.val ∈ (fixedSystem T k).neighborhood a Z → χ x = j :=
  relative_reservoir_colouring (fun _ h => vector_metric_souslin T k h) a B hne χ hχ

end VectorWedge
end ThreeUniformDiaries.DenseMatrix.Appendix
