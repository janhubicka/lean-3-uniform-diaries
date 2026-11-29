import DenseMatrixAppendix.GeneralFixedVectorEllentuck
import DenseMatrixAppendix.RelativeReservoir

namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Milliken Milliken.GeneralTree RamseySpace
namespace GeneralVectorWedge

/-- Actual relative coloring, for arbitrary positive finite dimension. -/
theorem vector_relative_colouring {d : Nat} (T : Fin (d+1) → AmbientTree) (k : Nat)
    {n colors : Nat} (a : (fixedSystem T k).Approx n) (B : FixedPoint T k)
    (hne : ((fixedSystem T k).neighborhood a B).Nonempty)
    (χ : (fixedSystem T k).neighborhood a B → Fin colors)
    (hχ : ∀ j, MetricSouslinOn (S := fixedSystem T k)
      ((fixedSystem T k).neighborhood a B) {x | χ x = j}) :
    ∃ Z, ∃ hZ : Z ∈ (fixedSystem T k).neighborhood a B, ∃ j : Fin colors,
      ∀ x : (fixedSystem T k).neighborhood a B,
        x.val ∈ (fixedSystem T k).neighborhood a Z → χ x = j :=
  relative_reservoir_colouring (fun _ h => vector_metric_souslin T k h) a B hne χ hχ

end GeneralVectorWedge
end ThreeUniformDiaries.DenseMatrix.Appendix
