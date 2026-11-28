import Milliken.GeneralTree.FixedStemUnconditional
import Milliken.GeneralTree.HeterogeneousWedgeHeights
import Milliken.GeneralTree.Identity

/-! The actual scalar Ramsey theorem on the common-root wedge.
This is the upstream combinatorial input, NOT yet the transport of
all vector subtrees to and from the wedge. The offset is explicit:
r fixed vector levels correspond to r+1 fixed scalar levels. -/

namespace ThreeUniformDiaries.DenseMatrix
open Milliken Milliken.GeneralTree

noncomputable abbrev wedge3 (T : Fin 3 → AmbientTree) : AmbientTree :=
  WedgeNode.ambientTree T (by decide)

theorem wedge3_rank (T : Fin 3 → AmbientTree) (i : Fin 3) (x : T i) :
    (wedge3 T).level (WedgeNode.embed T i x) = (T i).level x + 1 :=
  WedgeNode.ambient_level_embed T (by decide) i x

theorem wedge3_level (T : Fin 3 → AmbientTree) (n : Nat) :
    (wedge3 T).levelSet (n + 1) =
      ⋃ i : Fin 3, (WedgeNode.embed T i) '' (T i).levelSet n :=
  WedgeNode.ambient_levelSet_succ T (by decide) n

theorem wedge3_fixedStem (T : Fin 3 → AmbientTree) (stem height colors : Nat)
    [NeZero colors] (colour : SFinite (wedge3 T) (height + 1) → Fin colors) :
    ∃ B : StrongSubtree (wedge3 T), ∃ c : Fin colors,
      B.Refines (identityStrongSubtree (wedge3 T)) ∧
      r (stem + 1) B = r (stem + 1) (identityStrongSubtree (wedge3 T)) ∧
      ∀ X : StrongSubtree (wedge3 T), X.Refines B →
        r (stem + 1) X = r (stem + 1) (identityStrongSubtree (wedge3 T)) →
        colour (r (height + 1) X) = c :=
  millikenFixedStemMonochromatic_general (wedge3 T) (stem + 1) (height + 1)
    colors (identityStrongSubtree (wedge3 T)) colour

end ThreeUniformDiaries.DenseMatrix
