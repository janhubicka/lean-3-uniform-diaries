import DenseMatrix.TowerMaps

/-!
# Canonical composition on actual history nodes

A completed composite picture contains the images of all selected
inner nodes under the outer tower maps. This determines its
canonical maps by unique successor cones. The intermediate
immediate child is mapped by the outer recursion before skipping
to the final selected level; the extension law and monotonicity
provide the required ancestor relation.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Milliken Milliken.GeneralTree

namespace HistoryRealization

variable (U S V : HistoryRealization)

def CompositePicture : Prop :=
  (∀ i p, U.pairMap.node (S.S.pairNode i p) ∈ V.P.sourceLevel i) ∧
  (∀ i q, U.oneMap.node (S.S.oneNode i q) ∈ V.Q.sourceLevel i) ∧
  (∀ i b, U.enumMap.node (S.S.enumNode i b) ∈ V.B.sourceLevel i)

theorem composition_pair (h : CompositePicture U S V) (i : Nat) (p : PairHistory i) :
    V.S.pairNode i p = U.pairMap.node (S.S.pairNode i p) := by
  induction i with
  | zero => exact pairTower.source_zero_unique V.P (V.pair_mem 0 p) (h.1 0 p)
  | succ i ih =>
    let q := pairChild (S.S.level i) (S.S.mapPair i p.1)
      (S.S.mapPair i p.2.1) (S.S.mapPair i p.2.2.1) p.2.2.2
    have hc : V.S.pairCone i p = U.S.pairCone (S.S.level i) q :=
      pairChild_node_congr (ih p.1) (ih p.2.1) (ih p.2.2.1) rfl
    have hcone : V.S.pairCone i p ≤ U.pairMap.node (S.S.pairNode (i+1) p) := by
      rw [hc]
      have h1 := U.S.pairCone_le U.extension (S.S.level i) q
      have h2 := U.pairMap.node_mono (S.S.pairCone_le S.extension i p)
      exact h1.trans h2
    exact pairTower.source_child_unique V.P i
      (V.pair_mem i p.1) (V.S.pairCone_child i p)
      (V.pair_mem (i+1) p) (h.1 (i+1) p)
      (V.S.pairCone_le V.extension i p) hcone

theorem composition_one (h : CompositePicture U S V) (i : Nat) (p : OneHistory i) :
    V.S.oneNode i p = U.oneMap.node (S.S.oneNode i p) := by
  induction i with
  | zero => exact oneTower.source_zero_unique V.Q (V.one_mem 0 p) (h.2.1 0 p)
  | succ i ih =>
    let q := oneChild (S.S.level i) (S.S.mapOne i p.1) (S.S.mapPair i p.2)
    have hc : V.S.oneCone i p = U.S.oneCone (S.S.level i) q :=
      oneChild_node_congr (ih p.1) (composition_pair U S V h i p.2)
    have hcone : V.S.oneCone i p ≤ U.oneMap.node (S.S.oneNode (i+1) p) := by
      rw [hc]
      have h1 := U.S.oneCone_le U.extension (S.S.level i) q
      have h2 := U.oneMap.node_mono (S.S.oneCone_le S.extension i p)
      exact h1.trans h2
    exact oneTower.source_child_unique V.Q i
      (V.one_mem i p.1) (V.S.oneCone_child i p)
      (V.one_mem (i+1) p) (h.2.1 (i+1) p)
      (V.S.oneCone_le V.extension i p) hcone

theorem composition_enum (h : CompositePicture U S V) (i : Nat) (p : EnumHistory i) :
    V.S.enumNode i p = U.enumMap.node (S.S.enumNode i p) := by
  induction i with
  | zero => exact enumTower.source_zero_unique V.B (V.enum_mem 0 p) (h.2.2 0 p)
  | succ i ih =>
    let q := S.S.mapVertex i p
    have hc : V.S.hatNode i p = U.S.hatNode (S.S.level i) q :=
      enumChild_node_congr (ih p.1) (composition_one U S V h i p.2)
    have hcone : V.S.hatNode i p ≤ U.enumMap.node (S.S.enumNode (i+1) p) := by
      rw [hc]
      have h1 := U.S.hatNode_le U.extension (S.S.level i) q
      have h2 := U.enumMap.node_mono (S.S.hatNode_le S.extension i p)
      exact h1.trans h2
    exact enumTower.source_child_unique V.B i
      (V.enum_mem i p.1) (V.S.hatNode_child i p)
      (V.enum_mem (i+1) p) (h.2.2 (i+1) p)
      (V.S.hatNode_le V.extension i p) hcone

theorem composition_hat (h : CompositePicture U S V)
    (i : Nat) (p : EnumHistory (i+1)) :
    V.S.hatNode i p = U.S.hatNode (S.S.level i) (S.S.mapVertex i p) :=
  enumChild_node_congr (composition_enum U S V h i p.1)
    (composition_one U S V h i p.2)

end HistoryRealization
end ThreeUniformDiaries.DenseMatrix
