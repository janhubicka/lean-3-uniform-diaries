import DenseMatrix.CompositionAssembly

/-!
# Finite approximation independence of canonical maps

Only selected coordinate frontiers through index i are used to
form the hat map at i. Equality of scalar finite approximations
therefore gives identical finite vertex maps, regardless of the
chosen infinite completions. We also prove identity of the maps
on fixed initial levels.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Milliken Milliken.GeneralTree

namespace HistoryRealization

variable (R S : HistoryRealization)

def SameFrontiers (h : Nat) : Prop :=
  (∀ i < h, R.P.sourceLevel i = S.P.sourceLevel i) ∧
  (∀ i < h, R.Q.sourceLevel i = S.Q.sourceLevel i) ∧
  (∀ i < h, R.B.sourceLevel i = S.B.sourceLevel i)

theorem same_pair (h : Nat) (hh : SameFrontiers R S h)
    (i : Nat) (p : PairHistory i) (hi : i < h) :
    R.S.pairNode i p = S.S.pairNode i p := by
  induction i with
  | zero =>
    have hm := S.pair_mem 0 p
    rw [← hh.1 0 hi] at hm
    exact pairTower.source_zero_unique R.P (R.pair_mem 0 p) hm
  | succ i ih =>
    have he : R.S.pairCone i p = S.S.pairCone i p :=
      pairChild_node_congr (ih p.1 (by omega)) (ih p.2.1 (by omega)) (ih p.2.2.1 (by omega)) rfl
    have hm := S.pair_mem (i+1) p
    rw [← hh.1 (i+1) hi] at hm
    exact pairTower.source_child_unique R.P i (R.pair_mem i p.1)
      (R.S.pairCone_child i p) (R.pair_mem (i+1) p) hm
      (R.S.pairCone_le R.extension i p)
      (by rw [he]; exact S.S.pairCone_le S.extension i p)

theorem same_one (h : Nat) (hh : SameFrontiers R S h)
    (i : Nat) (p : OneHistory i) (hi : i < h) :
    R.S.oneNode i p = S.S.oneNode i p := by
  induction i with
  | zero =>
    have hm := S.one_mem 0 p
    rw [← hh.2.1 0 hi] at hm
    exact oneTower.source_zero_unique R.Q (R.one_mem 0 p) hm
  | succ i ih =>
    have he : R.S.oneCone i p = S.S.oneCone i p :=
      oneChild_node_congr (ih p.1 (by omega)) (same_pair R S h hh i p.2 (by omega))
    have hm := S.one_mem (i+1) p
    rw [← hh.2.1 (i+1) hi] at hm
    exact oneTower.source_child_unique R.Q i (R.one_mem i p.1)
      (R.S.oneCone_child i p) (R.one_mem (i+1) p) hm
      (R.S.oneCone_le R.extension i p)
      (by rw [he]; exact S.S.oneCone_le S.extension i p)

theorem same_enum (h : Nat) (hh : SameFrontiers R S h)
    (i : Nat) (p : EnumHistory i) (hi : i < h) :
    R.S.enumNode i p = S.S.enumNode i p := by
  induction i with
  | zero =>
    have hm := S.enum_mem 0 p
    rw [← hh.2.2 0 hi] at hm
    exact enumTower.source_zero_unique R.B (R.enum_mem 0 p) hm
  | succ i ih =>
    have he : R.S.hatNode i p = S.S.hatNode i p :=
      enumChild_node_congr (ih p.1 (by omega)) (same_one R S h hh i p.2 (by omega))
    have hm := S.enum_mem (i+1) p
    rw [← hh.2.2 (i+1) hi] at hm
    exact enumTower.source_child_unique R.B i (R.enum_mem i p.1)
      (R.S.hatNode_child i p) (R.enum_mem (i+1) p) hm
      (R.S.hatNode_le R.extension i p)
      (by rw [he]; exact S.S.hatNode_le S.extension i p)

theorem same_hat (h : Nat) (hh : SameFrontiers R S h)
    (i : Nat) (p : EnumHistory (i+1)) (hi : i < h) :
    R.S.hatNode i p = S.S.hatNode i p :=
  enumChild_node_congr (same_enum R S h hh i p.1 hi) (same_one R S h hh i p.2 hi)

theorem sameFrontiers_of_stem
    (U V : StrongSubtree (wedge3 historyFactors)) (hu : U.root = ⊥) (hv : V.root = ⊥)
    (h : Nat) (he : r (h+1) U = r (h+1) V) :
    SameFrontiers (ofWedge U hu) (ofWedge V hv) h := by
  have hs (i : Nat) (hi : i < h) : U.sourceLevel (i+1) = V.sourceLevel (i+1) :=
    WedgeCoordinates.stem_sourceLevel_eq historyFactors V U (i+1) (h+1) he (by omega)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    ext p
    exact (ofWedge_pair_source U hu i p).trans
      ((show WedgeNode.embed historyFactors 0 p ∈ U.sourceLevel (i+1) ↔
        WedgeNode.embed historyFactors 0 p ∈ V.sourceLevel (i+1) from
          Iff.of_eq (congrArg (fun X => WedgeNode.embed historyFactors 0 p ∈ X) (hs i hi))).trans
        (ofWedge_pair_source V hv i p).symm)
  · intro i hi
    ext p
    exact (ofWedge_one_source U hu i p).trans
      ((show WedgeNode.embed historyFactors 1 p ∈ U.sourceLevel (i+1) ↔
        WedgeNode.embed historyFactors 1 p ∈ V.sourceLevel (i+1) from
          Iff.of_eq (congrArg (fun X => WedgeNode.embed historyFactors 1 p ∈ X) (hs i hi))).trans
        (ofWedge_one_source V hv i p).symm)
  · intro i hi
    ext p
    exact (ofWedge_enum_source U hu i p).trans
      ((show WedgeNode.embed historyFactors 2 p ∈ U.sourceLevel (i+1) ↔
        WedgeNode.embed historyFactors 2 p ∈ V.sourceLevel (i+1) from
          Iff.of_eq (congrArg (fun X => WedgeNode.embed historyFactors 2 p ∈ X) (hs i hi))).trans
        (ofWedge_enum_source V hv i p).symm)

theorem finite_hat_independent
    (U V : StrongSubtree (wedge3 historyFactors)) (hu : U.root = ⊥) (hv : V.root = ⊥)
    (h : Nat) (he : r (h+1) U = r (h+1) V)
    (i : Nat) (p : EnumHistory (i+1)) (hi : i < h) :
    (ofWedge U hu).S.hatNode i p = (ofWedge V hv).S.hatNode i p :=
  same_hat (ofWedge U hu) (ofWedge V hv) h
    (sameFrontiers_of_stem U V hu hv h he) i p hi

end HistoryRealization

namespace HistorySelection
variable (S : HistorySelection) (hs : S.Extends)
include hs

theorem fixed_pair (n : Nat) (hf : ∀ i < n, S.level i = i)
    (i : Nat) (p : PairHistory i) (hi : i < n) :
    S.pairNode i p = pairTower.nodeAt i p := by
  induction i with
  | zero =>
    have h1 : (S.pairNode 0 p).rank = 0 := hf 0 hi
    have h2 : (pairTower.nodeAt 0 p).rank = 0 := rfl
    exact (pairTower.rank_zero_eq_root _ h1).trans (pairTower.rank_zero_eq_root _ h2).symm
  | succ i ih =>
    have he : S.pairCone i p = pairTower.nodeAt (i+1) p :=
      pairChild_node_congr (ih p.1 (by omega)) (ih p.2.1 (by omega)) (ih p.2.2.1 (by omega)) rfl
    have hle := S.pairCone_le hs i p
    rw [he] at hle
    have hr : (pairTower.nodeAt (i+1) p).rank = (S.pairNode (i+1) p).rank := by
      change i+1 = S.level (i+1)
      exact (hf (i+1) hi).symm
    exact (pairTower.eq_of_le_rank_eq hle hr).symm

theorem fixed_one (n : Nat) (hf : ∀ i < n, S.level i = i)
    (i : Nat) (p : OneHistory i) (hi : i < n) :
    S.oneNode i p = oneTower.nodeAt i p := by
  induction i with
  | zero =>
    have h1 : (S.oneNode 0 p).rank = 0 := hf 0 hi
    have h2 : (oneTower.nodeAt 0 p).rank = 0 := rfl
    exact (oneTower.rank_zero_eq_root _ h1).trans (oneTower.rank_zero_eq_root _ h2).symm
  | succ i ih =>
    have he : S.oneCone i p = oneTower.nodeAt (i+1) p :=
      oneChild_node_congr (ih p.1 (by omega)) (fixed_pair S hs n hf i p.2 (by omega))
    have hle := S.oneCone_le hs i p
    rw [he] at hle
    have hr : (oneTower.nodeAt (i+1) p).rank = (S.oneNode (i+1) p).rank := by
      change i+1 = S.level (i+1)
      exact (hf (i+1) hi).symm
    exact (oneTower.eq_of_le_rank_eq hle hr).symm

theorem fixed_enum (n : Nat) (hf : ∀ i < n, S.level i = i)
    (i : Nat) (p : EnumHistory i) (hi : i < n) :
    S.enumNode i p = enumTower.nodeAt i p := by
  induction i with
  | zero =>
    have h1 : (S.enumNode 0 p).rank = 0 := hf 0 hi
    have h2 : (enumTower.nodeAt 0 p).rank = 0 := rfl
    exact (enumTower.rank_zero_eq_root _ h1).trans (enumTower.rank_zero_eq_root _ h2).symm
  | succ i ih =>
    have he : S.hatNode i p = enumTower.nodeAt (i+1) p :=
      enumChild_node_congr (ih p.1 (by omega)) (fixed_one S hs n hf i p.2 (by omega))
    have hle := S.hatNode_le hs i p
    rw [he] at hle
    have hr : (enumTower.nodeAt (i+1) p).rank = (S.enumNode (i+1) p).rank := by
      change i+1 = S.level (i+1)
      exact (hf (i+1) hi).symm
    exact (enumTower.eq_of_le_rank_eq hle hr).symm

theorem fixed_hat (n : Nat) (hf : ∀ i < n, S.level i = i)
    (i : Nat) (p : EnumHistory (i+1)) (hi : i < n) :
    S.hatNode i p = enumTower.nodeAt (i+1) p :=
  enumChild_node_congr (fixed_enum S hs n hf i p.1 hi) (fixed_one S hs n hf i p.2 hi)

end HistorySelection
end ThreeUniformDiaries.DenseMatrix
