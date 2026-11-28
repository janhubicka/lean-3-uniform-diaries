import DenseMatrix.HistoryRealization
import DenseMatrix.StrongGeometry

/-!
# Actual meet-preserving maps of the raw history towers

A coherent injective level map into a genuine strong carrier
preserves ambient meets. Strongness guarantees that the ambient
meet of two selected nodes is again selected; injectivity and
restriction compatibility then identify it with the source meet.
The generic proof applies to all three history coordinates.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Milliken Milliken.GeneralTree

namespace HistoryTower

structure TowerMap (T : HistoryTower) where
  levels : Nat → Nat
  increasing : StrictMono levels
  onLevel : (i : Nat) → T.F i → T.F (levels i)
  inj : ∀ i, Function.Injective (onLevel i)
  restriction : ∀ {i j : Nat} (h : i ≤ j) (p : T.F j),
    restrictHistory T.parent (levels i) (levels j) (increasing.monotone h) (onLevel j p) =
      onLevel i (restrictHistory T.parent i j h p)
  target : StrongSubtree T.ambient
  target_levels : target.levels = levels
  mem : ∀ i p, T.nodeAt (levels i) (onLevel i p) ∈ target.sourceLevel i

namespace TowerMap
variable {T : HistoryTower} (M : T.TowerMap)

def node (x : T.Node) : T.Node :=
  T.nodeAt (M.levels x.rank) (M.onLevel x.rank x.data)

@[simp] theorem node_rank (x : T.Node) :
    (M.node x).rank = M.levels x.rank := rfl

theorem node_mem (x : T.Node) : M.node x ∈ M.target.sourceLevel x.rank :=
  M.mem x.rank x.data

theorem node_mono : Monotone M.node := by
  intro x y hxy
  rcases x with ⟨i,p⟩
  rcases y with ⟨j,q⟩
  change T.nodeAt i p ≤ T.nodeAt j q at hxy
  obtain ⟨h,he⟩ := (T.nodeAt_le_iff p q).mp hxy
  change T.nodeAt (M.levels i) (M.onLevel i p) ≤
    T.nodeAt (M.levels j) (M.onLevel j q)
  exact (T.nodeAt_le_iff _ _).mpr ⟨M.increasing.monotone h,
    (M.restriction h q).trans (congrArg (M.onLevel i) he)⟩

theorem node_le_reflect {x y : T.Node} (hxy : M.node x ≤ M.node y) :
    x ≤ y := by
  rcases x with ⟨i,p⟩
  rcases y with ⟨j,q⟩
  change T.nodeAt (M.levels i) (M.onLevel i p) ≤
    T.nodeAt (M.levels j) (M.onLevel j q) at hxy
  obtain ⟨h,he⟩ := (T.nodeAt_le_iff _ _).mp hxy
  have hij := M.increasing.le_iff_le.mp h
  change T.nodeAt i p ≤ T.nodeAt j q
  refine (T.nodeAt_le_iff _ _).mpr ⟨hij, M.inj i ?_⟩
  exact (M.restriction hij q).symm.trans he

theorem node_injective : Function.Injective M.node := by
  intro x y h
  exact le_antisymm (M.node_le_reflect h.le) (M.node_le_reflect h.ge)

/-- The actual ambient meet, not merely the meet of the
compressed source order, is preserved. -/
theorem node_inf (x y : T.Node) :
    M.node (x ⊓ y) = M.node x ⊓ M.node y := by
  let w := M.node x ⊓ M.node y
  have hw : w ∈ M.target.carrier :=
    StrongGeometry.inf_mem M.target (M.node_mem x).1 (M.node_mem y).1
  obtain ⟨k,hk⟩ := M.target.carrier_levels w hw
  have hkr : w.rank = M.levels k :=
    (T.ambient_rank w).symm.trans (hk.trans (congrFun M.target_levels k))
  have hwx : w ≤ M.node x := inf_le_left
  have hwy : w ≤ M.node y := inf_le_right
  have hkx : k ≤ x.rank := by
    apply M.increasing.le_iff_le.mp
    exact hkr.symm.trans_le (T.rank_mono hwx)
  let a := T.ancestor x k hkx
  have hax : a ≤ x := T.ancestor_le x hkx
  have hma : M.node a ≤ M.node x := M.node_mono hax
  have hr : (M.node a).rank = w.rank := by
    rw [node_rank, hkr]
    rfl
  have hwa : w = M.node a :=
    T.eq_of_le_rank_eq (T.le_of_common_ancestor hwx hma hr.symm.le) hr.symm
  have hay : a ≤ y := M.node_le_reflect (by rw [← hwa]; exact hwy)
  apply le_antisymm
  · exact le_inf (M.node_mono inf_le_left) (M.node_mono inf_le_right)
  · change w ≤ M.node (x ⊓ y)
    rw [hwa]
    exact M.node_mono (le_inf hax hay)

theorem image_meet_closed (D : Set T.Node)
    (hD : ∀ x ∈ D, ∀ y ∈ D, x ⊓ y ∈ D) :
    ∀ x ∈ M.node '' D, ∀ y ∈ M.node '' D, x ⊓ y ∈ M.node '' D := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨x ⊓ y,hD x hx y hy,M.node_inf x y⟩

end TowerMap
end HistoryTower

namespace HistoryRealization

def pairMap (R : HistoryRealization) : pairTower.TowerMap where
  levels := R.S.level
  increasing := R.S.increasing
  onLevel := R.S.mapPair
  inj := R.S.mapPair_injective
  restriction := R.S.mapPair_restrict R.extension
  target := R.P
  target_levels := R.pLevels
  mem := R.pair_mem

def oneMap (R : HistoryRealization) : oneTower.TowerMap where
  levels := R.S.level
  increasing := R.S.increasing
  onLevel := R.S.mapOne
  inj := R.S.mapOne_injective
  restriction := R.S.mapOne_restrict R.extension
  target := R.Q
  target_levels := R.qLevels
  mem := R.one_mem

def enumMap (R : HistoryRealization) : enumTower.TowerMap where
  levels := R.S.level
  increasing := R.S.increasing
  onLevel := R.S.mapEnum
  inj := R.S.mapEnum_injective
  restriction := R.S.mapEnum_restrict R.extension
  target := R.B
  target_levels := R.bLevels
  mem := R.enum_mem

end HistoryRealization
end ThreeUniformDiaries.DenseMatrix
