import DenseMatrix.TowerSelectors
import DenseMatrix.MeetBridge
import DenseMatrix.DiaryEmbedding

/-!
# Capped full-type meets are the actual history-tree meets

The converse needs histories at DIFFERENT cuts, not only equality
of histories on one level. A single generic tower calculation
reduces their meet to the greatest common restriction. The two
full-type instances are then immediate from the already verified
history equality and exact cut meet theorems.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph

namespace HistoryTower
variable (T : HistoryTower)

theorem nodeAt_inf_eq {i j k : Nat} (p : T.F i) (q : T.F j)
    (hki : k ≤ i) (hkj : k ≤ j)
    (he : restrictHistory T.parent k i hki p = restrictHistory T.parent k j hkj q)
    (hmax : ∀ l (hli : l ≤ i) (hlj : l ≤ j),
      restrictHistory T.parent l i hli p = restrictHistory T.parent l j hlj q → l ≤ k) :
    T.nodeAt i p ⊓ T.nodeAt j q =
      T.nodeAt k (restrictHistory T.parent k i hki p) := by
  let x := T.nodeAt i p
  let y := T.nodeAt j q
  let z := T.nodeAt k (restrictHistory T.parent k i hki p)
  have hzx : z ≤ x := (T.nodeAt_le_iff _ _).mpr ⟨hki,rfl⟩
  have hzy : z ≤ y := (T.nodeAt_le_iff _ _).mpr ⟨hkj,he.symm⟩
  have hzm : z ≤ x ⊓ y := le_inf hzx hzy
  let m := x ⊓ y
  have hmx : m ≤ x := inf_le_left
  have hmy : m ≤ y := inf_le_right
  have hmi : m.rank ≤ i := T.rank_mono hmx
  have hmj : m.rank ≤ j := T.rank_mono hmy
  have hm1 : m = T.nodeAt m.rank (restrictHistory T.parent m.rank i hmi p) :=
    T.eq_ancestor hmx
  have hm2 : m = T.nodeAt m.rank (restrictHistory T.parent m.rank j hmj q) :=
    T.eq_ancestor hmy
  have hle : m.rank ≤ k :=
    hmax m.rank hmi hmj (T.nodeAt_injective _ (hm1.symm.trans hm2))
  change m = z
  exact (T.eq_of_le_rank_eq hzm (le_antisymm (T.rank_mono hzm) hle)).symm

end HistoryTower

/-- The exact singleton history meet, with truncation by both
prescribed cuts. No assumption that the two cuts are equal. -/
theorem oneHistory_inf (H : Ordered3Graph Nat) (i j x y : Nat)
    (hix : i ≤ x) (hjy : j ≤ y) :
    oneTower.nodeAt i (oneHistory H i x) ⊓ oneTower.nodeAt j (oneHistory H j y) =
      oneTower.nodeAt (min (min i j) (H.oneMeetLevel x y))
        (oneHistory H (min (min i j) (H.oneMeetLevel x y)) x) := by
  let k := min (min i j) (H.oneMeetLevel x y)
  have hki : k ≤ i := (min_le_left _ _).trans (min_le_left _ _)
  have hkj : k ≤ j := (min_le_left _ _).trans (min_le_right _ _)
  have hkm : k ≤ H.oneMeetLevel x y := min_le_right _ _
  have he : oneHistory H k x = oneHistory H k y := by
    apply (oneHistory_eq_iff H k x y).mpr
    exact (oneAgreement_iff_le_meet H k x y (le_min (hki.trans hix) (hkj.trans hjy))).mpr hkm
  have hrestr : restrictHistory oneTower.parent k i hki (oneHistory H i x) =
      restrictHistory oneTower.parent k j hkj (oneHistory H j y) :=
    (restrict_oneHistory H hki x).trans (he.trans (restrict_oneHistory H hkj y).symm)
  have hmax : ∀ l (hli : l ≤ i) (hlj : l ≤ j),
      restrictHistory oneTower.parent l i hli (oneHistory H i x) =
        restrictHistory oneTower.parent l j hlj (oneHistory H j y) → l ≤ k := by
    intro l hli hlj hl
    have hh : oneHistory H l x = oneHistory H l y :=
      (restrict_oneHistory H hli x).symm.trans (hl.trans (restrict_oneHistory H hlj y))
    exact le_min (le_min hli hlj)
      ((oneAgreement_iff_le_meet H l x y (le_min (hli.trans hix) (hlj.trans hjy))).mp
        ((oneHistory_eq_iff H l x y).mp hh))
  have h := oneTower.nodeAt_inf_eq (oneHistory H i x) (oneHistory H j y)
    hki hkj hrestr hmax
  exact h.trans (congrArg (oneTower.nodeAt k) (restrict_oneHistory H hki x))

/-- The corresponding identity for full ordered-pair histories. -/
theorem pairHistory_inf (H : Ordered3Graph Nat) (i j x y z w : Nat)
    (hix : i ≤ x) (hjz : j ≤ z) :
    pairTower.nodeAt i (pairHistory H i x y) ⊓ pairTower.nodeAt j (pairHistory H j z w) =
      pairTower.nodeAt (min (min i j) (H.twoMeetLevel x y z w))
        (pairHistory H (min (min i j) (H.twoMeetLevel x y z w)) x y) := by
  let k := min (min i j) (H.twoMeetLevel x y z w)
  have hki : k ≤ i := (min_le_left _ _).trans (min_le_left _ _)
  have hkj : k ≤ j := (min_le_left _ _).trans (min_le_right _ _)
  have hkm : k ≤ H.twoMeetLevel x y z w := min_le_right _ _
  have he : pairHistory H k x y = pairHistory H k z w := by
    apply (pairHistory_eq_iff H k x y z w).mpr
    exact (twoAgreement_iff_le_meet H k x y z w
      (le_min (hki.trans hix) (hkj.trans hjz))).mpr hkm
  have hrestr : restrictHistory pairTower.parent k i hki (pairHistory H i x y) =
      restrictHistory pairTower.parent k j hkj (pairHistory H j z w) :=
    (restrict_pairHistory H hki x y).trans (he.trans (restrict_pairHistory H hkj z w).symm)
  have hmax : ∀ l (hli : l ≤ i) (hlj : l ≤ j),
      restrictHistory pairTower.parent l i hli (pairHistory H i x y) =
        restrictHistory pairTower.parent l j hlj (pairHistory H j z w) → l ≤ k := by
    intro l hli hlj hl
    have hh : pairHistory H l x y = pairHistory H l z w :=
      (restrict_pairHistory H hli x y).symm.trans (hl.trans (restrict_pairHistory H hlj z w))
    exact le_min (le_min hli hlj)
      ((twoAgreement_iff_le_meet H l x y z w (le_min (hli.trans hix) (hlj.trans hjz))).mp
        ((pairHistory_eq_iff H l x y z w).mp hh))
  have h := pairTower.nodeAt_inf_eq (pairHistory H i x y) (pairHistory H j z w)
    hki hkj hrestr hmax
  exact h.trans (congrArg (pairTower.nodeAt k) (restrict_pairHistory H hki x y))

theorem enumHistory_le (H : Ordered3Graph Nat) {i j : Nat} (h : i ≤ j) :
    enumTower.nodeAt i (enumHistory H i) ≤ enumTower.nodeAt j (enumHistory H j) :=
  (enumTower.nodeAt_le_iff _ _).mpr ⟨h,restrict_enumHistory H h⟩

theorem enumHistory_inf (H : Ordered3Graph Nat) (i j : Nat) :
    enumTower.nodeAt i (enumHistory H i) ⊓ enumTower.nodeAt j (enumHistory H j) =
      enumTower.nodeAt (min i j) (enumHistory H (min i j)) := by
  rcases le_total i j with h | h
  · rw [min_eq_left h,inf_eq_left.mpr (enumHistory_le H h)]
  · rw [min_eq_right h,inf_eq_right.mpr (enumHistory_le H h)]

end ThreeUniformDiaries.DenseMatrix
