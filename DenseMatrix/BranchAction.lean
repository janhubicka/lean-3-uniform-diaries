import DenseMatrix.HistoryRestriction

/-! The branch action on an arbitrary decoded raw branch. The only
assumption on the branch is that its selected entries are exactly
the prescribed mapped histories. No assertion that raw skipped
entries are canonical or realizable is needed. -/

namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph

theorem decodeBranch_edge_iff (b : (k : Nat) → OneHistory k)
    {i j k : Nat} (hij : i < j) (hjk : j < k) :
    (decodeBranch b).edge i j k ↔ pairBit j (oneEntry k (b k) j hjk) i = true := by
  constructor
  · rintro ⟨_, h, hb⟩
    exact hb
  · intro h
    exact ⟨hij, hjk, h⟩

namespace HistorySelection
variable (S : HistorySelection) (hs : S.Extends)
variable (H : Ordered3Graph Nat) (b : (k : Nat) → OneHistory k)
variable (hb : ∀ x, b (S.level x) = S.mapOne x (oneHistory H x x))

include hs hb

theorem branch_table (i x : Nat) (hi : i ≤ x) :
    restrictOne (S.level i) (S.level x) (S.increasing.monotone hi) (b (S.level x)) =
      S.mapOne i (oneHistory H i x) := by
  rw [hb, S.mapOne_restrict hs hi, restrict_oneHistory H hi]

theorem branch_pair_entry (x y : Nat) (hxy : x < y) :
    oneEntry (S.level y) (b (S.level y)) (S.level x) (S.increasing hxy) =
      S.mapPair x (pairHistory H x x y) := by
  rw [hb, S.mapOne_selectedEntry hs hxy, oneEntry_history]

theorem branch_pair_prefix (i x y : Nat) (hi : i ≤ x) (hxy : x < y) :
    restrictPair (S.level i) (S.level x) (S.increasing.monotone hi)
      (oneEntry (S.level y) (b (S.level y)) (S.level x) (S.increasing hxy)) =
      S.mapPair i (pairHistory H i x y) := by
  rw [S.branch_pair_entry hs H b hb x y hxy, S.mapPair_restrict hs hi,
    restrict_pairHistory H hi]

theorem branch_induced (i j k : Nat) (hij : i < j) (hjk : j < k) :
    H.edge i j k ↔ (decodeBranch b).edge (S.level i) (S.level j) (S.level k) := by
  rw [decodeBranch_edge_iff b (S.increasing hij) (S.increasing hjk),
    S.branch_pair_entry hs H b hb j k hjk, S.mapPair_selectedBit hs hij,
    pairBit_pairHistory H j i j k hij]
  classical
  simp [edgeBit]

theorem branch_one_forward (i x y : Nat) (hix : i ≤ x) (hiy : i ≤ y)
    (ha : H.SameOneTypeBelow i x y) :
    (decodeBranch b).SameOneTypeBelow (S.level i) (S.level x) (S.level y) := by
  have he := (oneHistory_eq_iff H i x y).mpr ha
  have ht := (S.branch_table hs H b hb i x hix).trans
    ((congrArg (S.mapOne i) he).trans (S.branch_table hs H b hb i y hiy).symm)
  intro u v huv hv
  have hvx : v < S.level x := lt_of_lt_of_le hv (S.increasing.monotone hix)
  have hvy : v < S.level y := lt_of_lt_of_le hv (S.increasing.monotone hiy)
  rw [decodeBranch_edge_iff b huv hvx, decodeBranch_edge_iff b huv hvy]
  rw [← oneEntry_restrict (S.increasing.monotone hix) hv,
      ← oneEntry_restrict (S.increasing.monotone hiy) hv, ht]

theorem branch_two_forward (i x y z w : Nat) (hix : i ≤ x) (hxy : x < y)
    (hiz : i ≤ z) (hzw : z < w) (ha : H.SameTwoTypeBelow i x y z w) :
    (decodeBranch b).SameTwoTypeBelow (S.level i)
      (S.level x) (S.level y) (S.level z) (S.level w) := by
  refine ⟨S.branch_one_forward hs H b hb i x z hix hiz ha.1,
    S.branch_one_forward hs H b hb i y w (hix.trans hxy.le) (hiz.trans hzw.le) ha.2.1, ?_⟩
  have he := (pairHistory_eq_iff H i x y z w).mpr ha
  have ht := (S.branch_pair_prefix hs H b hb i x y hix hxy).trans
    ((congrArg (S.mapPair i) he).trans (S.branch_pair_prefix hs H b hb i z w hiz hzw).symm)
  intro u hu
  have hux : u < S.level x := lt_of_lt_of_le hu (S.increasing.monotone hix)
  have huz : u < S.level z := lt_of_lt_of_le hu (S.increasing.monotone hiz)
  rw [decodeBranch_edge_iff b hux (S.increasing hxy),
    decodeBranch_edge_iff b huz (S.increasing hzw)]
  rw [← pairBit_restrict (S.increasing.monotone hix) hu,
    ← pairBit_restrict (S.increasing.monotone hiz) hu, ht]

/-- The actual induced map of the decoded branch. -/
def branchEmbedding : H.Embedding (decodeBranch b) where
  toFun := S.level
  strictMono := S.increasing
  edge_iff := fun {a b' c} hab hbc => S.branch_induced hs H b hb a b' c hab hbc

theorem branch_exactOneMeet (x y : Nat) :
    (decodeBranch b).oneMeetLevel (S.level x) (S.level y) = S.level (H.oneMeetLevel x y) :=
  oneMeet_of_forward H (decodeBranch b) (S.branchEmbedding hs H b hb)
    (S.branch_one_forward hs H b hb) x y

theorem branch_exactTwoMeet (x y z w : Nat) (hxy : x < y) (hzw : z < w) :
    (decodeBranch b).twoMeetLevel (S.level x) (S.level y) (S.level z) (S.level w) =
      S.level (H.twoMeetLevel x y z w) :=
  twoMeet_of_forward H (decodeBranch b) (S.branchEmbedding hs H b hb)
    (S.branch_two_forward hs H b hb) x y z w hxy hzw

end HistorySelection
end ThreeUniformDiaries.DenseMatrix
