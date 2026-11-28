import DenseMatrix.BranchAction

/-! Construct the actual image branch from the nested selected
enumeration histories. No arbitrary filling of skipped entries.
-/

namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph
namespace HistorySelection

theorem level_ge_index (S : HistorySelection) (n : Nat) : n ≤ S.level n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hs : S.level n < S.level (n+1) := S.increasing (Nat.lt_succ_self n)
    change n+1 ≤ S.level (n+1)
    omega

/-- The entry at ambient index k can be read from a sufficiently
long mapped source enumeration. Source index k+1 always suffices. -/
noncomputable def mappedBranch (S : HistorySelection) (H : Ordered3Graph Nat)
    (k : Nat) : OneHistory k :=
  enumEntry (S.level (k+1)) (S.mapEnum (k+1) (enumHistory H (k+1))) k
    (by have h := S.level_ge_index (k+1); omega)

theorem mappedBranch_read (S : HistorySelection) (hs : S.Extends)
    (H : Ordered3Graph Nat) (k n : Nat) (hn : k < S.level n) :
    S.mappedBranch H k = enumEntry (S.level n) (S.mapEnum n (enumHistory H n)) k hn := by
  let m := max n (k+1)
  have hnm : n ≤ m := le_max_left _ _
  have hkm : k+1 ≤ m := le_max_right _ _
  have hkm' : k < S.level (k+1) := by have h := S.level_ge_index (k+1); omega
  have h1 := enumEntry_restrict (S.increasing.monotone hkm) hkm'
    (S.mapEnum m (enumHistory H m))
  rw [S.mapEnum_restrict hs hkm, restrict_enumHistory H hkm] at h1
  have h2 := enumEntry_restrict (S.increasing.monotone hnm) hn
    (S.mapEnum m (enumHistory H m))
  rw [S.mapEnum_restrict hs hnm, restrict_enumHistory H hnm] at h2
  exact h1.trans h2.symm

theorem mappedBranch_selected (S : HistorySelection) (hs : S.Extends)
    (H : Ordered3Graph Nat) (x : Nat) :
    S.mappedBranch H (S.level x) = S.mapOne x (oneHistory H x x) := by
  rw [S.mappedBranch_read hs H (S.level x) (x+1) (S.increasing (Nat.lt_succ_self x)),
    S.mapEnum_selectedEntry hs (Nat.lt_succ_self x), enumEntry_history]

/-- The fully induced, exact-meet preserving map into the actual
mapped raw branch. The sole geometric hypothesis is Extends. -/
noncomputable def mappedBranchEmbedding (S : HistorySelection) (hs : S.Extends)
    (H : Ordered3Graph Nat) : H.Embedding (decodeBranch (S.mappedBranch H)) :=
  S.branchEmbedding hs H _ (S.mappedBranch_selected hs H)

theorem mappedBranch_oneMeet (S : HistorySelection) (hs : S.Extends)
    (H : Ordered3Graph Nat) (x y : Nat) :
    (decodeBranch (S.mappedBranch H)).oneMeetLevel (S.level x) (S.level y) =
      S.level (H.oneMeetLevel x y) :=
  S.branch_exactOneMeet hs H _ (S.mappedBranch_selected hs H) x y

theorem mappedBranch_twoMeet (S : HistorySelection) (hs : S.Extends)
    (H : Ordered3Graph Nat) (x y z w : Nat) (hxy : x < y) (hzw : z < w) :
    (decodeBranch (S.mappedBranch H)).twoMeetLevel (S.level x) (S.level y) (S.level z) (S.level w) =
      S.level (H.twoMeetLevel x y z w) :=
  S.branch_exactTwoMeet hs H _ (S.mappedBranch_selected hs H) x y z w hxy hzw

end HistorySelection
end ThreeUniformDiaries.DenseMatrix
