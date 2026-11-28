import DenseMatrix.BranchPrefixAction

/-!
# The full-type-respecting action of a reservoir into G

The universal raw-node map is independent of the branch. Use the
prefix cone of length max(n,1), so the case n=0 requires no
special choice of a map and does NOT force the level selection to
fix its first ordinary level.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Milliken Milliken.GeneralTree Ordered3Graph

namespace HistorySelection

noncomputable def action (S : HistorySelection) (G : GenericEnumerated3Graph)
    (H : Ordered3Graph Nat) (n : Nat) (i : Nat) : Nat :=
  RawPrefixCone.rawValue G (max n 1) (by omega)
    (S.hatRaw (rawBranchNode (fun k => oneHistory H k k) i))

theorem mappedBranch_compatible (S : HistorySelection) (hs : S.Extends)
    (G : GenericEnumerated3Graph) (H : Ordered3Graph Nat) (n : Nat)
    (hfix : ∀ i < n, S.level i = i)
    (he : ∀ i x y, i < x → x < y → y < n →
      (H.edge i x y ↔ G.graph.edge i x y)) :
    branchPrefix (S.mappedBranch H) (max n 1) =
      branchPrefix (RawPrefixCone.genericBase G) (max n 1) := by
  by_cases hn : n = 0
  · subst n
    exact RawPrefixCone.firstPrefix_unique _ _
  · have hm : max n 1 = n := by omega
    rw [hm]
    exact (S.mappedBranch_fixed_prefix hs H n hfix).trans
      ((enumHistory_prefix_agree H G.graph n he).trans (branchPrefix_canonical G.graph n).symm)

theorem action_eq_universal (S : HistorySelection) (hs : S.Extends)
    (G : GenericEnumerated3Graph) (H : Ordered3Graph Nat) (n : Nat)
    (hb : branchPrefix (S.mappedBranch H) (max n 1) =
      branchPrefix (RawPrefixCone.genericBase G) (max n 1)) (i : Nat) :
    S.action G H n i =
      RawPrefixCone.universalBranch G (max n 1) (by omega) (S.mappedBranch H) hb (S.level i) := by
  unfold action
  rw [← S.mappedBranch_hat hs H i]
  exact RawPrefixCone.rawValue_branch G (max n 1) (by omega) _ hb _

theorem action_exact (S : HistorySelection) (hs : S.Extends)
    (G : GenericEnumerated3Graph) (H : Ordered3Graph Nat) (n : Nat)
    (hfix : ∀ i < n, S.level i = i)
    (he : ∀ i x y, i < x → x < y → y < n →
      (H.edge i x y ↔ G.graph.edge i x y)) :
    StrictMono (S.action G H n) ∧
    (∀ i < n, S.action G H n i = i) ∧
    (∀ i x y, i < x → x < y →
      (H.edge i x y ↔ G.graph.edge (S.action G H n i) (S.action G H n x) (S.action G H n y))) ∧
    (∀ x y, G.graph.oneMeetLevel (S.action G H n x) (S.action G H n y) =
      S.action G H n (H.oneMeetLevel x y)) ∧
    (∀ x y z w, x < y → z < w →
      G.graph.twoMeetLevel (S.action G H n x) (S.action G H n y)
        (S.action G H n z) (S.action G H n w) =
      S.action G H n (H.twoMeetLevel x y z w)) := by
  let b := S.mappedBranch H
  let hb := S.mappedBranch_compatible hs G H n hfix he
  let j := RawPrefixCone.universalBranch G (max n 1) (by omega) b hb
  have hj := RawPrefixCone.universalBranch_exact G (max n 1) (by omega) b hb
  have hf : S.action G H n = j ∘ S.level := by
    funext i
    exact S.action_eq_universal hs G H n hb i
  rw [hf]
  refine ⟨hj.1.comp S.increasing,?_,?_,?_,?_⟩
  · intro i hi
    change j (S.level i) = i
    rw [hfix i hi]
    exact hj.2.1 i (hi.trans_le (le_max_left _ _))
  · intro i x y hix hxy
    exact ((S.mappedBranchEmbedding hs H).edge_iff hix hxy).trans
      (hj.2.2.1 (S.level i) (S.level x) (S.level y) (S.increasing hix) (S.increasing hxy))
  · intro x y
    change G.graph.oneMeetLevel (j (S.level x)) (j (S.level y)) =
      j (S.level (H.oneMeetLevel x y))
    rw [hj.2.2.2.1,S.mappedBranch_oneMeet hs H]
  · intro x y z w hxy hzw
    change G.graph.twoMeetLevel (j (S.level x)) (j (S.level y)) (j (S.level z)) (j (S.level w)) =
      j (S.level (H.twoMeetLevel x y z w))
    rw [hj.2.2.2.2 _ _ _ _ (S.increasing hxy) (S.increasing hzw),
      S.mappedBranch_twoMeet hs H x y z w hxy hzw]

theorem action_of_equal_hat (S T : HistorySelection)
    (G : GenericEnumerated3Graph) (H K : Ordered3Graph Nat) (n i j : Nat)
    (he : S.hatNode i (enumHistory H (i+1)) = T.hatNode j (enumHistory K (j+1))) :
    S.action G H n i = T.action G K n j := by
  apply congrArg (RawPrefixCone.rawValue G (max n 1) (by omega))
  apply RawBranchNode.asHistoryNode_injective
  change S.hatNode i (branchPrefix (fun k => oneHistory H k k) (i+1)) =
    T.hatNode j (branchPrefix (fun k => oneHistory K k k) (j+1))
  rw [branchPrefix_canonical,branchPrefix_canonical]
  exact he

end HistorySelection

end ThreeUniformDiaries.DenseMatrix
