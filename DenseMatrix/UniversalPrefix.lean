import DenseMatrix.RawPrefixCone
import DenseMatrix.UniversalGap

/-!
# The single indexed universal raw branch graph for a prescribed prefix

All branches extending the prefix share one generic map. The fixed
positive-prefix construction below has no extra type-realizability
hypothesis. The empty-prefix case follows from the fact that all raw
branches have identical first entries. A prescribed avoidance bound
requires a separate bounded initial-stage extension.
-/

namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph

theorem branchPrefix_canonical (H : Ordered3Graph Nat) (n : Nat) :
    branchPrefix (fun k => oneHistory H k k) n = enumHistory H n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change enumChild n (branchPrefix (fun k => oneHistory H k k) n)
      (oneHistory H n n) = _
    rw [ih]
    rfl

theorem graph_initialSegment_eq_of_increasing {H K : Ordered3Graph Nat}
    (n : Nat) (h : ∀ a b c : Nat, a < b → b < c → c < n →
      (H.edge a b c ↔ K.edge a b c)) :
    H.initialSegment n = K.initialSegment n := by
  apply EnumNode.ext_triples
  funext a b c
  by_cases hh : a < b ∧ b < c ∧ c < n
  · have he : (H.initialSegment n).triple a b c = true ↔
        (K.initialSegment n).triple a b c = true :=
      (H.initialSegment_edge_iff hh.1 hh.2.1 hh.2.2).trans
        ((h a b c hh.1 hh.2.1 hh.2.2).trans
          (K.initialSegment_edge_iff hh.1 hh.2.1 hh.2.2).symm)
    cases h1 : (H.initialSegment n).triple a b c <;>
      cases h2 : (K.initialSegment n).triple a b c <;> simp_all
  · rw [(H.initialSegment n).support a b c hh,
      (K.initialSegment n).support a b c hh]

namespace RawPrefixCone

noncomputable def genericBase (G : GenericEnumerated3Graph) (k : Nat) : OneHistory k :=
  oneHistory G.graph k k

theorem generic_initial (G : GenericEnumerated3Graph) (n : Nat) :
    (index (genericBase G) n).graph.initialSegment n =
      G.graph.initialSegment n := by
  apply graph_initialSegment_eq_of_increasing
  intro a b c hab hbc hc
  let B := genericBase G
  let C := index B n
  have h := C.indexed_branch_edge B (branchIndex B n B rfl)
    (code_branchIndex B n B rfl) a b c hab hbc
  rw [branchIndex_fixed B n B rfl a (by omega),
      branchIndex_fixed B n B rfl b (by omega),
      branchIndex_fixed B n B rfl c hc] at h
  exact h.symm.trans (decode_canonical G.graph a b c hab hbc)

noncomputable def universalMap (G : GenericEnumerated3Graph) (n : Nat)
    (hn : 0 < n) : Nat → Nat :=
  (index (genericBase G) n).genericMap G n (generic_initial G n)
    (parentSchedule (genericBase G) n hn)

noncomputable def universalBranch (G : GenericEnumerated3Graph) (n : Nat)
    (hn : 0 < n) (b : (k : Nat) → OneHistory k)
    (hb : branchPrefix b n = branchPrefix (genericBase G) n) : Nat → Nat :=
  universalMap G n hn ∘ branchIndex (genericBase G) n b hb

/-- A single map for ALL raw branches of this cone, fixing the
positive prefix and preserving all exact singleton and pair meets. -/
theorem universalBranch_exact (G : GenericEnumerated3Graph) (n : Nat)
    (hn : 0 < n) (b : (k : Nat) → OneHistory k)
    (hb : branchPrefix b n = branchPrefix (genericBase G) n) :
    let f := universalBranch G n hn b hb
    StrictMono f ∧
    (∀ i < n, f i = i) ∧
    (∀ a b' c : Nat, a < b' → b' < c →
      ((decodeBranch b).edge a b' c ↔ G.graph.edge (f a) (f b') (f c))) ∧
    (∀ x y, G.graph.oneMeetLevel (f x) (f y) = f ((decodeBranch b).oneMeetLevel x y)) ∧
    (∀ x y z w, x < y → z < w →
      G.graph.twoMeetLevel (f x) (f y) (f z) (f w) =
        f ((decodeBranch b).twoMeetLevel x y z w)) := by
  dsimp only
  let B := genericBase G
  let C := index B n
  let e := branchIndex B n b hb
  have he := code_branchIndex B n b hb
  have hp : GenericEnumerated3Graph.FollowsFixedParents n (parentSchedule B n hn) e :=
    branchIndex_follows B n hn b hb
  let f := C.genericBranchEmbedding G n (generic_initial G n)
    (parentSchedule B n hn) b e he
  have hf := C.generic_branch_exact G n (generic_initial G n)
    (parentSchedule B n hn) b e he hp (branchIndex_fixed B n b hb)
  exact ⟨f.strictMono,hf.1,fun _ _ _ hab hbc => f.edge_iff hab hbc,hf.2⟩

theorem firstPrefix_unique (b c : (k : Nat) → OneHistory k) :
    branchPrefix b 1 = branchPrefix c 1 := by
  have h : b 0 = c 0 := by
    change (b 0 : Unit) = (c 0 : Unit)
    exact @Subsingleton.elim Unit inferInstance (b 0) (c 0)
  change enumChild 0 () (b 0) = enumChild 0 () (c 0)
  rw [h]

/-- The empty fixed stem is handled by the unique first raw node.
No avoidance bound is claimed in this version. -/
theorem universalBranch_zero (G : GenericEnumerated3Graph)
    (b : (k : Nat) → OneHistory k) :
    let f := universalBranch G 1 (by decide) b
      (firstPrefix_unique b (genericBase G))
    StrictMono f ∧
    (∀ a b' c : Nat, a < b' → b' < c →
      ((decodeBranch b).edge a b' c ↔ G.graph.edge (f a) (f b') (f c))) ∧
    (∀ x y, G.graph.oneMeetLevel (f x) (f y) = f ((decodeBranch b).oneMeetLevel x y)) ∧
    (∀ x y z w, x < y → z < w →
      G.graph.twoMeetLevel (f x) (f y) (f z) (f w) =
        f ((decodeBranch b).twoMeetLevel x y z w)) := by
  dsimp only
  have h := universalBranch_exact G 1 (by decide) b
    (firstPrefix_unique b (genericBase G))
  exact ⟨h.1,h.2.2⟩

end RawPrefixCone
end ThreeUniformDiaries.DenseMatrix
