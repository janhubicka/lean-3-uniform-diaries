import DenseMatrix.HistoryRestriction
import ThreeUniformDiaries.TypeCutTransfer

/-!
# Raw enumeration histories as a graph of comparable nodes

This is the actual raw carrier of K_I before taking its prefix cone.
The entries of a branch are arbitrary, not necessarily canonical
histories of its decoded graph. The source-side zero comparisons are
separate from omitted *target* gaps, which need inheritance.
-/

namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph

def branchPrefix (b : (k : Nat) → OneHistory k) : (n : Nat) → EnumHistory n
  | 0 => ()
  | n+1 => enumChild n (branchPrefix b n) (b n)

theorem branchPrefix_restrict (b : (k : Nat) → OneHistory k)
    {i j : Nat} (h : i ≤ j) :
    restrictEnum i j h (branchPrefix b j) = branchPrefix b i := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      simp
    · have h' : i ≤ j := by omega
      rw [restrictEnum_step h']
      exact ih h'

structure RawBranchNode where
  last : Nat
  history : EnumHistory (last+1)

def rawBranchNode (b : (k : Nat) → OneHistory k) (i : Nat) : RawBranchNode :=
  ⟨i,branchPrefix b (i+1)⟩

namespace RawBranchNode

def IsPrefix (a c : RawBranchNode) : Prop :=
  ∃ h : a.last ≤ c.last,
    restrictEnum (a.last+1) (c.last+1) (Nat.succ_le_succ h) c.history = a.history

theorem branch_prefix (b : (k : Nat) → OneHistory k) {i j : Nat} (h : i ≤ j) :
    (rawBranchNode b i).IsPrefix (rawBranchNode b j) :=
  ⟨h,branchPrefix_restrict b (Nat.succ_le_succ h)⟩

theorem prefix_of_branch_eq (b : (k : Nat) → OneHistory k)
    (a : RawBranchNode) (i : Nat)
    (h : a.IsPrefix (rawBranchNode b i)) :
    a = rawBranchNode b a.last := by
  rcases a with ⟨n,p⟩
  obtain ⟨hn,he⟩ := h
  change restrictEnum (n+1) (i+1) (Nat.succ_le_succ hn)
    (branchPrefix b (i+1)) = p at he
  rw [branchPrefix_restrict b] at he
  exact congrArg (RawBranchNode.mk n) he.symm

/-- Three nodes are a hyperedge only when their lengths are strictly
increasing and the two earlier nodes are prefixes of the last. -/
def graph : Ordered3Graph RawBranchNode where
  edge a b c :=
    a.last < b.last ∧ a.IsPrefix c ∧ b.IsPrefix c ∧
    ∃ h : b.last < c.last,
      pairBit b.last (oneEntry c.last c.history.2 b.last h) a.last = true

theorem branch_edge_iff (b : (k : Nat) → OneHistory k)
    {i j k : Nat} (hij : i < j) (hjk : j < k) :
    graph.edge (rawBranchNode b i) (rawBranchNode b j) (rawBranchNode b k) ↔
      (decodeBranch b).edge i j k := by
  change (i < j ∧ (rawBranchNode b i).IsPrefix (rawBranchNode b k) ∧
    (rawBranchNode b j).IsPrefix (rawBranchNode b k) ∧
    ∃ h : j < k, pairBit j (oneEntry k (b k) j h) i = true) ↔ _
  have h1 := branch_prefix b (hij.trans hjk).le
  have h2 := branch_prefix b hjk.le
  change _ ↔ (i < j ∧ ∃ h : j < k, pairBit j (oneEntry k (b k) j h) i = true)
  simp [h1,h2]

end RawBranchNode

/-- Length-first indexing of a prefix cone, with distinct nodes.
The construction of this enumeration from finite tower levels
will be supplied separately. -/
structure RawBranchIndex where
  code : Nat → RawBranchNode
  injective : Function.Injective code
  length_mono : Monotone (fun i => (code i).last)

namespace RawBranchIndex

def graph (C : RawBranchIndex) : Ordered3Graph Nat :=
  ⟨fun i j k => RawBranchNode.graph.edge (C.code i) (C.code j) (C.code k)⟩

variable (C : RawBranchIndex) (b : (k : Nat) → OneHistory k)
variable (e : Nat → Nat) (he : ∀ i, C.code (e i) = rawBranchNode b i)

include he

theorem branch_strictMono : StrictMono e := by
  intro i j hij
  by_contra hn
  have hh := C.length_mono (Nat.le_of_not_gt hn)
  change (C.code (e j)).last ≤ (C.code (e i)).last at hh
  rw [he j,he i] at hh
  change j ≤ i at hh
  omega

theorem indexed_branch_edge (i j k : Nat) (hij : i < j) (hjk : j < k) :
    (decodeBranch b).edge i j k ↔ C.graph.edge (e i) (e j) (e k) := by
  change _ ↔ RawBranchNode.graph.edge (C.code (e i)) (C.code (e j)) (C.code (e k))
  rw [he i,he j,he k]
  exact (RawBranchNode.branch_edge_iff b hij hjk).symm

theorem early_prefix_is_branch (i k x : Nat) (hx : x < e i)
    (hik : i ≤ k) (hp : (C.code x).IsPrefix (C.code (e k))) :
    ∃ j : Nat, j < i ∧ e j = x := by
  rw [he k] at hp
  let j := (C.code x).last
  have heq := RawBranchNode.prefix_of_branch_eq b (C.code x) k hp
  have hxe : x = e j := C.injective (heq.trans (he j).symm)
  have hj : j < i := by
    apply (C.branch_strictMono b e he).lt_iff_lt.mp
    simpa only [hxe] using hx
  exact ⟨j,hj,hxe.symm⟩

/-- Edges with a branch leaf and an earlier non-branch test vertex
are absent in the raw graph. This is not a statement about target gaps. -/
theorem one_offbranch_zero (i k x y : Nat) (hxy : x < y) (hy : y < e i)
    (hik : i ≤ k) (hmiss : (¬ ∃ a : Nat, e a = x) ∨ (¬ ∃ a : Nat, e a = y)) :
    ¬ C.graph.edge x y (e k) := by
  intro h
  change RawBranchNode.graph.edge (C.code x) (C.code y) (C.code (e k)) at h
  rcases hmiss with hm | hm
  · obtain ⟨j,_,hj⟩ := C.early_prefix_is_branch b e he i k x (hxy.trans hy) hik h.2.1
    exact hm ⟨j,hj⟩
  · obtain ⟨j,_,hj⟩ := C.early_prefix_is_branch b e he i k y hy hik h.2.2.1
    exact hm ⟨j,hj⟩

theorem aux_offbranch_zero (i u v x : Nat) (hi : i ≤ u) (huv : u < v)
    (hx : x < e i) (hm : ¬ ∃ a : Nat, e a = x) :
    ¬ C.graph.edge x (e u) (e v) := by
  intro h
  change RawBranchNode.graph.edge (C.code x) (C.code (e u)) (C.code (e v)) at h
  obtain ⟨j,_,hj⟩ := C.early_prefix_is_branch b e he i v x hx
    (hi.trans huv.le) h.2.1
  exact hm ⟨j,hj⟩

theorem raw_one_forward (i x y : Nat) (hix : i ≤ x) (hiy : i ≤ y)
    (h : (decodeBranch b).SameOneTypeBelow i x y) :
    C.graph.SameOneTypeBelow (e i) (e x) (e y) := by
  apply oneTypeAgreement_transfer (decodeBranch b) C.graph e
    (C.branch_strictMono b e he)
    (fun a b' c hab hbc => C.indexed_branch_edge b e he a b' c hab hbc)
    i x y hix hiy h
  intro a b' hab hb hm
  exact iff_of_false (C.one_offbranch_zero b e he i x a b' hab hb hix hm)
    (C.one_offbranch_zero b e he i y a b' hab hb hiy hm)

theorem raw_aux_forward (i x y z w : Nat) (hix : i ≤ x) (hxy : x < y)
    (hiz : i ≤ z) (hzw : z < w)
    (h : (decodeBranch b).SameAuxTypeBelow i x y z w) :
    C.graph.SameAuxTypeBelow (e i) (e x) (e y) (e z) (e w) := by
  apply auxTypeAgreement_transfer (decodeBranch b) C.graph e
    (C.branch_strictMono b e he)
    (fun a b' c hab hbc => C.indexed_branch_edge b e he a b' c hab hbc)
    i x y z w hix hxy hiz hzw h
  intro a ha hm
  exact ⟨C.aux_offbranch_zero b e he i x y a hix hxy ha hm,
    C.aux_offbranch_zero b e he i z w a hiz hzw ha hm⟩

end RawBranchIndex
end ThreeUniformDiaries.DenseMatrix
