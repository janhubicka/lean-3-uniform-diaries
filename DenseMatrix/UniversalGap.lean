import DenseMatrix.MeetBridge
import DenseMatrix.RawBranchGraph
import ThreeUniformDiaries.FixedPrefixBranchGap

/-!
# Generic embedding of an indexed raw branch graph: omitted-target gaps

Reuse the verified predecessor-relative generic extension and its
countable fixed-prefix construction. This module does not reuse the
old aux-history tree or ATR Ramsey theorem. The input is the new raw
history branch graph and its actual length-first indexing.

A separate obligation is the construction of a length-first prefix
cone enumeration and its parent schedule, including the arbitrary
avoidance bound. The following theorem proves the full exact-meet
transport once that geometric data has been constructed.
-/

namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph

namespace RawBranchIndex

variable (C : RawBranchIndex)
variable (G : GenericEnumerated3Graph)
variable (n : Nat) (hI : C.graph.initialSegment n = G.graph.initialSegment n)
variable (parent : GenericEnumerated3Graph.PrefixParentSchedule n)

noncomputable def genericMap : Nat → Nat :=
  G.fixedInheritedEmbedding C.graph n hI parent

theorem genericMap_strictMono : StrictMono (C.genericMap G n hI parent) :=
  (G.fixedInheritedEmbedding_isEmbedding C.graph n hI parent).1

theorem genericMap_fixed (i : Nat) (hi : i < n) :
    C.genericMap G n hI parent i = i :=
  G.fixedInheritedEmbedding_prefix C.graph n hI parent i hi

theorem genericMap_edge (a b c : Nat) (hab : a < b) (hbc : b < c) :
    C.graph.edge a b c ↔ G.graph.edge (C.genericMap G n hI parent a)
      (C.genericMap G n hI parent b) (C.genericMap G n hI parent c) :=
  (G.fixedInheritedEmbedding_isEmbedding C.graph n hI parent).2.2 a b c hab hbc

variable (b : (k : Nat) → OneHistory k) (e : Nat → Nat)
variable (he : ∀ i, C.code (e i) = rawBranchNode b i)
variable (hp : GenericEnumerated3Graph.FollowsFixedParents n parent e)

include he hp

/-- Forward singleton agreement on the actual raw branch followed
by the generic inherited embedding. -/
theorem generic_branch_one (i x y : Nat) (hix : i ≤ x) (hiy : i ≤ y)
    (h : (decodeBranch b).SameOneTypeBelow i x y) :
    G.graph.SameOneTypeBelow
      (C.genericMap G n hI parent (e i))
      (C.genericMap G n hI parent (e x))
      (C.genericMap G n hI parent (e y)) := by
  let f := C.genericMap G n hI parent
  have hf := C.genericMap_strictMono G n hI parent
  have he' := C.branch_strictMono b e he
  apply oneTypeAgreement_transfer C.graph G.graph f hf
    (C.genericMap_edge G n hI parent) (e i) (e x) (e y)
    (he'.monotone hix) (he'.monotone hiy) (C.raw_one_forward b e he i x y hix hiy h)
  intro a b' hab hb hm
  apply G.fixed_branch_omitted_oneType C.graph n hI parent e hp
    i x y a b' hix hiy hab hb
  rcases hm with hm | hm
  · exact Or.inl (fun j hj => hm ⟨j,hj⟩)
  · exact Or.inr (fun j hj => hm ⟨j,hj⟩)

theorem generic_branch_aux (i x y z w : Nat) (hix : i ≤ x) (hxy : x < y)
    (hiz : i ≤ z) (hzw : z < w)
    (h : (decodeBranch b).SameAuxTypeBelow i x y z w) :
    G.graph.SameAuxTypeBelow (C.genericMap G n hI parent (e i))
      (C.genericMap G n hI parent (e x)) (C.genericMap G n hI parent (e y))
      (C.genericMap G n hI parent (e z)) (C.genericMap G n hI parent (e w)) := by
  let f := C.genericMap G n hI parent
  have hf := C.genericMap_strictMono G n hI parent
  have he' := C.branch_strictMono b e he
  apply auxTypeAgreement_transfer C.graph G.graph f hf
    (C.genericMap_edge G n hI parent) (e i) (e x) (e y) (e z) (e w)
    (he'.monotone hix) (he' hxy) (he'.monotone hiz) (he' hzw)
    (C.raw_aux_forward b e he i x y z w hix hxy hiz hzw h)
  intro a ha hm
  have hmiss : ∀ j : Nat, f j ≠ a := fun j hj => hm ⟨j,hj⟩
  exact ⟨G.fixed_branch_omitted_auxType C.graph n hI parent e hp x y a hxy
      (ha.trans_le (hf.monotone (he'.monotone hix))) hmiss,
    G.fixed_branch_omitted_auxType C.graph n hI parent e hp z w a hzw
      (ha.trans_le (hf.monotone (he'.monotone hiz))) hmiss⟩

theorem generic_branch_two (i x y z w : Nat) (hix : i ≤ x) (hxy : x < y)
    (hiz : i ≤ z) (hzw : z < w)
    (h : (decodeBranch b).SameTwoTypeBelow i x y z w) :
    G.graph.SameTwoTypeBelow (C.genericMap G n hI parent (e i))
      (C.genericMap G n hI parent (e x)) (C.genericMap G n hI parent (e y))
      (C.genericMap G n hI parent (e z)) (C.genericMap G n hI parent (e w)) :=
  ⟨C.generic_branch_one G n hI parent b e he hp i x z hix hiz h.1,
    C.generic_branch_one G n hI parent b e he hp i y w
      (hix.trans hxy.le) (hiz.trans hzw.le) h.2.1,
    C.generic_branch_aux G n hI parent b e he hp i x y z w hix hxy hiz hzw h.2.2⟩

noncomputable def genericBranchEmbedding : (decodeBranch b).Embedding G.graph where
  toFun := C.genericMap G n hI parent ∘ e
  strictMono := (C.genericMap_strictMono G n hI parent).comp
    (C.branch_strictMono b e he)
  edge_iff := by
    intro a b' c hab hbc
    have he' := C.branch_strictMono b e he
    exact (C.indexed_branch_edge b e he a b' c hab hbc).trans
      (C.genericMap_edge G n hI parent (e a) (e b') (e c) (he' hab) (he' hbc))

theorem generic_branch_exact (hfix : ∀ i < n, e i = i) :
    (∀ i < n, C.genericBranchEmbedding G n hI parent b e he hp i = i) ∧
    (∀ x y, G.graph.oneMeetLevel
      (C.genericBranchEmbedding G n hI parent b e he hp x)
      (C.genericBranchEmbedding G n hI parent b e he hp y) =
        C.genericBranchEmbedding G n hI parent b e he hp
          ((decodeBranch b).oneMeetLevel x y)) ∧
    (∀ x y z w, x < y → z < w →
      G.graph.twoMeetLevel
        (C.genericBranchEmbedding G n hI parent b e he hp x)
        (C.genericBranchEmbedding G n hI parent b e he hp y)
        (C.genericBranchEmbedding G n hI parent b e he hp z)
        (C.genericBranchEmbedding G n hI parent b e he hp w) =
        C.genericBranchEmbedding G n hI parent b e he hp
          ((decodeBranch b).twoMeetLevel x y z w)) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    change C.genericMap G n hI parent (e i) = i
    rw [hfix i hi]
    exact C.genericMap_fixed G n hI parent i hi
  · exact oneMeet_of_forward (decodeBranch b) G.graph
      (C.genericBranchEmbedding G n hI parent b e he hp)
      (C.generic_branch_one G n hI parent b e he hp)
  · exact twoMeet_of_forward (decodeBranch b) G.graph
      (C.genericBranchEmbedding G n hI parent b e he hp)
      (C.generic_branch_two G n hI parent b e he hp)

end RawBranchIndex
end ThreeUniformDiaries.DenseMatrix
