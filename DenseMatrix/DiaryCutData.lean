import DenseMatrix.DiaryTransitions
import DenseMatrix.DiaryEmbedding

/-!
# The stabilized cut interface, independently of any Ramsey input.
This allows the entire local pre-embedding argument to be checked
while the full TR and stabilization assemblies are still compiling.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

/-- The exact interface needed for the subsequent pre-embedding.
The outer map is increasing and induced on all source test
vertices, not just the genuine leaves. The cuts are retained
separately to avoid treating it as TR. -/
structure DiaryCutData (H K : Ordered3Graph Nat) (a : H.Embedding K) (L : Nat → Nat) : Prop where
  separation : ∀ i j, i < j → 3 ≤ j → a i < L j
  upper : ∀ i, 3 ≤ i → L i ≤ a i
  marker_bound : ∀ i, 3 ≤ i → 2 < L i
  one : ∀ i x y, 3 ≤ i → i ≤ x → i ≤ y →
    IsLeaf H x → IsLeaf H y → H.SameOneTypeBelow i x y →
    K.SameOneTypeBelow (L i) (a x) (a y)
  two : ∀ i x y z w, 3 ≤ i → i ≤ x → x < y → i ≤ z → z < w →
    IsLeaf H x → IsLeaf H y → IsLeaf H z → IsLeaf H w →
    H.SameTwoTypeBelow i x y z w →
    K.SameTwoTypeBelow (L i) (a x) (a y) (a z) (a w)

/-- Restricting agreement to a smaller cut is valid even though
the cut and the target test vertices need not belong to the range. -/
theorem one_agreement_down {K : Ordered3Graph Nat} {i j x y : Nat}
    (h : i ≤ j) (he : K.SameOneTypeBelow j x y) :
    K.SameOneTypeBelow i x y :=
  fun _ _ hab hb => he hab (hb.trans_le h)

theorem two_agreement_down {K : Ordered3Graph Nat} {i j x y z w : Nat}
    (h : i ≤ j) (he : K.SameTwoTypeBelow j x y z w) :
    K.SameTwoTypeBelow i x y z w :=
  ⟨one_agreement_down h he.1,one_agreement_down h he.2.1,
    fun _ ha => he.2.2 (ha.trans_le h)⟩

end ThreeUniformDiaries.DenseMatrix
