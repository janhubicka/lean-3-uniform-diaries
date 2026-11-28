import DenseMatrix.CanonicalPartition
import DenseMatrix.ExactTypeDegrees

/-!
# Exact unlabelled degree on any union of genuine support types

A fixed unordered finite hypergraph selects a union of support
types by the isomorphism type of the finite leaf reduct. We
first prove the stronger degree theorem for every such union.
The final identification with the manuscript's ordered
presentation sum is a separate finite-counting obligation.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

namespace UnmarkedDegrees

variable {K : Ordered3Graph Nat} (m : Nat)
variable (P : BoundedShape (supportBound m) → Prop)

abbrev Copies := {L : LeafSets K m // P (leafShape K m L)}

noncomputable def typeOf (L : Copies (K := K) m P) : BoundedShape (supportBound m) :=
  leafShape K m L.val

/-- The copy set of a universal leaf range; this formulation
does not assume the ambient enumeration is respected by
arbitrary self-embeddings of the unordered leaf reduct. -/
def good (Y : Set (Copies (K := K) m P)) : Prop :=
  ∃ R : Set Nat, (∀ x ∈ R, IsLeaf K x) ∧ UniversalRange K R ∧
    Y = {L | ∀ x ∈ L.val.val, x ∈ R}

theorem unavoidable (D : RoleDiary K) :
    ExactTypeDegrees.Unavoidable (typeOf (K := K) m P) (good (K := K) m P) := by
  intro Y hY L
  obtain ⟨R,hR,hu,rfl⟩ := hY
  obtain ⟨M,hM,he⟩ := leafShape_unavoidable D m L.val R hR hu
  have hp : P (leafShape K m M) := by rw [he]; exact L.property
  exact ⟨⟨M,hp⟩,hM,he⟩

theorem canonical (D : RoleDiary K) (hu : UniversalRange K {x | IsLeaf K x}) :
    ExactTypeDegrees.Canonical (typeOf (K := K) m P) (good (K := K) m P) := by
  classical
  intro colors hcolors χ
  letI : NeZero colors := ⟨ne_of_gt hcolors⟩
  let χ' : LeafSets K m → Fin colors := fun L =>
    if h : P (leafShape K m L) then χ ⟨L,h⟩ else ⟨0,hcolors⟩
  obtain ⟨f,hf,hl,hm⟩ := CanonicalPartition.canonical D m colors χ' hu
  let e := hf.embedding
  let R := f '' {x | IsLeaf K x}
  have hR : ∀ x ∈ R, IsLeaf K x := by
    rintro x ⟨y,hy,rfl⟩
    exact hl y hy
  have huR : UniversalRange K R := ordered_image_universal e hl hu
  refine ⟨{L | ∀ x ∈ L.val.val, x ∈ R},⟨R,hR,huR,rfl⟩,?_⟩
  intro L hL M hM he
  obtain ⟨A,hA⟩ := leafSet_preimage f hf.1.injective hl L.val hL
  obtain ⟨B,hB⟩ := leafSet_preimage f hf.1.injective hl M.val hM
  have hh : leafShape K m (LeafSets.map f hf.1.injective hl A) =
      leafShape K m (LeafSets.map f hf.1.injective hl B) := by
    rw [hA,hB]
    exact he
  have hχ := hm A B hh
  rw [hA,hB] at hχ
  simpa [χ',L.property,M.property] using hχ

/-- Exact number of realized finite support shapes, for any
prescribed collection of them. The count has no upper-bound
overcount from the padded Boolean code universe. -/
theorem exact_degree (D : RoleDiary K) (hu : UniversalRange K {x | IsLeaf K x})
    (d : Nat) :
    ExactTypeDegrees.IsBound (good (K := K) m P) d ↔
      (ExactTypeDegrees.realized (typeOf (K := K) m P)).card ≤ d :=
  ExactTypeDegrees.exact_degree_iff (typeOf (K := K) m P) (good (K := K) m P)
    (canonical m P D hu) (unavoidable m P D) d

end UnmarkedDegrees
end ThreeUniformDiaries.DenseMatrix
