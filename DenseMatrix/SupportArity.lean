import DenseMatrix.DiaryTransitions
import Mathlib.ModelTheory.Basic

/-! Terms for vertices in the leaf support of a diary.
Each term uses at most four leaves. Comparing two terms uses at
most eight; edges with a split and two leaves use at most six.
The finite-arity lower-bound locality statement applies also to
tuples with repeated entries and nullary relations. -/

namespace ThreeUniformDiaries.DenseMatrix

open Ordered3Graph

inductive SupportTerm where
  | marker (i : Fin 3)
  | leaf (a : Nat)
  | one (a b : Nat)
  | two (a b c d : Nat)

namespace SupportTerm

def leaves : SupportTerm → Finset Nat
  | .marker _ => ∅
  | .leaf a => {a}
  | .one a b => {a,b}
  | .two a b c d => {a,b,c,d}

noncomputable def eval (H : Ordered3Graph Nat) : SupportTerm → Nat
  | .marker i => i.val
  | .leaf a => a
  | .one a b => H.oneMeetLevel a b
  | .two a b c d => H.twoMeetLevel a b c d

theorem leaves_card (t : SupportTerm) : t.leaves.card ≤ 4 := by
  cases t with
  | marker i => simp [leaves]
  | leaf a => simp [leaves]
  | one a b =>
    change ({a,b} : Finset Nat).card ≤ 4
    have h := Finset.card_insert_le a ({b} : Finset Nat)
    simp at h
    omega
  | two a b c d =>
    change ({a,b,c,d} : Finset Nat).card ≤ 4
    have h1 := Finset.card_insert_le a ({b,c,d} : Finset Nat)
    have h2 := Finset.card_insert_le b ({c,d} : Finset Nat)
    have h3 := Finset.card_insert_le c ({d} : Finset Nat)
    simp at h3
    omega

theorem comparison_support_card (s t : SupportTerm) :
    (s.leaves ∪ t.leaves).card ≤ 8 := by
  have h := Finset.card_union_le s.leaves t.leaves
  have hs := s.leaves_card
  have ht := t.leaves_card
  omega

theorem edge_support_card (s : SupportTerm) (a b : Nat) :
    (s.leaves ∪ ({a,b} : Finset Nat)).card ≤ 6 := by
  have h := Finset.card_union_le s.leaves ({a,b} : Finset Nat)
  have hs := s.leaves_card
  have ht := Finset.card_insert_le a ({b} : Finset Nat)
  simp at ht
  omega

/-- Equality of all comparisons witnessed on at most eight leaves
gives equality of all comparisons on the entire term family.
The actual small-support isomorphism transport is still required. -/
theorem comparison_locality (X : Finset Nat) (C D : SupportTerm → SupportTerm → Prop)
    (h : ∀ Y : Finset Nat, Y ⊆ X → Y.card ≤ 8 →
      ∀ s t : SupportTerm, s.leaves ⊆ Y → t.leaves ⊆ Y → (C s t ↔ D s t))
    (s t : SupportTerm) (hs : s.leaves ⊆ X) (ht : t.leaves ⊆ X) :
    C s t ↔ D s t := by
  apply h (s.leaves ∪ t.leaves)
  · exact Finset.union_subset hs ht
  · exact comparison_support_card s t
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

end SupportTerm

/-- The general relational locality step in the arity-seven obstruction:
if two relational interpretations agree on all tuples supported on at
most seven elements, they agree on every relation tuple. This does not
assume injectivity of the tuple; arity zero is included. -/
theorem arity_seven_locality {α : Type*} [DecidableEq α]
    (L : FirstOrder.Language) (M N : L.Structure α)
    (harity : ∀ n, L.Relations n → n ≤ 7)
    (h : ∀ n (R : L.Relations n) (x : Fin n → α) (X : Finset α),
      X.card ≤ 7 → (∀ i, x i ∈ X) → (M.RelMap R x ↔ N.RelMap R x))
    (n : Nat) (R : L.Relations n) (x : Fin n → α) :
    M.RelMap R x ↔ N.RelMap R x := by
  classical
  let X := Finset.univ.image x
  apply h n R x X
  · have hc := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := x)
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    exact hc.trans (harity n R)
  · intro i
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

end ThreeUniformDiaries.DenseMatrix
