import DenseMatrix.WedgeCoordinates
import DenseMatrix.StrongGeometry

/-!
# Join three actual coordinate pictures at the added root

Meets of different tagged coordinates are the added root; all
same-coordinate meets remain genuine meets. Selected level indices
are shifted by one. This is the common completion interface for
both converse and composition.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Milliken Milliken.GeneralTree

namespace WedgePicture
variable (T : Fin 3 → AmbientTree)

def join (P : Set (T 0)) (Q : Set (T 1)) (B : Set (T 2)) :
    Set (wedge3 T) :=
  {⊥} ∪ ((WedgeNode.embed T 0) '' P ∪
    ((WedgeNode.embed T 1) '' Q ∪ (WedgeNode.embed T 2) '' B))

theorem root_mem (P : Set (T 0)) (Q : Set (T 1)) (B : Set (T 2)) :
    (⊥ : wedge3 T) ∈ join T P Q B :=
  Or.inl rfl

theorem pair_mem {P : Set (T 0)} {Q : Set (T 1)} {B : Set (T 2)}
    {x : T 0} (hx : x ∈ P) : WedgeNode.embed T 0 x ∈ join T P Q B :=
  Or.inr (Or.inl ⟨x,hx,rfl⟩)

theorem one_mem {P : Set (T 0)} {Q : Set (T 1)} {B : Set (T 2)}
    {x : T 1} (hx : x ∈ Q) : WedgeNode.embed T 1 x ∈ join T P Q B :=
  Or.inr (Or.inr (Or.inl ⟨x,hx,rfl⟩))

theorem enum_mem {P : Set (T 0)} {Q : Set (T 1)} {B : Set (T 2)}
    {x : T 2} (hx : x ∈ B) : WedgeNode.embed T 2 x ∈ join T P Q B :=
  Or.inr (Or.inr (Or.inr ⟨x,hx,rfl⟩))

theorem meet_same (i : Fin 3) (x y : T i) :
    (WedgeNode.embed T i x : wedge3 T) ⊓ WedgeNode.embed T i y =
      WedgeNode.embed T i (x ⊓ y) :=
  WedgeNode.meet_embed_same T i x y

theorem meet_diff {i j : Fin 3} (h : i ≠ j) (x : T i) (y : T j) :
    (WedgeNode.embed T i x : wedge3 T) ⊓ WedgeNode.embed T j y = ⊥ :=
  WedgeNode.meet_embed_diff T h x y

theorem meet_closed (P : Set (T 0)) (Q : Set (T 1)) (B : Set (T 2))
    (hp : ∀ x ∈ P, ∀ y ∈ P, x ⊓ y ∈ P)
    (hq : ∀ x ∈ Q, ∀ y ∈ Q, x ⊓ y ∈ Q)
    (hb : ∀ x ∈ B, ∀ y ∈ B, x ⊓ y ∈ B) :
    ∀ x ∈ join T P Q B, ∀ y ∈ join T P Q B, x ⊓ y ∈ join T P Q B := by
  intro x hx y hy
  simp only [join,Set.mem_union,Set.mem_singleton_iff,Set.mem_image] at hx hy
  rcases hx with rfl | ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
  · change (⊥ : wedge3 T) ⊓ y ∈ join T P Q B
    exact (show (⊥ : wedge3 T) ⊓ y = ⊥ from bot_inf_eq y).symm ▸ root_mem T P Q B
  all_goals
    rcases hy with rfl | ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
    · exact (show _ ⊓ (⊥ : wedge3 T) = ⊥ from inf_bot_eq _).symm ▸ root_mem T P Q B
  · exact (meet_same T 0 x y).symm ▸ pair_mem T (hp x hx y hy)
  · exact (meet_diff T (by decide : (0 : Fin 3) ≠ 1) x y).symm ▸ root_mem T P Q B
  · exact (meet_diff T (by decide : (0 : Fin 3) ≠ 2) x y).symm ▸ root_mem T P Q B
  · exact (meet_diff T (by decide : (1 : Fin 3) ≠ 0) x y).symm ▸ root_mem T P Q B
  · exact (meet_same T 1 x y).symm ▸ one_mem T (hq x hx y hy)
  · exact (meet_diff T (by decide : (1 : Fin 3) ≠ 2) x y).symm ▸ root_mem T P Q B
  · exact (meet_diff T (by decide : (2 : Fin 3) ≠ 0) x y).symm ▸ root_mem T P Q B
  · exact (meet_diff T (by decide : (2 : Fin 3) ≠ 1) x y).symm ▸ root_mem T P Q B
  · exact (meet_same T 2 x y).symm ▸ enum_mem T (hb x hx y hy)

/-- A shifted level map retains the artificial root. -/
def shift (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => a k+1

@[simp] theorem shift_zero (a : Nat → Nat) : shift a 0 = 0 := rfl
@[simp] theorem shift_succ (a : Nat → Nat) (k : Nat) :
    shift a (k+1) = a k+1 := rfl

theorem shift_strictMono (a : Nat → Nat) (ha : StrictMono a) :
    StrictMono (shift a) := by
  intro i j hij
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j => change 0 < a j+1; omega
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      have h : i < j := by omega
      have hh := ha h
      change a i+1 < a j+1
      omega

theorem shift_fixes (a : Nat → Nat) (n : Nat) (ha : ∀ i < n, a i = i) :
    ∀ i < n+1, shift a i = i := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    change a i+1 = i+1
    rw [ha i (by omega)]

/-- Common level membership in the identity wedge. -/
theorem identity_selected (a : Nat → Nat)
    (P : Set (T 0)) (Q : Set (T 1)) (B : Set (T 2))
    (hp : ∀ x ∈ P, ∃ i, (T 0).level x = a i)
    (hq : ∀ x ∈ Q, ∃ i, (T 1).level x = a i)
    (hb : ∀ x ∈ B, ∃ i, (T 2).level x = a i) :
    ∀ z ∈ join T P Q B, ∃ k,
      z ∈ (identityStrongSubtree (wedge3 T)).sourceLevel (shift a k) := by
  intro z hz
  simp only [join,Set.mem_union,Set.mem_singleton_iff,Set.mem_image] at hz
  rcases hz with rfl | ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
  · exact ⟨0,Set.mem_univ _,(wedge3 T).level_root⟩
  · obtain ⟨i,hi⟩ := hp x hx
    refine ⟨i+1,Set.mem_univ _,?_⟩
    change (wedge3 T).level (WedgeNode.embed T 0 x) = a i+1
    rw [wedge3_rank,hi]
  · obtain ⟨i,hi⟩ := hq x hx
    refine ⟨i+1,Set.mem_univ _,?_⟩
    change (wedge3 T).level (WedgeNode.embed T 1 x) = a i+1
    rw [wedge3_rank,hi]
  · obtain ⟨i,hi⟩ := hb x hx
    refine ⟨i+1,Set.mem_univ _,?_⟩
    change (wedge3 T).level (WedgeNode.embed T 2 x) = a i+1
    rw [wedge3_rank,hi]

end WedgePicture
end ThreeUniformDiaries.DenseMatrix
