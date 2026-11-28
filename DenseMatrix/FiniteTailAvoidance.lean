import Mathlib

/-!
# Finite-colour tail avoidance from the Ramsey property

Once the full TR theorem is available, there is no need for a second
generic recursion with an arbitrarily large initial bound. Apply the
Ramsey property to each of the finitely many one-point extension
types of the fixed initial segment. The homogeneous class cannot
remain bounded. This abstract lemma isolates the argument from the
finite-hypergraph encoding and is intended for type stabilization.
-/

namespace ThreeUniformDiaries.DenseMatrix

theorem strictMono_nat_ge (f : Nat → Nat) (hf : StrictMono f) (x : Nat) :
    x ≤ f x := by
  induction x with
  | zero => omega
  | succ x ih =>
    have h : f x < f (x+1) := hf (Nat.lt_succ_self x)
    change x+1 ≤ f (x+1)
    omega

/-- A homogeneous image of an unbounded set under an increasing
map cannot be contained in the bounded part of a threshold colouring. -/
theorem homogeneous_threshold_avoids (C : Set Nat) (f : Nat → Nat)
    (hf : StrictMono f) (B : Nat)
    (hunbounded : ∀ M : Nat, ∃ x ∈ C, M < x)
    (hhom : ∀ x ∈ C, ∀ y ∈ C, (f x ≤ B ↔ f y ≤ B)) :
    ∀ x ∈ C, B < f x := by
  intro x hx
  obtain ⟨y,hy,hB⟩ := hunbounded B
  have hy' := strictMono_nat_ge f hf y
  by_contra hn
  have hfB : f x ≤ B := by omega
  have hfy := (hhom x hx y hy).mp hfB
  omega

/-- Finite successive refinements simultaneously avoid an arbitrary
threshold on a finite family of invariant unbounded classes. Empty
classes may be discarded before applying the lemma. -/
theorem finite_family_tail_avoidance {ι : Type*}
    (J : Finset ι) (C : ι → Set Nat)
    (M : Set (Nat → Nat))
    (hid : id ∈ M)
    (hcomp : ∀ f ∈ M, ∀ g ∈ M, f ∘ g ∈ M)
    (hmono : ∀ f ∈ M, StrictMono f)
    (hinvariant : ∀ i ∈ J, ∀ f ∈ M, ∀ x ∈ C i, f x ∈ C i)
    (hunbounded : ∀ i ∈ J, ∀ B : Nat, ∃ x ∈ C i, B < x)
    (hRamsey : ∀ i ∈ J, ∀ B : Nat, ∃ f ∈ M,
      ∀ x ∈ C i, ∀ y ∈ C i, (f x ≤ B ↔ f y ≤ B))
    (B : Nat) :
    ∃ f ∈ M, ∀ i ∈ J, ∀ x ∈ C i, B < f x := by
  classical
  have aux : ∀ K : Finset ι, K ⊆ J →
      ∃ f ∈ M, ∀ i ∈ K, ∀ x ∈ C i, B < f x := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨id,hid,?_⟩
      simp
    | @insert i K hi ih =>
      intro hK
      have hiJ : i ∈ J := hK (Finset.mem_insert_self i K)
      have hsub : K ⊆ J := fun j hj => hK (Finset.mem_insert_of_mem hj)
      obtain ⟨f,hf,havoid⟩ := ih hsub
      obtain ⟨g,hg,hhom⟩ := hRamsey i hiJ B
      have hnew := homogeneous_threshold_avoids (C i) g (hmono g hg) B
        (hunbounded i hiJ) hhom
      refine ⟨f ∘ g,hcomp f hf g hg,?_⟩
      intro j hj x hx
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have h1 := hnew x hx
        have h2 := strictMono_nat_ge f (hmono f hf) (g x)
        change B < f (g x)
        omega
      · exact havoid j hj (g x) (hinvariant j (hsub hj) g hg x hx)
  exact aux J (fun _ h => h)

/-- If the finite classes cover the tail, the resulting one map
avoids the entire bounded region on the tail. -/
theorem finite_cover_tail_avoidance {ι : Type*}
    (J : Finset ι) (C : ι → Set Nat) (M : Set (Nat → Nat))
    (hid : id ∈ M)
    (hcomp : ∀ f ∈ M, ∀ g ∈ M, f ∘ g ∈ M)
    (hmono : ∀ f ∈ M, StrictMono f)
    (hinvariant : ∀ i ∈ J, ∀ f ∈ M, ∀ x ∈ C i, f x ∈ C i)
    (hunbounded : ∀ i ∈ J, ∀ B : Nat, ∃ x ∈ C i, B < x)
    (hRamsey : ∀ i ∈ J, ∀ B : Nat, ∃ f ∈ M,
      ∀ x ∈ C i, ∀ y ∈ C i, (f x ≤ B ↔ f y ≤ B))
    (n B : Nat)
    (hcover : ∀ x : Nat, n ≤ x → ∃ i ∈ J, x ∈ C i) :
    ∃ f ∈ M, ∀ x : Nat, n ≤ x → B < f x := by
  obtain ⟨f,hf,h⟩ := finite_family_tail_avoidance J C M hid hcomp
    hmono hinvariant hunbounded hRamsey B
  refine ⟨f,hf,?_⟩
  intro x hx
  obtain ⟨i,hi,hxi⟩ := hcover x hx
  exact h i hi x hxi

end ThreeUniformDiaries.DenseMatrix
