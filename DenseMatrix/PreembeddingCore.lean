import DenseMatrix.DiaryTransitions

/-! The cut-interval and sign-injection steps of the countable
preembedding argument, separated from the future TR fusion. -/

namespace ThreeUniformDiaries.DenseMatrix

open Ordered3Graph

theorem split_one_interval (K : Ordered3Graph Nat) (L a x y : Nat)
    (hLa : L ≤ a) (hax : a < x) (hay : a < y)
    (h : K.SameOneTypeBelow L x y)
    (hn : ¬ K.SameOneTypeBelow (a+1) x y) :
    L ≤ K.oneMeetLevel x y ∧ K.oneMeetLevel x y ≤ a := by
  classical
  constructor
  · exact Nat.le_findGreatest (by omega) h
  · by_contra hh
    apply hn
    have hm := K.oneMeetLevel_agree x y
    intro u v huv hv
    exact hm huv (by omega)

theorem split_two_interval (K : Ordered3Graph Nat) (L a x y z w : Nat)
    (hLa : L ≤ a) (hax : a < x) (haz : a < z)
    (h : K.SameTwoTypeBelow L x y z w)
    (hn : ¬ K.SameTwoTypeBelow (a+1) x y z w) :
    L ≤ K.twoMeetLevel x y z w ∧ K.twoMeetLevel x y z w ≤ a := by
  classical
  constructor
  · exact Nat.le_findGreatest (by omega) h
  · by_contra hh
    apply hn
    have hm := K.twoMeetLevel_agree x y z w
    refine ⟨?_, ?_, ?_⟩
    · intro u v huv hv; exact hm.1 huv (by omega)
    · intro u v huv hv; exact hm.2.1 huv (by omega)
    · intro u hu; exact hm.2.2 (by omega)

/-- Choosing a split or leaf anywhere in its assigned interval
produces a strictly increasing map, independently of the choices. -/
theorem interval_choice_strictMono (L a θ : Nat → Nat)
    (hsep : ∀ i j, i < j → a i < L j)
    (hinside : ∀ i, L i ≤ θ i ∧ θ i ≤ a i) : StrictMono θ := by
  intro i j hij
  exact lt_of_le_of_lt (hinside i).2
    (lt_of_lt_of_le (hsep i j hij) (hinside j).1)

/-- The opposite-sign witness suffices to make the stabilised
map on the two marker-one signs injective. -/
theorem sign_map_injective (f : Bool → Bool) (h : f false ≠ f true) :
    Function.Injective f := by
  intro x y he
  cases x <;> cases y
  · rfl
  · exact (h he).elim
  · exact (h he.symm).elim
  · rfl

theorem sign_map_from_witness (f : Bool → Bool) (a b : Bool)
    (h : f a ≠ f b) : Function.Injective f := by
  apply sign_map_injective f
  cases a <;> cases b
  · exact (h rfl).elim
  · exact h
  · exact fun he => h he.symm
  · exact (h rfl).elim

/-- The same-first-leaf cap in the preembedding proof follows from
agreement of the second coordinates one cut after that leaf. -/
theorem pair_cap_from_later_oneType (K : Ordered3Graph Nat) (a x y : Nat)
    (hax : a < x) (hay : a < y) (h : K.SameOneTypeBelow (a+1) x y) :
    K.twoMeetLevel a x a y = a := by
  classical
  have hh : K.SameTwoTypeBelow a a x a y := by
    refine ⟨?_, ?_, ?_⟩
    · intro u v huv hv; rfl
    · intro u v huv hv; exact h huv (by omega)
    · intro u hu; exact h hu (by omega)
  have hl : a ≤ K.twoMeetLevel a x a y :=
    Nat.le_findGreatest (by simp) hh
  have hu := K.twoMeetLevel_le_min a x a y
  omega

end ThreeUniformDiaries.DenseMatrix
