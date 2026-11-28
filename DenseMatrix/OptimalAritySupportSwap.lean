import DenseMatrix.OptimalArityFiniteBlock
import DenseMatrix.DiarySupport

/-! The proper-support part of the optimal-arity witness.
The transposition is not an ordered map of the whole frame.
It is ordered on a support missing at least one of the two events.
Prove this from actual meet terms, not from the pair code alone. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority
namespace OptimalArity

def swapVertex (v : Nat) : Nat := if v = 28 then 29 else if v = 29 then 28 else v

theorem swap_involutive (v : Nat) : swapVertex (swapVertex v) = v := by
  unfold swapVertex
  split_ifs <;> omega

theorem swap_fixed (v : Nat) (h : v < 28 ∨ 29 < v) : swapVertex v = v := by
  unfold swapVertex
  split_ifs <;> omega

theorem swap_order (v w : Nat)
    (h : ¬ (v = 28 ∧ w = 29)) (h' : ¬ (v = 29 ∧ w = 28)) :
    swapVertex v < swapVertex w ↔ v < w := by
  unfold swapVertex
  split_ifs <;> omega

theorem first_vertex_swap (e : Nat) :
    swapVertex (e+3) = swapIndex e+3 := by
  unfold swapVertex swapIndex
  split_ifs <;> omega

theorem singleton_meet_symm (H : Ordered3Graph Nat) (a b : Nat) :
    H.oneMeetLevel a b = H.oneMeetLevel b a := by
  apply le_antisymm
  · have hb := H.oneMeetLevel_le_min a b
    rw [min_comm] at hb
    apply (oneAgreement_iff_le_meet H _ b a hb).mp
    intro u v huv hv
    exact (H.oneMeetLevel_agree a b huv hv).symm
  · have hb := H.oneMeetLevel_le_min b a
    rw [min_comm] at hb
    apply (oneAgreement_iff_le_meet H _ a b hb).mp
    intro u v huv hv
    exact (H.oneMeetLevel_agree b a huv hv).symm

theorem singleton_meet_self (H : Ordered3Graph Nat) (a : Nat) :
    H.oneMeetLevel a a = a := by
  apply le_antisymm
  · simpa only [min_self] using H.oneMeetLevel_le_min a a
  · apply (oneAgreement_iff_le_meet H a a a (by simp)).mp
    intro u v huv hv
    exact Iff.rfl

theorem singleton_formula (reverse : Bool) (a b : Nat)
    (ha : 37 ≤ a) (ha' : a < 45) (hb : 37 ≤ b) (hb' : b < 45) :
    (graph reverse).oneMeetLevel a b = if a = b then a else min a b - 7 := by
  rcases lt_trichotomy a b with h | h | h
  · rw [if_neg (ne_of_lt h),min_eq_left h.le]
    exact singleton_meet reverse a b ha h hb'
  · subst b
    simp only [if_pos rfl,singleton_meet_self]
  · rw [if_neg (ne_of_gt h),min_eq_right h.le,singleton_meet_symm (graph reverse) a b]
    exact singleton_meet reverse b a hb h ha'

theorem pair_formula_swap (p q : Pair) :
    (graph true).twoMeetLevel
      (leafVertex (left p)) (leafVertex (right p))
      (leafVertex (left q)) (leafVertex (right q)) =
    swapVertex ((graph false).twoMeetLevel
      (leafVertex (left p)) (leafVertex (right p))
      (leafVertex (left q)) (leafVertex (right q))) := by
  by_cases he : p = q
  · subst q
    rw [pair_self,pair_self]
    exact (swap_fixed _ (Or.inr (by have h := (leaf_bounds p).1; omega))).symm
  · rw [pair_meet true p q he,pair_meet false p q he,first_swap,first_vertex_swap]

theorem term_eval_swap (t : SupportTerm) (ht : t.Valid)
    (hb : ∀ x ∈ t.leaves, 37 ≤ x ∧ x < 45) :
    t.eval (graph true) = swapVertex (t.eval (graph false)) := by
  cases t with
  | marker i => exact (swap_fixed i.val (Or.inl (by have h := i.isLt; omega))).symm
  | leaf a => exact (swap_fixed a (Or.inr (by have h := (hb a (by simp [SupportTerm.leaves])).1; omega))).symm
  | one a b =>
    have ha := hb a (by simp [SupportTerm.leaves])
    have hb' := hb b (by simp [SupportTerm.leaves])
    change (graph true).oneMeetLevel a b = swapVertex ((graph false).oneMeetLevel a b)
    rw [singleton_formula true a b ha.1 ha.2 hb'.1 hb'.2,
      singleton_formula false a b ha.1 ha.2 hb'.1 hb'.2]
    apply Eq.symm
    apply swap_fixed
    right
    split_ifs <;> omega
  | two a b c d =>
    have ha := hb a (by simp [SupportTerm.leaves])
    have hb' := hb b (by simp [SupportTerm.leaves])
    have hc := hb c (by simp [SupportTerm.leaves])
    have hd := hb d (by simp [SupportTerm.leaves])
    obtain ⟨p,rfl,rfl⟩ := pair_of_leaves a b ha.1 ht.1 hb'.2
    obtain ⟨q,rfl,rfl⟩ := pair_of_leaves c d hc.1 ht.2 hd.2
    exact pair_formula_swap p q

theorem support_swap (X : Set Nat) (hX : ∀ x ∈ X, 37 ≤ x ∧ x < 45) (v : Nat) :
    v ∈ leafSupport (graph false) X ↔ swapVertex v ∈ leafSupport (graph true) X := by
  constructor
  · rintro ⟨t,ht,hb,he⟩
    exact ⟨t,ht,hb,(term_eval_swap t ht (fun x hx => hX x (hb x hx))).trans (congrArg swapVertex he)⟩
  · rintro ⟨t,ht,hb,he⟩
    refine ⟨t,ht,hb,?_⟩
    have hh := (term_eval_swap t ht (fun x hx => hX x (hb x hx))).symm.trans he
    have hh' := congrArg swapVertex hh
    simpa only [swap_involutive] using hh'

/-- A term evaluating to one of the two special events has all
four of its respective witness leaves. -/
theorem term_special (t : SupportTerm) (ht : t.Valid)
    (hb : ∀ x ∈ t.leaves, 37 ≤ x ∧ x < 45)
    (e : Nat) (he : e = 28 ∨ e = 29) (hv : t.eval (graph false) = e) :
    ∀ x, (if e = 28 then 37 else 41) ≤ x →
      x ≤ (if e = 28 then 40 else 44) → x ∈ t.leaves := by
  have he' : e < 30 := by omega
  cases t with
  | marker i =>
    change i.val = e at hv
    have h := i.isLt
    omega
  | leaf a =>
    have h := hb a (by simp [SupportTerm.leaves])
    change a = e at hv
    omega
  | one a b =>
    have ha := hb a (by simp [SupportTerm.leaves])
    have hb' := hb b (by simp [SupportTerm.leaves])
    change (graph false).oneMeetLevel a b = e at hv
    rw [singleton_formula false a b ha.1 ha.2 hb'.1 hb'.2] at hv
    split_ifs at hv <;> omega
  | two a b c d =>
    have ha := hb a (by simp [SupportTerm.leaves])
    have hb' := hb b (by simp [SupportTerm.leaves])
    have hc := hb c (by simp [SupportTerm.leaves])
    have hd := hb d (by simp [SupportTerm.leaves])
    obtain ⟨p,rfl,rfl⟩ := pair_of_leaves a b ha.1 ht.1 hb'.2
    obtain ⟨q,rfl,rfl⟩ := pair_of_leaves c d hc.1 ht.2 hd.2
    change (graph false).twoMeetLevel _ _ _ _ = e at hv
    have hpq : p ≠ q := by
      intro h
      subst q
      rw [pair_self] at hv
      have h := (leaf_bounds p).1
      omega
    rw [pair_meet false p q hpq] at hv
    rcases he with rfl | rfl
    · have hs := (special_first_25 p q).mp (by omega)
      rcases hs with ⟨hp,hq⟩ | ⟨hp,hq⟩
      · have hP : p = (0 : Pair) := Fin.ext hp
        have hQ : q = (13 : Pair) := Fin.ext hq
        subst p
        subst q
        intro x hx hx'
        norm_num at hx hx'
        have h : x = 37 ∨ x = 38 ∨ x = 39 ∨ x = 40 := by omega
        rcases h with rfl | rfl | rfl | rfl <;> decide
      · have hP : p = (13 : Pair) := Fin.ext hp
        have hQ : q = (0 : Pair) := Fin.ext hq
        subst p
        subst q
        intro x hx hx'
        norm_num at hx hx'
        have h : x = 37 ∨ x = 38 ∨ x = 39 ∨ x = 40 := by omega
        rcases h with rfl | rfl | rfl | rfl <;> decide
    · have hs := (special_first_26 p q).mp (by omega)
      rcases hs with ⟨hp,hq⟩ | ⟨hp,hq⟩
      · have hP : p = (22 : Pair) := Fin.ext hp
        have hQ : q = (27 : Pair) := Fin.ext hq
        subst p
        subst q
        intro x hx hx'
        norm_num at hx hx'
        have h : x = 41 ∨ x = 42 ∨ x = 43 ∨ x = 44 := by omega
        rcases h with rfl | rfl | rfl | rfl <;> decide
      · have hP : p = (27 : Pair) := Fin.ext hp
        have hQ : q = (22 : Pair) := Fin.ext hq
        subst p
        subst q
        intro x hx hx'
        norm_num at hx hx'
        have h : x = 41 ∨ x = 42 ∨ x = 43 ∨ x = 44 := by omega
        rcases h with rfl | rfl | rfl | rfl <;> decide

theorem proper_support_omits_event (X : Set Nat)
    (hX : ∀ x ∈ X, 37 ≤ x ∧ x < 45)
    (hproper : ∃ x, 37 ≤ x ∧ x < 45 ∧ x ∉ X) :
    ¬ (28 ∈ leafSupport (graph false) X ∧ 29 ∈ leafSupport (graph false) X) := by
  rintro ⟨⟨s,hs,hS,he⟩,⟨t,ht,hT,hf⟩⟩
  obtain ⟨x,hx,hx',hn⟩ := hproper
  apply hn
  by_cases h : x ≤ 40
  · exact hS x (term_special s hs (fun y hy => hX y (hS y hy)) 28
      (Or.inl rfl) he x (by simpa using hx) (by simpa using h))
  · exact hT x (term_special t ht (fun y hy => hX y (hT y hy)) 29
      (Or.inr rfl) hf x (by norm_num; omega) (by norm_num; omega))

theorem proper_support_order (X : Set Nat)
    (hX : ∀ x ∈ X, 37 ≤ x ∧ x < 45)
    (hproper : ∃ x, 37 ≤ x ∧ x < 45 ∧ x ∉ X)
    (v w : Nat) (hv : v ∈ leafSupport (graph false) X)
    (hw : w ∈ leafSupport (graph false) X) :
    swapVertex v < swapVertex w ↔ v < w := by
  have h := proper_support_omits_event X hX hproper
  apply swap_order
  · rintro ⟨rfl,rfl⟩
    exact h ⟨hv,hw⟩
  · rintro ⟨rfl,rfl⟩
    exact h ⟨hw,hv⟩

end OptimalArity
end ThreeUniformDiaries.DenseMatrix
