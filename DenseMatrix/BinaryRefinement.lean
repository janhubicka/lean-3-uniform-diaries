import Mathlib

/-!
# Finite binary refinement of arbitrary (even infinite) active sets

The feature alphabet and old class labels are finite. For each
old class and initial feature prefix, introduce a split exactly
when both next-bit values occur. The positive side is the
one-bit side. This is the finite list of possible events used
in a block of the universal diary, without requiring the active
leaf set itself to be finite.
-/
namespace ThreeUniformDiaries.DenseMatrix
namespace BinaryRefinement

variable {X C : Type*} [Fintype C] (old : X → C)
variable (m : Nat) (feature : X → Fin m → Bool)

structure Key (C : Type*) (m : Nat) where
  cls : C
  atBit : Fin m
  prior : Fin m → Bool

noncomputable instance : Fintype (Key C m) :=
  Fintype.ofEquiv (C × Fin m × (Fin m → Bool))
    { toFun := fun x => ⟨x.1,x.2.1,x.2.2⟩
      invFun := fun x => (x.cls,x.atBit,x.prior)
      left_inv := by intro x; cases x; rfl
      right_inv := by intro x; cases x; rfl }

def InClass (k : Key C m) (x : X) : Prop :=
  old x = k.cls ∧ ∀ i : Fin m, i < k.atBit → feature x i = k.prior i

/-- Canonical padding removes duplicate descriptions of the same
prefix class. -/
def Padded (k : Key C m) : Prop :=
  ∀ i : Fin m, k.atBit ≤ i → k.prior i = false

def Present (k : Key C m) : Prop :=
  Padded m k ∧
    (∃ x, InClass old m feature k x ∧ feature x k.atBit = false) ∧
    (∃ x, InClass old m feature k x ∧ feature x k.atBit = true)

def Positive (k : Key C m) (x : X) : Prop :=
  InClass old m feature k x ∧ feature x k.atBit = true

noncomputable def events : Finset (Key C m) := by
  classical
  exact Finset.univ.filter (Present old m feature)

theorem mem_events (k : Key C m) :
    k ∈ events old m feature ↔ Present old m feature k := by
  classical
  simp [events]

theorem positive_witnesses (k : Key C m) (hk : k ∈ events old m feature) :
    (∃ x, InClass old m feature k x ∧ ¬ Positive old m feature k x) ∧
      (∃ y, Positive old m feature k y) := by
  obtain ⟨_,⟨x,hx,hxb⟩,⟨y,hy,hyb⟩⟩ := (mem_events old m feature k).mp hk
  exact ⟨⟨x,hx,fun he => Bool.false_ne_true (hxb.symm.trans he.2)⟩,
    ⟨y,hy,hyb⟩⟩

theorem positive_same_prefix (k : Key C m) (x y : X)
    (hx : Positive old m feature k x) (hy : Positive old m feature k y) :
    old x = old y ∧ ∀ i : Fin m, i ≤ k.atBit → feature x i = feature y i := by
  refine ⟨hx.1.1.trans hy.1.1.symm,?_⟩
  intro i hi
  rcases lt_or_eq_of_le hi with h | rfl
  · exact (hx.1.2 i h).trans (hy.1.2 i h).symm
  · exact hx.2.trans hy.2.symm

/-- If the features differ, the first differing coordinate
separates the two objects by an actually present event. -/
theorem separating_event (x y : X) (hold : old x = old y)
    (hne : feature x ≠ feature y) :
    ∃ k ∈ events old m feature, ¬ (Positive old m feature k x ↔ Positive old m feature k y) := by
  classical
  have hex : ∃ i : Nat, ∃ hi : i < m, feature x ⟨i,hi⟩ ≠ feature y ⟨i,hi⟩ := by
    by_contra h
    apply hne
    funext i
    by_contra hh
    exact h ⟨i.val,i.isLt,hh⟩
  let i := Nat.find hex
  obtain ⟨hi,hbit⟩ := Nat.find_spec hex
  let j : Fin m := ⟨i,hi⟩
  let k : Key C m := ⟨old x,j,fun l => if l < j then feature x l else false⟩
  have hpad : Padded m k := by
    intro l hl
    change (if l < j then feature x l else false) = false
    rw [if_neg (not_lt_of_ge hl)]
  have hx : InClass old m feature k x := by
    refine ⟨rfl,?_⟩
    intro l hl
    change feature x l = (if l < j then feature x l else false)
    rw [if_pos hl]
  have hy : InClass old m feature k y := by
    refine ⟨hold.symm,?_⟩
    intro l hl
    change feature y l = (if l < j then feature x l else false)
    rw [if_pos hl]
    by_contra hh
    have hmin : i ≤ l.val := Nat.find_min' hex ⟨l.isLt,Ne.symm hh⟩
    exact (not_lt_of_ge hmin) (show l.val < i from hl)
  have hdiff : feature x j ≠ feature y j := hbit
  cases hxbit : feature x j <;> cases hybit : feature y j
  · exact (hdiff (hxbit.trans hybit.symm)).elim
  · refine ⟨k,(mem_events old m feature k).mpr ⟨hpad,⟨x,hx,hxbit⟩,⟨y,hy,hybit⟩⟩,?_⟩
    intro h
    have hh := h.mpr ⟨hy,hybit⟩
    exact Bool.false_ne_true (hxbit.symm.trans hh.2)
  · refine ⟨k,(mem_events old m feature k).mpr ⟨hpad,⟨y,hy,hybit⟩,⟨x,hx,hxbit⟩⟩,?_⟩
    intro h
    have hh := h.mp ⟨hx,hxbit⟩
    exact Bool.false_ne_true (hybit.symm.trans hh.2)
  · exact (hdiff (hxbit.trans hybit.symm)).elim

/-- All split incidences recover the complete new feature
partition, even after omitting empty-side events. -/
theorem features_iff_all_events (x y : X) (hold : old x = old y) :
    feature x = feature y ↔
      ∀ k ∈ events old m feature, (Positive old m feature k x ↔ Positive old m feature k y) := by
  constructor
  · intro hf k _
    unfold Positive InClass
    rw [hold,hf]
  · intro h
    by_contra hn
    obtain ⟨k,hk,hneq⟩ := separating_event old m feature x y hold hn
    exact hneq (h k hk)

/-- Before the next feature bit, all previously introduced
positive tests are already determined by the old class and
the earlier feature bits. -/
theorem earlier_event_agreement (x y : X) (hold : old x = old y)
    (k : Key C m) (h : ∀ i : Fin m, i ≤ k.atBit → feature x i = feature y i) :
    Positive old m feature k x ↔ Positive old m feature k y := by
  constructor
  · rintro ⟨⟨hc,hp⟩,hb⟩
    exact ⟨⟨hold.symm.trans hc,fun i hi => (h i hi.le).symm.trans (hp i hi)⟩,
      (h k.atBit (le_refl _)).symm.trans hb⟩
  · rintro ⟨⟨hc,hp⟩,hb⟩
    exact ⟨⟨hold.trans hc,fun i hi => (h i hi.le).trans (hp i hi)⟩,
      (h k.atBit (le_refl _)).trans hb⟩

end BinaryRefinement
end ThreeUniformDiaries.DenseMatrix
