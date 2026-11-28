import DenseMatrix.BinaryRefinement

/-! Partial cuts of a finite binary refinement. A key is processed
after all smaller bit indices and in some fixed order within its
own bit index. Its two sides have the same class immediately
before that event, and no earlier tests can distinguish them.
This is independent of any particular block enumeration. -/
namespace ThreeUniformDiaries.DenseMatrix
namespace BinaryRefinement

variable {X C : Type*} [Fintype C] (old : X → C)
variable (m : Nat) (feature : X → Fin m → Bool)

theorem firstDifference_event (x y : X) (hold : old x = old y)
    (j : Fin m) (hprev : ∀ i : Fin m, i < j → feature x i = feature y i)
    (hdiff : feature x j ≠ feature y j) :
    ∃ k : Key C m, Present old m feature k ∧ k.atBit = j ∧
      InClass old m feature k x ∧ InClass old m feature k y ∧
      ¬ (Positive old m feature k x ↔ Positive old m feature k y) := by
  classical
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
    rw [if_pos hl, hprev l hl]
  cases hxbit : feature x j <;> cases hybit : feature y j
  · exact (hdiff (hxbit.trans hybit.symm)).elim
  · refine ⟨k,⟨hpad,⟨x,hx,hxbit⟩,⟨y,hy,hybit⟩⟩,rfl,hx,hy,?_⟩
    intro h
    exact Bool.false_ne_true (hxbit.symm.trans (h.mpr ⟨hy,hybit⟩).2)
  · refine ⟨k,⟨hpad,⟨y,hy,hybit⟩,⟨x,hx,hxbit⟩⟩,rfl,hx,hy,?_⟩
    intro h
    exact Bool.false_ne_true (hybit.symm.trans (h.mp ⟨hx,hxbit⟩).2)
  · exact (hdiff (hxbit.trans hybit.symm)).elim

theorem key_eq_at_same_bit (k l : Key C m) (x : X)
    (hk : Padded m k) (hl : Padded m l)
    (hb : k.atBit = l.atBit)
    (hx : InClass old m feature k x) (hy : InClass old m feature l x) :
    k = l := by
  cases k with
  | mk c i p =>
    cases l with
    | mk d j q =>
      change i = j at hb
      subst j
      have hc : c = d := hx.1.symm.trans hy.1
      subst d
      have hp : p = q := by
        funext z
        by_cases hz : z < i
        · exact (hx.2 z hz).symm.trans (hy.2 z hz)
        · exact (hk z (le_of_not_gt hz)).trans (hl z (le_of_not_gt hz)).symm
      subst q
      rfl

variable (code : Key C m → Nat)
variable (hcode : ∀ k l : Key C m, k.atBit < l.atBit → code k < code l)

def Before (b : Nat) (x y : X) : Prop :=
  old x = old y ∧
    ∀ k : Key C m, Present old m feature k → code k < b →
      (Positive old m feature k x ↔ Positive old m feature k y)

include hcode in
theorem before_prefix (k : Key C m) (x y : X)
    (h : Before old m feature code (code k) x y) :
    ∀ i : Fin m, i < k.atBit → feature x i = feature y i := by
  classical
  intro i hi
  by_contra hn
  have hex : ∃ j : Nat, ∃ hj : j < m,
      feature x ⟨j,hj⟩ ≠ feature y ⟨j,hj⟩ := ⟨i.val,i.isLt,hn⟩
  let j := Nat.find hex
  obtain ⟨hj,hd⟩ := Nat.find_spec hex
  have hji : j ≤ i.val := Nat.find_min' hex ⟨i.isLt,hn⟩
  let b : Fin m := ⟨j,hj⟩
  have hp : ∀ l : Fin m, l < b → feature x l = feature y l := by
    intro l hl
    by_contra hf
    have hh : j ≤ l.val := Nat.find_min' hex ⟨l.isLt,hf⟩
    exact (not_lt_of_ge hh) (show l.val < j from hl)
  obtain ⟨l,hl,he,_,_,hneq⟩ := firstDifference_event old m feature x y h.1 b hp hd
  have hlt : l.atBit < k.atBit := by
    rw [he]
    exact (show b ≤ i from hji).trans_lt hi
  exact hneq (h.2 l hl (hcode l k hlt))

include hcode in
theorem same_class_before (k : Key C m) (hk : Present old m feature k)
    (x y : X) (hx : InClass old m feature k x) (hy : InClass old m feature k y) :
    Before old m feature code (code k) x y := by
  refine ⟨hx.1.trans hy.1.symm,?_⟩
  intro l hl hlt
  have hb : l.atBit ≤ k.atBit := by
    by_contra hn
    exact (not_lt_of_ge (hcode k l (lt_of_not_ge hn)).le) hlt
  rcases lt_or_eq_of_le hb with hbit | hbit
  · exact earlier_event_agreement old m feature x y (hx.1.trans hy.1.symm) l
      (fun i hi => (hx.2 i (hi.trans_lt hbit)).trans (hy.2 i (hi.trans_lt hbit)).symm)
  · have hnx : ¬ Positive old m feature l x := by
      intro he
      have hkl := key_eq_at_same_bit old m feature l k x hl.1 hk.1 hbit he.1 hx
      exact (ne_of_lt hlt) (congrArg code hkl)
    have hny : ¬ Positive old m feature l y := by
      intro he
      have hkl := key_eq_at_same_bit old m feature l k y hl.1 hk.1 hbit he.1 hy
      exact (ne_of_lt hlt) (congrArg code hkl)
    exact iff_of_false hnx hny

include hcode in
theorem positive_before (k : Key C m) (hk : Present old m feature k) (x y : X)
    (hx : Positive old m feature k x) (hy : Positive old m feature k y) :
    Before old m feature code (code k) x y :=
  same_class_before old m feature code hcode k hk x y hx.1 hy.1

include hcode in
theorem witness_before (k : Key C m) (hk : Present old m feature k) :
    ∃ x y, Before old m feature code (code k) x y ∧
      ¬ Positive old m feature k x ∧ Positive old m feature k y := by
  have hk' := hk
  obtain ⟨_,⟨x,hx,hb⟩,⟨y,hy,hb'⟩⟩ := hk'
  exact ⟨x,y,same_class_before old m feature code hcode k hk x y hx hy,
    fun he => Bool.false_ne_true (hb.symm.trans he.2),⟨hy,hb'⟩⟩

include hcode in
theorem disagree_at_cut (k : Key C m) (x y : X)
    (h : Before old m feature code (code k) x y)
    (hn : ¬ (Positive old m feature k x ↔ Positive old m feature k y)) :
    (∀ j : Fin m, j < k.atBit → feature x j = feature y j) ∧
      (Positive old m feature k y ↔ feature y k.atBit = true) ∧
      feature x k.atBit ≠ feature y k.atBit := by
  classical
  have hp := before_prefix old m feature code hcode k x y h
  have hmem : InClass old m feature k x ∧ InClass old m feature k y := by
    by_cases hx : Positive old m feature k x
    · exact ⟨hx.1,⟨h.1.symm.trans hx.1.1,
        fun j hj => (hp j hj).symm.trans (hx.1.2 j hj)⟩⟩
    · have hy : Positive old m feature k y := by
        by_contra hy
        exact hn (iff_of_false hx hy)
      exact ⟨⟨h.1.trans hy.1.1,fun j hj => (hp j hj).trans (hy.1.2 j hj)⟩,hy.1⟩
  have hy : Positive old m feature k y ↔ feature y k.atBit = true :=
    ⟨fun h => h.2,fun h => ⟨hmem.2,h⟩⟩
  refine ⟨hp,hy,?_⟩
  intro he
  exact hn ⟨fun hx => hy.mpr (he.symm.trans hx.2),
    fun hy' => ⟨hmem.1,he.trans hy'.2⟩⟩

end BinaryRefinement
end ThreeUniformDiaries.DenseMatrix
