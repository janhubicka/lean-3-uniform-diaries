import DenseMatrix.OptimalAritySupportSwap
import DenseMatrix.FiniteAtomicTypes

/-! Edge reflection and proper marked-support equality for the actual
finite witness. The transposition changes the ambient enumeration,
not any incidence, and is increasing on each proper leaf support. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority SupportLanguage FiniteAtomicTypes
namespace OptimalArity

theorem swap_small_eq (x k : Nat) (hk : k < 28) :
    swapVertex x = k ↔ x = k := by
  constructor
  · intro h
    have he := congrArg swapVertex h
    rw [swap_involutive,swap_fixed k (Or.inl hk)] at he
    exact he
  · intro he
    subst x
    exact swap_fixed k (Or.inl hk)

theorem swap_leaf_eq (x k : Nat) (hk : 29 < k) :
    swapVertex x = k ↔ x = k := by
  constructor
  · intro h
    have he := congrArg swapVertex h
    rw [swap_involutive,swap_fixed k (Or.inr hk)] at he
    exact he
  · intro he
    subst x
    exact swap_fixed k (Or.inr hk)

theorem swap_one_role (x : Nat) :
    (raw true).one (swapVertex x) ↔ (raw false).one x := by
  rw [raw_one,raw_one]
  unfold swapVertex
  split_ifs <;> omega

theorem swap_two_role (x : Nat) :
    (raw true).two (swapVertex x) ↔ (raw false).two x := by
  rw [raw_two,raw_two]
  unfold swapVertex
  split_ifs <;> omega

theorem swap_leaf_role (x : Nat) :
    (raw true).leaf (swapVertex x) ↔ (raw false).leaf x := by
  rw [raw_leaf,raw_leaf]
  unfold swapVertex
  split_ifs <;> omega

theorem swap_bound (x : Nat) : swapVertex x < 45 ↔ x < 45 := by
  unfold swapVertex
  split_ifs <;> omega

theorem swap_pair_bit (x y z : Nat) (hx : 3 ≤ x ∧ x < 30) :
    (raw true).pairBit (swapVertex x) (swapVertex y) (swapVertex z) ↔
      (raw false).pairBit x y z := by
  have hidx : swapVertex x = swapIndex (x-3)+3 := by
    have h := first_vertex_swap (x-3)
    have he : x-3+3 = x := by omega
    rw [he] at h
    exact h
  have hsub : swapVertex x - 3 = swapIndex (x-3) := by omega
  change (∃ p : Pair, swapVertex y = leafVertex (left p) ∧
      swapVertex z = leafVertex (right p) ∧
      bit true (swapVertex x - 3) p = true) ↔
    (∃ p : Pair, y = leafVertex (left p) ∧ z = leafVertex (right p) ∧
      bit false (x-3) p = true)
  apply exists_congr
  intro p
  have hb := leaf_bounds p
  have hbit := bit_swap ⟨x-3,by omega⟩ p
  change bit true (swapIndex (x-3)) p = bit false (x-3) p at hbit
  rw [hsub,hbit,swap_leaf_eq y _ (by omega),swap_leaf_eq z _ (by omega)]

theorem swap_one_incidence (y z : Nat) :
    ((raw true).one (swapVertex y) ∧ (raw true).leaf (swapVertex z) ∧
      (raw true).oneBit (swapVertex y) (swapVertex z)) ↔
    ((raw false).one y ∧ (raw false).leaf z ∧ (raw false).oneBit y z) := by
  rw [swap_one_role,swap_leaf_role]
  by_cases hy : (raw false).one y
  · by_cases hz : (raw false).leaf z
    · have hy' := (raw_one false y).mp hy
      have hz' := (raw_leaf false z).mp hz
      rw [swap_fixed y (Or.inr (by omega)),swap_fixed z (Or.inr (by omega))]
      rfl
    · simp [hz]
  · simp [hy]

theorem swap_two_incidence (x y z : Nat) :
    ((raw true).two (swapVertex x) ∧ (raw true).leaf (swapVertex y) ∧
      (raw true).leaf (swapVertex z) ∧
      (raw true).pairBit (swapVertex x) (swapVertex y) (swapVertex z)) ↔
    ((raw false).two x ∧ (raw false).leaf y ∧ (raw false).leaf z ∧
      (raw false).pairBit x y z) := by
  rw [swap_two_role,swap_leaf_role,swap_leaf_role]
  by_cases hx : (raw false).two x
  · rw [swap_pair_bit x y z ((raw_two false x).mp hx)]
  · simp [hx]

theorem edge_swap_of_order (x y z : Nat)
    (hxy : swapVertex x < swapVertex y ↔ x < y)
    (hyz : swapVertex y < swapVertex z ↔ y < z) :
    (graph true).edge (swapVertex x) (swapVertex y) (swapVertex z) ↔
      (graph false).edge x y z := by
  change (swapVertex z < 45 ∧ swapVertex x < swapVertex y ∧ swapVertex y < swapVertex z ∧
    ((swapVertex x = 0 ∧ swapVertex y = 1 ∧ (raw true).one (swapVertex z)) ∨
     (swapVertex x = 0 ∧ swapVertex y = 2 ∧ (raw true).two (swapVertex z)) ∨
     (swapVertex x = 0 ∧ (raw true).one (swapVertex y) ∧ (raw true).leaf (swapVertex z) ∧
      (raw true).oneBit (swapVertex y) (swapVertex z)) ∨
     ((raw true).two (swapVertex x) ∧ (raw true).leaf (swapVertex y) ∧ (raw true).leaf (swapVertex z) ∧
      (raw true).pairBit (swapVertex x) (swapVertex y) (swapVertex z)) ∨
     (swapVertex x = 1 ∧ (raw true).leaf (swapVertex y) ∧ (raw true).leaf (swapVertex z) ∧ True) ∨
     (swapVertex x = 2 ∧ (raw true).leaf (swapVertex y) ∧ (raw true).leaf (swapVertex z) ∧ ¬ True) ∨
     ((raw true).leaf (swapVertex x) ∧ (raw true).leaf (swapVertex y) ∧ (raw true).leaf (swapVertex z) ∧ False))) ↔
    (z < 45 ∧ x < y ∧ y < z ∧
    ((x = 0 ∧ y = 1 ∧ (raw false).one z) ∨
     (x = 0 ∧ y = 2 ∧ (raw false).two z) ∨
     (x = 0 ∧ (raw false).one y ∧ (raw false).leaf z ∧ (raw false).oneBit y z) ∨
     ((raw false).two x ∧ (raw false).leaf y ∧ (raw false).leaf z ∧ (raw false).pairBit x y z) ∨
     (x = 1 ∧ (raw false).leaf y ∧ (raw false).leaf z ∧ True) ∨
     (x = 2 ∧ (raw false).leaf y ∧ (raw false).leaf z ∧ ¬ True) ∨
     ((raw false).leaf x ∧ (raw false).leaf y ∧ (raw false).leaf z ∧ False)))
  rw [swap_one_incidence y z,swap_two_incidence x y z]
  simp only [swap_bound,hxy,hyz,swap_small_eq x 0 (by decide),
    swap_small_eq x 1 (by decide),swap_small_eq x 2 (by decide),
    swap_small_eq y 1 (by decide),swap_small_eq y 2 (by decide),
    swap_one_role,swap_two_role,swap_leaf_role]

theorem no_leaf_edge (reverse : Bool) (a b c : Nat)
    (ha : 37 ≤ a) (hb : 37 ≤ b) (hc : 37 ≤ c) :
    ¬ (graph reverse).edge a b c := by
  intro he
  have ho := ordered reverse a b c he
  have h := (raw reverse).normal_incidence a b c
    ((raw_leaf reverse a).mpr ha) ((raw_leaf reverse b).mpr hb)
    ((raw_leaf reverse c).mpr hc) ho.1 ho.2.1
  exact h.mp he.2

theorem no_symmetric_leaf_edge (reverse : Bool) (a b c : Nat)
    (ha : 37 ≤ a) (hb : 37 ≤ b) (hc : 37 ≤ c) :
    ¬ symmetricEdge (graph reverse) a b c := by
  unfold symmetricEdge
  simp only [no_leaf_edge reverse a b c ha hb hc,
    no_leaf_edge reverse a c b ha hc hb,no_leaf_edge reverse b a c hb ha hc,
    no_leaf_edge reverse b c a hb hc ha,no_leaf_edge reverse c a b hc ha hb,
    no_leaf_edge reverse c b a hc hb ha,and_false,or_self,not_false_eq_true]

/-- Proper leaf tuples, including repeated entries, have literally
equal marked support-test diagrams in the two finite witnesses. -/
theorem proper_sameType {m : Nat} (a : Fin m → Nat) (X : Set Nat)
    (ha : ∀ i, a i ∈ X) (hX : ∀ x ∈ X, 37 ≤ x ∧ x < 45)
    (hproper : ∃ x, 37 ≤ x ∧ x < 45 ∧ x ∉ X) :
    SameType (graph false) (graph true) a a := by
  intro n r u
  let v : Fin n → Nat := a ∘ u
  have hmem (p : Pattern n) (x : Nat) (hx : x ∈ (realize v p).leaves) : x ∈ X := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (realize_leaves v p hx)
    exact ha (u i)
  have hterm (p : Pattern n) (hp : (realize v p).Valid) :
      (realize v p).eval (graph true) = swapVertex ((realize v p).eval (graph false)) :=
    term_eval_swap _ hp (fun x hx => hX x (hmem p x hx))
  have hsup (p : Pattern n) (hp : (realize v p).Valid) :
      (realize v p).eval (graph false) ∈ leafSupport (graph false) X :=
    ⟨realize v p,hp,hmem p,rfl⟩
  have horder (p q : Pattern n) (hp : (realize v p).Valid) (hq : (realize v q).Valid) :
      swapVertex ((realize v p).eval (graph false)) <
        swapVertex ((realize v q).eval (graph false)) ↔
      (realize v p).eval (graph false) < (realize v q).eval (graph false) :=
    proper_support_order X hX hproper _ _ (hsup p hp) (hsup q hq)
  rcases r with ⟨⟨p,q⟩,hn⟩ | (⟨⟨p,q,r⟩,hn⟩ | r)
  · change ((realize v p).Valid ∧ (realize v q).Valid ∧
      (realize v p).eval (graph false) < (realize v q).eval (graph false)) ↔
      ((realize v p).Valid ∧ (realize v q).Valid ∧
      (realize v p).eval (graph true) < (realize v q).eval (graph true))
    constructor
    · rintro ⟨hp,hq,h⟩
      refine ⟨hp,hq,?_⟩
      rw [hterm p hp,hterm q hq]
      exact (horder p q hp hq).mpr h
    · rintro ⟨hp,hq,h⟩
      refine ⟨hp,hq,?_⟩
      rw [hterm p hp,hterm q hq] at h
      exact (horder p q hp hq).mp h
  · change ((realize v p).Valid ∧ (realize v q).Valid ∧ (realize v r).Valid ∧
      (graph false).edge ((realize v p).eval (graph false)) ((realize v q).eval (graph false)) ((realize v r).eval (graph false))) ↔
      ((realize v p).Valid ∧ (realize v q).Valid ∧ (realize v r).Valid ∧
      (graph true).edge ((realize v p).eval (graph true)) ((realize v q).eval (graph true)) ((realize v r).eval (graph true)))
    constructor
    · rintro ⟨hp,hq,hr,h⟩
      refine ⟨hp,hq,hr,?_⟩
      rw [hterm p hp,hterm q hq,hterm r hr]
      exact (edge_swap_of_order _ _ _ (horder p q hp hq) (horder q r hq hr)).mpr h
    · rintro ⟨hp,hq,hr,h⟩
      refine ⟨hp,hq,hr,?_⟩
      rw [hterm p hp,hterm q hq,hterm r hr] at h
      exact (edge_swap_of_order _ _ _ (horder p q hp hq) (horder q r hq hr)).mp h
  · have hn := r.property
    subst n
    change symmetricEdge (graph false) (v 0) (v 1) (v 2) ↔
      symmetricEdge (graph true) (v 0) (v 1) (v 2)
    have hb (i : Fin 3) : 37 ≤ v i := (hX _ (ha (u i))).1
    exact iff_of_false (no_symmetric_leaf_edge false _ _ _ (hb 0) (hb 1) (hb 2))
      (no_symmetric_leaf_edge true _ _ _ (hb 0) (hb 1) (hb 2))

end OptimalArity
end ThreeUniformDiaries.DenseMatrix
