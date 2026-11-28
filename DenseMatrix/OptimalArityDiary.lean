import DenseMatrix.OptimalArityPairCertificate
import DenseMatrix.RoleEdgeTable
import ThreeUniformDiaries.DiaryFiniteRoleBlockInterface

/-! The actual zero-extended finite ordered graphs of length 45.
The pair certificate is converted to numerical meet equations
by the checked first-disagreement lemmas. The singleton split
chain is symbolic, and all ordinary leaf edges are zero. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority
namespace OptimalArity

def leafVertex (i : Nat) : Nat := 37+i

def raw (reverse : Bool) : RoleEdgeTable where
  role := fun i => if i < 30 then .two else if i < 37 then .one else .leaf
  oneBit := fun i x => i-30 < x-37
  pairBit := fun i x y => ∃ p : Pair, x = leafVertex (left p) ∧
    y = leafVertex (right p) ∧ bit reverse (i-3) p = true
  sign := fun _ _ => True
  normal := fun _ _ _ => False

def graph (reverse : Bool) : Ordered3Graph Nat :=
  ⟨fun a b c => c < 45 ∧ (raw reverse).graph.edge a b c⟩

theorem raw_one (reverse : Bool) (x : Nat) : (raw reverse).one x ↔ 30 ≤ x ∧ x < 37 := by
  unfold RoleEdgeTable.one raw
  simp only
  by_cases h1 : x < 30 <;> by_cases h2 : x < 37 <;> simp [h1,h2] <;> omega

theorem raw_two (reverse : Bool) (x : Nat) : (raw reverse).two x ↔ 3 ≤ x ∧ x < 30 := by
  unfold RoleEdgeTable.two raw
  simp only
  by_cases h1 : x < 30 <;> by_cases h2 : x < 37 <;> simp [h1,h2] <;> omega

theorem raw_leaf (reverse : Bool) (x : Nat) : (raw reverse).leaf x ↔ 37 ≤ x := by
  unfold RoleEdgeTable.leaf raw
  simp only
  by_cases h1 : x < 30 <;> by_cases h2 : x < 37 <;> simp [h1,h2] <;> omega

theorem marker_one (reverse : Bool) (x : Nat) :
    (graph reverse).edge 0 1 x ↔ 30 ≤ x ∧ x < 37 := by
  change (x < 45 ∧ (raw reverse).graph.edge 0 1 x) ↔ _
  rw [(raw reverse).marker_one,raw_one]
  omega

theorem marker_two (reverse : Bool) (x : Nat) :
    (graph reverse).edge 0 2 x ↔ 3 ≤ x ∧ x < 30 := by
  change (x < 45 ∧ (raw reverse).graph.edge 0 2 x) ↔ _
  rw [(raw reverse).marker_two,raw_two]
  omega

theorem one_role (reverse : Bool) (x : Nat) :
    IsOneSplit (graph reverse) x ↔ 30 ≤ x ∧ x < 37 := by
  unfold IsOneSplit
  rw [marker_one,marker_two]
  omega

theorem two_role (reverse : Bool) (x : Nat) :
    IsTwoSplit (graph reverse) x ↔ 3 ≤ x ∧ x < 30 := by
  unfold IsTwoSplit
  rw [marker_one,marker_two]
  omega

theorem leaf_role (reverse : Bool) (x : Nat) :
    IsLeaf (graph reverse) x ↔ 37 ≤ x := by
  unfold IsLeaf
  rw [marker_one,marker_two]
  omega

theorem raw_role_transfer (reverse : Bool) (x : Nat) :
    (IsLeaf (raw reverse).graph x ↔ IsLeaf (graph reverse) x) ∧
    (IsOneSplit (raw reverse).graph x ↔ IsOneSplit (graph reverse) x) ∧
    (IsTwoSplit (raw reverse).graph x ↔ IsTwoSplit (graph reverse) x) := by
  rw [(raw reverse).leaf_iff,(raw reverse).one_iff,(raw reverse).two_iff,
    raw_leaf,raw_one,raw_two,leaf_role,one_role,two_role]
  simp

theorem permitted (reverse : Bool) (x y z : Nat) (he : (graph reverse).edge x y z) :
    PermittedDiaryEdge (graph reverse) x y z := by
  have h := (raw reverse).permitted x y z he.2
  unfold PermittedDiaryEdge at h ⊢
  rw [← (raw_role_transfer reverse x).1,← (raw_role_transfer reverse y).1,
    ← (raw_role_transfer reverse z).1,← (raw_role_transfer reverse y).2.1,
    ← (raw_role_transfer reverse x).2.2]
  exact h

theorem ordered (reverse : Bool) (x y z : Nat) (he : (graph reverse).edge x y z) :
    x < y ∧ y < z ∧ 3 ≤ z ∧ z < 45 := by
  have ho := (raw reverse).ordered x y z he.2
  have hp := permitted reverse x y z he
  have hz : 3 ≤ z := by
    rcases hp with h | h | h | h | h
    · exact h.2.2
    · exact h.2.2.1
    · exact h.2.2.1
    · exact h.2.2.1
    · exact h.2.2.1
  exact ⟨ho.1,ho.2,hz,he.1⟩

theorem singleton_test (reverse : Bool) (a b x : Nat)
    (hab : a < b) (hb : b < 37) (hx : 37 ≤ x) (hx' : x < 45) :
    (graph reverse).edge a b x ↔ a = 0 ∧ 30 ≤ b ∧ b < 37 ∧ b-30 < x-37 := by
  have hbx : b < x := by omega
  change (x < 45 ∧ a < b ∧ b < x ∧
    ((a = 0 ∧ b = 1 ∧ (raw reverse).one x) ∨
     (a = 0 ∧ b = 2 ∧ (raw reverse).two x) ∨
     (a = 0 ∧ (raw reverse).one b ∧ (raw reverse).leaf x ∧ (raw reverse).oneBit b x) ∨
     ((raw reverse).two a ∧ (raw reverse).leaf b ∧ (raw reverse).leaf x ∧ (raw reverse).pairBit a b x) ∨
     (a = 1 ∧ (raw reverse).leaf b ∧ (raw reverse).leaf x ∧ (raw reverse).sign b x) ∨
     (a = 2 ∧ (raw reverse).leaf b ∧ (raw reverse).leaf x ∧ ¬ (raw reverse).sign b x) ∨
     ((raw reverse).leaf a ∧ (raw reverse).leaf b ∧ (raw reverse).leaf x ∧ (raw reverse).normal a b x))) ↔ _
  simp only [raw_one,raw_two,raw_leaf,hx,hx',hab,hbx,hb,not_le_of_gt hb,
    show ¬ x < 37 by omega,show ¬ x < 30 by omega,true_and,and_false,false_and,false_or,or_false]
  simp only [raw, true_and, and_true, hb]

theorem one_below_30 (reverse : Bool) (i x y : Nat) (hi : i ≤ 30)
    (hx : 37 ≤ x) (hx' : x < 45) (hy : 37 ≤ y) (hy' : y < 45) :
    (graph reverse).SameOneTypeBelow i x y := by
  intro a b hab hb
  rw [singleton_test reverse a b x hab (by omega) hx hx',
    singleton_test reverse a b y hab (by omega) hy hy']
  omega

theorem singleton_meet (reverse : Bool) (x y : Nat)
    (hx : 37 ≤ x) (hxy : x < y) (hy : y < 45) :
    (graph reverse).oneMeetLevel x y = x-7 := by
  have hx' : x < 45 := by omega
  have hyl : 37 ≤ y := by omega
  let i := x-7
  have hi : i < 37 := by omega
  have hsame : (graph reverse).SameOneTypeBelow i x y := by
    intro a b hab hb
    rw [singleton_test reverse a b x hab (by omega) hx hx',
      singleton_test reverse a b y hab (by omega) hyl hy]
    omega
  apply one_first_difference _ i x y (by omega) hsame
  intro h
  have hh := h (a := 0) (b := i) (by omega) (Nat.lt_succ_self i)
  rw [singleton_test reverse 0 i x (by omega) hi hx hx',
    singleton_test reverse 0 i y (by omega) hi hyl hy] at hh
  omega

theorem leaf_bounds (p : Pair) :
    37 ≤ leafVertex (left p) ∧ leafVertex (left p)<leafVertex (right p) ∧ leafVertex (right p)<45 := by
  have h := pair_ordered p
  unfold leafVertex
  omega

theorem pair_bit_iff (reverse : Bool) (i : Nat) (p : Pair) :
    (raw reverse).pairBit i (leafVertex (left p)) (leafVertex (right p)) ↔
      bit reverse (i-3) p = true := by
  constructor
  · rintro ⟨q,hq,hq',hb⟩
    have h1 : left p = left q := by unfold leafVertex at hq; omega
    have h2 : right p = right q := by unfold leafVertex at hq'; omega
    have he := pair_unique p q h1 h2
    rwa [← he] at hb
  · intro hb
    exact ⟨p,rfl,rfl,hb⟩

theorem pair_test (reverse : Bool) (i : Nat) (p : Pair) (hi : i < 30) :
    (graph reverse).edge i (leafVertex (left p)) (leafVertex (right p)) ↔
      i = 1 ∨ (3 ≤ i ∧ bit reverse (i-3) p = true) := by
  have h := leaf_bounds p
  let x := leafVertex (left p)
  let y := leafVertex (right p)
  have hx : 37 ≤ x := h.1
  have hy : 37 ≤ y := h.1.trans h.2.1.le
  have hxy : x < y := h.2.1
  have hy' : y < 45 := h.2.2
  change (y < 45 ∧ i < x ∧ x < y ∧
    ((i = 0 ∧ x = 1 ∧ (raw reverse).one y) ∨
     (i = 0 ∧ x = 2 ∧ (raw reverse).two y) ∨
     (i = 0 ∧ (raw reverse).one x ∧ (raw reverse).leaf y ∧ (raw reverse).oneBit x y) ∨
     ((raw reverse).two i ∧ (raw reverse).leaf x ∧ (raw reverse).leaf y ∧ (raw reverse).pairBit i x y) ∨
     (i = 1 ∧ (raw reverse).leaf x ∧ (raw reverse).leaf y ∧ (raw reverse).sign x y) ∨
     (i = 2 ∧ (raw reverse).leaf x ∧ (raw reverse).leaf y ∧ ¬ (raw reverse).sign x y) ∨
     ((raw reverse).leaf i ∧ (raw reverse).leaf x ∧ (raw reverse).leaf y ∧ (raw reverse).normal i x y))) ↔ _
  have hb := pair_bit_iff reverse i p
  change (raw reverse).pairBit i x y ↔ _ at hb
  have hsign : (raw reverse).sign x y := trivial
  have hn : ¬ (raw reverse).normal i x y := id
  simp only [raw_one,raw_two,raw_leaf,hi,show i < x by omega,hxy,hx,hy,hy',
    show ¬ y < 37 by omega,show ¬ y < 30 by omega,show ¬ x < 37 by omega,show ¬ 37 ≤ i by omega,
    true_and,and_true,and_false,false_and,false_or,or_false,hsign,not_true_eq_false,hn,hb] <;> tauto

theorem pair_agree (reverse : Bool) (p q : Pair) (n : Nat)
    (hn : n ≤ first reverse p q+3) (hn' : n ≤ 30) :
    (graph reverse).SameTwoTypeBelow n
      (leafVertex (left p)) (leafVertex (right p))
      (leafVertex (left q)) (leafVertex (right q)) := by
  have hp := leaf_bounds p
  have hq := leaf_bounds q
  refine ⟨one_below_30 reverse n _ _ hn' hp.1 (hp.2.1.trans hp.2.2)
    hq.1 (hq.2.1.trans hq.2.2),
    one_below_30 reverse n _ _ hn' (hp.1.trans hp.2.1.le) hp.2.2
      (hq.1.trans hq.2.1.le) hq.2.2,?_⟩
  intro i hi
  rw [pair_test reverse i p (by omega),pair_test reverse i q (by omega)]
  by_cases h3 : 3 ≤ i
  · have he := prefix_certificate reverse p q ⟨i-3,by omega⟩ (by change i-3 < first reverse p q; omega)
    change bit reverse (i-3) p = bit reverse (i-3) q at he
    rw [he]
  · simp [h3]

theorem pair_meet (reverse : Bool) (p q : Pair) (hne : p ≠ q) :
    (graph reverse).twoMeetLevel
      (leafVertex (left p)) (leafVertex (right p))
      (leafVertex (left q)) (leafVertex (right q)) = first reverse p q+3 := by
  let i := first reverse p q+3
  have hi : i < 30 := by have h := first_bound reverse p q hne; omega
  have hp := leaf_bounds p
  have hq := leaf_bounds q
  apply two_first_difference _ i _ _ _ _ (by omega)
    (pair_agree reverse p q i (le_refl _) hi.le)
  intro he
  have haux : (graph reverse).SameAuxTypeBelow (i+1)
      (leafVertex (left p)) (leafVertex (right p))
      (leafVertex (left q)) (leafVertex (right q)) := he.2.2
  have hb := haux (a := i) (Nat.lt_succ_self i)
  rw [pair_test reverse i p hi,pair_test reverse i q hi] at hb
  have h3 : 3 ≤ i := by omega
  have h1 : i ≠ 1 := by omega
  have hs : i-3 = first reverse p q := by omega
  simp only [h1,false_or,h3,true_and,hs] at hb
  have hne' := difference_certificate reverse p q hne
  cases hP : bit reverse (first reverse p q) p <;>
    cases hQ : bit reverse (first reverse p q) q <;> simp_all

theorem pair_self (reverse : Bool) (p : Pair) :
    (graph reverse).twoMeetLevel
      (leafVertex (left p)) (leafVertex (right p))
      (leafVertex (left p)) (leafVertex (right p)) = leafVertex (left p) := by
  apply le_antisymm
  · exact ((graph reverse).twoMeetLevel_le_min _ _ _ _).trans (min_le_left _ _)
  · apply (twoAgreement_iff_le_meet (graph reverse) (leafVertex (left p))
      (leafVertex (left p)) (leafVertex (right p)) (leafVertex (left p)) (leafVertex (right p)) (by simp)).mp
    exact ⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theorem pair_of_leaves (x y : Nat) (hx : 37 ≤ x) (hxy : x < y) (hy : y < 45) :
    ∃ p : Pair, x = leafVertex (left p) ∧ y = leafVertex (right p) := by
  obtain ⟨p,hp,hq⟩ := pair_covers ⟨x-37,by omega⟩ ⟨y-37,by omega⟩ (by change x-37 < y-37; omega)
  change left p = x - 37 at hp
  change right p = y - 37 at hq
  refine ⟨p,?_,?_⟩ <;> unfold leafVertex <;> omega

end OptimalArity
end ThreeUniformDiaries.DenseMatrix
