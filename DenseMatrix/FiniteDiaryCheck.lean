import DenseMatrix.GenuineDiaryShapes

/-!
# Computable finite diary certificate, with exact reflection

The old padded shape codes use classical decidability of a predicate
over Nat. That is fine for a cardinal theorem, but not for a kernel
calculation. Here all universal and existential searches are over Fin n.
The actual graph is zero outside the increasing finite frame, and the
computed meets use the same capped greatest-cut definition.

This module supplies the bridge required for any independent finite
enumerator: the check is equivalent to FiniteRoleDiaryBlock, not merely
a necessary condition or an unverified Boolean test.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

namespace FiniteDiaryCheck

abbrev Table (n : Nat) := Fin n → Fin n → Fin n → Bool

def bit {n : Nat} (t : Table n) (a b c : Nat) : Bool :=
  if hc : a < b ∧ b < c ∧ 3 ≤ c ∧ c < n then
    t ⟨a,hc.1.trans (hc.2.1.trans hc.2.2.2)⟩
      ⟨b,hc.2.1.trans hc.2.2.2⟩ ⟨c,hc.2.2.2⟩
  else false

abbrev Edge {n : Nat} (t : Table n) (a b c : Nat) : Prop := bit t a b c = true

def graph {n : Nat} (t : Table n) : Ordered3Graph Nat :=
  ⟨Edge t⟩

theorem edge_bounds {n : Nat} (t : Table n) (a b c : Nat)
    (h : (graph t).edge a b c) : a < b ∧ b < c ∧ 3 ≤ c ∧ c < n := by
  change bit t a b c = true at h
  unfold bit at h
  split at h
  · assumption
  · simp at h

abbrev Leaf {n : Nat} (t : Table n) (v : Nat) : Prop :=
  3 ≤ v ∧ ¬ Edge t 0 1 v ∧ ¬ Edge t 0 2 v

abbrev One {n : Nat} (t : Table n) (v : Nat) : Prop :=
  3 ≤ v ∧ Edge t 0 1 v ∧ ¬ Edge t 0 2 v

abbrev Two {n : Nat} (t : Table n) (v : Nat) : Prop :=
  3 ≤ v ∧ ¬ Edge t 0 1 v ∧ Edge t 0 2 v

abbrev Permitted {n : Nat} (t : Table n) (a b c : Nat) : Prop :=
  (a = 0 ∧ (b = 1 ∨ b = 2) ∧ 3 ≤ c) ∨
  (a = 0 ∧ One t b ∧ Leaf t c) ∨
  (Two t a ∧ Leaf t b ∧ Leaf t c) ∨
  ((a = 1 ∨ a = 2) ∧ Leaf t b ∧ Leaf t c) ∨
  (Leaf t a ∧ Leaf t b ∧ Leaf t c)

instance {n : Nat} (t : Table n) (a b c : Nat) : Decidable (Edge t a b c) :=
  inferInstanceAs (Decidable (bit t a b c = true))

instance {n : Nat} (t : Table n) (x : Nat) : Decidable (Leaf t x) := by
  unfold Leaf
  infer_instance

instance {n : Nat} (t : Table n) (x : Nat) : Decidable (One t x) := by
  unfold One
  infer_instance

instance {n : Nat} (t : Table n) (x : Nat) : Decidable (Two t x) := by
  unfold Two
  infer_instance

instance {n : Nat} (t : Table n) (a b c : Nat) : Decidable (Permitted t a b c) := by
  unfold Permitted
  infer_instance

def BelowOne {n : Nat} (t : Table n) (i x y : Nat) : Prop :=
  ∀ a b : Fin n, a.val < b.val → b.val < i →
    (Edge t a.val b.val x ↔ Edge t a.val b.val y)

instance {n : Nat} (t : Table n) (i x y : Nat) : Decidable (BelowOne t i x y) := by
  unfold BelowOne
  infer_instance

def BelowTwo {n : Nat} (t : Table n) (i x y z w : Nat) : Prop :=
  BelowOne t i x z ∧ BelowOne t i y w ∧
    ∀ a : Fin n, a.val < i → (Edge t a.val x y ↔ Edge t a.val z w)

instance {n : Nat} (t : Table n) (i x y z w : Nat) :
    Decidable (BelowTwo t i x y z w) := by
  unfold BelowTwo
  infer_instance

def oneMeet {n : Nat} (t : Table n) (x y : Nat) : Nat :=
  Nat.findGreatest (fun i => BelowOne t i x y) (min x y)

def twoMeet {n : Nat} (t : Table n) (x y z w : Nat) : Nat :=
  Nat.findGreatest (fun i => BelowTwo t i x y z w) (min x z)

abbrev Lex {n : Nat} (t : Table n) (x y : Nat) : Prop :=
  (x < y ∧ oneMeet t x y = x) ∨
  (let m := oneMeet t x y
   m < min x y ∧ Edge t (twoMeet t m x m y) m y)

instance {n : Nat} (t : Table n) (x y : Nat) : Decidable (Lex t x y) := by
  unfold Lex
  dsimp only
  infer_instance

theorem belowOne_iff {n : Nat} (t : Table n) (i x y : Nat) (hi : i ≤ n) :
    BelowOne t i x y ↔ (graph t).SameOneTypeBelow i x y := by
  constructor
  · intro h a b hab hb
    exact h ⟨a,hab.trans (hb.trans_le hi)⟩ ⟨b,hb.trans_le hi⟩ hab hb
  · intro h a b hab hb
    exact h hab hb

theorem belowTwo_iff {n : Nat} (t : Table n) (i x y z w : Nat) (hi : i ≤ n) :
    BelowTwo t i x y z w ↔ (graph t).SameTwoTypeBelow i x y z w := by
  unfold BelowTwo Ordered3Graph.SameTwoTypeBelow
  refine and_congr (belowOne_iff t i x z hi) (and_congr (belowOne_iff t i y w hi) ?_)
  constructor
  · intro h a ha
    exact h ⟨a,ha.trans_le hi⟩ ha
  · intro h a ha
    exact h ha

/-- Equality of computable and classical greatest cuts when the tests
agree on the finite interval actually searched. -/
theorem findGreatest_congr_bounded (P Q : Nat → Prop)
    [DecidablePred P] [DecidablePred Q] (k : Nat)
    (h : ∀ i ≤ k, P i ↔ Q i) :
    Nat.findGreatest P k = Nat.findGreatest Q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hh := h (k+1) le_rfl
    rw [Nat.findGreatest_succ,Nat.findGreatest_succ]
    by_cases hp : P (k+1)
    · rw [if_pos hp,if_pos (hh.mp hp)]
    · rw [if_neg hp,if_neg (fun hn => hp (hh.mpr hn))]
      exact ih (fun i hi => h i (hi.trans (Nat.le_succ k)))

theorem oneMeet_eq {n : Nat} (t : Table n) (x y : Nat) (h : min x y ≤ n) :
    oneMeet t x y = (graph t).oneMeetLevel x y := by
  classical
  unfold oneMeet Ordered3Graph.oneMeetLevel
  exact findGreatest_congr_bounded _ _ _ (fun i hi => belowOne_iff t i x y (hi.trans h))

theorem twoMeet_eq {n : Nat} (t : Table n) (x y z w : Nat) (h : min x z ≤ n) :
    twoMeet t x y z w = (graph t).twoMeetLevel x y z w := by
  classical
  unfold twoMeet Ordered3Graph.twoMeetLevel
  exact findGreatest_congr_bounded _ _ _ (fun i hi => belowTwo_iff t i x y z w (hi.trans h))

theorem lex_iff {n : Nat} (t : Table n) (x y : Nat) (h : min x y ≤ n) :
    Lex t x y ↔ LexEarlier (graph t) x y := by
  have hm := oneMeet_eq t x y h
  have hb := (graph t).oneMeetLevel_le_min x y
  have hm' : (graph t).oneMeetLevel x y ≤ n := hb.trans h
  change ((x < y ∧ oneMeet t x y = x) ∨
    (oneMeet t x y < min x y ∧ Edge t
      (twoMeet t (oneMeet t x y) x (oneMeet t x y) y) (oneMeet t x y) y)) ↔ _
  rw [hm,twoMeet_eq t _ _ _ _ (by simpa using hm')]
  rfl

/-- The bounded V/E/S tests. Each quantifier has a finite domain.
The role guards are literal marker bits and the meet tests are
the computed full singleton/pair meets. -/
def Valid {n : Nat} (t : Table n) : Prop :=
  3 ≤ n ∧
  (∀ x : Fin n, 3 ≤ x.val → Leaf t x.val ∨ One t x.val ∨ Two t x.val) ∧
  (∀ s a b : Fin n, One t s.val → Leaf t a.val → Leaf t b.val →
    Edge t 0 s.val a.val → Edge t 0 s.val b.val → BelowOne t s.val a.val b.val) ∧
  (∀ s : Fin n, One t s.val → ∃ a b : Fin n, Leaf t a.val ∧ Leaf t b.val ∧
    s.val < a.val ∧ s.val < b.val ∧ oneMeet t a.val b.val = s.val) ∧
  (∀ s a b c d : Fin n, Two t s.val → a.val < b.val → c.val < d.val →
    Leaf t a.val → Leaf t b.val → Leaf t c.val → Leaf t d.val →
    Edge t s.val a.val b.val → Edge t s.val c.val d.val →
    BelowTwo t s.val a.val b.val c.val d.val) ∧
  (∀ s : Fin n, Two t s.val → ∃ a b c d : Fin n, a.val < b.val ∧ c.val < d.val ∧
    Leaf t a.val ∧ Leaf t b.val ∧ Leaf t c.val ∧ Leaf t d.val ∧
    s.val < a.val ∧ s.val < c.val ∧ twoMeet t a.val b.val c.val d.val = s.val) ∧
  (∀ a b : Fin n, a.val < b.val → Leaf t a.val → Leaf t b.val →
    (Edge t 1 a.val b.val ↔ Lex t a.val b.val)) ∧
  (∀ a b : Fin n, a.val < b.val → Leaf t a.val → Leaf t b.val →
    (Edge t 2 a.val b.val ↔ ¬ Lex t a.val b.val)) ∧
  (∀ a b c : Fin n, Edge t a.val b.val c.val → Permitted t a.val b.val c.val) ∧
  (∀ a b : Fin n, a.val < b.val → Leaf t a.val → Leaf t b.val →
    One t (oneMeet t a.val b.val)) ∧
  (∀ a b c d : Fin n, a.val < b.val → c.val < d.val →
    Leaf t a.val → Leaf t b.val → Leaf t c.val → Leaf t d.val →
    twoMeet t a.val b.val c.val d.val = min a.val c.val ∨
    twoMeet t a.val b.val c.val d.val = 1 ∨ Two t (twoMeet t a.val b.val c.val d.val))

-- Use the explicit finite quantifiers rather than asking the instance
-- search procedure to elaborate the whole nested V/E/S predicate.
private def decAnd (P Q : Prop) (p : Decidable P) (q : Decidable Q) :
    Decidable (P ∧ Q) := by
  letI : Decidable P := p
  letI : Decidable Q := q
  infer_instance

private def decImp (P Q : Prop) (p : Decidable P) (q : Decidable Q) :
    Decidable (P → Q) := by
  letI : Decidable P := p
  letI : Decidable Q := q
  infer_instance

private def decAll {n : Nat} (p : Fin n → Prop)
    (d : ∀ i, Decidable (p i)) : Decidable (∀ i, p i) := by
  letI : DecidablePred p := d
  exact Fintype.decidableForallFintype

private def decEx {n : Nat} (p : Fin n → Prop)
    (d : ∀ i, Decidable (p i)) : Decidable (∃ i, p i) := by
  letI : DecidablePred p := d
  exact Fintype.decidableExistsFintype

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
instance {n : Nat} (t : Table n) : Decidable (Valid t) := by
  unfold Valid
  repeat' first
    | refine decAnd _ _ ?_ ?_
    | refine decAll _ ?_
      intro i
    | refine decEx _ ?_
      intro i
    | refine decImp _ _ ?_ ?_
    | infer_instance

def check {n : Nat} (t : Table n) : Bool := decide (Valid t)

theorem valid_to_diary {n : Nat} (t : Table n) (h : Valid t) :
    FiniteRoleDiaryBlock (graph t) n := by
  obtain ⟨hn,hr,ho,how,ht,htw,hs,hs',hp,h1,h2⟩ := h
  refine ⟨⟨⟨hn,edge_bounds t⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro x hx hxn
    exact hr ⟨x,hxn⟩ hx
  · intro s a b hs ha hb hea heb
    have hA := edge_bounds t 0 s a hea
    have hB := edge_bounds t 0 s b heb
    have hsn := hA.2.1.trans hA.2.2.2
    exact (belowOne_iff t s a b hsn.le).mp
      (ho ⟨s,hsn⟩ ⟨a,hA.2.2.2⟩ ⟨b,hB.2.2.2⟩ hs ha hb hea heb)
  · intro s hs hsn
    obtain ⟨a,b,ha,hb,hsa,hsb,hm⟩ := how ⟨s,hsn⟩ hs
    exact ⟨a.val,b.val,a.isLt,b.isLt,ha,hb,hsa,hsb,
      (oneMeet_eq t a.val b.val ((min_le_left _ _).trans a.isLt.le)).symm.trans hm⟩
  · intro s a b c d hs hab hcd ha hb hc hd he hf
    have hA := edge_bounds t s a b he
    have hB := edge_bounds t s c d hf
    have hsn := hA.1.trans (hA.2.1.trans hA.2.2.2)
    exact (belowTwo_iff t s a b c d hsn.le).mp
      (ht ⟨s,hsn⟩ ⟨a,hab.trans hA.2.2.2⟩ ⟨b,hA.2.2.2⟩
        ⟨c,hcd.trans hB.2.2.2⟩ ⟨d,hB.2.2.2⟩ hs hab hcd ha hb hc hd he hf)
  · intro s hs hsn
    obtain ⟨a,b,c,d,hab,hcd,ha,hb,hc,hd,hsa,hsc,hm⟩ := htw ⟨s,hsn⟩ hs
    exact ⟨a.val,b.val,c.val,d.val,hab,hcd,a.isLt,b.isLt,c.isLt,d.isLt,ha,hb,hc,hd,hsa,hsc,
      (twoMeet_eq t a.val b.val c.val d.val ((min_le_left _ _).trans a.isLt.le)).symm.trans hm⟩
  · intro a b hab hbn ha hb
    exact (hs ⟨a,hab.trans hbn⟩ ⟨b,hbn⟩ hab ha hb).trans
      (lex_iff t a b ((min_le_right _ _).trans hbn.le))
  · intro a b hab hbn ha hb
    exact (hs' ⟨a,hab.trans hbn⟩ ⟨b,hbn⟩ hab ha hb).trans
      (not_congr (lex_iff t a b ((min_le_right _ _).trans hbn.le)))
  · intro a b c he
    have h := edge_bounds t a b c he
    exact hp ⟨a,h.1.trans (h.2.1.trans h.2.2.2)⟩ ⟨b,h.2.1.trans h.2.2.2⟩ ⟨c,h.2.2.2⟩ he
  · intro a b hab hbn ha hb
    have hh := h1 ⟨a,hab.trans hbn⟩ ⟨b,hbn⟩ hab ha hb
    rw [oneMeet_eq t a b ((min_le_right _ _).trans hbn.le)] at hh
    exact hh
  · intro a b c d hab hcd hbn hdn ha hb hc hd
    have hh := h2 ⟨a,hab.trans hbn⟩ ⟨b,hbn⟩ ⟨c,hcd.trans hdn⟩ ⟨d,hdn⟩
      hab hcd ha hb hc hd
    rw [twoMeet_eq t a b c d ((min_le_left _ _).trans (hab.trans hbn).le)] at hh
    exact hh

theorem diary_to_valid {n : Nat} (t : Table n) (D : FiniteRoleDiaryBlock (graph t) n) :
    Valid t := by
  let P := D.prediary
  refine ⟨P.frame.length_ge_three,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact P.role_valid x.val hx x.isLt
  · intro s a b hs ha hb he hf
    exact (belowOne_iff t s.val a.val b.val s.isLt.le).mpr
      (P.one_split_coherent s.val a.val b.val hs ha hb he hf)
  · intro s hs
    obtain ⟨a,b,ha,hb,haL,hbL,hsa,hsb,hm⟩ := P.one_split_witness s.val hs s.isLt
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,haL,hbL,hsa,hsb,
      (oneMeet_eq t a b ((min_le_left _ _).trans ha.le)).trans hm⟩
  · intro s a b c d hs hab hcd ha hb hc hd he hf
    exact (belowTwo_iff t s.val a.val b.val c.val d.val s.isLt.le).mpr
      (P.two_split_coherent s.val a.val b.val c.val d.val hs hab hcd ha hb hc hd he hf)
  · intro s hs
    obtain ⟨a,b,c,d,hab,hcd,ha,hb,hc,hd,haL,hbL,hcL,hdL,hsa,hsc,hm⟩ :=
      P.two_split_witness s.val hs s.isLt
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,hab,hcd,haL,hbL,hcL,hdL,hsa,hsc,
      (twoMeet_eq t a b c d ((min_le_left _ _).trans ha.le)).trans hm⟩
  · intro a b hab ha hb
    exact (P.leaf_marker_one a.val b.val hab b.isLt ha hb).trans
      (lex_iff t a.val b.val ((min_le_left _ _).trans a.isLt.le)).symm
  · intro a b hab ha hb
    exact (P.leaf_marker_two a.val b.val hab b.isLt ha hb).trans
      (not_congr (lex_iff t a.val b.val ((min_le_left _ _).trans a.isLt.le))).symm
  · intro a b c he
    exact P.permitted_edge a.val b.val c.val he
  · intro a b hab ha hb
    rw [oneMeet_eq t a.val b.val ((min_le_left _ _).trans a.isLt.le)]
    exact D.singleton_meets a.val b.val hab b.isLt ha hb
  · intro a b c d hab hcd ha hb hc hd
    rw [twoMeet_eq t a.val b.val c.val d.val ((min_le_left _ _).trans a.isLt.le)]
    exact D.pair_meets a.val b.val c.val d.val hab hcd b.isLt d.isLt ha hb hc hd

theorem check_iff {n : Nat} (t : Table n) :
    check t = true ↔ FiniteRoleDiaryBlock (graph t) n := by
  rw [check,decide_eq_true_eq]
  exact ⟨valid_to_diary t,diary_to_valid t⟩

/-- Every actual finite diary frame has a finite Boolean table with
exactly the same edge relation, not just the same leaf reduct. -/
noncomputable def encode (H : Ordered3Graph Nat) (n : Nat) : Table n :=
  shapeCode H n

theorem decode_encode {H : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) : graph (encode H n) = H := by
  classical
  apply graph_eq_of_edges
  intro a b c
  constructor
  · intro he
    have hh := edge_bounds (encode H n) a b c he
    change bit (encode H n) a b c = true at he
    simpa [bit,hh,encode,shapeCode,edgeBit] using he
  · intro he
    have hh := D.prediary.frame.edge_support a b c he
    change bit (encode H n) a b c = true
    simp [bit,hh,encode,shapeCode,edgeBit,he]

theorem check_encode {H : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) : check (encode H n) = true := by
  apply (check_iff _).mpr
  rwa [decode_encode D]

end FiniteDiaryCheck
end ThreeUniformDiaries.DenseMatrix
