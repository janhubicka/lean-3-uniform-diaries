import ThreeUniformDiaries.AuxTypes

/-!
# Three level-indexed full-history trees

The literal recurrences of main-dense-matrix.tex, tr:pair and tr:exact.
These trees deliberately include noncanonical histories. In particular
the pair successor has two *full* history parameters, not two bits.
-/

namespace ThreeUniformDiaries.DenseMatrix

open Ordered3Graph

def PairHistory : Nat → Type
  | 0 => Unit
  | n + 1 => PairHistory n × PairHistory n × PairHistory n × Bool

def OneHistory : Nat → Type
  | 0 => Unit
  | n + 1 => OneHistory n × PairHistory n

def EnumHistory : Nat → Type
  | 0 => Unit
  | n + 1 => EnumHistory n × OneHistory n

def pairFintype : (n : Nat) → Fintype (PairHistory n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    letI : Fintype (PairHistory n) := pairFintype n
    inferInstanceAs (Fintype (PairHistory n × PairHistory n × PairHistory n × Bool))

instance (n : Nat) : Fintype (PairHistory n) := pairFintype n

def oneFintype : (n : Nat) → Fintype (OneHistory n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    letI : Fintype (OneHistory n) := oneFintype n
    inferInstanceAs (Fintype (OneHistory n × PairHistory n))

instance (n : Nat) : Fintype (OneHistory n) := oneFintype n

def enumFintype : (n : Nat) → Fintype (EnumHistory n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    letI : Fintype (EnumHistory n) := enumFintype n
    inferInstanceAs (Fintype (EnumHistory n × OneHistory n))

instance (n : Nat) : Fintype (EnumHistory n) := enumFintype n

/-- Immediate predecessor, iterated over an explicitly specified gap. -/
def pairPrefix : (n k : Nat) → PairHistory (n + k) → PairHistory n
  | _, 0, p => p
  | n, k + 1, p => pairPrefix n k p.1

def onePrefix : (n k : Nat) → OneHistory (n + k) → OneHistory n
  | _, 0, p => p
  | n, k + 1, p => onePrefix n k p.1

def enumPrefix : (n k : Nat) → EnumHistory (n + k) → EnumHistory n
  | _, 0, p => p
  | n, k + 1, p => enumPrefix n k p.1

noncomputable def edgeBit (H : Ordered3Graph Nat) (a b c : Nat) : Bool := by
  classical
  exact if H.edge a b c then true else false

theorem edgeBit_eq_iff (H : Ordered3Graph Nat) (a b c x y z : Nat) :
    edgeBit H a b c = edgeBit H x y z ↔ (H.edge a b c ↔ H.edge x y z) := by
  classical
  by_cases h : H.edge a b c <;> by_cases h' : H.edge x y z <;>
    simp [edgeBit, h, h']

noncomputable def pairHistory (H : Ordered3Graph Nat) :
    (n : Nat) → Nat → Nat → PairHistory n
  | 0, _, _ => ()
  | n + 1, x, y =>
    (pairHistory H n x y, pairHistory H n n x, pairHistory H n n y, edgeBit H n x y)

noncomputable def oneHistory (H : Ordered3Graph Nat) :
    (n : Nat) → Nat → OneHistory n
  | 0, _ => ()
  | n + 1, x => (oneHistory H n x, pairHistory H n n x)

noncomputable def enumHistory (H : Ordered3Graph Nat) :
    (n : Nat) → EnumHistory n
  | 0 => ()
  | n + 1 => (enumHistory H n, oneHistory H n n)

def pairBit : (n : Nat) → PairHistory n → Nat → Bool
  | 0, _, _ => false
  | n + 1, p, i => if i = n then p.2.2.2 else pairBit n p.1 i

theorem pairBit_pairHistory (H : Ordered3Graph Nat) (n i x y : Nat)
    (hi : i < n) :
    pairBit n (pairHistory H n x y) i = edgeBit H i x y := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst i
      simp [pairBit, pairHistory]
    · have hil : i < n := by omega
      simp [pairBit, pairHistory, h, ih hil]

theorem pairPrefix_pairHistory (H : Ordered3Graph Nat) (n k x y : Nat) :
    pairPrefix n k (pairHistory H (n + k) x y) = pairHistory H n x y := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [pairPrefix, pairHistory] using ih

theorem onePrefix_oneHistory (H : Ordered3Graph Nat) (n k x : Nat) :
    onePrefix n k (oneHistory H (n + k) x) = oneHistory H n x := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [onePrefix, oneHistory] using ih

theorem enumPrefix_enumHistory (H : Ordered3Graph Nat) (n k : Nat) :
    enumPrefix n k (enumHistory H (n + k)) = enumHistory H n := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [enumPrefix, enumHistory] using ih

/-- A singleton type at the next cut is exactly the full type
of the pair with the fixed new first coordinate at the old cut. -/
theorem sameOne_succ_iff_fixedPair (H : Ordered3Graph Nat) (n x z : Nat) :
    H.SameOneTypeBelow (n + 1) x z ↔ H.SameTwoTypeBelow n n x n z := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab hb
      rfl
    · intro a b hab hb
      exact h hab (by omega)
    · intro a ha
      exact h ha (by omega)
  · intro h a b hab hb
    by_cases he : b = n
    · subst b
      exact h.2.2 hab
    · exact h.2.1 hab (by omega)

/-- The exact local full-pair recurrence. No assumption about
independence or realizability of arbitrary history nodes is used. -/
theorem sameTwo_succ_iff (H : Ordered3Graph Nat) (n x y z w : Nat) :
    H.SameTwoTypeBelow (n + 1) x y z w ↔
      H.SameTwoTypeBelow n x y z w ∧
      H.SameTwoTypeBelow n n x n z ∧
      H.SameTwoTypeBelow n n y n w ∧
      (H.edge n x y ↔ H.edge n z w) := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_, ?_⟩, (sameOne_succ_iff_fixedPair H n x z).mp h.1,
      (sameOne_succ_iff_fixedPair H n y w).mp h.2.1, h.2.2 (by omega)⟩
    · intro a b hab hb
      exact h.1 hab (by omega)
    · intro a b hab hb
      exact h.2.1 hab (by omega)
    · intro a ha
      exact h.2.2 (by omega)
  · rintro ⟨h, hx, hy, hb⟩
    refine ⟨(sameOne_succ_iff_fixedPair H n x z).mpr hx,
      (sameOne_succ_iff_fixedPair H n y w).mpr hy, ?_⟩
    intro a ha
    by_cases he : a = n
    · subst a
      exact hb
    · exact h.2.2 (by omega)

/-- tr:exact, pair assertion, for the actual full histories. -/
theorem pairHistory_eq_iff (H : Ordered3Graph Nat) (n x y z w : Nat) :
    pairHistory H n x y = pairHistory H n z w ↔ H.SameTwoTypeBelow n x y z w := by
  induction n generalizing x y z w with
  | zero =>
    constructor
    · intro _
      refine ⟨?_, ?_, ?_⟩
      · intro a b hab hb; omega
      · intro a b hab hb; omega
      · intro a ha; omega
    · intro _
      rfl
  | succ n ih =>
    change ((pairHistory H n x y, pairHistory H n n x, pairHistory H n n y,
      edgeBit H n x y) : PairHistory n × PairHistory n × PairHistory n × Bool) =
      (pairHistory H n z w, pairHistory H n n z, pairHistory H n n w,
      edgeBit H n z w) ↔ _
    simp only [Prod.mk.injEq, ih, edgeBit_eq_iff, sameTwo_succ_iff]

/-- tr:exact, singleton assertion. -/
theorem oneHistory_eq_iff (H : Ordered3Graph Nat) (n x z : Nat) :
    oneHistory H n x = oneHistory H n z ↔ H.SameOneTypeBelow n x z := by
  induction n generalizing x z with
  | zero =>
    constructor
    · intro _ a b hab hb; omega
    · intro _; rfl
  | succ n ih =>
    change ((oneHistory H n x, pairHistory H n n x) : OneHistory n × PairHistory n) =
      (oneHistory H n z, pairHistory H n n z) ↔ _
    simp only [Prod.mk.injEq, ih, pairHistory_eq_iff]
    rw [sameOne_succ_iff_fixedPair]
    exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

end ThreeUniformDiaries.DenseMatrix
