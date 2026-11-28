import Mathlib

/-! Explicit pair-separation certificate for the two finite
eight-leaf diagrams. There are 28 ordered leaf pairs, 25 initial
pair tests and two final independent tests. Use kernel decide,
not native_decide. Only the small finite pair index set is
enumerated, never all possible 45-vertex ternary graphs. -/
namespace ThreeUniformDiaries.DenseMatrix
namespace OptimalArity

abbrev Pair := Fin 28

def left : Pair → Nat := ![0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,3,3,3,3,4,4,4,5,5,6]
def right : Pair → Nat := ![1,2,3,4,5,6,7,2,3,4,5,6,7,3,4,5,6,7,4,5,6,7,5,6,7,6,7,7]
def group : Pair → Nat := ![24,0,1,2,3,4,5,6,7,8,9,10,11,24,12,13,14,15,16,17,18,19,25,20,21,22,23,25]

def tail (reverse : Bool) (p : Pair) : Nat :=
  if p.val = 13 then (if reverse then 26 else 25)
  else if p.val = 27 then (if reverse then 25 else 26)
  else 27

def bit (reverse : Bool) (e : Nat) (p : Pair) : Bool :=
  if e < 25 then decide (group p = e) else decide (tail reverse p = e)

def first (reverse : Bool) (p q : Pair) : Nat :=
  if p = q then 27 else
  if group p ≠ group q then min (group p) (group q)
  else if group p = 24 then (if reverse then 26 else 25)
  else (if reverse then 25 else 26)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem pair_ordered : ∀ p : Pair, left p < right p ∧ right p < 8 := by decide

theorem pair_unique : ∀ p q : Pair, left p = left q → right p = right q → p = q := by
  decide

theorem pair_covers : ∀ a b : Fin 8, a < b → ∃ p : Pair, left p = a.val ∧ right p = b.val := by
  decide

theorem first_bound : ∀ reverse : Bool, ∀ p q : Pair, p ≠ q → first reverse p q < 27 := by
  decide

theorem first_self (reverse : Bool) (p : Pair) : first reverse p p = 27 := by
  simp [first]

/-- All earlier bit tests agree, including the case of a pair
compared with itself. The finite quantifier over e is deliberately
bounded by 27. -/
theorem prefix_certificate : ∀ reverse : Bool, ∀ p q : Pair, ∀ e : Fin 27,
    e.val < first reverse p q → bit reverse e.val p = bit reverse e.val q := by
  intro reverse p
  cases reverse <;> fin_cases p <;> decide

theorem difference_certificate : ∀ reverse : Bool, ∀ p q : Pair,
    p ≠ q → bit reverse (first reverse p q) p ≠ bit reverse (first reverse p q) q := by
  intro reverse p
  cases reverse <;> fin_cases p <;> decide

theorem positive_certificate : ∀ reverse : Bool, ∀ p q : Pair, ∀ e : Fin 27,
    bit reverse e.val p = true → bit reverse e.val q = true → e.val ≤ first reverse p q := by
  intro reverse p
  cases reverse <;> fin_cases p <;> decide

theorem witness_certificate : ∀ reverse : Bool, ∀ e : Fin 27,
    ∃ p q : Pair, p ≠ q ∧ first reverse p q = e.val := by
  intro reverse e
  cases reverse <;> fin_cases e <;> decide

def swapIndex (e : Nat) : Nat := if e=25 then 26 else if e=26 then 25 else e

theorem first_swap : ∀ p q : Pair, first true p q = swapIndex (first false p q) := by
  decide

theorem bit_swap : ∀ e : Fin 27, ∀ p : Pair,
    bit true (swapIndex e.val) p = bit false e.val p := by decide

/-- Precisely the two disjoint pairs in each distinguished
class generate its final split. -/
theorem special_first_25 : ∀ p q : Pair,
    first false p q = 25 ↔ (p.val=0 ∧ q.val=13) ∨ (p.val=13 ∧ q.val=0) := by decide

theorem special_first_26 : ∀ p q : Pair,
    first false p q = 26 ↔ (p.val=22 ∧ q.val=27) ∨ (p.val=27 ∧ q.val=22) := by decide

end OptimalArity
end ThreeUniformDiaries.DenseMatrix
