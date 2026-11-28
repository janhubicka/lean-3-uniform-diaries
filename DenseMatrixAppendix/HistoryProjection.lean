import DenseMatrixAppendix.BlockBoundary
import DenseMatrix.FiniteStemMaps

/-! The relative projections of raw history nodes to block labels.

Use the number of levels beyond the fixed physical cut as the
recursion parameter. The output length grows from the block
length, which is generally much smaller than the physical cut.
All identities are about actual triangular tables and pair words,
not an alternative abstract representation.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority BlockLabels

namespace Projection

structure Base (c n : Nat) where
  table : OneHistory c → Table n
  word : PairHistory c → (Fin n → Bool)
  c_ge : 3 ≤ c
  n_ge : 3 ≤ n
  permitted : ∀ p, Permitted n (table p)
  zero_bit : ∀ p, word p ⟨0,by omega⟩ = pairBit c p 0

noncomputable def blockBase (k : Nat) : Base (BlockBoundary.start k) (k+3) where
  table := BlockBoundary.tableBase k
  word := BlockBoundary.wordBase k
  c_ge := BlockBoundary.start_ge_three k
  n_ge := by omega
  permitted := BlockBoundary.tableBase_permitted k
  zero_bit := BlockBoundary.wordBase_zero k

/-- Initial words for an arbitrary diary at the three markers.
For unrealized histories the first bit is still retained. -/
def markerWord (p : PairHistory 3) : Fin 3 → Bool :=
  fun i => if i.val = 0 then pairBit 3 p 0
    else if i.val = 1 then pairBit 3 p 1 else !(pairBit 3 p 1)

def markerBase : Base 3 3 where
  table := fun _ => zeroTable 3
  word := markerWord
  c_ge := le_rfl
  n_ge := le_rfl
  permitted := fun _ => zero_permitted 3
  zero_bit := fun _ => rfl

variable {c n : Nat} (B : Base c n)

def word : (k : Nat) → PairHistory (c+k) → Fin (n+k) → Bool
  | 0,p => B.word p
  | k+1,p => wordAppend (n+k) (word k p.1) p.2.2.2

def table : (k : Nat) → OneHistory (c+k) → Table (n+k)
  | 0,p => B.table p
  | k+1,p => append (n+k) (table k p.1) (word B k p.2)

theorem permitted_table (k : Nat) (p : OneHistory (c+k)) :
    Permitted (n+k) (table B k p) := by
  induction k with
  | zero => exact B.permitted p
  | succ k ih =>
    exact permitted_append (n+k) (by have h := B.n_ge; omega) _ (ih p.1) _

theorem word_zero (k : Nat) (p : PairHistory (c+k)) :
    word B k p ⟨0,by have h := B.n_ge; omega⟩ = pairBit (c+k) p 0 := by
  induction k with
  | zero => exact B.zero_bit p
  | succ k ih =>
    change wordAppend (n+k) (word B k p.1) p.2.2.2 _ = _
    rw [wordAppend_old (n+k) _ _ (⟨0,by have h := B.n_ge; omega⟩ : Fin (n+k))]
    rw [ih]
    have hc : c+k ≠ 0 := by have h := B.c_ge; omega
    simp [pairBit,Ne.symm hc]

/-- Every newly appended projected bit is exactly the bit at the
corresponding physical history index. -/
theorem word_new (k j : Nat) (hj : j < k) (p : PairHistory (c+k)) :
    word B k p ⟨n+j,by omega⟩ = pairBit (c+k) p (c+j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : j = k
    · subst j
      change wordAppend (n+k) (word B k p.1) p.2.2.2 _ = _
      rw [wordAppend_new]
      simp [pairBit]
    · have hj' : j < k := by omega
      change wordAppend (n+k) (word B k p.1) p.2.2.2 _ = _
      rw [wordAppend_old (n+k) _ _ (⟨n+j,by omega⟩ : Fin (n+k)),ih hj' p.1]
      simp [pairBit,he]

theorem word_prefix {i j : Nat} (h : i ≤ j) (p : PairHistory (c+j)) (a : Fin (n+i)) :
    word B i (restrictPair (c+i) (c+j) (by omega) p) a =
      word B j p ⟨a.val,by have h' := a.isLt; omega⟩ := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    subst i
    rw [restrictPair_self]
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      rw [restrictPair_self]
    · have hj : i ≤ j := by omega
      change word B i (restrictPair (c+i) (c+j+1) _ p) a =
        wordAppend (n+j) (word B j p.1) p.2.2.2 _
      rw [restrictPair_step (show c+i ≤ c+j by omega)]
      change word B i (restrictPair (c+i) (c+j) _ p.1) a =
        wordAppend (n+j) (word B j p.1) p.2.2.2 _
      exact (ih hj p.1).trans (wordAppend_old (n+j) _ _ ⟨a.val,by have h' := a.isLt; omega⟩).symm

theorem table_prefix {i j : Nat} (h : i ≤ j) (p : OneHistory (c+j)) :
    restrictTable (n+i) (n+j) (by omega) (table B j p) =
      table B i (restrictOne (c+i) (c+j) (by omega) p) := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    subst i
    rw [prefix_self,restrictOne_self]
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      rw [prefix_self,restrictOne_self]
    · have hj : i ≤ j := by omega
      change restrictTable (n+i) (n+j+1) _ (append (n+j) (table B j p.1) (word B j p.2)) =
        table B i (restrictOne (c+i) (c+j+1) _ p)
      rw [prefix_step (show n+i ≤ n+j by omega),
        restrictOne_step (show c+i ≤ c+j by omega)]
      exact ih hj p.1

/-- A projected column is the projected pair history in that
column. This is the identity needed for the history-map formula. -/
theorem table_new_column (k j : Nat) (hj : j < k) (p : OneHistory (c+k))
    (a : Fin (n+j)) :
    columnBit (n+k) (table B k p) (n+j) a.val =
      word B j (oneEntry (c+k) p (c+j) (by omega)) a := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : j = k
    · subst j
      change columnBit (n+k+1) (append (n+k) (table B k p.1) (word B k p.2)) _ _ = _
      rw [columnBit_append_new _ _ _ _ a.isLt]
      simp [oneEntry]
    · have hj' : j < k := by omega
      change columnBit (n+k+1) (append (n+k) (table B k p.1) (word B k p.2)) _ _ = _
      rw [columnBit_append_old _ _ _ _ _ (by omega),ih hj' p.1]
      simp [oneEntry,he]

/-- Convenient absolute-index wrapper for the paper's pi_1, pi_2. -/
abbrev translate {c n : Nat} (i : Nat) : Nat := n + (i-c)

def wordAt (i : Nat) (hi : c ≤ i) (p : PairHistory i) : Fin (translate (c := c) (n := n) i) → Bool :=
  word B (i-c) ((show i = c+(i-c) by omega) ▸ p)

def tableAt (i : Nat) (hi : c ≤ i) (p : OneHistory i) : Table (translate (c := c) (n := n) i) :=
  table B (i-c) ((show i = c+(i-c) by omega) ▸ p)

theorem translate_strict {i j : Nat} (hi : c ≤ i) (hij : i < j) :
    translate (c := c) (n := n) i < translate (c := c) (n := n) j := by
  unfold translate
  omega

theorem tableAt_permitted (i : Nat) (hi : c ≤ i) (p : OneHistory i) :
    Permitted (translate (c := c) (n := n) i) (tableAt B i hi p) :=
  permitted_table B _ _

end Projection
end ThreeUniformDiaries.DenseMatrix.Appendix
