import DenseMatrixAppendix.AnchoredLift

/-!
# Prescribed levels and padding in the actual history towers

A raw history node may be extended through any number of skipped
levels. The inserted pair bits and one-history columns are common
to all nodes at a given skipped level. The genuine selected child
at the beginning of each interval is never changed.

For the marker projection, raw filler columns have normalized
marker bits; we need only prescribe their bit at the spectator
position 3. This is sufficient for the cross-edge obstruction.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority BlockLabels
namespace Padding

/-- Extend a node by repeatedly applying a prescribed right inverse
of the parent maps. The starting rank and ending rank are literal. -/
def extendHistory {F : Nat → Type} (step : ∀ n, F n → F (n+1))
    (i : Nat) (x : F i) : (j : Nat) → i ≤ j → F j
  | 0,h => (Nat.eq_zero_of_le_zero h) ▸ x
  | j+1,h => if e : i = j+1 then e ▸ x
      else step j (extendHistory step i x j (by omega))

@[simp] theorem extend_self {F : Nat → Type}
    (step : ∀ n, F n → F (n+1)) (i : Nat) (x : F i) :
    extendHistory step i x i le_rfl = x := by
  cases i <;> simp [extendHistory]

theorem extend_step {F : Nat → Type}
    (step : ∀ n, F n → F (n+1)) {i j : Nat} (h : i ≤ j) (x : F i) :
    extendHistory step i x (j+1) (h.trans (Nat.le_succ j)) =
      step j (extendHistory step i x j h) := by
  simp [extendHistory,show i ≠ j+1 by omega]

theorem restrict_extend_middle {F : Nat → Type}
    (parent : ∀ n, F (n+1) → F n)
    (step : ∀ n, F n → F (n+1))
    (hstep : ∀ n x, parent n (step n x) = x)
    {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k) (x : F i) :
    restrictHistory parent j k hjk (extendHistory step i x k (hij.trans hjk)) =
      extendHistory step i x j hij := by
  induction k with
  | zero =>
    have he : j = 0 := by omega
    subst j
    rw [restrictHistory_self]
  | succ k ih =>
    by_cases he : j = k+1
    · subst j
      rw [restrictHistory_self]
    · have hj : j ≤ k := by omega
      rw [restrictHistory_step parent hj,extend_step step (hij.trans hj),hstep]
      exact ih hj

theorem restrict_extend {F : Nat → Type}
    (parent : ∀ n, F (n+1) → F n)
    (step : ∀ n, F n → F (n+1))
    (hstep : ∀ n x, parent n (step n x) = x)
    {i j : Nat} (hij : i ≤ j) (x : F i) :
    restrictHistory parent i j hij (extendHistory step i x j hij) = x := by
  exact (restrict_extend_middle parent step hstep le_rfl hij x).trans (extend_self step i x)

theorem extend_injective {F : Nat → Type}
    (parent : ∀ n, F (n+1) → F n)
    (step : ∀ n, F n → F (n+1))
    (hstep : ∀ n x, parent n (step n x) = x)
    {i j : Nat} (hij : i ≤ j) :
    Function.Injective (fun x : F i => extendHistory step i x j hij) := by
  intro x y h
  exact (restrict_extend parent step hstep hij x).symm.trans
    ((congrArg (restrictHistory parent i j hij) h).trans
      (restrict_extend parent step hstep hij y))

/-- A raw pair history with arbitrarily prescribed bits, including
the bit at rank 3. The other two entries do not affect its word. -/
def bitHistory (b : Nat → Bool) : (n : Nat) → PairHistory n
  | 0 => ()
  | n+1 => pairChild n (bitHistory b n) (bitHistory b n) (bitHistory b n) (b n)

theorem bitHistory_bit (b : Nat → Bool) (n a : Nat) (ha : a < n) :
    pairBit n (bitHistory b n) a = b a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : a = n
    · subst a
      simp [bitHistory,pairBit,pairChild]
    · simp [bitHistory,pairBit,pairChild,he,ih (by omega)]

def pairStep (b : Nat → Bool) (n : Nat) (p : PairHistory n) : PairHistory (n+1) :=
  pairChild n p (bitHistory (fun _ => false) n) (bitHistory (fun _ => false) n) (b n)

def oneStep (col : Nat → Nat → Bool) (n : Nat) (q : OneHistory n) : OneHistory (n+1) :=
  oneChild n q (bitHistory (col n) n)

def zeroOne : (n : Nat) → OneHistory n
  | 0 => ()
  | n+1 => oneChild n (zeroOne n) (bitHistory (fun _ => false) n)

def enumStep (n : Nat) (s : EnumHistory n) : EnumHistory (n+1) :=
  enumChild n s (zeroOne n)

theorem pairStep_parent (b : Nat → Bool) (n : Nat) (p : PairHistory n) :
    pairParent n (pairStep b n p) = p := rfl

theorem oneStep_parent (col : Nat → Nat → Bool) (n : Nat) (q : OneHistory n) :
    oneParent n (oneStep col n q) = q := rfl

theorem enumStep_parent (n : Nat) (s : EnumHistory n) :
    enumParent n (enumStep n s) = s := rfl

/-- A skipped pair bit is exactly the prescribed filler bit. -/
theorem extendPair_bit (b : Nat → Bool) {i j a : Nat}
    (hij : i ≤ j) (hia : i ≤ a) (haj : a < j) (p : PairHistory i) :
    pairBit j (extendHistory (pairStep b) i p j hij) a = b a := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hij' : i ≤ j := by omega
    rw [extend_step (pairStep b) hij']
    by_cases he : a = j
    · subst a
      simp [pairStep,pairBit,pairChild]
    · simp only [pairStep,pairChild,pairBit,if_neg he]
      exact ih hij' (by omega)

/-- A skipped column is literally the common raw pair-history node
chosen at that level. -/
theorem extendOne_entry (col : Nat → Nat → Bool) {i j a : Nat}
    (hij : i ≤ j) (hia : i ≤ a) (haj : a < j) (p : OneHistory i) :
    oneEntry j (extendHistory (oneStep col) i p j hij) a haj = bitHistory (col a) a := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hij' : i ≤ j := by omega
    rw [extend_step (oneStep col) hij']
    by_cases he : a = j
    · subst a
      simp [oneEntry,oneStep,oneChild]
    · simp only [oneEntry,oneStep,oneChild,dif_neg he]
      exact ih hij' (by omega)

/-- The actual history-selection interface accepts arbitrary selected
levels with arbitrary common unused bits and raw unused columns.
Injectivity follows from the checked restriction left inverses. -/
def selection (l : Nat → Nat) (hl : StrictMono l) (h0 : l 0 = 0)
    (b : Nat → Bool) (col : Nat → Nat → Bool) : HistorySelection where
  level := l
  increasing := hl
  pairRoot := h0.symm ▸ (() : PairHistory 0)
  oneRoot := h0.symm ▸ (() : OneHistory 0)
  enumRoot := h0.symm ▸ (() : EnumHistory 0)
  selectPair := fun n p => extendHistory (pairStep b) (l n+1) p (l (n+1)) (hl (Nat.lt_succ_self n))
  selectOne := fun n p => extendHistory (oneStep col) (l n+1) p (l (n+1)) (hl (Nat.lt_succ_self n))
  selectEnum := fun n p => extendHistory enumStep (l n+1) p (l (n+1)) (hl (Nat.lt_succ_self n))
  pair_inj := fun n => extend_injective pairParent (pairStep b) (pairStep_parent b) (hl (Nat.lt_succ_self n))
  one_inj := fun n => extend_injective oneParent (oneStep col) (oneStep_parent col) (hl (Nat.lt_succ_self n))
  enum_inj := fun n => extend_injective enumParent enumStep enumStep_parent (hl (Nat.lt_succ_self n))

theorem selection_extends (l : Nat → Nat) (hl : StrictMono l) (h0 : l 0 = 0)
    (b : Nat → Bool) (col : Nat → Nat → Bool) :
    (selection l hl h0 b col).Extends := by
  constructor
  · intro n p
    exact restrict_extend pairParent (pairStep b) (pairStep_parent b) (hl (Nat.lt_succ_self n)) p
  · intro n p
    exact restrict_extend oneParent (oneStep col) (oneStep_parent col) (hl (Nat.lt_succ_self n)) p
  · intro n p
    exact restrict_extend enumParent enumStep enumStep_parent (hl (Nat.lt_succ_self n)) p

section Readout
variable (l : Nat → Nat) (hl : StrictMono l) (h0 : l 0 = 0)
variable (b : Nat → Bool) (col : Nat → Nat → Bool)

local notation "S" => selection l hl h0 b col

/-- Reading any later mapped pair history at a skipped coordinate
gives its common padding bit, not a selected source edge. -/
theorem mappedPair_gap_bit {u i a : Nat}
    (hui : u+1 ≤ i) (hua : l u < a) (hau : a < l (u+1))
    (p : PairHistory i) :
    pairBit (l i) ((S).mapPair i p) a = b a := by
  have h := hl.monotone hui
  have ha : a < l i := hau.trans_le h
  have hr := pairBit_restrict h hau ((S).mapPair i p)
  have hre : restrictPair (l (u+1)) (l i) (hl.monotone hui) ((S).mapPair i p) =
      (S).mapPair (u+1) (restrictPair (u+1) i hui p) :=
    (S).mapPair_restrict (selection_extends l hl h0 b col) hui p
  rw [hre] at hr
  rw [← hr]
  change pairBit (l (u+1))
    ((S).mapPair (u+1) (restrictPair (u+1) i hui p)) a = b a
  rw [HistorySelection.mapPair]
  exact extendPair_bit b (hl (Nat.lt_succ_self u)) hua hau _

/-- The corresponding statement for a skipped column, valid for
every later mapped singleton history. -/
theorem mappedOne_gap_entry {u i a : Nat}
    (hui : u+1 ≤ i) (hua : l u < a) (hau : a < l (u+1))
    (p : OneHistory i) :
    oneEntry (l i) ((S).mapOne i p) a (hau.trans_le (hl.monotone hui)) =
      bitHistory (col a) a := by
  have hr := oneEntry_restrict (hl.monotone hui) hau ((S).mapOne i p)
  have hre : restrictOne (l (u+1)) (l i) (hl.monotone hui) ((S).mapOne i p) =
      (S).mapOne (u+1) (restrictOne (u+1) i hui p) :=
    (S).mapOne_restrict (selection_extends l hl h0 b col) hui p
  rw [hre] at hr
  rw [← hr]
  change oneEntry (l (u+1))
    ((S).mapOne (u+1) (restrictOne (u+1) i hui p)) a hau = _
  rw [HistorySelection.mapOne]
  exact extendOne_entry col (hl (Nat.lt_succ_self u)) hua hau _

end Readout
end Padding
end ThreeUniformDiaries.DenseMatrix.Appendix
