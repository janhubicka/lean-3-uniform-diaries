import DenseMatrix.Histories
import DenseMatrix.MeetBridge

/-! Canonical history decoding and recursive successor maps.
No consistency restriction is imposed on raw history nodes. -/

namespace ThreeUniformDiaries.DenseMatrix

open Ordered3Graph

def oneEntry : (n : Nat) → OneHistory n → (j : Nat) → j < n → PairHistory j
  | 0, _, j, hj => False.elim (Nat.not_lt_zero j hj)
  | n + 1, q, j, hj =>
    if h : j = n then h.symm ▸ q.2 else oneEntry n q.1 j (by omega)

def enumEntry : (n : Nat) → EnumHistory n → (j : Nat) → j < n → OneHistory j
  | 0, _, j, hj => False.elim (Nat.not_lt_zero j hj)
  | n + 1, q, j, hj =>
    if h : j = n then h.symm ▸ q.2 else enumEntry n q.1 j (by omega)

theorem oneEntry_history (H : Ordered3Graph Nat) (n x j : Nat) (hj : j < n) :
    oneEntry n (oneHistory H n x) j hj = pairHistory H j j x := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j = n
    · subst j
      simp [oneEntry, oneHistory]
    · have hj' : j < n := by omega
      simpa [oneEntry, oneHistory, h] using ih hj'

theorem enumEntry_history (H : Ordered3Graph Nat) (n j : Nat) (hj : j < n) :
    enumEntry n (enumHistory H n) j hj = oneHistory H j j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j = n
    · subst j
      simp [enumEntry, enumHistory]
    · have hj' : j < n := by omega
      simpa [enumEntry, enumHistory, h] using ih hj'

/-- A general branch is a sequence of raw one-history entries. It is
not required to be the sequence of actual histories of its decoded graph. -/
def decodeBranch (b : (k : Nat) → OneHistory k) : Ordered3Graph Nat where
  edge i j k := i < j ∧ ∃ h : j < k, pairBit j (oneEntry k (b k) j h) i = true

theorem decode_canonical (H : Ordered3Graph Nat) (i j k : Nat)
    (hij : i < j) (hjk : j < k) :
    (decodeBranch (fun k => oneHistory H k k)).edge i j k ↔ H.edge i j k := by
  classical
  change (i < j ∧ ∃ h : j < k,
    pairBit j (oneEntry k (oneHistory H k k) j h) i = true) ↔ _
  simp only [oneEntry_history, pairBit_pairHistory H j i j k hij, hij, hjk, true_and]
  simp [edgeBit]

/-- A literal successor in each tree, with the dependent product type
made explicit for the kernel and simplifier. -/
def pairChild (n : Nat) (p u v : PairHistory n) (b : Bool) : PairHistory (n+1) :=
  (p,u,v,b)

def oneChild (n : Nat) (q : OneHistory n) (p : PairHistory n) : OneHistory (n+1) :=
  (q,p)

def enumChild (n : Nat) (s : EnumHistory n) (q : OneHistory n) : EnumHistory (n+1) :=
  (s,q)

/-- Data extracted from an infinite strong vector subtree.
Each successor selector chooses an extension at the next selected
level. Injectivity here is the consequence of disjoint immediate cones;
the geometric construction of these selectors is a separate obligation. -/
structure HistorySelection where
  level : Nat → Nat
  increasing : StrictMono level
  pairRoot : PairHistory (level 0)
  oneRoot : OneHistory (level 0)
  enumRoot : EnumHistory (level 0)
  selectPair : (n : Nat) → PairHistory (level n + 1) → PairHistory (level (n+1))
  selectOne : (n : Nat) → OneHistory (level n + 1) → OneHistory (level (n+1))
  selectEnum : (n : Nat) → EnumHistory (level n + 1) → EnumHistory (level (n+1))
  pair_inj : ∀ n, Function.Injective (selectPair n)
  one_inj : ∀ n, Function.Injective (selectOne n)
  enum_inj : ∀ n, Function.Injective (selectEnum n)

namespace HistorySelection

def mapPair (S : HistorySelection) : (n : Nat) → PairHistory n → PairHistory (S.level n)
  | 0, _ => S.pairRoot
  | n+1, p => S.selectPair n (pairChild _ (mapPair S n p.1)
      (mapPair S n p.2.1) (mapPair S n p.2.2.1) p.2.2.2)

def mapOne (S : HistorySelection) : (n : Nat) → OneHistory n → OneHistory (S.level n)
  | 0, _ => S.oneRoot
  | n+1, q => S.selectOne n (oneChild _ (mapOne S n q.1) (S.mapPair n q.2))

def mapEnum (S : HistorySelection) : (n : Nat) → EnumHistory n → EnumHistory (S.level n)
  | 0, _ => S.enumRoot
  | n+1, s => S.selectEnum n (enumChild _ (mapEnum S n s.1) (S.mapOne n s.2))

/-- The manuscript's hat map lands immediately after a selected level,
not at the next selected level. -/
def mapVertex (S : HistorySelection) (n : Nat) (s : EnumHistory (n+1)) :
    EnumHistory (S.level n + 1) :=
  enumChild _ (S.mapEnum n s.1) (S.mapOne n s.2)

theorem mapPair_injective (S : HistorySelection) (n : Nat) :
    Function.Injective (S.mapPair n) := by
  induction n with
  | zero =>
    intro a b _
    change Unit at a b
    cases a; cases b; rfl
  | succ n ih =>
    intro a b h
    change PairHistory n × PairHistory n × PairHistory n × Bool at a b
    have hh := S.pair_inj n h
    change ((S.mapPair n a.1, S.mapPair n a.2.1, S.mapPair n a.2.2.1, a.2.2.2) :
      PairHistory (S.level n) × PairHistory (S.level n) × PairHistory (S.level n) × Bool) =
      (S.mapPair n b.1, S.mapPair n b.2.1, S.mapPair n b.2.2.1, b.2.2.2) at hh
    rcases Prod.mk.inj hh with ⟨h1, hrest⟩
    rcases Prod.mk.inj hrest with ⟨h2, hrest⟩
    rcases Prod.mk.inj hrest with ⟨h3,h4⟩
    exact Prod.ext (ih h1) (Prod.ext (ih h2) (Prod.ext (ih h3) h4))

theorem mapOne_injective (S : HistorySelection) (n : Nat) :
    Function.Injective (S.mapOne n) := by
  induction n with
  | zero =>
    intro a b _
    change Unit at a b
    cases a; cases b; rfl
  | succ n ih =>
    intro a b h
    change OneHistory n × PairHistory n at a b
    have hh := S.one_inj n h
    change ((S.mapOne n a.1, S.mapPair n a.2) :
      OneHistory (S.level n) × PairHistory (S.level n)) =
      (S.mapOne n b.1, S.mapPair n b.2) at hh
    exact Prod.ext (ih (congrArg Prod.fst hh))
      (S.mapPair_injective n (congrArg Prod.snd hh))

theorem mapVertex_injective (S : HistorySelection) (n : Nat)
    (he : Function.Injective (S.mapEnum n)) : Function.Injective (S.mapVertex n) := by
  intro a b h
  change EnumHistory n × OneHistory n at a b
  change ((S.mapEnum n a.1, S.mapOne n a.2) :
    EnumHistory (S.level n) × OneHistory (S.level n)) =
    (S.mapEnum n b.1, S.mapOne n b.2) at h
  exact Prod.ext (he (congrArg Prod.fst h))
    (S.mapOne_injective n (congrArg Prod.snd h))

theorem mapEnum_injective (S : HistorySelection) (n : Nat) :
    Function.Injective (S.mapEnum n) := by
  induction n with
  | zero =>
    intro a b _
    change Unit at a b
    cases a; cases b; rfl
  | succ n ih =>
    intro a b h
    exact S.mapVertex_injective n ih (S.enum_inj n h)

end HistorySelection
end ThreeUniformDiaries.DenseMatrix
