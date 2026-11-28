import DenseMatrix.CanonicalHistory

/-! Uniform restriction calculus for all three history trees.
The proof uses the actual parent operation, rather than imposing
consistency on raw history entries. -/

namespace ThreeUniformDiaries.DenseMatrix

def restrictHistory {F : Nat → Type} (parent : ∀ n, F (n+1) → F n)
    (i : Nat) : (j : Nat) → i ≤ j → F j → F i
  | 0, h, x => (Nat.eq_zero_of_le_zero h).symm ▸ x
  | j+1, h, x =>
    if e : i = j+1 then e.symm ▸ x
    else restrictHistory parent i j (by omega) (parent j x)

@[simp] theorem restrictHistory_self {F : Nat → Type}
    (parent : ∀ n, F (n+1) → F n) (i : Nat) (x : F i) :
    restrictHistory parent i i (le_refl i) x = x := by
  cases i <;> simp [restrictHistory]

theorem restrictHistory_step {F : Nat → Type}
    (parent : ∀ n, F (n+1) → F n) {i j : Nat} (h : i ≤ j) (x : F (j+1)) :
    restrictHistory parent i (j+1) (by omega) x =
      restrictHistory parent i j h (parent j x) := by
  simp [restrictHistory, show i ≠ j+1 by omega]

theorem restrictHistory_trans {F : Nat → Type}
    (parent : ∀ n, F (n+1) → F n) {i j k : Nat}
    (hij : i ≤ j) (hjk : j ≤ k) (x : F k) :
    restrictHistory parent i j hij (restrictHistory parent j k hjk x) =
      restrictHistory parent i k (hij.trans hjk) x := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    subst j
    have hi : i = 0 := by omega
    subst i
    simp
  | succ k ih =>
    by_cases he : j = k+1
    · subst j
      rw [restrictHistory_self]
    · have h : j ≤ k := by omega
      rw [restrictHistory_step parent h, restrictHistory_step parent (hij.trans h)]
      exact ih h (parent k x)

def pairParent (n : Nat) (p : PairHistory (n+1)) : PairHistory n := p.1
def oneParent (n : Nat) (q : OneHistory (n+1)) : OneHistory n := q.1
def enumParent (n : Nat) (s : EnumHistory (n+1)) : EnumHistory n := s.1

abbrev restrictPair := @restrictHistory PairHistory pairParent
abbrev restrictOne := @restrictHistory OneHistory oneParent
abbrev restrictEnum := @restrictHistory EnumHistory enumParent

theorem restrict_pairHistory (H : Ordered3Graph Nat) {i j : Nat} (h : i ≤ j)
    (x y : Nat) :
    restrictPair i j h (pairHistory H j x y) = pairHistory H i x y := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      simp
    · have h' : i ≤ j := by omega
      rw [restrictHistory_step pairParent h']
      exact ih h'

theorem restrict_oneHistory (H : Ordered3Graph Nat) {i j : Nat} (h : i ≤ j)
    (x : Nat) :
    restrictOne i j h (oneHistory H j x) = oneHistory H i x := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      simp
    · have h' : i ≤ j := by omega
      rw [restrictHistory_step oneParent h']
      exact ih h'

theorem restrict_enumHistory (H : Ordered3Graph Nat) {i j : Nat} (h : i ≤ j) :
    restrictEnum i j h (enumHistory H j) = enumHistory H i := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      simp
    · have h' : i ≤ j := by omega
      rw [restrictHistory_step enumParent h']
      exact ih h'

theorem pairBit_restrict {i j a : Nat} (h : i ≤ j) (ha : a < i) (p : PairHistory j) :
    pairBit i (restrictPair i j h p) a = pairBit j p a := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      simp
    · have h' : i ≤ j := by omega
      rw [restrictHistory_step pairParent h']
      have hh := ih h' (pairParent j p)
      simpa [pairBit, pairParent, show a ≠ j by omega] using hh

theorem oneEntry_restrict {i j a : Nat} (h : i ≤ j) (ha : a < i) (p : OneHistory j) :
    oneEntry i (restrictOne i j h p) a ha = oneEntry j p a (by omega) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      simp
    · have h' : i ≤ j := by omega
      rw [restrictHistory_step oneParent h']
      have hh := ih h' (oneParent j p)
      simpa [oneEntry, oneParent, show a ≠ j by omega] using hh

theorem enumEntry_restrict {i j a : Nat} (h : i ≤ j) (ha : a < i) (p : EnumHistory j) :
    enumEntry i (restrictEnum i j h p) a ha = enumEntry j p a (by omega) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      simp
    · have h' : i ≤ j := by omega
      rw [restrictHistory_step enumParent h']
      have hh := ih h' (enumParent j p)
      simpa [enumEntry, enumParent, show a ≠ j by omega] using hh

/-- General iteration of the immediate selected-parent law. -/
theorem map_restrictHistory {F : Nat → Type} (parent : ∀ n, F (n+1) → F n)
    (l : Nat → Nat) (hl : StrictMono l)
    (map : ∀ n, F n → F (l n))
    (hstep : ∀ n (x : F (n+1)),
      restrictHistory parent (l n) (l (n+1)) (hl.monotone (by omega)) (map (n+1) x) =
        map n (parent n x))
    {i j : Nat} (h : i ≤ j) (x : F j) :
    restrictHistory parent (l i) (l j) (hl.monotone h) (map j x) =
      map i (restrictHistory parent i j h x) := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      simp
    · have h' : i ≤ j := by omega
      rw [← restrictHistory_trans parent (hl.monotone h') (hl.monotone (Nat.le_succ j))]
      rw [hstep, ih h', restrictHistory_step parent h']

namespace HistorySelection

/-- The geometric content still to be discharged by a genuine strong
subtree: every selector lies above its prescribed immediate successor.
No claim about actual selected carriers is made in this record. -/
structure Extends (S : HistorySelection) : Prop where
  pair : ∀ n (p : PairHistory (S.level n + 1)),
    restrictPair (S.level n+1) (S.level (n+1))
      (S.increasing (Nat.lt_succ_self n)) (S.selectPair n p) = p
  one : ∀ n (q : OneHistory (S.level n + 1)),
    restrictOne (S.level n+1) (S.level (n+1))
      (S.increasing (Nat.lt_succ_self n)) (S.selectOne n q) = q
  enum : ∀ n (s : EnumHistory (S.level n + 1)),
    restrictEnum (S.level n+1) (S.level (n+1))
      (S.increasing (Nat.lt_succ_self n)) (S.selectEnum n s) = s

theorem mapPair_parent (S : HistorySelection) (hs : S.Extends) (n : Nat)
    (p : PairHistory (n+1)) :
    restrictPair (S.level n) (S.level (n+1)) (S.increasing.monotone (Nat.le_succ n))
      (S.mapPair (n+1) p) = S.mapPair n (pairParent n p) := by
  rw [← restrictHistory_trans pairParent (Nat.le_succ (S.level n))
    (S.increasing (Nat.lt_succ_self n))]
  change restrictPair (S.level n) (S.level n+1) _
    (restrictPair (S.level n+1) (S.level (n+1)) _
      (S.selectPair n (pairChild _ (S.mapPair n p.1)
        (S.mapPair n p.2.1) (S.mapPair n p.2.2.1) p.2.2.2))) = _
  rw [hs.pair, restrictHistory_step pairParent (le_refl _), restrictHistory_self]
  rfl

theorem mapOne_parent (S : HistorySelection) (hs : S.Extends) (n : Nat)
    (p : OneHistory (n+1)) :
    restrictOne (S.level n) (S.level (n+1)) (S.increasing.monotone (Nat.le_succ n))
      (S.mapOne (n+1) p) = S.mapOne n (oneParent n p) := by
  rw [← restrictHistory_trans oneParent (Nat.le_succ (S.level n))
    (S.increasing (Nat.lt_succ_self n))]
  change restrictOne (S.level n) (S.level n+1) _
    (restrictOne (S.level n+1) (S.level (n+1)) _
      (S.selectOne n (oneChild _ (S.mapOne n p.1) (S.mapPair n p.2)))) = _
  rw [hs.one, restrictHistory_step oneParent (le_refl _), restrictHistory_self]
  rfl

theorem mapEnum_parent (S : HistorySelection) (hs : S.Extends) (n : Nat)
    (p : EnumHistory (n+1)) :
    restrictEnum (S.level n) (S.level (n+1)) (S.increasing.monotone (Nat.le_succ n))
      (S.mapEnum (n+1) p) = S.mapEnum n (enumParent n p) := by
  rw [← restrictHistory_trans enumParent (Nat.le_succ (S.level n))
    (S.increasing (Nat.lt_succ_self n))]
  change restrictEnum (S.level n) (S.level n+1) _
    (restrictEnum (S.level n+1) (S.level (n+1)) _
      (S.selectEnum n (enumChild _ (S.mapEnum n p.1) (S.mapOne n p.2)))) = _
  rw [hs.enum, restrictHistory_step enumParent (le_refl _), restrictHistory_self]
  rfl

theorem mapPair_restrict (S : HistorySelection) (hs : S.Extends)
    {i j : Nat} (h : i ≤ j) (p : PairHistory j) :
    restrictPair (S.level i) (S.level j) (S.increasing.monotone h) (S.mapPair j p) =
      S.mapPair i (restrictPair i j h p) :=
  map_restrictHistory pairParent S.level S.increasing S.mapPair (S.mapPair_parent hs) h p

theorem mapOne_restrict (S : HistorySelection) (hs : S.Extends)
    {i j : Nat} (h : i ≤ j) (p : OneHistory j) :
    restrictOne (S.level i) (S.level j) (S.increasing.monotone h) (S.mapOne j p) =
      S.mapOne i (restrictOne i j h p) :=
  map_restrictHistory oneParent S.level S.increasing S.mapOne (S.mapOne_parent hs) h p

theorem mapEnum_restrict (S : HistorySelection) (hs : S.Extends)
    {i j : Nat} (h : i ≤ j) (p : EnumHistory j) :
    restrictEnum (S.level i) (S.level j) (S.increasing.monotone h) (S.mapEnum j p) =
      S.mapEnum i (restrictEnum i j h p) :=
  map_restrictHistory enumParent S.level S.increasing S.mapEnum (S.mapEnum_parent hs) h p

theorem mapPair_selectedBit (S : HistorySelection) (hs : S.Extends)
    {i j : Nat} (h : i < j) (p : PairHistory j) :
    pairBit (S.level j) (S.mapPair j p) (S.level i) = pairBit j p i := by
  have hij : i+1 ≤ j := by omega
  let q := restrictPair (i+1) j hij p
  have h1 := pairBit_restrict (S.increasing.monotone hij)
    (S.increasing (Nat.lt_succ_self i)) (S.mapPair j p)
  rw [S.mapPair_restrict hs hij] at h1
  rw [← h1, ← pairBit_restrict hij (Nat.lt_succ_self i) p]
  change pairBit (S.level (i+1))
    (S.selectPair i (pairChild _ (S.mapPair i q.1) (S.mapPair i q.2.1)
      (S.mapPair i q.2.2.1) q.2.2.2)) (S.level i) = pairBit (i+1) q i
  have hh := pairBit_restrict (S.increasing (Nat.lt_succ_self i))
    (Nat.lt_succ_self (S.level i))
    (S.selectPair i (pairChild _ (S.mapPair i q.1) (S.mapPair i q.2.1)
      (S.mapPair i q.2.2.1) q.2.2.2))
  rw [hs.pair] at hh
  rw [← hh]
  simp [pairBit, pairChild]

theorem mapOne_selectedEntry (S : HistorySelection) (hs : S.Extends)
    {i j : Nat} (h : i < j) (p : OneHistory j) :
    oneEntry (S.level j) (S.mapOne j p) (S.level i) (S.increasing h) =
      S.mapPair i (oneEntry j p i h) := by
  have hij : i+1 ≤ j := by omega
  let q := restrictOne (i+1) j hij p
  have h1 := oneEntry_restrict (S.increasing.monotone hij)
    (S.increasing (Nat.lt_succ_self i)) (S.mapOne j p)
  rw [S.mapOne_restrict hs hij] at h1
  rw [← h1, ← oneEntry_restrict hij (Nat.lt_succ_self i) p]
  change oneEntry (S.level (i+1))
    (S.selectOne i (oneChild _ (S.mapOne i q.1) (S.mapPair i q.2))) (S.level i) _ =
      S.mapPair i (oneEntry (i+1) q i _)
  have hh := oneEntry_restrict (S.increasing (Nat.lt_succ_self i))
    (Nat.lt_succ_self (S.level i))
    (S.selectOne i (oneChild _ (S.mapOne i q.1) (S.mapPair i q.2)))
  rw [hs.one] at hh
  rw [← hh]
  simp [oneEntry, oneChild]

end HistorySelection
end ThreeUniformDiaries.DenseMatrix
