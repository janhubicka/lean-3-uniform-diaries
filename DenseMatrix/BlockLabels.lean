import DenseMatrix.HistoryRestriction
import Mathlib

/-!
# The concrete triangular tables and pair words of the block diary

A table is literally Q(n+1) = Q(n) × 2^n. No arbitrary
nontriangular entries are introduced. The first three columns
are fixed to zero. A pair word has the initial marker bits and
thereafter reads a column of its later endpoint, exactly as in
the manuscript. This module is independent of the TR theorem.
-/
namespace ThreeUniformDiaries.DenseMatrix
namespace BlockLabels

def Table : Nat → Type
  | 0 => Unit
  | n+1 => Table n × (Fin n → Bool)

def tableFintype : (n : Nat) → Fintype (Table n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    letI : Fintype (Table n) := tableFintype n
    inferInstanceAs (Fintype (Table n × (Fin n → Bool)))

instance (n : Nat) : Fintype (Table n) := tableFintype n

def zeroTable : (n : Nat) → Table n
  | 0 => ()
  | n+1 => (zeroTable n,fun _ => false)

def parent (n : Nat) (t : Table (n+1)) : Table n := t.1
abbrev restrictTable := @restrictHistory Table parent

def append (n : Nat) (t : Table n) (c : Fin n → Bool) : Table (n+1) := (t,c)

theorem prefix_self (n : Nat) (t : Table n) :
    restrictTable n n (le_refl n) t = t :=
  restrictHistory_self parent n t

theorem prefix_step {i j : Nat} (h : i ≤ j) (t : Table (j+1)) :
    restrictTable i (j+1) (by omega) t = restrictTable i j h (parent j t) :=
  restrictHistory_step parent h t

theorem prefix_trans {i j k : Nat} (h : i ≤ j) (h' : j ≤ k) (t : Table k) :
    restrictTable i j h (restrictTable j k h' t) = restrictTable i k (h.trans h') t :=
  restrictHistory_trans parent h h' t

theorem prefix_append (n : Nat) (t : Table n) (c : Fin n → Bool) :
    restrictTable n (n+1) (Nat.le_succ n) (append n t c) = t := by
  rw [prefix_step (le_refl n),prefix_self]
  rfl

def columnBit : (n : Nat) → Table n → Nat → Nat → Bool
  | 0,_,_,_ => false
  | n+1,t,j,i =>
    if j = n then
      if hi : i < n then t.2 ⟨i,hi⟩ else false
    else columnBit n t.1 j i

theorem columnBit_append_old (n : Nat) (t : Table n) (c : Fin n → Bool)
    (j i : Nat) (hj : j < n) :
    columnBit (n+1) (append n t c) j i = columnBit n t j i := by
  simp [columnBit,append,show j ≠ n by omega]

theorem columnBit_append_new (n : Nat) (t : Table n) (c : Fin n → Bool)
    (i : Nat) (hi : i < n) :
    columnBit (n+1) (append n t c) n i = c ⟨i,hi⟩ := by
  simp [columnBit,append,hi]

theorem columnBit_prefix {i j : Nat} (h : i ≤ j) (t : Table j)
    (u v : Nat) (hu : u < i) :
    columnBit i (restrictTable i j h t) u v = columnBit j t u v := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      rw [prefix_self]
    · have h' : i ≤ j := by omega
      rw [prefix_step h']
      exact (ih h' (parent j t)).trans
        (columnBit_append_old j t.1 t.2 u v (hu.trans_le h')).symm

def ColumnLex {n : Nat} (c d : Fin n → Bool) : Prop :=
  ∃ i : Fin n, c i = false ∧ d i = true ∧ ∀ j : Fin n, j < i → c j = d j

def tableLex : (n : Nat) → Table n → Table n → Prop
  | 0,_,_ => False
  | n+1,s,t => tableLex n s.1 t.1 ∨ (s.1 = t.1 ∧ ColumnLex s.2 t.2)

theorem tableLex_irrefl (n : Nat) (s : Table n) : ¬ tableLex n s s := by
  induction n with
  | zero => exact id
  | succ n ih =>
    rintro (h | ⟨_,i,hf,ht,_⟩)
    · exact ih s.1 h
    · rw [hf] at ht
      contradiction

theorem tableLex_append (n : Nat) (s t : Table n) (c d : Fin n → Bool) :
    tableLex (n+1) (append n s c) (append n t d) ↔
      tableLex n s t ∨ (s=t ∧ ColumnLex c d) :=
  Iff.rfl

theorem constant_columns_lex (n : Nat) (hn : 0 < n) (sigma : Bool) :
    ColumnLex (fun _ : Fin n => !sigma) (fun _ : Fin n => sigma) ↔ sigma = true := by
  cases sigma with
  | false =>
    constructor
    · rintro ⟨i,hf,ht,_⟩
      contradiction
    · intro h
      contradiction
  | true =>
    constructor
    · intro _
      rfl
    · intro _
      refine ⟨⟨0,hn⟩,rfl,rfl,?_⟩
      intro j hj
      have hh : j.val < 0 := hj
      omega

theorem constant_columns_ne (n : Nat) (hn : 0 < n) (sigma : Bool) :
    (fun _ : Fin n => !sigma) ≠ (fun _ : Fin n => sigma) := by
  intro h
  have he := congrFun h ⟨0,hn⟩
  cases sigma <;> contradiction

def Permitted (n : Nat) (t : Table n) : Prop :=
  ∀ h : 3 ≤ n, restrictTable 3 n h t = zeroTable 3

theorem permitted_append (n : Nat) (hn : 3 ≤ n) (t : Table n)
    (ht : Permitted n t) (c : Fin n → Bool) :
    Permitted (n+1) (append n t c) := by
  intro h
  rw [prefix_step hn]
  exact ht hn

structure Label where
  length : Nat
  data : Table length
  large : 3 ≤ length
  permitted : Permitted length data

def Label.truncate (a : Label) (n : Nat) (h : n ≤ a.length) : Table n :=
  restrictTable n a.length h a.data

def Label.lex (a b : Label) : Prop :=
  if h : a.length ≤ b.length then
    tableLex a.length a.data (b.truncate a.length h) ∨
      (a.data = b.truncate a.length h ∧ a.length < b.length)
  else tableLex b.length (a.truncate b.length (Nat.le_of_lt (Nat.lt_of_not_ge h))) b.data

noncomputable def Label.sign (a b : Label) : Bool := by
  classical
  exact if a.lex b then true else false

noncomputable def pairWordBit (a b : Label) (j : Nat) : Bool :=
  if j = 0 then false else if j = 1 then a.sign b else if j = 2 then !(a.sign b)
  else if a.length < b.length then columnBit b.length b.data a.length j else false

noncomputable def pairWord (n : Nat) (a b : Label) : Fin n → Bool :=
  fun j => pairWordBit a b j.val

noncomputable def continuationBit (n : Nat) (a b : Label) : Bool :=
  if a.length = n then false else pairWordBit a b n

def wordAppend (n : Nat) (p : Fin n → Bool) (bit : Bool) : Fin (n+1) → Bool :=
  fun j => if hj : j.val < n then p ⟨j.val,hj⟩ else bit

theorem wordAppend_old (n : Nat) (p : Fin n → Bool) (bit : Bool) (j : Fin n) :
    wordAppend n p bit ⟨j.val,by omega⟩ = p j := by simp [wordAppend,j.isLt]

theorem wordAppend_new (n : Nat) (p : Fin n → Bool) (bit : Bool) :
    wordAppend n p bit ⟨n,Nat.lt_succ_self n⟩ = bit := by simp [wordAppend]

/-- Two continuing labels realizing any prescribed admissible
state and any next bit. The independent last column of the later
label is used to realize the full pair word. -/
noncomputable def availableLeft (n : Nat) (hn : 3 ≤ n) (s : Table n)
    (hs : Permitted n s) (sigma : Bool) : Label :=
  ⟨n+1,append n s (fun _ => !sigma),by omega,permitted_append n hn s hs _⟩

noncomputable def availableRight (n : Nat) (hn : 3 ≤ n) (t : Table n)
    (ht : Permitted n t) (sigma : Bool) (p : Fin n → Bool) (bit : Bool) : Label :=
  ⟨(n+1)+1,append (n+1) (append n t (fun _ => sigma)) (wordAppend n p bit),by omega,
    permitted_append (n+1) (by omega) _ (permitted_append n hn t ht _) _⟩

theorem available_left_prefix (n : Nat) (hn : 3 ≤ n) (s : Table n)
    (hs : Permitted n s) (sigma : Bool) :
    (availableLeft n hn s hs sigma).truncate n (Nat.le_succ n) = s :=
  prefix_append n s _

theorem available_right_prefix (n : Nat) (hn : 3 ≤ n) (t : Table n)
    (ht : Permitted n t) (sigma : Bool) (p : Fin n → Bool) (bit : Bool) :
    (availableRight n hn t ht sigma p bit).truncate n (by change n ≤ n+1+1; omega) = t := by
  change restrictTable n ((n+1)+1) (by omega) (append (n+1) (append n t (fun _ => sigma)) (wordAppend n p bit)) = _
  rw [← prefix_trans (Nat.le_succ n) (Nat.le_succ (n+1)),prefix_append,prefix_append]

theorem available_sign (n : Nat) (hn : 3 ≤ n) (s t : Table n)
    (hs : Permitted n s) (ht : Permitted n t) (sigma : Bool)
    (p : Fin n → Bool) (bit : Bool)
    (hcompat : s ≠ t → (tableLex n s t ↔ sigma = true)) :
    (availableLeft n hn s hs sigma).sign (availableRight n hn t ht sigma p bit) = sigma := by
  classical
  let a := availableLeft n hn s hs sigma
  let b := availableRight n hn t ht sigma p bit
  have hlex : a.lex b ↔ sigma = true := by
    have hle : a.length ≤ b.length := by change n+1 ≤ n+1+1; omega
    unfold Label.lex
    rw [dif_pos hle]
    change (tableLex (n+1) (append n s (fun _ => !sigma))
      (restrictTable (n+1) ((n+1)+1) (Nat.le_succ (n+1)) (append (n+1)
        (append n t (fun _ => sigma)) (wordAppend n p bit))) ∨
      (append n s (fun _ => !sigma) =
        restrictTable (n+1) ((n+1)+1) (Nat.le_succ (n+1)) (append (n+1)
          (append n t (fun _ => sigma)) (wordAppend n p bit)) ∧ _)) ↔ _
    rw [prefix_append]
    have hne : append n s (fun _ => !sigma) ≠ append n t (fun _ => sigma) := by
      intro he
      have hh : (fun _ : Fin n => !sigma) = (fun _ : Fin n => sigma) :=
        congrArg (fun z : Table (n+1) => z.2) he
      exact constant_columns_ne n (by omega) sigma hh
    simp only [hne,false_and,or_false,tableLex_append]
    by_cases he : s = t
    · subst t
      have hh := tableLex_irrefl n s
      simp only [hh,false_or,true_and]
      exact constant_columns_lex n (by omega) sigma
    · simpa only [he,false_and,or_false] using hcompat he
  change a.sign b = sigma
  unfold Label.sign
  by_cases he : a.lex b
  · rw [if_pos he]
    exact (hlex.mp he).symm
  · rw [if_neg he]
    cases sigma with
    | false => rfl
    | true => exact (he (hlex.mpr rfl)).elim

theorem designated_pair_available (n : Nat) (hn : 3 ≤ n) (s t : Table n)
    (hs : Permitted n s) (ht : Permitted n t) (sigma : Bool)
    (p : Fin n → Bool)
    (hp0 : p ⟨0,by omega⟩ = false)
    (hp1 : p ⟨1,by omega⟩ = sigma)
    (hp2 : p ⟨2,by omega⟩ = !sigma)
    (hcompat : s ≠ t → (tableLex n s t ↔ sigma = true))
    (bit : Bool) :
    ∃ a b : Label, ∃ ha : n < a.length, ∃ hb : a.length < b.length,
      a.truncate n ha.le = s ∧ b.truncate n (ha.le.trans hb.le) = t ∧
      pairWord n a b = p ∧ continuationBit n a b = bit := by
  let a := availableLeft n hn s hs sigma
  let b := availableRight n hn t ht sigma p bit
  have ha : n < a.length := Nat.lt_succ_self n
  have hb : a.length < b.length := Nat.lt_succ_self (n+1)
  have hsign := available_sign n hn s t hs ht sigma p bit hcompat
  refine ⟨a,b,ha,hb,available_left_prefix n hn s hs sigma,
    available_right_prefix n hn t ht sigma p bit,?_,?_⟩
  · funext j
    have hj := j.isLt
    change pairWordBit a b j.val = p j
    by_cases h0 : j.val = 0
    · have hp : p j = false := (congrArg p (Fin.ext h0)).trans hp0
      simp [pairWordBit,h0,hp]
    · by_cases h1 : j.val = 1
      · have hp : p j = sigma := (congrArg p (Fin.ext h1)).trans hp1
        have hh : a.sign b = sigma := hsign
        simp [pairWordBit,h0,h1,hp,hh]
      · by_cases h2 : j.val = 2
        · have hp : p j = !sigma := (congrArg p (Fin.ext h2)).trans hp2
          have hh : a.sign b = sigma := hsign
          simp [pairWordBit,h0,h1,h2,hp,hh]
        · simp only [pairWordBit,h0,h1,h2,if_false,if_pos hb]
          change columnBit (n+1+1)
            (append (n+1) (append n t (fun _ => sigma)) (wordAppend n p bit))
            (n+1) j.val = p j
          rw [columnBit_append_new _ _ _ _ (by omega)]
          exact wordAppend_old n p bit j
  · have hn' : a.length ≠ n := by exact ne_of_gt ha
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    simp only [continuationBit,hn',if_false,pairWordBit,h0,h1,h2,if_pos hb]
    change columnBit (n+1+1)
      (append (n+1) (append n t (fun _ => sigma)) (wordAppend n p bit)) (n+1) n = bit
    rw [columnBit_append_new _ _ _ _ (Nat.lt_succ_self n)]
    exact wordAppend_new n p bit

/-- The normal leaf-edge rule and the bit prescribed at deletion. -/
def normalEdge (a b c : Label) : Bool :=
  if a.length < b.length ∧ b.length < c.length then
    columnBit c.length c.data b.length a.length
  else false

theorem deletion_bit (n : Nat) (hn : 3 ≤ n) (s a b : Label)
    (hs : s.length = n) (ha : n ≤ a.length) :
    normalEdge s a b = continuationBit n a b := by
  unfold normalEdge continuationBit
  rw [hs]
  by_cases he : a.length = n
  · simp [he]
  · have hlt : n < a.length := lt_of_le_of_ne ha (Ne.symm he)
    simp [he,hlt,pairWordBit,show n ≠ 0 by omega,show n ≠ 1 by omega,show n ≠ 2 by omega]

end BlockLabels
end ThreeUniformDiaries.DenseMatrix
