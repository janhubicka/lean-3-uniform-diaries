import DenseMatrix.BlockLabels

/-!
# End classes and terminal deletion in the actual block labels

All facts here concern the literal table/word construction, not
an assumed partition schedule. The terminal flag is essential:
equality of end classes isolates a terminal label and, for
continuing labels, is exactly equality of the extended prefixes.
-/
namespace ThreeUniformDiaries.DenseMatrix
namespace BlockLabels

theorem restrict_zero (i j : Nat) (h : i ≤ j) :
    restrictTable i j h (zeroTable j) = zeroTable i := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    rw [prefix_self]
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      rw [prefix_self]
    · have hh : i ≤ j := by omega
      rw [prefix_step hh]
      exact ih hh

theorem zero_permitted (n : Nat) : Permitted n (zeroTable n) :=
  fun h => restrict_zero 3 n h

theorem prefix_parent (n : Nat) (t : Table (n+1)) :
    restrictTable n (n+1) (Nat.le_succ n) t = t.1 := by
  rw [prefix_step (le_refl n),prefix_self]
  rfl

theorem Label.truncate_trans (a : Label) {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ a.length) :
    restrictTable i j hij (a.truncate j hj) = a.truncate i (hij.trans hj) :=
  prefix_trans hij hj a.data

theorem Label.ext_of_data {a b : Label} (h : a.length = b.length)
    (he : HEq a.data b.data) : a = b := by
  cases a with
  | mk i s hi hs =>
    cases b with
    | mk j t hj ht =>
      change i = j at h
      subst j
      have hh : s = t := eq_of_heq he
      subst t
      rfl

theorem label_same_terminal {a b : Label} {n : Nat}
    (ha : a.length = n) (hb : b.length = n)
    (he : a.truncate n ha.ge = b.truncate n hb.ge) : a = b := by
  cases a with
  | mk i s hi hs =>
    cases b with
    | mk j t hj ht =>
      change i = n at ha
      change j = n at hb
      subst i
      subst j
      change restrictTable n n _ s = restrictTable n n _ t at he
      rw [prefix_self,prefix_self] at he
      subst t
      rfl

theorem next_prefix_column (a : Label) (n : Nat) (h : n+1 ≤ a.length) :
    a.truncate (n+1) h =
      append n (a.truncate n ((Nat.le_succ n).trans h))
        (fun j => columnBit a.length a.data n j.val) := by
  let t := a.truncate (n+1) h
  have hp : t.1 = a.truncate n ((Nat.le_succ n).trans h) :=
    (prefix_parent n t).symm.trans (a.truncate_trans (Nat.le_succ n) h)
  have hc : t.2 = fun j : Fin n => columnBit a.length a.data n j.val := by
    funext j
    have hh := columnBit_prefix h a.data n j.val (Nat.lt_succ_self n)
    change columnBit (n+1) t n j.val = _ at hh
    have h0 : columnBit (n+1) t n j.val = t.2 j := by
      change columnBit (n+1) (append n t.1 t.2) n j.val = _
      exact columnBit_append_new n t.1 t.2 j.val j.isLt
    exact h0.symm.trans hh
  exact Prod.ext hp hc

/-- Extending two distinct prefixes never changes their lexicographic
comparison. This proof does not require an enumeration order on
the tables. -/
theorem tableLex_restrict_iff {i j : Nat} (h : i ≤ j) (s t : Table j)
    (hne : restrictTable i j h s ≠ restrictTable i j h t) :
    tableLex j s t ↔ tableLex i (restrictTable i j h s) (restrictTable i j h t) := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    rw [prefix_self,prefix_self]
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      rw [prefix_self,prefix_self]
    · have hh : i ≤ j := by omega
      have hs : restrictTable i (j+1) h s = restrictTable i j hh s.1 :=
        prefix_step hh s
      have ht : restrictTable i (j+1) h t = restrictTable i j hh t.1 :=
        prefix_step hh t
      have hne' : restrictTable i j hh s.1 ≠ restrictTable i j hh t.1 := by
        intro he
        exact hne (hs.trans (he.trans ht.symm))
      have hparents : s.1 ≠ t.1 := fun he => hne' (congrArg (restrictTable i j hh) he)
      rw [hs,ht]
      change (tableLex j s.1 t.1 ∨ (s.1=t.1 ∧ ColumnLex s.2 t.2)) ↔ _
      simp only [hparents,false_and,or_false]
      exact ih hh s.1 t.1 hne'

theorem labelLex_of_distinct_cut (a b : Label) (n : Nat)
    (ha : n ≤ a.length) (hb : n ≤ b.length)
    (hne : a.truncate n ha ≠ b.truncate n hb) :
    a.lex b ↔ tableLex n (a.truncate n ha) (b.truncate n hb) := by
  unfold Label.lex
  split
  · rename_i h
    have hs : restrictTable n a.length ha a.data = a.truncate n ha := rfl
    have ht := b.truncate_trans ha h
    have hne' : restrictTable n a.length ha a.data ≠
        restrictTable n a.length ha (b.truncate a.length h) := by
      rw [hs,ht]
      exact hne
    have hd : a.data ≠ b.truncate a.length h :=
      fun he => hne' (congrArg (restrictTable n a.length ha) he)
    simp only [hd,false_and,or_false]
    simpa only [hs,ht] using tableLex_restrict_iff ha a.data (b.truncate a.length h) hne'
  · rename_i h
    have hh : b.length ≤ a.length := Nat.le_of_lt (Nat.lt_of_not_ge h)
    have hs := a.truncate_trans hb hh
    have ht : restrictTable n b.length hb b.data = b.truncate n hb := rfl
    have hne' : restrictTable n b.length hb (a.truncate b.length hh) ≠
        restrictTable n b.length hb b.data := by
      rw [hs,ht]
      exact hne
    simpa only [hs,ht] using tableLex_restrict_iff hb (a.truncate b.length hh) b.data hne'

noncomputable def localRank (a : Label) : Nat :=
  ((Fintype.equivFin (Table a.length)) a.data).val

/-- The enumeration order is by length, with arbitrary but fixed
finite ordinal labels within a length. It is NOT the order
determining Devlin signs. -/
def Earlier (a b : Label) : Prop :=
  a.length < b.length ∨ (a.length = b.length ∧ localRank a < localRank b)

theorem Earlier.length_le {a b : Label} (h : Earlier a b) :
    a.length ≤ b.length := h.elim Nat.le_of_lt (fun h => h.1.le)

theorem Earlier.ne {a b : Label} (h : Earlier a b) : a ≠ b := by
  intro he
  subst b
  rcases h with h | ⟨_,h⟩ <;> exact (Nat.lt_irrefl _ h)

theorem Earlier.trans {a b c : Label} (h : Earlier a b) (h' : Earlier b c) : Earlier a c := by
  rcases h with h | ⟨he,hr⟩
  · exact Or.inl (h.trans_le h'.length_le)
  · rcases h' with h' | ⟨he',hr'⟩
    · exact Or.inl (he.trans_lt h')
    · exact Or.inr ⟨he.trans he',hr.trans hr'⟩

theorem localRank_inj_same_length {a b : Label} (h : a.length = b.length)
    (he : localRank a = localRank b) : a = b := by
  cases a with
  | mk i s hi hs =>
    cases b with
    | mk j t hj ht =>
      change i = j at h
      subst j
      have hh : (Fintype.equivFin (Table i)) s = (Fintype.equivFin (Table i)) t :=
        Fin.ext he
      have hd := (Fintype.equivFin (Table i)).injective hh
      subst t
      rfl

theorem Earlier.total_of_ne {a b : Label} (hne : a ≠ b) :
    Earlier a b ∨ Earlier b a := by
  rcases lt_trichotomy a.length b.length with h | h | h
  · exact Or.inl (Or.inl h)
  · have hn : localRank a ≠ localRank b := fun he => hne (localRank_inj_same_length h he)
    rcases lt_or_gt_of_ne hn with hr | hr
    · exact Or.inl (Or.inr ⟨h,hr⟩)
    · exact Or.inr (Or.inr ⟨h.symm,hr⟩)
  · exact Or.inr (Or.inl h)

/-- The manuscript's c_n feature including its terminal flag. -/
def endBits (n : Nat) (a : Label) : Fin (n+1) → Bool :=
  fun j => if a.length = n then false else
    if j.val < n then columnBit a.length a.data n j.val else true

theorem endBits_terminal (n : Nat) (a : Label) (h : a.length = n) :
    endBits n a = fun _ => false := by
  funext j
  simp [endBits,h]

theorem endBits_flag (n : Nat) (a : Label) :
    endBits n a ⟨n,Nat.lt_succ_self n⟩ = if a.length = n then false else true := by
  simp [endBits]

theorem endBits_column (n : Nat) (a : Label) (h : n < a.length) (j : Fin n) :
    endBits n a ⟨j.val,by omega⟩ = columnBit a.length a.data n j.val := by
  simp [endBits,ne_of_gt h,j.isLt]

abbrev Active (n : Nat) := {a : Label // n ≤ a.length}

def oldClass (n : Nat) (a : Active n) : Table n := a.val.truncate n a.property

def endClass (n : Nat) (a : Active n) : Table n × (Fin (n+1) → Bool) :=
  (oldClass n a,endBits n a.val)

theorem endClass_terminal_unique (n : Nat) (a b : Active n)
    (ha : a.val.length = n) (he : endClass n a = endClass n b) : a = b := by
  have hbits : endBits n a.val = endBits n b.val := congrArg Prod.snd he
  have hflag := congrFun hbits (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1))
  rw [endBits_flag,endBits_flag,if_pos ha] at hflag
  have hb : b.val.length = n := by
    by_contra hn
    rw [if_neg hn] at hflag
    contradiction
  apply Subtype.ext
  exact label_same_terminal ha hb (congrArg Prod.fst he)

theorem continuing_of_equal_end (n : Nat) (a b : Active n)
    (ha : n < a.val.length) (he : endClass n a = endClass n b) :
    n < b.val.length := by
  by_contra hn
  have hb : b.val.length = n := by have hh := b.property; omega
  have he' := endClass_terminal_unique n b a hb he.symm
  have heq := congrArg (fun x : Active n => x.val.length) he'
  omega

/-- Equality of end classes of continuing labels is exactly
equality at the next table level. -/
theorem continuing_end_iff (n : Nat) (a b : Active n)
    (ha : n < a.val.length) (hb : n < b.val.length) :
    endClass n a = endClass n b ↔
      a.val.truncate (n+1) ha = b.val.truncate (n+1) hb := by
  constructor
  · intro he
    have hp : oldClass n a = oldClass n b := congrArg Prod.fst he
    have hc : endBits n a.val = endBits n b.val := congrArg Prod.snd he
    rw [next_prefix_column a.val n ha,next_prefix_column b.val n hb]
    apply Prod.ext hp
    funext j
    have hh := congrFun hc (⟨j.val,by omega⟩ : Fin (n+1))
    exact (endBits_column n a.val ha j).symm.trans (hh.trans (endBits_column n b.val hb j))
  · intro he
    apply Prod.ext
    · exact (a.val.truncate_trans (Nat.le_succ n) ha).symm.trans
        ((congrArg (restrictTable n (n+1) (Nat.le_succ n)) he).trans
          (b.val.truncate_trans (Nat.le_succ n) hb))
    · change endBits n a.val = endBits n b.val
      funext j
      by_cases hj : j.val < n
      · let k : Fin n := ⟨j.val,hj⟩
        have h1 := columnBit_prefix ha a.val.data n j.val (Nat.lt_succ_self n)
        have h2 := columnBit_prefix hb b.val.data n j.val (Nat.lt_succ_self n)
        have hh := h1.symm.trans ((congrArg (fun t => columnBit (n+1) t n j.val) he).trans h2)
        simpa [endBits,ne_of_gt ha,ne_of_gt hb,hj] using hh
      · simp [endBits,ne_of_gt ha,ne_of_gt hb,hj]

structure ActivePair (n : Nat) where
  left : Active n
  right : Active n
  ordered : Earlier left.val right.val

abbrev PairState (n : Nat) := Table n × Table n × (Fin n → Bool)

noncomputable def oldPair (n : Nat) (p : ActivePair n) : PairState n :=
  (oldClass n p.left,oldClass n p.right,pairWord n p.left.val p.right.val)

noncomputable def endPair (n : Nat) (p : ActivePair n) :
    PairState n × Bool × (Fin (n+1) → Bool) × (Fin (n+1) → Bool) :=
  (oldPair n p,continuationBit n p.left.val p.right.val,
    endBits n p.left.val,endBits n p.right.val)

theorem endPair_coordinates (n : Nat) (p q : ActivePair n) (he : endPair n p = endPair n q) :
    endClass n p.left = endClass n q.left ∧ endClass n p.right = endClass n q.right := by
  have hstate : oldPair n p = oldPair n q := congrArg Prod.fst he
  have hl : oldClass n p.left = oldClass n q.left :=
    congrArg (fun z : PairState n => z.1) hstate
  have hr : oldClass n p.right = oldClass n q.right :=
    congrArg (fun z : PairState n => z.2.1) hstate
  have hcl : endBits n p.left.val = endBits n q.left.val :=
    congrArg (fun z => z.2.2.1) he
  have hcr : endBits n p.right.val = endBits n q.right.val :=
    congrArg (fun z => z.2.2.2) he
  exact ⟨Prod.ext hl hcl,Prod.ext hr hcr⟩

theorem endPair_terminal_first (n : Nat) (p q : ActivePair n)
    (h : p.left.val.length = n) (he : endPair n p = endPair n q) :
    p.left = q.left :=
  endClass_terminal_unique n p.left q.left h (endPair_coordinates n p q he).1

theorem endPair_terminal_second (n : Nat) (p q : ActivePair n)
    (h : p.right.val.length = n) (he : endPair n p = endPair n q) :
    p.right = q.right :=
  endClass_terminal_unique n p.right q.right h (endPair_coordinates n p q he).2

def Active.continue (n : Nat) (a : Active n) (h : n < a.val.length) : Active (n+1) :=
  ⟨a.val,h⟩

def ActivePair.continue (n : Nat) (p : ActivePair n)
    (h : n < p.left.val.length) : ActivePair (n+1) :=
  ⟨Active.continue n p.left h,Active.continue n p.right (h.trans_le p.ordered.length_le),p.ordered⟩

theorem pairWord_succ (n : Nat) (a b : Label) :
    pairWord (n+1) a b = wordAppend n (pairWord n a b) (pairWordBit a b n) := by
  funext j
  by_cases hj : j.val < n
  · simp [pairWord,wordAppend,hj]
  · have he : j.val = n := by have hh := j.isLt; omega
    simp [pairWord,wordAppend,hj,he]

/-- The next-block pair state is exactly the end pair class
on surviving (continuing) pairs. -/
theorem continuing_pair_iff (n : Nat) (p q : ActivePair n)
    (hp : n < p.left.val.length) (hq : n < q.left.val.length) :
    endPair n p = endPair n q ↔
      oldPair (n+1) (ActivePair.continue n p hp) = oldPair (n+1) (ActivePair.continue n q hq) := by
  have hp' := hp.trans_le p.ordered.length_le
  have hq' := hq.trans_le q.ordered.length_le
  constructor
  · intro he
    have hc := endPair_coordinates n p q he
    have hword : pairWord n p.left.val p.right.val = pairWord n q.left.val q.right.val :=
      congrArg (fun x => x.2.2) (congrArg Prod.fst he)
    have hbit : pairWordBit p.left.val p.right.val n = pairWordBit q.left.val q.right.val n := by
      have hh : continuationBit n p.left.val p.right.val = continuationBit n q.left.val q.right.val :=
        congrArg (fun z => z.2.1) he
      simpa [continuationBit,ne_of_gt hp,ne_of_gt hq] using hh
    refine Prod.ext ((continuing_end_iff n p.left q.left hp hq).mp hc.1) (Prod.ext
      ((continuing_end_iff n p.right q.right hp' hq').mp hc.2) ?_)
    change pairWord (n+1) p.left.val p.right.val = pairWord (n+1) q.left.val q.right.val
    rw [pairWord_succ,pairWord_succ,hword,hbit]
  · intro he
    have hl : p.left.val.truncate (n+1) hp = q.left.val.truncate (n+1) hq := congrArg Prod.fst he
    have hr : p.right.val.truncate (n+1) hp' = q.right.val.truncate (n+1) hq' :=
      congrArg (fun x => x.2.1) he
    have hc := (continuing_end_iff n p.left q.left hp hq).mpr hl
    have hd := (continuing_end_iff n p.right q.right hp' hq').mpr hr
    have hw : pairWord (n+1) p.left.val p.right.val = pairWord (n+1) q.left.val q.right.val :=
      congrArg (fun x => x.2.2) he
    have hword : pairWord n p.left.val p.right.val = pairWord n q.left.val q.right.val := by
      funext j
      exact congrFun hw (⟨j.val,by omega⟩ : Fin (n+1))
    have hbit : continuationBit n p.left.val p.right.val = continuationBit n q.left.val q.right.val := by
      have hh := congrFun hw (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1))
      simpa [pairWord,continuationBit,ne_of_gt hp,ne_of_gt hq] using hh
    have hl' : oldClass n p.left = oldClass n q.left :=
      congrArg (fun z : Table n × (Fin (n+1) → Bool) => z.1) hc
    have hr' : oldClass n p.right = oldClass n q.right :=
      congrArg (fun z : Table n × (Fin (n+1) → Bool) => z.1) hd
    have hcl : endBits n p.left.val = endBits n q.left.val :=
      congrArg (fun z : Table n × (Fin (n+1) → Bool) => z.2) hc
    have hcr : endBits n p.right.val = endBits n q.right.val :=
      congrArg (fun z : Table n × (Fin (n+1) → Bool) => z.2) hd
    have hold : oldPair n p = oldPair n q := Prod.ext hl' (Prod.ext hr' hword)
    exact Prod.ext hold (Prod.ext hbit (Prod.ext hcl hcr))

/-- The edge with a coded terminal label is constant on an
end pair class, even when a surviving endpoint is another
terminal label of the same block. -/
theorem endPair_leaf_bits (n : Nat) (hn : 3 ≤ n) (s : Label) (hs : s.length = n)
    (p q : ActivePair n) (he : endPair n p = endPair n q) :
    normalEdge s p.left.val p.right.val = normalEdge s q.left.val q.right.val := by
  rw [deletion_bit n hn s p.left.val p.right.val hs p.left.property,
    deletion_bit n hn s q.left.val q.right.val hs q.left.property]
  exact congrArg (fun x => x.2.1) he

/-- For a terminal s and two continuing labels in one end
class, the incident pair words coincide. -/
theorem terminal_pairWord_equal (n : Nat) (hn : 3 ≤ n) (s : Label) (hs : s.length = n)
    (a b : Active n) (ha : n < a.val.length) (hb : n < b.val.length)
    (he : endClass n a = endClass n b) :
    pairWord n s a.val = pairWord n s b.val := by
  have hp : oldClass n a = oldClass n b := congrArg Prod.fst he
  have hc : endBits n a.val = endBits n b.val := congrArg Prod.snd he
  have hla : s.length ≤ a.val.length := by rw [hs]; exact ha.le
  have hlb : s.length ≤ b.val.length := by rw [hs]; exact hb.le
  have hcut : a.val.truncate s.length hla = b.val.truncate s.length hlb := by
    -- compare at a common rank by transport along the terminal length
    cases s with
    | mk i t hi ht =>
      change i = n at hs
      subst i
      exact hp
  have hsign : s.sign a.val = s.sign b.val := by
    classical
    have hx : s.lex a.val ↔ s.lex b.val := by
      unfold Label.lex
      rw [dif_pos hla,dif_pos hlb,hcut]
      have ha' : s.length < a.val.length := by rw [hs]; exact ha
      have hb' : s.length < b.val.length := by rw [hs]; exact hb
      simp [ha',hb']
    unfold Label.sign
    by_cases h : s.lex a.val
    · rw [if_pos h,if_pos (hx.mp h)]
    · rw [if_neg h,if_neg (fun h' => h (hx.mpr h'))]
  funext j
  have hj := j.isLt
  have h1 : s.length < a.val.length := hs ▸ ha
  have h2 : s.length < b.val.length := hs ▸ hb
  have hh := congrFun hc (⟨j.val,by omega⟩ : Fin (n+1))
  have hcol := (endBits_column n a.val ha j).symm.trans
    (hh.trans (endBits_column n b.val hb j))
  simp [pairWord,pairWordBit,hsign,hs,ha,hb,hcol]

/-- The full end-pair class of (s,a) and (s,b) agrees whenever
a,b are in one surviving end class. If they are distinct,
terminal isolation makes both labels continuing. -/
theorem endPair_leaf_columns (n : Nat) (hn : 3 ≤ n) (s : Active n)
    (hs : s.val.length = n) (a b : Active n)
    (hsa : Earlier s.val a.val) (hsb : Earlier s.val b.val)
    (he : endClass n a = endClass n b) :
    endPair n ⟨s,a,hsa⟩ = endPair n ⟨s,b,hsb⟩ := by
  by_cases hab : a = b
  · subst b
    rfl
  have ha : n < a.val.length := by
    by_contra h
    have ha' : a.val.length = n := by have hh := a.property; omega
    exact hab (endClass_terminal_unique n a b ha' he)
  have hb := continuing_of_equal_end n a b ha he
  have hw := terminal_pairWord_equal n hn s.val hs a b ha hb he
  have hp : oldClass n a = oldClass n b := congrArg Prod.fst he
  have hc : endBits n a.val = endBits n b.val := congrArg Prod.snd he
  refine Prod.ext (Prod.ext rfl (Prod.ext hp hw)) (Prod.ext ?_ (Prod.ext rfl hc))
  change continuationBit n s.val a.val = continuationBit n s.val b.val
  simp [continuationBit,hs]

end BlockLabels
end ThreeUniformDiaries.DenseMatrix
