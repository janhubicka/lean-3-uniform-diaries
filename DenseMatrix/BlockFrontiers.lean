import DenseMatrix.BlockEventData
import DenseMatrix.RefinementCuts

/-! Exact block-boundary classification by all past positive
split incidences. At a boundary, accumulated singleton tests
recover the table prefix and accumulated pair tests plus the
initial sign recover the full pair state. This induction uses
the complete refinement theorem and the actual deletion
identities; there is no assumption of actual type-meet preservation. -/
namespace ThreeUniformDiaries.DenseMatrix
namespace BlockLabels
open BinaryRefinement

def activePairOf (n : Nat) (a b : Label) (ha : n ≤ a.length) (hab : Earlier a b) :
    ActivePair n :=
  ⟨⟨a,ha⟩,⟨b,ha.trans hab.length_le⟩,hab⟩

def PastOne (k : Nat) (a b : Label) : Prop :=
  ∀ j < k, ∀ ha : j+3 ≤ a.length, ∀ hb : j+3 ≤ b.length,
    ∀ e : OneEvent (j+3),
      Positive (oldClass (j+3)) (j+4) (oneFeature (j+3)) e.val ⟨a,ha⟩ ↔
      Positive (oldClass (j+3)) (j+4) (oneFeature (j+3)) e.val ⟨b,hb⟩

def PastPair (k : Nat) (a b c d : Label) (hab : Earlier a b) (hcd : Earlier c d) : Prop :=
  a.sign b = c.sign d ∧
    ∀ j < k, ∀ ha : j+3 ≤ a.length, ∀ hc : j+3 ≤ c.length,
      ∀ e : PairEvent (j+3),
        Positive (oldPair (j+3)) (pairWidth (j+3)) (pairFeature (j+3)) e.val
          (activePairOf (j+3) a b ha hab) ↔
        Positive (oldPair (j+3)) (pairWidth (j+3)) (pairFeature (j+3)) e.val
          (activePairOf (j+3) c d hc hcd)

theorem fullOne_iff_end (n : Nat) (a b : Active n)
    (h : oldClass n a = oldClass n b) :
    endClass n a = endClass n b ↔
      ∀ e : OneEvent n,
        Positive (oldClass n) (n+1) (oneFeature n) e.val a ↔
        Positive (oldClass n) (n+1) (oneFeature n) e.val b := by
  have he := features_iff_all_events (oldClass n) (n+1) (oneFeature n) a b h
  constructor
  · intro hh e
    have hf : oneFeature n a = oneFeature n b := congrArg (fun x => x.2) hh
    exact he.mp hf e.val ((mem_events _ _ _ _).mpr e.property)
  · intro hh
    have hf := he.mpr (fun e he => hh ⟨e,(mem_events _ _ _ _).mp he⟩)
    exact Prod.ext h hf

theorem fullPair_iff_end (n : Nat) (p q : ActivePair n)
    (h : oldPair n p = oldPair n q) :
    endPair n p = endPair n q ↔
      ∀ e : PairEvent n,
        Positive (oldPair n) (pairWidth n) (pairFeature n) e.val p ↔
        Positive (oldPair n) (pairWidth n) (pairFeature n) e.val q := by
  have he := features_iff_all_events (oldPair n) (pairWidth n) (pairFeature n) p q h
  constructor
  · intro hh e
    exact he.mp ((endPair_eq_iff n p q).mp hh).2 e.val
      ((mem_events _ _ _ _).mpr e.property)
  · intro hh
    exact (endPair_eq_iff n p q).mpr ⟨h,
      he.mpr (fun e he => hh ⟨e,(mem_events _ _ _ _).mp he⟩)⟩

theorem pastOne_iff (k : Nat) (a b : Label)
    (ha : k+3 ≤ a.length) (hb : k+3 ≤ b.length) :
    PastOne k a b ↔ a.truncate (k+3) ha = b.truncate (k+3) hb := by
  induction k with
  | zero =>
    have he : a.truncate 3 ha = b.truncate 3 hb :=
      (a.permitted ha).trans (b.permitted hb).symm
    exact iff_of_true (fun j hj => (Nat.not_lt_zero j hj).elim) he
  | succ k ih =>
    have ha' : k+3 < a.length := by omega
    have hb' : k+3 < b.length := by omega
    let x : Active (k+3) := ⟨a,ha'.le⟩
    let y : Active (k+3) := ⟨b,hb'.le⟩
    have old := ih ha'.le hb'.le
    have step := continuing_end_iff (k+3) x y ha' hb'
    constructor
    · intro h
      have hp : PastOne k a b := fun j hj => h j (hj.trans (Nat.lt_succ_self k))
      have h0 : oldClass (k+3) x = oldClass (k+3) y := old.mp hp
      have h1 := (fullOne_iff_end (k+3) x y h0).mpr
        (fun e => h k (Nat.lt_succ_self k) ha'.le hb'.le e)
      exact step.mp h1
    · intro h
      have hend := step.mpr h
      have h0 : oldClass (k+3) x = oldClass (k+3) y :=
        congrArg (fun p : Table (k+3) × (Fin (k+4) → Bool) => p.1) hend
      have hp := old.mpr h0
      have hcur := (fullOne_iff_end (k+3) x y h0).mp hend
      intro j hj hja hjb e
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | he
      · exact hp j hlt hja hjb e
      · subst j
        exact hcur e

theorem word_three_iff (a b c d : Label) :
    pairWord 3 a b = pairWord 3 c d ↔ a.sign b = c.sign d := by
  constructor
  · intro h
    have he := congrFun h (⟨1,by decide⟩ : Fin 3)
    simpa [pairWord,pairWordBit] using he
  · intro h
    funext j
    have hj := j.isLt
    have he : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases he with he | he | he <;> simp [pairWord,pairWordBit,he,h]

theorem oldPair_three_iff (p q : ActivePair 3) :
    oldPair 3 p = oldPair 3 q ↔ p.left.val.sign p.right.val = q.left.val.sign q.right.val := by
  have h1 : oldClass 3 p.left = oldClass 3 q.left :=
    (p.left.val.permitted p.left.property).trans (q.left.val.permitted q.left.property).symm
  have h2 : oldClass 3 p.right = oldClass 3 q.right :=
    (p.right.val.permitted p.right.property).trans (q.right.val.permitted q.right.property).symm
  constructor
  · intro h
    exact (word_three_iff _ _ _ _).mp (congrArg (fun z : PairState 3 => z.2.2) h)
  · intro h
    exact Prod.ext h1 (Prod.ext h2 ((word_three_iff _ _ _ _).mpr h))

theorem pastPair_iff (k : Nat) (a b c d : Label)
    (hab : Earlier a b) (hcd : Earlier c d)
    (ha : k+3 ≤ a.length) (hc : k+3 ≤ c.length) :
    PastPair k a b c d hab hcd ↔
      oldPair (k+3) (activePairOf (k+3) a b ha hab) =
      oldPair (k+3) (activePairOf (k+3) c d hc hcd) := by
  induction k with
  | zero =>
    have he := oldPair_three_iff (activePairOf 3 a b ha hab) (activePairOf 3 c d hc hcd)
    exact ⟨fun h => he.mpr h.1,
      fun h => ⟨he.mp h,fun j hj => (Nat.not_lt_zero j hj).elim⟩⟩
  | succ k ih =>
    have ha' : k+3 < a.length := by omega
    have hc' : k+3 < c.length := by omega
    let p := activePairOf (k+3) a b ha'.le hab
    let q := activePairOf (k+3) c d hc'.le hcd
    have old := ih ha'.le hc'.le
    have step := continuing_pair_iff (k+3) p q ha' hc'
    constructor
    · intro h
      have hp : PastPair k a b c d hab hcd :=
        ⟨h.1,fun j hj => h.2 j (hj.trans (Nat.lt_succ_self k))⟩
      have h0 : oldPair (k+3) p = oldPair (k+3) q := old.mp hp
      have h1 := (fullPair_iff_end (k+3) p q h0).mpr
        (fun e => h.2 k (Nat.lt_succ_self k) ha'.le hc'.le e)
      exact step.mp h1
    · intro h
      have hend := step.mpr h
      have h0 : oldPair (k+3) p = oldPair (k+3) q := ((endPair_eq_iff _ _ _).mp hend).1
      have hp := old.mpr h0
      have hcur := (fullPair_iff_end (k+3) p q h0).mp hend
      refine ⟨hp.1,?_⟩
      intro j hj hja hjc e
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | he
      · exact hp.2 j hlt hja hjc e
      · subst j
        exact hcur e

/-- The complete old pair state always determines the two
singleton signatures, before any processing of the current block. -/
theorem pastPair_coordinates (k : Nat) (a b c d : Label)
    (hab : Earlier a b) (hcd : Earlier c d)
    (ha : k+3 ≤ a.length) (hc : k+3 ≤ c.length)
    (h : PastPair k a b c d hab hcd) : PastOne k a c ∧ PastOne k b d := by
  have he := (pastPair_iff k a b c d hab hcd ha hc).mp h
  exact ⟨(pastOne_iff k a c ha hc).mpr (congrArg (fun z : PairState (k+3) => z.1) he),
    (pastOne_iff k b d (ha.trans hab.length_le) (hc.trans hcd.length_le)).mpr
      (congrArg (fun z : PairState (k+3) => z.2.1) he)⟩

end BlockLabels
end ThreeUniformDiaries.DenseMatrix
