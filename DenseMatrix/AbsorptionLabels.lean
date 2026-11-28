import DenseMatrix.BlockEndClasses
import DenseMatrix.MarkerOrientation
import ThreeUniformDiaries.DiaryOneSplitNextCut
import ThreeUniformDiaries.DiaryTwoSplitNextCut

/-!
# Recursive labels for absorption with arbitrary orientations

The source's actual full types determine the split class. There
is no choice of a witness hidden in the recursion: membership
means sharing a type with some positive incidence. The common
1-split flip is epsilon. The independent pair flip is a function
of the block and the full state, so it can subsequently be
instantiated by the orientation of the designated target event.
The recursion is defined for all indices, but only active leaves
and increasing active pairs enter its correctness theorem.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority BlockLabels

namespace AbsorptionLabels

def orient (flip b : Bool) : Bool := if flip then !b else b

theorem orient_injective (flip : Bool) : Function.Injective (orient flip) := by
  intro b c h
  cases flip <;> cases b <;> cases c <;> simp_all [orient]

theorem orient_twice (flip b : Bool) : orient flip (orient flip b) = b := by
  cases flip <;> cases b <;> rfl

def inOneClass (H : Ordered3Graph Nat) (n x : Nat) : Prop :=
  ∃ y, IsLeaf H y ∧ H.edge 0 n y ∧ H.SameOneTypeBelow n x y

def inPairClass (H : Ordered3Graph Nat) (n x y : Nat) : Prop :=
  ∃ z w, z < w ∧ IsLeaf H z ∧ IsLeaf H w ∧ H.edge n z w ∧ H.SameTwoTypeBelow n x y z w

theorem one_member_congr {H : Ordered3Graph Nat} {n x y : Nat}
    (he : H.SameOneTypeBelow n x y) :
    inOneClass H n x ↔ inOneClass H n y := by
  constructor
  · rintro ⟨z,hz,hbit,ht⟩
    exact ⟨z,hz,hbit,fun _ _ hab hb => (he hab hb).symm.trans (ht hab hb)⟩
  · rintro ⟨z,hz,hbit,ht⟩
    exact ⟨z,hz,hbit,fun _ _ hab hb => (he hab hb).trans (ht hab hb)⟩

theorem pair_member_congr {H : Ordered3Graph Nat} {n x y z w : Nat}
    (he : H.SameTwoTypeBelow n x y z w) :
    inPairClass H n x y ↔ inPairClass H n z w := by
  constructor
  · rintro ⟨a,b,hab,ha,hb,hbit,ht⟩
    exact ⟨a,b,hab,ha,hb,hbit,
      ⟨fun _ _ hab hb => (he.1 hab hb).symm.trans (ht.1 hab hb),
       fun _ _ hab hb => (he.2.1 hab hb).symm.trans (ht.2.1 hab hb),
       fun _ ha => (he.2.2 ha).symm.trans (ht.2.2 ha)⟩⟩
  · rintro ⟨a,b,hab,ha,hb,hbit,ht⟩
    exact ⟨a,b,hab,ha,hb,hbit,
      ⟨fun _ _ hab hb => (he.1 hab hb).trans (ht.1 hab hb),
       fun _ _ hab hb => (he.2.1 hab hb).trans (ht.2.1 hab hb),
       fun _ ha => (he.2.2 ha).trans (ht.2.2 ha)⟩⟩

theorem positive_one_member {H : Ordered3Graph Nat} {n x : Nat}
    (hx : IsLeaf H x) (he : H.edge 0 n x) : inOneClass H n x :=
  ⟨x,hx,he,fun _ _ _ _ => Iff.rfl⟩

theorem positive_pair_member {H : Ordered3Graph Nat} {n x y : Nat}
    (hxy : x < y) (hx : IsLeaf H x) (hy : IsLeaf H y) (he : H.edge n x y) :
    inPairClass H n x y :=
  ⟨x,y,hxy,hx,hy,he,⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩⟩

structure State (n : Nat) where
  tableAt : Nat → Table n
  wordAt : Nat → Nat → (Fin n → Bool)

def State.pairState {n : Nat} (S : State n) (x y : Nat) : PairState n :=
  (S.tableAt x,S.tableAt y,S.wordAt x y)

noncomputable def initialWord (H : Ordered3Graph Nat) (epsilon : Bool) (x y : Nat) :
    Fin 3 → Bool :=
  fun j => if j.val = 0 then false
    else if j.val = 1 then orient epsilon (edgeBit H 1 x y)
    else !(orient epsilon (edgeBit H 1 x y))

noncomputable def initial (H : Ordered3Graph Nat) (epsilon : Bool) : State 3 :=
  ⟨fun _ => zeroTable 3,initialWord H epsilon⟩

noncomputable def column (H : Ordered3Graph Nat) (epsilon : Bool) (n : Nat)
    (S : State n) (x : Nat) : Fin n → Bool := by
  classical
  exact if IsOneSplit H n then
    fun j => if j.val = 0 ∧ inOneClass H n x then orient epsilon (edgeBit H 0 n x) else false
  else if IsLeaf H n then S.wordAt n x
  else fun _ => false

noncomputable def nextBit (H : Ordered3Graph Nat)
    (delta : ∀ n, PairState n → Bool) (n : Nat) (S : State n) (x y : Nat) : Bool := by
  classical
  exact if IsTwoSplit H n then
    if inPairClass H n x y then orient (delta n (S.pairState x y)) (edgeBit H n x y) else false
  else if IsLeaf H n then edgeBit H n x y else false

noncomputable def next (H : Ordered3Graph Nat) (epsilon : Bool)
    (delta : ∀ n, PairState n → Bool) (n : Nat) (S : State n) : State (n+1) :=
  ⟨fun x => append n (S.tableAt x) (column H epsilon n S x),
   fun x y => wordAppend n (S.wordAt x y) (nextBit H delta n S x y)⟩

noncomputable def stages (H : Ordered3Graph Nat) (epsilon : Bool)
    (delta : ∀ n, PairState n → Bool) : (k : Nat) → State (k+3)
  | 0 => initial H epsilon
  | k+1 => next H epsilon delta (k+3) (stages H epsilon delta k)

theorem append_eq_iff (n : Nat) (s t : Table n) (c d : Fin n → Bool) :
    append n s c = append n t d ↔ s=t ∧ c=d := by
  constructor
  · intro h
    exact ⟨congrArg (fun z : Table (n+1) => z.1) h,
      congrArg (fun z : Table (n+1) => z.2) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem wordAppend_eq_iff (n : Nat) (p q : Fin n → Bool) (b c : Bool) :
    wordAppend n p b = wordAppend n q c ↔ p=q ∧ b=c := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · funext j
      have hh := congrFun h (⟨j.val,by omega⟩ : Fin (n+1))
      exact (wordAppend_old n p b j).symm.trans (hh.trans (wordAppend_old n q c j))
    · have hh := congrFun h (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1))
      exact (wordAppend_new n p b).symm.trans (hh.trans (wordAppend_new n q c))
  · rintro ⟨rfl,rfl⟩
    rfl

theorem next_one_eq_iff (H : Ordered3Graph Nat) (epsilon : Bool)
    (delta : ∀ n, PairState n → Bool) (n : Nat) (S : State n) (x y : Nat) :
    (next H epsilon delta n S).tableAt x = (next H epsilon delta n S).tableAt y ↔
      S.tableAt x = S.tableAt y ∧ column H epsilon n S x = column H epsilon n S y :=
  append_eq_iff n _ _ _ _

theorem next_pair_eq_iff (H : Ordered3Graph Nat) (epsilon : Bool)
    (delta : ∀ n, PairState n → Bool) (n : Nat) (S : State n) (x y z w : Nat) :
    (next H epsilon delta n S).pairState x y = (next H epsilon delta n S).pairState z w ↔
      S.pairState x y = S.pairState z w ∧
      column H epsilon n S x = column H epsilon n S z ∧
      column H epsilon n S y = column H epsilon n S w ∧
      nextBit H delta n S x y = nextBit H delta n S z w := by
  constructor
  · intro h
    have h1 := (next_one_eq_iff H epsilon delta n S x z).mp (congrArg Prod.fst h)
    have h2 := (next_one_eq_iff H epsilon delta n S y w).mp (congrArg (fun p => p.2.1) h)
    have h3 := (wordAppend_eq_iff n _ _ _ _).mp (congrArg (fun p => p.2.2) h)
    exact ⟨Prod.ext h1.1 (Prod.ext h2.1 h3.1),h1.2,h2.2,h3.2⟩
  · rintro ⟨h,h1,h2,h3⟩
    exact Prod.ext
      ((next_one_eq_iff H epsilon delta n S x z).mpr ⟨congrArg Prod.fst h,h1⟩)
      (Prod.ext
        ((next_one_eq_iff H epsilon delta n S y w).mpr ⟨congrArg (fun p => p.2.1) h,h2⟩)
        ((wordAppend_eq_iff n _ _ _ _).mpr ⟨congrArg (fun p => p.2.2) h,h3⟩))

theorem column_split_eq_iff (H : Ordered3Graph Nat) (epsilon : Bool)
    (n : Nat) (S : State n) (x y : Nat) (hm : IsOneSplit H n)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (ht : H.SameOneTypeBelow n x y) :
    column H epsilon n S x = column H epsilon n S y ↔
      (H.edge 0 n x ↔ H.edge 0 n y) := by
  classical
  have he := one_member_congr ht
  by_cases hc : inOneClass H n x
  · have hc' := he.mp hc
    constructor
    · intro h
      let j : Fin n := ⟨0,by have hh := hm.1; omega⟩
      have hh := congrFun h j
      have hb : orient epsilon (edgeBit H 0 n x) = orient epsilon (edgeBit H 0 n y) := by
        simpa [column,hm,hc,hc',j] using hh
      exact (edgeBit_eq_iff H 0 n x 0 n y).mp (orient_injective epsilon hb)
    · intro h
      have hb := (edgeBit_eq_iff H 0 n x 0 n y).mpr h
      funext j
      simp [column,hm,hc,hc',hb]
  · have hc' : ¬ inOneClass H n y := fun hh => hc (he.mpr hh)
    have h1 : ¬ H.edge 0 n x := fun h => hc (positive_one_member hx h)
    have h2 : ¬ H.edge 0 n y := fun h => hc' (positive_one_member hy h)
    constructor
    · intro _
      exact iff_of_false h1 h2
    · intro _
      funext j
      simp [column,hm,hc,hc']

theorem nextBit_split_eq_iff (H : Ordered3Graph Nat)
    (delta : ∀ n, PairState n → Bool) (n : Nat) (S : State n) (x y z w : Nat)
    (hm : IsTwoSplit H n) (hxy : x < y) (hzw : z < w)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) (hw : IsLeaf H w)
    (ht : H.SameTwoTypeBelow n x y z w) (hstate : S.pairState x y = S.pairState z w) :
    nextBit H delta n S x y = nextBit H delta n S z w ↔ (H.edge n x y ↔ H.edge n z w) := by
  classical
  have he := pair_member_congr ht
  by_cases hc : inPairClass H n x y
  · have hc' := he.mp hc
    simp only [nextBit,if_pos hm,if_pos hc,if_pos hc',hstate]
    exact ⟨fun h => (edgeBit_eq_iff H n x y n z w).mp (orient_injective _ h),
      fun h => congrArg (orient _) ((edgeBit_eq_iff H n x y n z w).mpr h)⟩
  · have hc' : ¬ inPairClass H n z w := fun hh => hc (he.mpr hh)
    have h1 : ¬ H.edge n x y := fun h => hc (positive_pair_member hxy hx hy h)
    have h2 : ¬ H.edge n z w := fun h => hc' (positive_pair_member hzw hz hw h)
    constructor
    · intro _
      exact iff_of_false h1 h2
    · intro _
      simp [nextBit,hm,hc,hc']

end AbsorptionLabels
end ThreeUniformDiaries.DenseMatrix
