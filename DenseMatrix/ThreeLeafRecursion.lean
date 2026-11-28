import Mathlib

/-! Executable three-leaf partition recursion from the manuscript.
Each state is an ordered list of nonempty classes, but their
order has no mathematical significance. Every actual choice
of positive side contributes separately, even if the resulting
unordered partition is the same. Pair labels 0,1,2 stand for
01,02,12. The only ordinary hyperedge may be present or absent;
after a leaf deletion at most one pair survives, so its bit
is constant on each class in either case.

The computed count below is an ordinary kernel-reducible
certificate of the finite recursion, NOT yet the identification
of this recursion with genuineDiaryTypes. -/
namespace ThreeUniformDiaries.DenseMatrix.ThreeLeafRecursion

abbrev Partition := List (List Nat)

structure State where
  one : Partition
  two : Partition
  deriving Repr, DecidableEq

def pairLeft : Nat → Nat
  | 0 => 0
  | 1 => 0
  | _ => 1

def pairRight : Nat → Nat
  | 0 => 1
  | _ => 2

def pairIndex (x y : Nat) : Nat :=
  if x = 0 then if y = 1 then 0 else 1 else 2

def classIndex (x : Nat) : Partition → Nat
  | [] => 0
  | c :: P => if c.contains x then 0 else 1 + classIndex x P

def position (order : List Nat) (x : Nat) : Nat :=
  classIndex x (order.map fun y => [y])

def compatibleClass (P : Partition) : List Nat → Bool
  | [] => true
  | p :: Q => Q.all (fun q =>
      classIndex (pairLeft p) P == classIndex (pairLeft q) P &&
      classIndex (pairRight p) P == classIndex (pairRight q) P)

def compatible (P Q : Partition) : Bool :=
  Q.all (compatibleClass P)

def replaceClass (P : Partition) (i : Nat) (a b : List Nat) : Partition :=
  P.take i ++ [a,b] ++ P.drop (i+1)

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => let s := subsets xs; s ++ s.map (List.cons x)

def oneSuccessors (order : List Nat) (s : State) : List State :=
  (List.range s.one.length).flatMap fun i =>
    let c := s.one.getD i []
    let sorted := order.filter (fun x => c.contains x)
    (List.range sorted.length).filterMap fun j =>
      if 0 < j then
        let P := replaceClass s.one i (sorted.take j) (sorted.drop j)
        if compatible P s.two then some ⟨P,s.two⟩ else none
      else none

def twoSuccessors (s : State) : List State :=
  (List.range s.two.length).flatMap fun i =>
    let c := s.two.getD i []
    (subsets c).filterMap fun pos =>
      let neg := c.filter (fun x => !(pos.contains x))
      if pos.isEmpty || neg.isEmpty then none
      else some ⟨s.one,replaceClass s.two i pos neg⟩

def deletionColumn (v : Nat) (Q : Partition) : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => classIndex (pairIndex v x) Q == classIndex (pairIndex v y) Q)

def deleteSuccessors (s : State) : List State :=
  let v := s.one.flatten.foldl min 3
  if s.one.contains [v] &&
      s.two.all (fun c => c.all (fun p => pairLeft p == v) ||
        c.all (fun p => pairLeft p != v)) then
    let P := s.one.filter (fun c => c != [v])
    let Q := s.two.filter (fun c => c.all (fun p => pairLeft p != v))
    if P.all (deletionColumn v s.two) then [⟨P,Q⟩] else []
  else []

def successors (order : List Nat) (s : State) : List State :=
  oneSuccessors order s ++ twoSuccessors s ++ deleteSuccessors s

def count (order : List Nat) : Nat → State → Nat
  | 0, s => if s.one.isEmpty then 1 else 0
  | k+1, s => if s.one.isEmpty then 1
    else (successors order s).foldl (fun acc t => acc + count order k t) 0

def initial (order : List Nat) : State :=
  let pairs := [0,1,2]
  let sign := fun p => decide (position order (pairLeft p) < position order (pairRight p))
  ⟨[[0,1,2]], [pairs.filter sign,pairs.filter (fun p => !(sign p))].filter (fun c => !c.isEmpty)⟩

def orders : List (List Nat) :=
  [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

def counts (fuel : Nat) : List Nat :=
  orders.map fun order => count order fuel (initial order)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem counts_at_seven : counts 7 = [34,7,6,7,6,34] := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem count_total : (counts 7).sum = 94 := by
  rw [counts_at_seven]
  decide

/-- The numerical multiplication by the automorphism factor
for the two three-vertex hypergraph presentations. -/
theorem labelled_total : (counts 7).sum * 6 = 564 := by
  rw [count_total]
  decide

end ThreeUniformDiaries.DenseMatrix.ThreeLeafRecursion
