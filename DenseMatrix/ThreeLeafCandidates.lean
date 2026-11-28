import DenseMatrix.FiniteEnumerationConditions
import Mathlib.Data.List.Sublists

/-!
# Executable compact candidate generation

Enumerate the three leaf positions and two singleton-split
positions inside the nonmarker range, with all remaining positions
being pair splits. At each split enumerate the nonempty proper
sublists of the corresponding active objects. Compute the marker
sign from the first singleton separation, so no extra free sign
choices are introduced.

This is the Lean version of the independent direct table search.
The generator coverage theorem is separate from the numerical
evaluation, and neither relies on the partition recursion.
-/
namespace ThreeUniformDiaries.DenseMatrix
namespace ThreeLeafCandidates

abbrev Pair := Nat × Nat

def positions (n : Nat) : List Nat :=
  (List.range n).filter (fun i => decide (3 ≤ i))

def pairs (xs : List Nat) : List Pair :=
  xs.flatMap fun x => (xs.filter (fun y => decide (x < y))).map fun y => (x,y)

def properSublists {α : Type*} (xs : List α) : List (List α) :=
  xs.sublists.filter fun s => !s.isEmpty && decide (s.length < xs.length)

theorem filtered_proper_mem {α : Type*} (xs : List α) (p : α → Bool)
    (hpos : ∃ x ∈ xs, p x = true) (hneg : ∃ x ∈ xs, p x = false) :
    xs.filter p ∈ properSublists xs := by
  obtain ⟨x,hx,hpx⟩ := hpos
  obtain ⟨y,hy,hpy⟩ := hneg
  have hsub : xs.filter p <+ xs := List.filter_sublist
  have hx' : x ∈ xs.filter p := List.mem_filter.mpr ⟨hx,hpx⟩
  have hne : xs.filter p ≠ [] := by
    intro h
    rw [h] at hx'
    simp at hx'
  have hlt : (xs.filter p).length < xs.length := by
    have hle := hsub.length_le
    by_contra hn
    have he : xs.filter p = xs := hsub.eq_of_length (le_antisymm hle (by omega))
    have hy' : y ∈ xs.filter p := by rw [he]; exact hy
    have hp := (List.mem_filter.mp hy').2
    rw [hpy] at hp
    contradiction
  apply List.mem_filter.mpr
  refine ⟨List.mem_sublists.mpr hsub,?_⟩
  simp [List.isEmpty_iff, hne,hlt]

/-- All positive-mask choices for each event, in event order.
Store the event index alongside the selected active sublist. -/
def assignments {α : Type*} (active : Nat → List α) :
    List Nat → List (List (Nat × List α))
  | [] => [[]]
  | i :: is =>
    (properSublists (active i)).flatMap fun s =>
      (assignments active is).map fun tail => (i,s) :: tail

def filteredAssignment {α : Type*} (active : Nat → List α) (p : Nat → α → Bool)
    (events : List Nat) : List (Nat × List α) :=
  events.map fun i => (i,(active i).filter (p i))

theorem filteredAssignment_mem {α : Type*} (active : Nat → List α)
    (p : Nat → α → Bool) (events : List Nat)
    (h : ∀ i ∈ events, (∃ x ∈ active i, p i x = true) ∧
      (∃ x ∈ active i, p i x = false)) :
    filteredAssignment active p events ∈ assignments active events := by
  induction events with
  | nil => simp [filteredAssignment,assignments]
  | cons i is ih =>
    have hi := h i (by simp)
    have htail := ih (fun j hj => h j (by simp [hj]))
    unfold filteredAssignment
    simp only [List.map_cons,assignments,List.mem_flatMap,List.mem_map]
    exact ⟨(active i).filter (p i),filtered_proper_mem _ _ hi.1 hi.2,
      filteredAssignment active p is,htail,rfl⟩

def activeLeaves (L : List Nat) (i : Nat) : List Nat :=
  L.filter fun x => decide (i < x)

def activePairs (L : List Nat) (i : Nat) : List Pair :=
  (pairs L).filter fun p => decide (i < p.1)

structure Candidate where
  length : Nat
  leaves : List Nat
  ones : List (Nat × List Nat)
  twos : List (Nat × List Pair)
  deriving Repr, DecidableEq

def Candidate.oneBit (c : Candidate) (s x : Nat) : Bool :=
  c.ones.any fun e => e.1 == s && e.2.contains x

def Candidate.twoBit (c : Candidate) (s x y : Nat) : Bool :=
  c.twos.any fun e => e.1 == s && e.2.contains (x,y)

def Candidate.oneRole (c : Candidate) (s : Nat) : Bool :=
  c.ones.any fun e => e.1 == s

def Candidate.twoRole (c : Candidate) (s : Nat) : Bool :=
  c.twos.any fun e => e.1 == s

def Candidate.separating (c : Candidate) (a b : Nat) : List (Nat × List Nat) :=
  c.ones.filter fun e =>
    decide (e.1 < a) && (e.2.contains a != e.2.contains b)

def Candidate.signDefined (c : Candidate) : Bool :=
  (pairs c.leaves).all fun p => !(c.separating p.1 p.2).isEmpty

def Candidate.sign (c : Candidate) (a b : Nat) : Bool :=
  match (c.separating a b).head? with
  | none => false
  | some e => e.2.contains b

def Candidate.edgeBit (ordinary : Bool) (c : Candidate) (a b d : Nat) : Bool :=
  decide (a < b ∧ b < d ∧ 3 ≤ d ∧ d < c.length) &&
  ((a == 0 && b == 1 && c.oneRole d) ||
   (a == 0 && b == 2 && c.twoRole d) ||
   (a == 0 && c.oneRole b && c.leaves.contains d && c.oneBit b d) ||
   (c.twoRole a && c.leaves.contains b && c.leaves.contains d && c.twoBit a b d) ||
   (a == 1 && c.leaves.contains b && c.leaves.contains d && c.sign b d) ||
   (a == 2 && c.leaves.contains b && c.leaves.contains d && !(c.sign b d)) ||
   (c.leaves.contains a && c.leaves.contains b && c.leaves.contains d && ordinary))

def Candidate.table (ordinary : Bool) (c : Candidate) :
    FiniteDiaryCheck.Table c.length :=
  fun a b d => c.edgeBit ordinary a.val b.val d.val

def Candidate.graph (ordinary : Bool) (c : Candidate) : Ordered3Graph Nat :=
  FiniteDiaryCheck.graph (c.table ordinary)

def candidatesOfLength (n : Nat) : List Candidate :=
  ((positions n).sublistsLen 3).flatMap fun L =>
    let rest := (positions n).filter fun i => !(L.contains i)
    (rest.sublistsLen 2).flatMap fun O =>
      let T := rest.filter fun i => !(O.contains i)
      (assignments (activeLeaves L) O).flatMap fun os =>
        (assignments (activePairs L) T).filterMap fun ts =>
          let c : Candidate := ⟨n,L,os,ts⟩
          if c.signDefined then some c else none

def candidates : List Candidate :=
  (candidatesOfLength 8 ++ candidatesOfLength 9) ++ candidatesOfLength 10

/-- The candidate search uses exactly the same three role choices
and positive-mask ranges as the independent Python regression. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem candidate_counts :
    [(candidatesOfLength 8).length,(candidatesOfLength 9).length,
      (candidatesOfLength 10).length] = [28,480,5616] := by
  decide

theorem candidate_total : candidates.length = 6124 := by
  have h := candidate_counts
  simp only [List.cons.injEq] at h
  simp only [candidates,List.length_append]
  omega

/-- For now compute the accepted counts using the exact finite
checker. The completeness proof must separately identify the
accepted candidate set with the compact genuine shape domain. -/
def accepted (ordinary : Bool) (n : Nat) : List Candidate :=
  (candidatesOfLength n).filter fun c => FiniteDiaryCheck.check (c.table ordinary)

theorem accepted_sound (ordinary : Bool) (n : Nat) (c : Candidate)
    (hc : c ∈ accepted ordinary n) :
    DiaryLeafPriority.FiniteRoleDiaryBlock (c.graph ordinary) c.length := by
  have h := (List.mem_filter.mp hc).2
  exact (FiniteDiaryCheck.check_iff _).mp h

end ThreeLeafCandidates
end ThreeUniformDiaries.DenseMatrix
