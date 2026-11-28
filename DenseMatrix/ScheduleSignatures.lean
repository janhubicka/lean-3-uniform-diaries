import DenseMatrix.PartitionSchedule

/-! The prescribed singleton partition is the record of all
earlier one-split tests; the prescribed pair partition is the
marker sign and all earlier pair-split tests. This directly
gives all transition equations and the initial classes.
The nontrivial coordinate and deletion conditions are to be
proved for the concrete graph, not assumed for all graphs. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

namespace ScheduleSignatures

def one (H : Ordered3Graph Nat) (i x y : Nat) : Prop :=
  ∀ j < i, IsOneSplit H j → (H.edge 0 j x ↔ H.edge 0 j y)

def pair (H : Ordered3Graph Nat) (i x y z w : Nat) : Prop :=
  (H.edge 1 x y ↔ H.edge 1 z w) ∧
    ∀ j < i, IsTwoSplit H j → (H.edge j x y ↔ H.edge j z w)

theorem initial_one (H : Ordered3Graph Nat) (x y : Nat) : one H 3 x y := by
  intro j hj hs
  have h := hs.1
  omega

theorem initial_pair (H : Ordered3Graph Nat) (x y z w : Nat) :
    pair H 3 x y z w ↔ (H.edge 1 x y ↔ H.edge 1 z w) := by
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  intro j hj hs
  have hh := hs.1
  omega

theorem one_succ (H : Ordered3Graph Nat) (i x y : Nat) :
    one H (i+1) x y ↔ one H i x y ∧
      (IsOneSplit H i → (H.edge 0 i x ↔ H.edge 0 i y)) := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (hj.trans (Nat.lt_succ_self i)),h i (Nat.lt_succ_self i)⟩
  · rintro ⟨h,h'⟩ j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
    · exact h j hj'
    · exact h'

theorem pair_succ (H : Ordered3Graph Nat) (i x y z w : Nat) :
    pair H (i+1) x y z w ↔ pair H i x y z w ∧
      (IsTwoSplit H i → (H.edge i x y ↔ H.edge i z w)) := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun j hj => h.2 j (hj.trans (Nat.lt_succ_self i))⟩,
      h.2 i (Nat.lt_succ_self i)⟩
  · rintro ⟨h,h'⟩
    refine ⟨h.1,?_⟩
    intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
    · exact h.2 j hj'
    · exact h'

/-- Exactly the nontrivial remaining schedule conditions for the
split signatures. The initial and transition fields are supplied
above, not included in this interface. -/
structure Conditions (H : Ordered3Graph Nat) : Prop where
  coordinates : ∀ i x y z w, 3 ≤ i → i ≤ x → i ≤ z → x < y → z < w →
    IsLeaf H x → IsLeaf H y → IsLeaf H z → IsLeaf H w →
    pair H i x y z w → one H i x z ∧ one H i y w
  leaf_isolated : ∀ i x, IsLeaf H i → IsLeaf H x → i < x → ¬ one H i i x
  leaf_columns : ∀ i x y, IsLeaf H i → IsLeaf H x → IsLeaf H y →
    i < x → i < y → one H i x y → pair H i i x i y
  leaf_bits : ∀ i x y z w, IsLeaf H i →
    i < x → i < z → x < y → z < w →
    IsLeaf H x → IsLeaf H y → IsLeaf H z → IsLeaf H w →
    pair H i x y z w → (H.edge i x y ↔ H.edge i z w)
  one_positive : ∀ i x y, IsOneSplit H i → IsLeaf H x → IsLeaf H y →
    H.edge 0 i x → H.edge 0 i y → one H i x y
  one_witness : ∀ i, IsOneSplit H i →
    ∃ x y, IsLeaf H x ∧ IsLeaf H y ∧ i < x ∧ i < y ∧
      one H i x y ∧ ¬ (H.edge 0 i x ↔ H.edge 0 i y)
  pair_positive : ∀ i x y z w, IsTwoSplit H i → x < y → z < w →
    IsLeaf H x → IsLeaf H y → IsLeaf H z → IsLeaf H w →
    H.edge i x y → H.edge i z w → pair H i x y z w
  pair_witness : ∀ i, IsTwoSplit H i →
    ∃ x y z w, x < y ∧ z < w ∧ IsLeaf H x ∧ IsLeaf H y ∧
      IsLeaf H z ∧ IsLeaf H w ∧ i < x ∧ i < z ∧ pair H i x y z w ∧
      ¬ (H.edge i x y ↔ H.edge i z w)
  orientation : ∀ i x y, IsOneSplit H i → IsLeaf H x → IsLeaf H y →
    i < x → x < y → one H i x y →
    ¬ (H.edge 0 i x ↔ H.edge 0 i y) →
    (H.edge 1 x y ↔ H.edge 0 i y)

def schedule (H : Ordered3Graph Nat)
    (hr : ∀ i, 3 ≤ i → IsLeaf H i ∨ IsOneSplit H i ∨ IsTwoSplit H i)
    (ho : ∀ x y z, H.edge x y z → x < y ∧ y < z)
    (he : ∀ x y z, H.edge x y z → PermittedDiaryEdge H x y z)
    (hc : ∀ x y, x < y → IsLeaf H x → IsLeaf H y →
      (H.edge 2 x y ↔ ¬ H.edge 1 x y))
    (C : Conditions H) : PartitionSchedule H where
  one := one H
  pair := pair H
  role_valid := hr
  ordered := ho
  permitted := he
  complement := hc
  initial_one := fun x y _ _ => initial_one H x y
  initial_pair := fun x y z w _ _ _ _ _ _ => initial_pair H x y z w
  coordinates := C.coordinates
  one_next := fun i x y _ _ _ _ _ => one_succ H i x y
  pair_next := fun i x y z w _ _ _ _ _ _ _ _ _ => pair_succ H i x y z w
  leaf_isolated := C.leaf_isolated
  leaf_columns := C.leaf_columns
  leaf_bits := C.leaf_bits
  one_positive := C.one_positive
  one_witness := C.one_witness
  pair_positive := C.pair_positive
  pair_witness := C.pair_witness
  orientation := C.orientation

end ScheduleSignatures
end ThreeUniformDiaries.DenseMatrix
