import DenseMatrix.PartitionSchedule

/-!
# A graph constructed from three vertex roles and four incidence tables

All the E axioms, the role marker bits, and complementary Devlin
marker bits are immediate from this construction. In particular
flips can change the incidence tables without changing the roles
or the ordinary leaf hypergraph. No type-meet assertion is assumed.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

inductive EventRole where
  | leaf
  | one
  | two
  deriving DecidableEq

structure RoleEdgeTable where
  role : Nat → EventRole
  oneBit : Nat → Nat → Prop
  pairBit : Nat → Nat → Nat → Prop
  sign : Nat → Nat → Prop
  normal : Nat → Nat → Nat → Prop

namespace RoleEdgeTable
variable (R : RoleEdgeTable)

def leaf (x : Nat) : Prop := 3 ≤ x ∧ R.role x = .leaf
def one (x : Nat) : Prop := 3 ≤ x ∧ R.role x = .one
def two (x : Nat) : Prop := 3 ≤ x ∧ R.role x = .two

def graph : Ordered3Graph Nat :=
  ⟨fun x y z => x < y ∧ y < z ∧
    ((x = 0 ∧ y = 1 ∧ R.one z) ∨
     (x = 0 ∧ y = 2 ∧ R.two z) ∨
     (x = 0 ∧ R.one y ∧ R.leaf z ∧ R.oneBit y z) ∨
     (R.two x ∧ R.leaf y ∧ R.leaf z ∧ R.pairBit x y z) ∨
     (x = 1 ∧ R.leaf y ∧ R.leaf z ∧ R.sign y z) ∨
     (x = 2 ∧ R.leaf y ∧ R.leaf z ∧ ¬ R.sign y z) ∨
     (R.leaf x ∧ R.leaf y ∧ R.leaf z ∧ R.normal x y z))⟩

theorem ordered (x y z : Nat) (h : R.graph.edge x y z) : x < y ∧ y < z :=
  ⟨h.1,h.2.1⟩

theorem role_disjoint_one_two (x : Nat) (h : R.one x) : ¬ R.two x := by
  intro ht
  have he : EventRole.one = EventRole.two := h.2.symm.trans ht.2
  cases he

theorem role_disjoint_leaf_one (x : Nat) (h : R.leaf x) : ¬ R.one x := by
  intro ht
  have he : EventRole.leaf = EventRole.one := h.2.symm.trans ht.2
  cases he

theorem role_disjoint_leaf_two (x : Nat) (h : R.leaf x) : ¬ R.two x := by
  intro ht
  have he : EventRole.leaf = EventRole.two := h.2.symm.trans ht.2
  cases he

theorem marker_one (x : Nat) : R.graph.edge 0 1 x ↔ R.one x := by
  change (0 < 1 ∧ 1 < x ∧ _) ↔ _
  constructor
  · rintro ⟨_,_,h⟩
    rcases h with h | h | h | h | h | h | h
    · exact h.2.2
    · omega
    · have hh := h.2.1.1
      omega
    · have hh := h.1.1
      omega
    · omega
    · omega
    · have hh := h.1.1
      omega
  · intro h
    exact ⟨by decide,by have hh := h.1; omega,Or.inl ⟨rfl,rfl,h⟩⟩

theorem marker_two (x : Nat) : R.graph.edge 0 2 x ↔ R.two x := by
  change (0 < 2 ∧ 2 < x ∧ _) ↔ _
  constructor
  · rintro ⟨_,_,h⟩
    rcases h with h | h | h | h | h | h | h
    · omega
    · exact h.2.2
    · have hh := h.2.1.1
      omega
    · have hh := h.1.1
      omega
    · omega
    · omega
    · have hh := h.1.1
      omega
  · intro h
    exact ⟨by decide,by have hh := h.1; omega,Or.inr (Or.inl ⟨rfl,rfl,h⟩)⟩

theorem leaf_iff (x : Nat) : IsLeaf R.graph x ↔ R.leaf x := by
  unfold IsLeaf
  rw [R.marker_one,R.marker_two]
  constructor
  · rintro ⟨hx,h1,h2⟩
    refine ⟨hx,?_⟩
    cases he : R.role x
    · rfl
    · exact (h1 ⟨hx,he⟩).elim
    · exact (h2 ⟨hx,he⟩).elim
  · intro h
    exact ⟨h.1,R.role_disjoint_leaf_one x h,R.role_disjoint_leaf_two x h⟩

theorem one_iff (x : Nat) : IsOneSplit R.graph x ↔ R.one x := by
  unfold IsOneSplit
  rw [R.marker_one,R.marker_two]
  exact ⟨fun h => h.2.1,fun h => ⟨h.1,h,R.role_disjoint_one_two x h⟩⟩

theorem two_iff (x : Nat) : IsTwoSplit R.graph x ↔ R.two x := by
  unfold IsTwoSplit
  rw [R.marker_one,R.marker_two]
  exact ⟨fun h => h.2.2,fun h => ⟨h.1,fun ho => R.role_disjoint_one_two x ho h,h⟩⟩

theorem role_valid (x : Nat) (hx : 3 ≤ x) :
    IsLeaf R.graph x ∨ IsOneSplit R.graph x ∨ IsTwoSplit R.graph x := by
  rw [R.leaf_iff,R.one_iff,R.two_iff]
  cases he : R.role x
  · exact Or.inl ⟨hx,he⟩
  · exact Or.inr (Or.inl ⟨hx,he⟩)
  · exact Or.inr (Or.inr ⟨hx,he⟩)

theorem permitted (x y z : Nat) (h : R.graph.edge x y z) :
    PermittedDiaryEdge R.graph x y z := by
  rcases h.2.2 with h | h | h | h | h | h | h
  · exact Or.inl ⟨h.1,Or.inl h.2.1,h.2.2.1⟩
  · exact Or.inl ⟨h.1,Or.inr h.2.1,h.2.2.1⟩
  · exact Or.inr (Or.inl ⟨h.1,(R.one_iff y).mpr h.2.1,(R.leaf_iff z).mpr h.2.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(R.two_iff x).mpr h.1,
      (R.leaf_iff y).mpr h.2.1,(R.leaf_iff z).mpr h.2.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl h.1,
      (R.leaf_iff y).mpr h.2.1,(R.leaf_iff z).mpr h.2.2.1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr h.1,
      (R.leaf_iff y).mpr h.2.1,(R.leaf_iff z).mpr h.2.2.1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(R.leaf_iff x).mpr h.1,
      (R.leaf_iff y).mpr h.2.1,(R.leaf_iff z).mpr h.2.2.1⟩)))

theorem one_incidence (i x : Nat) (hi : R.one i) (hx : R.leaf x) (hix : i < x) :
    R.graph.edge 0 i x ↔ R.oneBit i x := by
  have h0 : 0 < i := by have h := hi.1; omega
  have h1 : i ≠ 1 := by have h := hi.1; omega
  have h2 : i ≠ 2 := by have h := hi.1; omega
  have hnot : ¬ R.leaf i := fun h => R.role_disjoint_leaf_one i h hi
  have hn0 : ¬ R.two 0 := by intro h; have hh := h.1; omega
  have hl0 : ¬ R.leaf 0 := by intro h; have hh := h.1; omega
  simp [graph,h0,hix,h1,h2,hi,hx,hn0,hl0]

theorem two_incidence (i x y : Nat) (hi : R.two i) (hx : R.leaf x) (hy : R.leaf y)
    (hix : i < x) (hxy : x < y) :
    R.graph.edge i x y ↔ R.pairBit i x y := by
  have h0 : i ≠ 0 := by have h := hi.1; omega
  have h1 : i ≠ 1 := by have h := hi.1; omega
  have h2 : i ≠ 2 := by have h := hi.1; omega
  have hn : ¬ R.leaf i := fun h => R.role_disjoint_leaf_two i h hi
  simp [graph,hix,hxy,h0,h1,h2,hi,hx,hy,hn]

theorem sign_one (x y : Nat) (hx : R.leaf x) (hy : R.leaf y) (hxy : x < y) :
    R.graph.edge 1 x y ↔ R.sign x y := by
  have h1 : 1 < x := by have h := hx.1; omega
  have hn : ¬ R.two 1 := by intro h; have hh := h.1; omega
  have hl : ¬ R.leaf 1 := by intro h; have hh := h.1; omega
  simp [graph,h1,hxy,hx,hy,hn,hl]

theorem sign_two (x y : Nat) (hx : R.leaf x) (hy : R.leaf y) (hxy : x < y) :
    R.graph.edge 2 x y ↔ ¬ R.sign x y := by
  have h1 : 2 < x := by have h := hx.1; omega
  have hn : ¬ R.two 2 := by intro h; have hh := h.1; omega
  have hl : ¬ R.leaf 2 := by intro h; have hh := h.1; omega
  simp [graph,h1,hxy,hx,hy,hn,hl]

theorem complement (x y : Nat) (hxy : x < y) (hx : IsLeaf R.graph x) (hy : IsLeaf R.graph y) :
    R.graph.edge 2 x y ↔ ¬ R.graph.edge 1 x y :=
  (R.sign_two x y ((R.leaf_iff x).mp hx) ((R.leaf_iff y).mp hy) hxy).trans
    (not_congr (R.sign_one x y ((R.leaf_iff x).mp hx) ((R.leaf_iff y).mp hy) hxy).symm)

theorem normal_incidence (x y z : Nat) (hx : R.leaf x) (hy : R.leaf y) (hz : R.leaf z)
    (hxy : x < y) (hyz : y < z) :
    R.graph.edge x y z ↔ R.normal x y z := by
  have h0 : x ≠ 0 := by have h := hx.1; omega
  have h1 : x ≠ 1 := by have h := hx.1; omega
  have h2 : x ≠ 2 := by have h := hx.1; omega
  have hn := R.role_disjoint_leaf_two x hx
  simp [graph,hxy,hyz,h0,h1,h2,hx,hy,hz,hn]

end RoleEdgeTable
end ThreeUniformDiaries.DenseMatrix
