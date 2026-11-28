import DenseMatrix.DiaryEmbedding
import DenseMatrix.MarkerOrientation

/-! An ordered map fixing the markers and preserving the three
roles is induced once the two split incidences, the marker sign
and the ordinary leaf incidences are preserved. The proof uses
exactly the permitted V/E edge shapes in both directions. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

namespace DiaryIncidenceEmbedding
variable {H K : Ordered3Graph Nat}

theorem marker_role_one (D : RoleDiary H) (x : Nat) (hx : 3 ≤ x) :
    H.edge 0 1 x ↔ IsOneSplit H x := by
  refine ⟨?_,fun h => h.2.1⟩
  intro he
  rcases D.role_valid x hx with h | h | h
  · exact (h.2.1 he).elim
  · exact h
  · exact (h.2.1 he).elim

theorem marker_role_two (D : RoleDiary H) (x : Nat) (hx : 3 ≤ x) :
    H.edge 0 2 x ↔ IsTwoSplit H x := by
  refine ⟨?_,fun h => h.2.2⟩
  intro he
  rcases D.role_valid x hx with h | h | h
  · exact (h.2.2 he).elim
  · exact (h.2.2 he).elim
  · exact h

theorem marker_complement (D : RoleDiary H) (x y : Nat) (hxy : x < y)
    (hx : IsLeaf H x) (hy : IsLeaf H y) :
    H.edge 2 x y ↔ ¬ H.edge 1 x y :=
  (D.leaf_marker_two x y hxy hx hy).trans (not_congr (D.leaf_marker_one x y hxy hx hy)).symm

theorem edge_cases (D : RoleDiary H) (x y z : Nat) (hxy : x < y) (hyz : y < z) :
    H.edge x y z ↔
    ((x = 0 ∧ y = 1 ∧ IsOneSplit H z) ∨
     (x = 0 ∧ y = 2 ∧ IsTwoSplit H z) ∨
     (x = 0 ∧ IsOneSplit H y ∧ IsLeaf H z ∧ H.edge 0 y z) ∨
     (IsTwoSplit H x ∧ IsLeaf H y ∧ IsLeaf H z ∧ H.edge x y z) ∨
     (x = 1 ∧ IsLeaf H y ∧ IsLeaf H z ∧ H.edge 1 y z) ∨
     (x = 2 ∧ IsLeaf H y ∧ IsLeaf H z ∧ ¬ H.edge 1 y z) ∨
     (IsLeaf H x ∧ IsLeaf H y ∧ IsLeaf H z ∧ H.edge x y z)) := by
  constructor
  · intro he
    rcases D.permitted_edge x y z he with h | h | h | h | h
    · rcases h.2.1 with h1 | h2
      · have hz := h.2.2
        have hx := h.1
        subst x
        subst y
        exact Or.inl ⟨rfl,rfl,(marker_role_one D z hz).mp he⟩
      · have hz := h.2.2
        have hx := h.1
        subst x
        subst y
        exact Or.inr (Or.inl ⟨rfl,rfl,(marker_role_two D z hz).mp he⟩)
    · have hx := h.1
      subst x
      exact Or.inr (Or.inr (Or.inl ⟨rfl,h.2.1,h.2.2,he⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2,he⟩)))
    · rcases h.1 with h1 | h2
      · subst x
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,h.2.1,h.2.2,he⟩)))))
      · subst x
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,h.2.1,h.2.2,
          (marker_complement D y z hyz h.2.1 h.2.2).mp he⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1,h.2.1,h.2.2,he⟩))))))
  · rintro (⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,_,_,h⟩ |
      ⟨_,_,_,h⟩ | ⟨rfl,_,_,h⟩ | ⟨rfl,ha,hb,h⟩ | ⟨_,_,_,h⟩)
    · exact h.2.1
    · exact h.2.2
    · exact h
    · exact h
    · exact h
    · exact (marker_complement D y z hyz ha hb).mpr h
    · exact h

structure Data (H K : Ordered3Graph Nat) (f : Nat → Nat) : Prop where
  strictMono : StrictMono f
  markers : ∀ i < 3, f i = i
  leaf : ∀ i, IsLeaf H i ↔ IsLeaf K (f i)
  one : ∀ i, IsOneSplit H i ↔ IsOneSplit K (f i)
  two : ∀ i, IsTwoSplit H i ↔ IsTwoSplit K (f i)
  one_bit : ∀ i x, i < x → IsOneSplit H i → IsLeaf H x →
    (H.edge 0 i x ↔ K.edge 0 (f i) (f x))
  two_bit : ∀ i x y, i < x → x < y → IsTwoSplit H i → IsLeaf H x → IsLeaf H y →
    (H.edge i x y ↔ K.edge (f i) (f x) (f y))
  sign : ∀ x y, x < y → IsLeaf H x → IsLeaf H y →
    (H.edge 1 x y ↔ K.edge 1 (f x) (f y))
  normal : ∀ x y z, x < y → y < z → IsLeaf H x → IsLeaf H y → IsLeaf H z →
    (H.edge x y z ↔ K.edge (f x) (f y) (f z))

theorem role_iff_of_forward (D : RoleDiary H) (f : Nat → Nat)
    (hmono : StrictMono f) (hfix : ∀ i < 3, f i = i)
    (hl : ∀ i, IsLeaf H i → IsLeaf K (f i))
    (ho : ∀ i, IsOneSplit H i → IsOneSplit K (f i))
    (ht : ∀ i, IsTwoSplit H i → IsTwoSplit K (f i)) :
    (∀ i, IsLeaf H i ↔ IsLeaf K (f i)) ∧
    (∀ i, IsOneSplit H i ↔ IsOneSplit K (f i)) ∧
    (∀ i, IsTwoSplit H i ↔ IsTwoSplit K (f i)) := by
  have hge (i : Nat) (hi : 3 ≤ f i) : 3 ≤ i := by
    by_contra hn
    have he := hfix i (by omega)
    omega
  refine ⟨?_,?_,?_⟩
  · intro i
    refine ⟨hl i,?_⟩
    intro h
    rcases D.role_valid i (hge i h.1) with h' | h' | h'
    · exact h'
    · exact (h.2.1 (ho i h').2.1).elim
    · exact (h.2.2 (ht i h').2.2).elim
  · intro i
    refine ⟨ho i,?_⟩
    intro h
    rcases D.role_valid i (hge i h.1) with h' | h' | h'
    · exact ((hl i h').2.1 h.2.1).elim
    · exact h'
    · exact (h.2.2 (ht i h').2.2).elim
  · intro i
    refine ⟨ht i,?_⟩
    intro h
    rcases D.role_valid i (hge i h.1) with h' | h' | h'
    · exact ((hl i h').2.2 h.2.2).elim
    · exact (h.2.1 (ho i h').2.1).elim
    · exact h'

theorem induced (D : RoleDiary H) (E : RoleDiary K) (f : Nat → Nat) (C : Data H K f)
    (x y z : Nat) (hxy : x < y) (hyz : y < z) :
    H.edge x y z ↔ K.edge (f x) (f y) (f z) := by
  have hmark (i j : Nat) (hj : j < 3) : f i = j ↔ i = j := by
    constructor
    · intro he
      exact C.strictMono.injective (he.trans (C.markers j hj).symm)
    · rintro rfl
      exact C.markers j hj
  rw [edge_cases D x y z hxy hyz,edge_cases E (f x) (f y) (f z) (C.strictMono hxy) (C.strictMono hyz)]
  simp only [hmark _ 0 (by decide),hmark _ 1 (by decide),hmark _ 2 (by decide),
    ← C.leaf,← C.one,← C.two]
  constructor
  · rintro (h | h | h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases h with ⟨rfl,hi,hz,he⟩
      exact Or.inr (Or.inr (Or.inl ⟨rfl,hi,hz,(C.one_bit y z hyz hi hz).mp he⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2.1,
        (C.two_bit x y z hxy hyz h.1 h.2.1 h.2.2.1).mp h.2.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2.1,
        (C.sign y z hyz h.2.1 h.2.2.1).mp h.2.2.2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2.1,
        fun he => h.2.2.2 ((C.sign y z hyz h.2.1 h.2.2.1).mpr he)⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1,h.2.1,h.2.2.1,
        (C.normal x y z hxy hyz h.1 h.2.1 h.2.2.1).mp h.2.2.2⟩))))))
  · rintro (h | h | h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases h with ⟨rfl,hi,hz,he⟩
      exact Or.inr (Or.inr (Or.inl ⟨rfl,hi,hz,(C.one_bit y z hyz hi hz).mpr he⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2.1,
        (C.two_bit x y z hxy hyz h.1 h.2.1 h.2.2.1).mpr h.2.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2.1,
        (C.sign y z hyz h.2.1 h.2.2.1).mpr h.2.2.2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2.1,
        fun he => h.2.2.2 ((C.sign y z hyz h.2.1 h.2.2.1).mp he)⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1,h.2.1,h.2.2.1,
        (C.normal x y z hxy hyz h.1 h.2.1 h.2.2.1).mpr h.2.2.2⟩))))))

end DiaryIncidenceEmbedding
end ThreeUniformDiaries.DenseMatrix
