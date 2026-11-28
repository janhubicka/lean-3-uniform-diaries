import DenseMatrix.DiarySupport
import DenseMatrix.DiaryTransitions

/-! Actual leaf-support functoriality and range equality.
These are the algebraic steps of the support/pullback argument,
for arbitrary (finite or infinite) leaf sets. -/

namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

def SupportTerm.map (f : Nat → Nat) : SupportTerm → SupportTerm
  | .marker i => .marker i
  | .leaf a => .leaf (f a)
  | .one a b => .one (f a) (f b)
  | .two a b c d => .two (f a) (f b) (f c) (f d)

theorem SupportTerm.map_valid (f : Nat → Nat) (hf : StrictMono f)
    (t : SupportTerm) (ht : t.Valid) : (t.map f).Valid := by
  cases t with
  | marker i => trivial
  | leaf a => trivial
  | one a b => trivial
  | two a b c d => exact ⟨hf ht.1,hf ht.2⟩

theorem SupportTerm.map_leaves (f : Nat → Nat) (t : SupportTerm) :
    (t.map f).leaves = t.leaves.image f := by
  classical
  cases t <;> simp [SupportTerm.map, SupportTerm.leaves]

theorem SupportTerm.map_eval (H K : Ordered3Graph Nat) (f : Nat → Nat)
    (hmark : ∀ i < 3, f i = i)
    (hOne : ∀ a b, f (H.oneMeetLevel a b) = K.oneMeetLevel (f a) (f b))
    (hTwo : ∀ a b c d, a < b → c < d →
      f (H.twoMeetLevel a b c d) = K.twoMeetLevel (f a) (f b) (f c) (f d))
    (t : SupportTerm) (ht : t.Valid) :
    f (t.eval H) = (t.map f).eval K := by
  cases t with
  | marker i => exact hmark i i.isLt
  | leaf a => rfl
  | one a b => exact hOne a b
  | two a b c d => exact hTwo a b c d ht.1 ht.2

/-- An arbitrary support vertex has its image in the support
of the image leaf set. Only meet data are used. -/
theorem support_image_subset (H K : Ordered3Graph Nat) (X : Set Nat)
    (f : Nat → Nat) (hf : StrictMono f)
    (hmark : ∀ i < 3, f i = i)
    (hOne : ∀ a b, a ∈ X → b ∈ X →
      f (H.oneMeetLevel a b) = K.oneMeetLevel (f a) (f b))
    (hTwo : ∀ a b c d, a ∈ X → b ∈ X → c ∈ X → d ∈ X → a < b → c < d →
      f (H.twoMeetLevel a b c d) = K.twoMeetLevel (f a) (f b) (f c) (f d)) :
    f '' leafSupport H X ⊆ leafSupport K (f '' X) := by
  rintro _ ⟨v,⟨t,ht,hX,rfl⟩,rfl⟩
  refine ⟨t.map f,t.map_valid f hf ht,?_,?_⟩
  · intro a ha
    rw [SupportTerm.map_leaves] at ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨b,hX b hb,rfl⟩
  · symm
    cases t with
    | marker i => exact hmark i i.isLt
    | leaf a => rfl
    | one a b =>
      exact hOne a b (hX a (by simp [SupportTerm.leaves])) (hX b (by simp [SupportTerm.leaves]))
    | two a b c d =>
      exact hTwo a b c d
        (hX a (by simp [SupportTerm.leaves])) (hX b (by simp [SupportTerm.leaves]))
        (hX c (by simp [SupportTerm.leaves])) (hX d (by simp [SupportTerm.leaves])) ht.1 ht.2

/-- Conversely lift the at-most-four leaves witnessing a target
support term. Monotonicity reflects the two required pair orders. -/
theorem support_subset_image (H K : Ordered3Graph Nat) (X : Set Nat)
    (f : Nat → Nat) (hf : StrictMono f)
    (hmark : ∀ i < 3, f i = i)
    (hOne : ∀ a b, a ∈ X → b ∈ X →
      f (H.oneMeetLevel a b) = K.oneMeetLevel (f a) (f b))
    (hTwo : ∀ a b c d, a ∈ X → b ∈ X → c ∈ X → d ∈ X → a < b → c < d →
      f (H.twoMeetLevel a b c d) = K.twoMeetLevel (f a) (f b) (f c) (f d)) :
    leafSupport K (f '' X) ⊆ f '' leafSupport H X := by
  rintro v ⟨t,ht,hX,rfl⟩
  cases t with
  | marker i =>
    exact ⟨i,⟨.marker i,trivial,by simp [SupportTerm.leaves],rfl⟩,hmark i i.isLt⟩
  | leaf a =>
    obtain ⟨x,hx,rfl⟩ := hX a (by simp [SupportTerm.leaves])
    exact ⟨x,⟨.leaf x,trivial,by simpa [SupportTerm.leaves] using hx,rfl⟩,rfl⟩
  | one a b =>
    obtain ⟨x,hx,rfl⟩ := hX a (by simp [SupportTerm.leaves])
    obtain ⟨y,hy,rfl⟩ := hX b (by simp [SupportTerm.leaves])
    refine ⟨H.oneMeetLevel x y,⟨.one x y,trivial,?_,rfl⟩,hOne x y hx hy⟩
    intro u hu
    simp [SupportTerm.leaves] at hu
    rcases hu with rfl | rfl
    · exact hx
    · exact hy
  | two a b c d =>
    obtain ⟨x,hx,rfl⟩ := hX a (by simp [SupportTerm.leaves])
    obtain ⟨y,hy,rfl⟩ := hX b (by simp [SupportTerm.leaves])
    obtain ⟨z,hz,rfl⟩ := hX c (by simp [SupportTerm.leaves])
    obtain ⟨w,hw,rfl⟩ := hX d (by simp [SupportTerm.leaves])
    have hxy : x < y := hf.lt_iff_lt.mp ht.1
    have hzw : z < w := hf.lt_iff_lt.mp ht.2
    refine ⟨H.twoMeetLevel x y z w,⟨.two x y z w,⟨hxy,hzw⟩,?_,rfl⟩,
      hTwo x y z w hx hy hz hw hxy hzw⟩
    intro u hu
    simp [SupportTerm.leaves] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
    · exact hw

theorem support_image_eq (H K : Ordered3Graph Nat) (X : Set Nat)
    (f : Nat → Nat) (hf : StrictMono f)
    (hmark : ∀ i < 3, f i = i)
    (hOne : ∀ a b, a ∈ X → b ∈ X →
      f (H.oneMeetLevel a b) = K.oneMeetLevel (f a) (f b))
    (hTwo : ∀ a b c d, a ∈ X → b ∈ X → c ∈ X → d ∈ X → a < b → c < d →
      f (H.twoMeetLevel a b c d) = K.twoMeetLevel (f a) (f b) (f c) (f d)) :
    f '' leafSupport H X = leafSupport K (f '' X) :=
  Set.Subset.antisymm (support_image_subset H K X f hf hmark hOne hTwo)
    (support_subset_image H K X f hf hmark hOne hTwo)

end ThreeUniformDiaries.DenseMatrix
