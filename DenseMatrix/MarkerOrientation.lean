import DenseMatrix.SplitImages
import ThreeUniformDiaries.DiaryMarkerOnePairReduction

/-!
# Marker-one meet transfer via a three-leaf zigzag

This is the sign-injectivity step of the new pre-embedding proof.
Same source signs give the same target signs by J3 at cut 3.
A single zigzag of singleton meets forces two opposite signs
in both source and target. No global orientation preservation
is assumed; a simultaneous reversal is allowed.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

namespace MarkerOrientation
variable {H K : Ordered3Graph Nat}

theorem leaf_no_early_edge (D : RoleDiary H)
    (a x y : Nat) (ha : IsLeaf H a)
    (hxy : x < y) (hy : y < 3) :
    ¬ H.edge x y a := by
  intro he
  rcases D.permitted_edge x y a he with hrole | hone | htwo | hdev | hnormal
  · rcases hrole.2.1 with hy1 | hy2
    · have hx0 : x = 0 := hrole.1
      rw [hx0, hy1] at he
      exact ha.2.1 he
    · have hx0 : x = 0 := hrole.1
      rw [hx0, hy2] at he
      exact ha.2.2 he
  · have hle := (hone.2.1 : IsOneSplit H y).1
    omega
  · have hle := (htwo.1 : IsTwoSplit H x).1
    omega
  · have hle := (hdev.2.1 : IsLeaf H y).1
    omega
  · have hle := (hnormal.1 : IsLeaf H x).1
    omega

/-- All leaves of a complete role-based diary have identical
singleton one-types below marker cut 3. -/
theorem leaf_sameOneTypeBelow_three (D : RoleDiary H)
    (a c : Nat) (ha : IsLeaf H a) (hc : IsLeaf H c) :
    H.SameOneTypeBelow 3 a c := by
  intro x y hxy hy
  exact iff_of_false
    (leaf_no_early_edge D a x y ha hxy hy)
    (leaf_no_early_edge D c x y hc hxy hy)

/-- The marker cut 3 sees precisely the LexEarlier orientation
of each increasing ordered leaf pair, not any additional
singleton or auxiliary type information. -/
theorem leaf_sameTwoTypeBelow_three_iff_lex
    (D : RoleDiary H)
    (a b c d : Nat)
    (hab : a < b) (hcd : c < d)
    (ha : IsLeaf H a) (hb : IsLeaf H b)
    (hc : IsLeaf H c) (hd : IsLeaf H d) :
    H.SameTwoTypeBelow 3 a b c d ↔
      (LexEarlier H a b ↔ LexEarlier H c d) := by
  have hmarkAB : H.edge 1 a b ↔ LexEarlier H a b :=
    D.leaf_marker_one a b hab ha hb
  have hmarkCD : H.edge 1 c d ↔ LexEarlier H c d :=
    D.leaf_marker_one c d hcd hc hd
  have hmark2AB : H.edge 2 a b ↔ ¬ LexEarlier H a b :=
    D.leaf_marker_two a b hab ha hb
  have hmark2CD : H.edge 2 c d ↔ ¬ LexEarlier H c d :=
    D.leaf_marker_two c d hcd hc hd
  constructor
  · intro h
    have hAux : H.SameAuxTypeBelow 3 a b c d := h.2.2
    exact hmarkAB.symm.trans ((hAux (a := 1) (by omega)).trans hmarkCD)
  · intro h
    refine ⟨leaf_sameOneTypeBelow_three D a c ha hc,
      leaf_sameOneTypeBelow_three D b d hb hd, ?_⟩
    intro x hx
    have hcases : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hcases with hzero | hone | htwo
    · subst x
      exact iff_of_false
        (D.zero_leaf_pair_nonedge a b ha)
        (D.zero_leaf_pair_nonedge c d hc)
    · subst x
      exact hmarkAB.trans (h.trans hmarkCD.symm)
    · subst x
      exact hmark2AB.trans ((not_congr h).trans hmark2CD.symm)


/-- A zigzag of singleton meets yields two opposite lexicographic
signs, using the marker edge of the common one-split. -/
theorem zigzag_opposite (D : RoleDiary H)
    (x y z m : Nat) (hxy : x < y) (hyz : y < z)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z)
    (h1 : H.oneMeetLevel x y = m) (h2 : H.oneMeetLevel y z = m)
    (h3 : m < H.oneMeetLevel x z) :
    LexEarlier H x y ↔ ¬ LexEarlier H y z := by
  have hm := D.singleton_meets x y hx hy (ne_of_lt hxy)
  rw [h1] at hm
  have hp := SplitImages.one_split_before hm hx hy h1
  have hq := SplitImages.one_split_before hm hy hz h2
  have hsign1 := D.lexEarlier_iff_right_split_marker m x y hm hx hy hxy hp.1 h1
  have hsign2 := D.lexEarlier_iff_right_split_marker m y z hm hy hz hyz hq.1 h2
  have heq : H.edge 0 m x ↔ H.edge 0 m z :=
    H.oneMeetLevel_agree x z (by have hh := hm.1; omega) h3
  have hdiff := D.oneSplit_witness_opposite_marker m x y hm hx hy hp.1 hp.2 h1
  constructor
  · intro h ht
    have hybit := hsign1.mp h
    have hxbit := heq.mpr (hsign2.mp ht)
    exact hdiff (iff_of_true hxbit hybit)
  · intro h
    by_contra hn
    have hybit : ¬ H.edge 0 m y := fun hh => hn (hsign1.mpr hh)
    have hzbit : ¬ H.edge 0 m z := fun hh => h (hsign2.mpr hh)
    have hxbit : ¬ H.edge 0 m x := fun hh => hzbit (heq.mp hh)
    exact hdiff (iff_of_false hxbit hybit)

structure LeafPair (H : Ordered3Graph Nat) where
  left : Nat
  right : Nat
  ordered : left < right
  left_leaf : IsLeaf H left
  right_leaf : IsLeaf H right

/-- Two binary predicates whose equal classes map to equal classes
and which have one opposite pair in both predicates have identical
partitions. Prove this using their truth tables, not reduction of
the (potentially expensive) diary meet definitions. -/
theorem reflect_two_classes {ι : Type*} (s t : ι → Prop) (p q : ι)
    (hclass : ∀ x y, (s x ↔ s y) → (t x ↔ t y))
    (hs : s p ↔ ¬ s q) (ht : t p ↔ ¬ t q) :
    ∀ x y, (s x ↔ s y) ↔ (t x ↔ t y) := by
  classical
  intro x y
  refine ⟨hclass x y,?_⟩
  intro h
  by_cases hx : s x
  · by_cases hy : s y
    · exact iff_of_true hx hy
    · exfalso
      by_cases hp : s p
      · have hq : ¬ s q := hs.mp hp
        have hxp := hclass x p (iff_of_true hx hp)
        have hyq := hclass y q (iff_of_false hy hq)
        have hh := hxp.symm.trans (h.trans hyq)
        by_cases hp' : t p
        · exact (ht.mp hp') (hh.mp hp')
        · exact hp' (ht.mpr (fun hq' => hp' (hh.mpr hq')))
      · have hq : s q := by
          by_contra hn
          exact hp (hs.mpr hn)
        have hxp := hclass x q (iff_of_true hx hq)
        have hyq := hclass y p (iff_of_false hy hp)
        have hh := hyq.symm.trans (h.symm.trans hxp)
        by_cases hp' : t p
        · exact (ht.mp hp') (hh.mp hp')
        · exact hp' (ht.mpr (fun hq' => hp' (hh.mpr hq')))
  · by_cases hy : s y
    · exfalso
      by_cases hp : s p
      · have hq : ¬ s q := hs.mp hp
        have hxp := hclass x q (iff_of_false hx hq)
        have hyq := hclass y p (iff_of_true hy hp)
        have hh := hyq.symm.trans (h.symm.trans hxp)
        by_cases hp' : t p
        · exact (ht.mp hp') (hh.mp hp')
        · exact hp' (ht.mpr (fun hq' => hp' (hh.mpr hq')))
      · have hq : s q := by
          by_contra hn
          exact hp (hs.mpr hn)
        have hxp := hclass x p (iff_of_false hx hp)
        have hyq := hclass y q (iff_of_true hy hq)
        have hh := hxp.symm.trans (h.trans hyq)
        by_cases hp' : t p
        · exact (ht.mp hp') (hh.mp hp')
        · exact hp' (ht.mpr (fun hq' => hp' (hh.mpr hq')))
    · exact iff_of_false hx hy

theorem sign_class (D : RoleDiary H) (E : RoleDiary K)
    (a : H.Embedding K) (L : Nat → Nat) (C : DiaryCutData H K a L)
    (hLeaf : ∀ i, IsLeaf K (a i))
    (p q : LeafPair H)
    (hs : LexEarlier H p.left p.right ↔ LexEarlier H q.left q.right) :
    LexEarlier K (a p.left) (a p.right) ↔ LexEarlier K (a q.left) (a q.right) := by
  have hh := (leaf_sameTwoTypeBelow_three_iff_lex D
    p.left p.right q.left q.right p.ordered q.ordered
    p.left_leaf p.right_leaf q.left_leaf q.right_leaf).mpr hs
  have ht := C.two 3 p.left p.right q.left q.right (le_refl 3)
    p.left_leaf.1 p.ordered q.left_leaf.1 q.ordered
    p.left_leaf p.right_leaf q.left_leaf q.right_leaf hh
  have haux : K.SameAuxTypeBelow (L 3) (a p.left) (a p.right) (a q.left) (a q.right) := ht.2.2
  have he : K.edge 1 (a p.left) (a p.right) ↔ K.edge 1 (a q.left) (a q.right) :=
    haux (a := 1) (by have h := C.marker_bound 3 (le_refl 3); omega)
  exact (E.leaf_marker_one _ _ (a.strictMono p.ordered) (hLeaf _) (hLeaf _)).symm.trans
    (he.trans (E.leaf_marker_one _ _ (a.strictMono q.ordered) (hLeaf _) (hLeaf _)))

/-- The zigzag hypothesis is a statement about the actual source
diary. It is supplied by the explicit block diary construction,
not by a hypothetical extra target property. -/
def HasZigzag (H : Ordered3Graph Nat) : Prop :=
  ∃ x y z m : Nat, x < y ∧ y < z ∧ IsLeaf H x ∧ IsLeaf H y ∧ IsLeaf H z ∧
    H.oneMeetLevel x y = m ∧ H.oneMeetLevel y z = m ∧ m < H.oneMeetLevel x z

theorem relative_sign_of_zigzag (D : RoleDiary H) (E : RoleDiary K)
    (a : H.Embedding K) (L : Nat → Nat) (C : DiaryCutData H K a L)
    (hLeaf : ∀ i, IsLeaf K (a i))
    (θ : Nat → Nat) (hmono : StrictMono θ)
    (hθ : ∀ i, SplitImages.ImageAt a L i (θ i))
    (hz : HasZigzag H) :
    ∀ p q : LeafPair H,
      (LexEarlier H p.left p.right ↔ LexEarlier H q.left q.right) ↔
      (LexEarlier K (a p.left) (a p.right) ↔ LexEarlier K (a q.left) (a q.right)) := by
  obtain ⟨x,y,z,m,hxy,hyz,hx,hy,hz,h1,h2,h3⟩ := hz
  let p : LeafPair H := ⟨x,y,hxy,hx,hy⟩
  let q : LeafPair H := ⟨y,z,hyz,hy,hz⟩
  have hs := zigzag_opposite D x y z m hxy hyz hx hy hz h1 h2 h3
  have hm1 := SplitImages.leaf_one_meet D a L θ hθ x y hx hy
  have hm2 := SplitImages.leaf_one_meet D a L θ hθ y z hy hz
  have hm3 := SplitImages.leaf_one_meet D a L θ hθ x z hx hz
  rw [h1,(hθ x).leaf hx,(hθ y).leaf hy] at hm1
  rw [h2,(hθ y).leaf hy,(hθ z).leaf hz] at hm2
  rw [(hθ x).leaf hx,(hθ z).leaf hz] at hm3
  have hgt : θ m < K.oneMeetLevel (a x) (a z) := (hmono h3).trans_le hm3.symm.le
  have ht := zigzag_opposite E (a x) (a y) (a z) (θ m)
    (a.strictMono hxy) (a.strictMono hyz) (hLeaf x) (hLeaf y) (hLeaf z) hm1 hm2 hgt
  exact reflect_two_classes
    (fun p : LeafPair H => LexEarlier H p.left p.right)
    (fun p : LeafPair H => LexEarlier K (a p.left) (a p.right))
    p q (sign_class D E a L C hLeaf) hs ht

/-- The manuscript's full pre-embedding certificate, with all
roles and exact leaf-meet equations. No mixed split incidence
preservation is claimed; those bits are handled by the flip. -/
structure Preembedding (H K : Ordered3Graph Nat) (θ : Nat → Nat) : Prop where
  strictMono : StrictMono θ
  markers : ∀ i < 3, θ i = i
  leaf_role : ∀ i, IsLeaf H i → IsLeaf K (θ i)
  one_role : ∀ i, IsOneSplit H i → IsOneSplit K (θ i)
  two_role : ∀ i, IsTwoSplit H i → IsTwoSplit K (θ i)
  leaf_edge : ∀ x y z, x < y → y < z →
    IsLeaf H x → IsLeaf H y → IsLeaf H z →
    (H.edge x y z ↔ K.edge (θ x) (θ y) (θ z))
  one_meet : ∀ x y, IsLeaf H x → IsLeaf H y →
    K.oneMeetLevel (θ x) (θ y) = θ (H.oneMeetLevel x y)
  two_meet : ∀ x y z w, x < y → z < w →
    IsLeaf H x → IsLeaf H y → IsLeaf H z → IsLeaf H w →
    K.twoMeetLevel (θ x) (θ y) (θ z) (θ w) = θ (H.twoMeetLevel x y z w)

theorem preembedding_of_cuts_and_zigzag (D : RoleDiary H) (E : RoleDiary K)
    (a : H.Embedding K) (L : Nat → Nat) (C : DiaryCutData H K a L)
    (hLeaf : ∀ i, IsLeaf K (a i)) (hz : HasZigzag H) :
    ∃ θ : Nat → Nat, Preembedding H K θ ∧ ∀ i, IsLeaf H i → θ i = a i := by
  obtain ⟨θ,hmono,hθ⟩ := SplitImages.exists_map D E a L C hLeaf
  have hrel := relative_sign_of_zigzag D E a L C hLeaf θ hmono hθ hz
  refine ⟨θ,⟨hmono,fun i hi => (hθ i).marker hi,?_,?_,?_,?_,
    SplitImages.leaf_one_meet D a L θ hθ,?_⟩,fun i hi => (hθ i).leaf hi⟩
  · intro i hi
    rw [(hθ i).leaf hi]
    exact hLeaf i
  · intro i hi
    exact ((hθ i).one hi).1
  · intro i hi
    exact ((hθ i).two hi).1
  · intro x y z hxy hyz hx hy hz
    rw [(hθ x).leaf hx,(hθ y).leaf hy,(hθ z).leaf hz]
    exact a.edge_iff hxy hyz
  · intro x y z w hxy hzw hx hy hz hw
    rcases D.pair_meets x y z w hxy hzw hx hy hz hw with hcap | hm | hsplit
    · exact SplitImages.leaf_two_meet_at_cap D a L C θ hθ x y z w hxy hzw hx hy hz hw hcap
    · have hr := hrel ⟨x,y,hxy,hx,hy⟩ ⟨z,w,hzw,hz,hw⟩
      have ht := D.markerOne_pairMeet_transfer_of_relative_orientation E a
        x y z w hxy hzw hx hy hz hw (hLeaf x) (hLeaf y) (hLeaf z) (hLeaf w) hm hr
      rw [(hθ x).leaf hx,(hθ y).leaf hy,(hθ z).leaf hz,(hθ w).leaf hw,hm,
        (hθ 1).marker (by decide)]
      exact ht
    · exact SplitImages.leaf_two_meet_at_split a L θ hθ x y z w hxy hzw hx hy hz hw hsplit

end MarkerOrientation
end ThreeUniformDiaries.DenseMatrix
