import ThreeUniformDiaries.DiaryFullRoleDefinition

/-! Direct reuse of the old diary axioms, strengthening the old
capped pair alternative to the literal common-first-leaf clause.
First disagreement at a cut gives the numerical meet exactly. -/

namespace ThreeUniformDiaries.DenseMatrix

open Ordered3Graph DiaryLeafPriority

theorem pair_cap_common_first {H : Ordered3Graph Nat} (D : RoleDiary H)
    {a b c d : Nat} (hab : a < b) (hcd : c < d)
    (ha : IsLeaf H a) (hc : IsLeaf H c)
    (hcap : H.twoMeetLevel a b c d = min a c) : a = c := by
  by_contra hn
  have hs := D.singleton_meets a c ha hc hn
  have hle : H.twoMeetLevel a b c d ≤ H.oneMeetLevel a c := by
    rw [H.twoMeetLevel_eq_min a b c d hab hcd]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have he : H.oneMeetLevel a c = min a c := by
    apply le_antisymm (H.oneMeetLevel_le_min a c)
    rw [← hcap]
    exact hle
  rw [he] at hs
  rcases le_total a c with h | h
  · rw [min_eq_left h] at hs
    exact ha.2.1 hs.2.1
  · rw [min_eq_right h] at hs
    exact hc.2.1 hs.2.1

theorem diary_pair_cases {H : Ordered3Graph Nat} (D : RoleDiary H)
    {a b c d : Nat} (hab : a < b) (hcd : c < d)
    (ha : IsLeaf H a) (hb : IsLeaf H b) (hc : IsLeaf H c) (hd : IsLeaf H d) :
    H.twoMeetLevel a b c d = 1 ∨
    (a = c ∧ H.twoMeetLevel a b c d = a) ∨
    IsTwoSplit H (H.twoMeetLevel a b c d) := by
  rcases D.pair_meets a b c d hab hcd ha hb hc hd with h | h | h
  · have he := pair_cap_common_first D hab hcd ha hc h
    exact Or.inr (Or.inl ⟨he, by simpa [he] using h⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem one_first_difference (H : Ordered3Graph Nat) (i x y : Nat)
    (hi : i ≤ min x y) (h : H.SameOneTypeBelow i x y)
    (hn : ¬ H.SameOneTypeBelow (i+1) x y) :
    H.oneMeetLevel x y = i := by
  classical
  have hlo : i ≤ H.oneMeetLevel x y := Nat.le_findGreatest hi h
  have hm := H.oneMeetLevel_agree x y
  apply le_antisymm _ hlo
  by_contra hnot
  apply hn
  intro a b hab hb
  exact hm hab (by omega)

theorem two_first_difference (H : Ordered3Graph Nat) (i a b c d : Nat)
    (hi : i ≤ min a c) (h : H.SameTwoTypeBelow i a b c d)
    (hn : ¬ H.SameTwoTypeBelow (i+1) a b c d) :
    H.twoMeetLevel a b c d = i := by
  classical
  have hlo : i ≤ H.twoMeetLevel a b c d := Nat.le_findGreatest hi h
  have hm := H.twoMeetLevel_agree a b c d
  apply le_antisymm _ hlo
  by_contra hnot
  apply hn
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy hy
    exact hm.1 hxy (by omega)
  · intro x y hxy hy
    exact hm.2.1 hxy (by omega)
  · intro x hx
    exact hm.2.2 (by omega)

/-- A non-1-split event cannot refine the singleton partition.
This covers both 2-split and surviving-leaf transitions. -/
theorem singleton_stable_at_nonsplit {H : Ordered3Graph Nat} (D : RoleDiary H)
    {i x y : Nat} (hx : IsLeaf H x) (hy : IsLeaf H y)
    (hi : i ≤ min x y) (hrole : ¬ IsOneSplit H i)
    (h : H.SameOneTypeBelow i x y) : H.SameOneTypeBelow (i+1) x y := by
  by_contra hn
  have he := one_first_difference H i x y hi h hn
  have hne : x ≠ y := by
    intro hh
    subst y
    apply hn
    intro a b hab hb
    rfl
  have hs := D.singleton_meets x y hx hy hne
  rw [he] at hs
  exact hrole hs

/-- If the two pairs survive the current cut, a non-2-split
event (above marker 1) cannot refine the full pair partition. -/
theorem pair_stable_at_nonsplit {H : Ordered3Graph Nat} (D : RoleDiary H)
    {i a b c d : Nat} (hab : a < b) (hcd : c < d)
    (ha : IsLeaf H a) (hb : IsLeaf H b) (hc : IsLeaf H c) (hd : IsLeaf H d)
    (hi : i < min a c) (hmark : 1 < i) (hrole : ¬ IsTwoSplit H i)
    (h : H.SameTwoTypeBelow i a b c d) : H.SameTwoTypeBelow (i+1) a b c d := by
  by_contra hn
  have he := two_first_difference H i a b c d hi.le h hn
  rcases D.pair_meets a b c d hab hcd ha hb hc hd with hh | hh | hh
  · omega
  · omega
  · rw [he] at hh
    exact hrole hh

/-- At a leaf event no other active leaf can have its type:
the capped meet would have the role of a leaf rather than a split. -/
theorem leaf_event_singleton {H : Ordered3Graph Nat} (D : RoleDiary H)
    {i x : Nat} (hi : IsLeaf H i) (hx : IsLeaf H x) (hix : i < x) :
    ¬ H.SameOneTypeBelow i i x := by
  classical
  intro h
  have hl : i ≤ H.oneMeetLevel i x :=
    Nat.le_findGreatest (by omega : i ≤ min i x) h
  have hu := H.oneMeetLevel_le_min i x
  have he : H.oneMeetLevel i x = i := by omega
  have hs := D.singleton_meets i x hi hx (ne_of_lt hix)
  rw [he] at hs
  exact hi.2.1 hs.2.1

/-- At a coding leaf, pair classes containing that leaf in the first
coordinate cannot contain any pair with a different first coordinate. -/
theorem leaf_event_pair_first {H : Ordered3Graph Nat} (D : RoleDiary H)
    {i x y z : Nat} (hi : IsLeaf H i) (hy : IsLeaf H y)
    (hix : i < x) (hiy : i ≤ y) (hyz : y < z)
    (h : H.SameTwoTypeBelow i i x y z) : y = i := by
  by_contra hn
  have hlt : i < y := by omega
  exact leaf_event_singleton D hi hy hlt h.1

end ThreeUniformDiaries.DenseMatrix
