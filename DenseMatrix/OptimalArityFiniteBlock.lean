import DenseMatrix.OptimalArityDiary

/-! Assemble the actual two finite diaries from the certified pair tests.
No exhaustive search over ternary structures and no assumption of
a countable diary on the zero-extended frame. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority
namespace OptimalArity

theorem positive_one_coherent (reverse : Bool) (s a b : Nat)
    (hs : IsOneSplit (graph reverse) s) (ha : IsLeaf (graph reverse) a)
    (hb : IsLeaf (graph reverse) b)
    (hea : (graph reverse).edge 0 s a) (heb : (graph reverse).edge 0 s b) :
    (graph reverse).SameOneTypeBelow s a b := by
  rw [one_role] at hs
  rw [leaf_role] at ha hb
  have ha' := (ordered reverse 0 s a hea).2.2.2
  have hb' := (ordered reverse 0 s b heb).2.2.2
  have hA := (singleton_test reverse 0 s a (by omega) hs.2 ha ha').mp hea
  have hB := (singleton_test reverse 0 s b (by omega) hs.2 hb hb').mp heb
  intro u v huv hv
  rw [singleton_test reverse u v a huv (by omega) ha ha',
    singleton_test reverse u v b huv (by omega) hb hb']
  omega

theorem one_witness (reverse : Bool) (s : Nat)
    (hs : IsOneSplit (graph reverse) s) :
    ∃ a b : Nat, a < 45 ∧ b < 45 ∧
      IsLeaf (graph reverse) a ∧ IsLeaf (graph reverse) b ∧
      s < a ∧ s < b ∧ (graph reverse).oneMeetLevel a b = s := by
  rw [one_role] at hs
  refine ⟨s+7,s+8,by omega,by omega,?_,?_,by omega,by omega,?_⟩
  · rw [leaf_role]; omega
  · rw [leaf_role]; omega
  · rw [singleton_meet reverse (s+7) (s+8) (by omega) (by omega) (by omega)]
    omega

theorem positive_two_coherent (reverse : Bool) (s a b c d : Nat)
    (hs : IsTwoSplit (graph reverse) s) (hab : a < b) (hcd : c < d)
    (ha : IsLeaf (graph reverse) a) (_hb : IsLeaf (graph reverse) b)
    (hc : IsLeaf (graph reverse) c) (_hd : IsLeaf (graph reverse) d)
    (he : (graph reverse).edge s a b) (hf : (graph reverse).edge s c d) :
    (graph reverse).SameTwoTypeBelow s a b c d := by
  rw [two_role] at hs
  rw [leaf_role] at ha hc
  obtain ⟨p,rfl,rfl⟩ := pair_of_leaves a b ha hab (ordered reverse s a b he).2.2.2
  obtain ⟨q,rfl,rfl⟩ := pair_of_leaves c d hc hcd (ordered reverse s c d hf).2.2.2
  rw [pair_test reverse s p hs.2] at he
  rw [pair_test reverse s q hs.2] at hf
  have hp : bit reverse (s-3) p = true := by
    rcases he with he | he
    · omega
    · exact he.2
  have hq : bit reverse (s-3) q = true := by
    rcases hf with hf | hf
    · omega
    · exact hf.2
  have h := positive_certificate reverse p q ⟨s-3,by omega⟩ hp hq
  change s-3 ≤ first reverse p q at h
  exact pair_agree reverse p q s (by omega) (by omega)

theorem two_witness (reverse : Bool) (s : Nat)
    (hs : IsTwoSplit (graph reverse) s) :
    ∃ a b c d : Nat, a < b ∧ c < d ∧
      a < 45 ∧ b < 45 ∧ c < 45 ∧ d < 45 ∧
      IsLeaf (graph reverse) a ∧ IsLeaf (graph reverse) b ∧
      IsLeaf (graph reverse) c ∧ IsLeaf (graph reverse) d ∧
      s < a ∧ s < c ∧ (graph reverse).twoMeetLevel a b c d = s := by
  rw [two_role] at hs
  obtain ⟨p,q,hne,he⟩ := witness_certificate reverse ⟨s-3,by omega⟩
  change first reverse p q = s-3 at he
  have hp := leaf_bounds p
  have hq := leaf_bounds q
  refine ⟨_,_,_,_,hp.2.1,hq.2.1,hp.2.1.trans hp.2.2,hp.2.2,
    hq.2.1.trans hq.2.2,hq.2.2,?_,?_,?_,?_,by omega,by omega,?_⟩
  · rw [leaf_role]; exact hp.1
  · rw [leaf_role]; omega
  · rw [leaf_role]; exact hq.1
  · rw [leaf_role]; omega
  · rw [pair_meet reverse p q hne,he]
    omega

theorem lex_earlier (reverse : Bool) (a b : Nat) (ha : 37 ≤ a)
    (hab : a < b) (hb : b < 45) : LexEarlier (graph reverse) a b := by
  have ha' : a < 45 := by omega
  have hb' : 37 ≤ b := by omega
  let s := a-7
  have hs : s < 37 := by omega
  have hm : (graph reverse).oneMeetLevel a b = s := singleton_meet reverse a b ha hab hb
  have hpos : (graph reverse).edge 0 s b :=
    (singleton_test reverse 0 s b (by omega) hs hb' hb).mpr
      ⟨rfl,by omega,hs,by omega⟩
  have hneg : ¬ (graph reverse).edge 0 s a := by
    rw [singleton_test reverse 0 s a (by omega) hs ha ha']
    omega
  have hpair : (graph reverse).twoMeetLevel s a s b = 0 := by
    apply two_first_difference _ 0 s a s b (by omega)
    · refine ⟨?_,?_,?_⟩
      · intro u v huv hv; omega
      · intro u v huv hv; omega
      · intro u hu; omega
    · intro h
      have haux : (graph reverse).SameAuxTypeBelow 1 s a s b := h.2.2
      exact hneg ((haux (a := 0) (by decide)).mpr hpos)
  unfold LexEarlier
  rw [hm]
  exact Or.inr ⟨by omega,by rw [hpair]; exact hpos⟩

theorem finite_prediary (reverse : Bool) : FiniteRolePrediaryBlock (graph reverse) 45 := by
  refine ⟨⟨by decide,ordered reverse⟩,?_,positive_one_coherent reverse,
    ?_,positive_two_coherent reverse,?_,?_,?_,permitted reverse⟩
  · intro z hz _
    rw [leaf_role,one_role,two_role]
    omega
  · intro s hs _
    exact one_witness reverse s hs
  · intro s hs _
    exact two_witness reverse s hs
  · intro a b hab hb ha _
    rw [leaf_role] at ha
    obtain ⟨p,rfl,rfl⟩ := pair_of_leaves a b ha hab hb
    rw [pair_test reverse 1 p (by decide)]
    have hh := lex_earlier reverse _ _ ha hab hb
    simp [hh]
  · intro a b hab hb ha _
    rw [leaf_role] at ha
    obtain ⟨p,rfl,rfl⟩ := pair_of_leaves a b ha hab hb
    rw [pair_test reverse 2 p (by decide)]
    have hh := lex_earlier reverse _ _ ha hab hb
    simp [hh]

/-- The two finite frames are full genuine diaries. -/
theorem finite_diary (reverse : Bool) : FiniteRoleDiaryBlock (graph reverse) 45 := by
  refine ⟨finite_prediary reverse,?_,?_⟩
  · intro a b hab hb ha _
    rw [leaf_role] at ha
    rw [singleton_meet reverse a b ha hab hb,one_role]
    omega
  · intro a b c d hab hcd hb hd ha _ hc _
    rw [leaf_role] at ha hc
    obtain ⟨p,rfl,rfl⟩ := pair_of_leaves a b ha hab hb
    obtain ⟨q,rfl,rfl⟩ := pair_of_leaves c d hc hcd hd
    by_cases he : p = q
    · subst q
      rw [pair_self]
      exact Or.inl (by simp)
    · rw [pair_meet reverse p q he]
      refine Or.inr (Or.inr ?_)
      rw [two_role]
      have h := first_bound reverse p q he
      omega

/-- The two actual distinguished comparisons have opposite order.
This is an invariant of the complete marked eight-leaf support. -/
theorem distinguished_order :
    (graph false).twoMeetLevel 37 38 39 40 <
      (graph false).twoMeetLevel 41 42 43 44 ∧
    (graph true).twoMeetLevel 41 42 43 44 <
      (graph true).twoMeetLevel 37 38 39 40 := by
  have h1 := pair_meet false (0 : Pair) (13 : Pair) (by decide)
  have h2 := pair_meet false (22 : Pair) (27 : Pair) (by decide)
  have h3 := pair_meet true (0 : Pair) (13 : Pair) (by decide)
  have h4 := pair_meet true (22 : Pair) (27 : Pair) (by decide)
  change (graph false).twoMeetLevel 37 38 39 40 = 28 at h1
  change (graph false).twoMeetLevel 41 42 43 44 = 29 at h2
  change (graph true).twoMeetLevel 37 38 39 40 = 29 at h3
  change (graph true).twoMeetLevel 41 42 43 44 = 28 at h4
  rw [h1,h2,h3,h4]
  decide

end OptimalArity
end ThreeUniformDiaries.DenseMatrix
