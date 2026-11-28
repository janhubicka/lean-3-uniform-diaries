import DenseMatrix.CompactDiaryCodes

/-!
# Necessary local conditions for an efficient exhaustive diary search

Every genuine finite diary occurs among the candidate tables with
the exact numbers of role vertices, nontrivial active split masks,
and marker signs determined by the first singleton separation.
These restrictions are the mathematical reason that the exhaustive
three-leaf computation is small. The proof uses finite completion
only for the already checked countable local meet/orientation laws.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

namespace FiniteEnumerationConditions

theorem one_opposite {H : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n)
    (s a b : Nat) (hs : IsOneSplit H s) (ha : IsLeaf H a) (hb : IsLeaf H b)
    (han : a < n) (hbn : b < n) (hsa : s < a) (hsb : s < b)
    (hm : H.oneMeetLevel a b = s) :
    ¬ (H.edge 0 s a ↔ H.edge 0 s b) := by
  obtain ⟨K,E,f,F⟩ := finite_countable_completion D
  have hsn := hsa.trans han
  have hfs := (F.oneSplit_iff s hs.1 hsn).mpr hs
  have hfa := (F.leaf_iff a ha.1 han).mpr ha
  have hfb := (F.leaf_iff b hb.1 hbn).mpr hb
  have hm' := F.oneMeet a b ha.1 han hb.1 hbn
  rw [hm] at hm'
  have hA := F.edge_iff 0 s a (by have h := hs.1; omega) hsa han
  have hB := F.edge_iff 0 s b (by have h := hs.1; omega) hsb hbn
  rw [F.marker_zero] at hA hB
  intro h
  exact E.oneSplit_witness_opposite_marker (f s) (f a) (f b) hfs hfa hfb
    (F.strictMono hsa) (F.strictMono hsb) hm' (hA.trans (h.trans hB.symm))

theorem two_opposite {H : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n)
    (s a b c d : Nat) (hs : IsTwoSplit H s) (hab : a < b) (hcd : c < d)
    (ha : IsLeaf H a) (hb : IsLeaf H b) (hc : IsLeaf H c) (hd : IsLeaf H d)
    (hbn : b < n) (hdn : d < n) (hsa : s < a) (hsc : s < c)
    (hm : H.twoMeetLevel a b c d = s) :
    ¬ (H.edge s a b ↔ H.edge s c d) := by
  obtain ⟨K,E,f,F⟩ := finite_countable_completion D
  have han := hab.trans hbn
  have hcn := hcd.trans hdn
  have hfs := (F.twoSplit_iff s hs.1 (hsa.trans han)).mpr hs
  have hm' := F.twoMeet a b c d hab hcd ha.1 han hb.1 hbn hc.1 hcn hd.1 hdn
  rw [hm] at hm'
  have hA := F.edge_iff s a b hsa hab hbn
  have hB := F.edge_iff s c d hsc hcd hdn
  intro h
  exact FlipPartitions.pair_bits_differ E (f s) (f a) (f b) (f c) (f d)
    hfs (F.strictMono hsa) (F.strictMono hsc) hm'
    (hA.trans (h.trans hB.symm))

/-- Both sides of every finite singleton split contain actual
selected leaves which have not yet been coded. -/
theorem one_nontrivial {H : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n)
    (s : Nat) (hs : IsOneSplit H s) (hsn : s < n) :
    ∃ a b : Nat, a ∈ frameLeaves H n ∧ b ∈ frameLeaves H n ∧
      s < a ∧ s < b ∧ H.edge 0 s a ∧ ¬ H.edge 0 s b := by
  obtain ⟨a,b,han,hbn,ha,hb,hsa,hsb,hm⟩ := D.prediary.one_split_witness s hs hsn
  have hdiff := one_opposite D hn s a b hs ha hb han hbn hsa hsb hm
  have ha' := (mem_frameLeaves H n a).mpr ⟨ha.1,han,ha⟩
  have hb' := (mem_frameLeaves H n b).mpr ⟨hb.1,hbn,hb⟩
  by_cases h : H.edge 0 s a
  · exact ⟨a,b,ha',hb',hsa,hsb,h,fun he => hdiff (iff_of_true h he)⟩
  · have h' : H.edge 0 s b := by
      by_contra hn'
      exact hdiff (iff_of_false h hn')
    exact ⟨b,a,hb',ha',hsb,hsa,h',h⟩

/-- Both sides of every finite pair split contain actual active
ordered pairs of selected leaves. -/
theorem two_nontrivial {H : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n)
    (s : Nat) (hs : IsTwoSplit H s) (hsn : s < n) :
    ∃ p q : Nat × Nat,
      p ∈ finiteOrderedLeafPairs (frameLeaves H n) ∧
      q ∈ finiteOrderedLeafPairs (frameLeaves H n) ∧
      s < p.1 ∧ s < q.1 ∧ H.edge s p.1 p.2 ∧ ¬ H.edge s q.1 q.2 := by
  obtain ⟨a,b,c,d,hab,hcd,han,hbn,hcn,hdn,ha,hb,hc,hd,hsa,hsc,hm⟩ :=
    D.prediary.two_split_witness s hs hsn
  have hp : (a,b) ∈ finiteOrderedLeafPairs (frameLeaves H n) :=
    (SharpSplitCounts.mem_pairs _ _).mpr ⟨(mem_frameLeaves H n a).mpr ⟨ha.1,han,ha⟩,
      (mem_frameLeaves H n b).mpr ⟨hb.1,hbn,hb⟩,hab⟩
  have hq : (c,d) ∈ finiteOrderedLeafPairs (frameLeaves H n) :=
    (SharpSplitCounts.mem_pairs _ _).mpr ⟨(mem_frameLeaves H n c).mpr ⟨hc.1,hcn,hc⟩,
      (mem_frameLeaves H n d).mpr ⟨hd.1,hdn,hd⟩,hcd⟩
  have hdiff := two_opposite D hn s a b c d hs hab hcd ha hb hc hd hbn hdn hsa hsc hm
  by_cases h : H.edge s a b
  · exact ⟨(a,b),(c,d),hp,hq,hsa,hsc,h,fun he => hdiff (iff_of_true h he)⟩
  · have h' : H.edge s c d := by
      by_contra hn'
      exact hdiff (iff_of_false h hn')
    exact ⟨(c,d),(a,b),hq,hp,hsc,hsa,h',h⟩

/-- The first singleton separation controls the leaf-pair sign.
This is an exact finite-frame statement, not a test only on the
finite examples used in the optimal arity proof. -/
theorem first_singleton_sign {H : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n)
    (a b : Nat) (hab : a < b) (hbn : b < n)
    (ha : IsLeaf H a) (hb : IsLeaf H b) :
    let s := H.oneMeetLevel a b
    IsOneSplit H s ∧ s < a ∧
      ¬ (H.edge 0 s a ↔ H.edge 0 s b) ∧
      (∀ i < s, 0 < i → (H.edge 0 i a ↔ H.edge 0 i b)) ∧
      (H.edge 1 a b ↔ H.edge 0 s b) := by
  let s := H.oneMeetLevel a b
  have hs := D.singleton_meets a b hab hbn ha hb
  have hsa : s < a := by
    have hle := (H.oneMeetLevel_le_min a b).trans (min_le_left _ _)
    by_contra h
    have he : s = a := le_antisymm hle (by omega)
    exact ha.2.1 (by simpa only [← he] using hs.2.1)
  have hsb := hsa.trans hab
  have han := hab.trans hbn
  have hdiff := one_opposite D hn s a b hs ha hb han hbn hsa hsb rfl
  refine ⟨hs,hsa,hdiff,?_,?_⟩
  · intro i hi h0
    exact H.oneMeetLevel_agree a b h0 hi
  · obtain ⟨K,E,f,F⟩ := finite_countable_completion D
    have hfs := (F.oneSplit_iff s hs.1 (hsa.trans han)).mpr hs
    have hfa := (F.leaf_iff a ha.1 han).mpr ha
    have hfb := (F.leaf_iff b hb.1 hbn).mpr hb
    have hmeet := F.oneMeet a b ha.1 han hb.1 hbn
    have h1 := F.edge_iff 1 a b (by have h := ha.1; omega) hab hbn
    have h2 := F.edge_iff 0 s b (by have h := hs.1; omega) hsb hbn
    rw [F.marker_one] at h1
    rw [F.marker_zero] at h2
    have hsign := (E.leaf_marker_one (f a) (f b) (F.strictMono hab) hfa hfb).trans
      (E.lexEarlier_iff_right_split_marker (f s) (f a) (f b) hfs hfa hfb
        (F.strictMono hab) (F.strictMono hsa) hmeet)
    exact h1.symm.trans (hsign.trans h2)

/-- A finite diary's edge table is determined by its three role
sets, split/leaf incidences, leaf-pair signs, and ordinary leaf edges. -/
theorem finite_edge_cases {H : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (a b c : Nat) (hab : a < b) (hbc : b < c)
    (hc : c < n) :
    H.edge a b c ↔
    ((a = 0 ∧ b = 1 ∧ IsOneSplit H c) ∨
     (a = 0 ∧ b = 2 ∧ IsTwoSplit H c) ∨
     (a = 0 ∧ IsOneSplit H b ∧ IsLeaf H c ∧ H.edge 0 b c) ∨
     (IsTwoSplit H a ∧ IsLeaf H b ∧ IsLeaf H c ∧ H.edge a b c) ∨
     (a = 1 ∧ IsLeaf H b ∧ IsLeaf H c ∧ H.edge 1 b c) ∨
     (a = 2 ∧ IsLeaf H b ∧ IsLeaf H c ∧ ¬ H.edge 1 b c) ∨
     (IsLeaf H a ∧ IsLeaf H b ∧ IsLeaf H c ∧ H.edge a b c)) := by
  have hcomp (hL : IsLeaf H b) (hL' : IsLeaf H c) :
      H.edge 2 b c ↔ ¬ H.edge 1 b c :=
    (D.prediary.leaf_marker_two b c hbc hc hL hL').trans
      (not_congr (D.prediary.leaf_marker_one b c hbc hc hL hL')).symm
  constructor
  · intro he
    rcases D.prediary.permitted_edge a b c he with h | h | h | h | h
    · obtain ⟨rfl,hb,hc3⟩ := h
      rcases D.prediary.role_valid c hc3 hc with hl | ho | ht
      · rcases hb with rfl | rfl
        · exact (hl.2.1 he).elim
        · exact (hl.2.2 he).elim
      · rcases hb with rfl | rfl
        · exact Or.inl ⟨rfl,rfl,ho⟩
        · exact (ho.2.2 he).elim
      · rcases hb with rfl | rfl
        · exact (ht.2.1 he).elim
        · exact Or.inr (Or.inl ⟨rfl,rfl,ht⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2,by simpa only [← h.1] using he⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2,he⟩)))
    · obtain ⟨ha,hb,hc'⟩ := h
      rcases ha with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,hb,hc',he⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,hb,hc',(hcomp hb hc').mp he⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1,h.2.1,h.2.2,he⟩)))))
  · intro h
    rcases h with h | h | h | h | h | h | h
    · rcases h with ⟨rfl,rfl,h⟩
      exact h.2.1
    · rcases h with ⟨rfl,rfl,h⟩
      exact h.2.2
    · rcases h with ⟨rfl,_,_,h⟩
      exact h
    · exact h.2.2.2
    · rcases h with ⟨rfl,_,_,h⟩
      exact h
    · rcases h with ⟨rfl,hb,hc',h⟩
      exact (hcomp hb hc').mpr h
    · exact h.2.2.2

end FiniteEnumerationConditions
end ThreeUniformDiaries.DenseMatrix
