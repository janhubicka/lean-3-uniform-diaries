import DenseMatrix.PartitionCount
import Mathlib.Data.Nat.Pairing

/-! Sharp counts on a selected finite leaf support of a genuine
countable diary. Use all selected leaves and pairs throughout;
classes freeze when their first vertex is coded. Thus only
genuine split events contribute to the number of classes.
The final count on leaves is discrete; the final pair count is
bounded by the number of ordered pairs, which is binomial(m,2). -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority PartitionCount
namespace SharpSplitCounts

theorem count_events {α : Type*} [DecidableEq α]
    (L : Finset α) (rank : α → Nat) (R : Nat → α → α → Prop)
    (S : Finset Nat) (lo hi : Nat) (hlo : lo ≤ hi)
    (hrank : Set.InjOn rank (↑L : Set α)) (hR : ∀ i, Equivalence (R i))
    (hS : ∀ i ∈ S, lo ≤ i ∧ i < hi) (bit : Nat → α → Prop)
    (hstep : ∀ i, lo ≤ i → i < hi → ∀ x ∈ L, ∀ y ∈ L,
      R (i+1) x y ↔ R i x y ∧ (bit i x ↔ bit i y))
    (hpos : ∀ i ∈ S, ∀ x ∈ L, ∀ y ∈ L, bit i x → bit i y → R i x y)
    (hwit : ∀ i ∈ S, ∃ a ∈ L, ∃ b ∈ L, R i a b ∧ bit i a ∧ ¬ bit i b)
    (hzero : ∀ i, i ∉ S → ∀ x ∈ L, ¬ bit i x) :
    (reps L rank (R hi)).card = (reps L rank (R lo)).card + S.card := by
  classical
  let c := fun i => (reps L rank (R i)).card
  have hinc (i : Nat) (hil : lo ≤ i) (hih : i < hi) :
      c (i+1) = c i + if i ∈ S then 1 else 0 := by
    by_cases hs : i ∈ S
    · obtain ⟨a,ha,b,hb,hab,hba,hbb⟩ := hwit i hs
      simpa only [if_pos hs] using
        reps_binary_split L rank (R i) (R (i+1)) (bit i) hrank (hR i) (hR (i+1))
          (hstep i hil hih) (hpos i hs) a b ha hb hab hba hbb
    · have he := reps_congr L rank (R i) (R (i+1)) (fun x hx y hy =>
        ⟨fun h => (hstep i hil hih x hx y hy).mpr
          ⟨h,iff_of_false (hzero i hs x hx) (hzero i hs y hy)⟩,
          fun h => ((hstep i hil hih x hx y hy).mp h).1⟩)
      simp only [c,if_neg hs,Nat.add_zero,he]
  have hc := telescoping c (fun i => i ∈ S) lo hi hlo hinc
  have he : (Finset.Ico lo hi).filter (fun i => i ∈ S) = S := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_Ico]
    exact ⟨And.right,fun h => ⟨hS i h,h⟩⟩
  simpa only [c,he] using hc

theorem one_equiv (H : Ordered3Graph Nat) (i : Nat) :
    Equivalence (H.SameOneTypeBelow i) := by
  constructor
  · intro x _ _ _ _
    exact Iff.rfl
  · intro x y h _ _ hab hb
    exact (h hab hb).symm
  · intro x y z h g _ _ hab hb
    exact (h hab hb).trans (g hab hb)

def pairRel (H : Ordered3Graph Nat) (i : Nat) (p q : Nat × Nat) : Prop :=
  H.SameTwoTypeBelow i p.1 p.2 q.1 q.2

theorem pair_equiv (H : Ordered3Graph Nat) (i : Nat) :
    Equivalence (pairRel H i) := by
  constructor
  · intro p
    exact ⟨(one_equiv H i).refl _,(one_equiv H i).refl _,fun _ _ => Iff.rfl⟩
  · intro p q h
    exact ⟨(one_equiv H i).symm h.1,(one_equiv H i).symm h.2.1,
      fun _ ha => (h.2.2 ha).symm⟩
  · intro p q r h g
    exact ⟨(one_equiv H i).trans h.1 g.1,(one_equiv H i).trans h.2.1 g.2.1,
      fun _ ha => (h.2.2 ha).trans (g.2.2 ha)⟩

def endCut (L : Finset Nat) : Nat := max 3 (L.sup id + 1)

theorem endCut_ge (L : Finset Nat) : 3 ≤ endCut L := le_max_left _ _

theorem lt_endCut (L : Finset Nat) {x : Nat} (hx : x ∈ L) : x < endCut L := by
  have h : x ≤ L.sup id := Finset.le_sup (f := id) hx
  exact (Nat.lt_succ_of_le h).trans_le (le_max_right _ _)

theorem mem_oneEvents (H : Ordered3Graph Nat) (L : Finset Nat) (i : Nat) :
    i ∈ finiteOneMeetSupport H L ↔
      ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ H.oneMeetLevel x y = i := by
  classical
  unfold finiteOneMeetSupport
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hxy,he⟩ := Finset.mem_image.mp h
    have hh := Finset.mem_filter.mp hxy
    have hp := Finset.mem_product.mp hh.1
    exact ⟨x,hp.1,y,hp.2,hh.2,he⟩
  · rintro ⟨x,hx,y,hy,hn,he⟩
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hn⟩,he⟩

theorem oneEvent_role {H : Ordered3Graph Nat} (D : RoleDiary H)
    (L : Finset Nat) (hL : ∀ x ∈ L, IsLeaf H x) (i : Nat)
    (hi : i ∈ finiteOneMeetSupport H L) : IsOneSplit H i := by
  obtain ⟨x,hx,y,hy,hn,he⟩ := (mem_oneEvents H L i).mp hi
  rw [← he]
  exact D.singleton_meets x y (hL x hx) (hL y hy) hn

theorem one_separation {H : Ordered3Graph Nat} (D : RoleDiary H)
    {i x y : Nat} (hx : IsLeaf H x) (hy : IsLeaf H y)
    (hix : i ≤ x) (hiy : i ≤ y) (h : H.SameOneTypeBelow i x y) :
    x = i ↔ y = i := by
  constructor
  · intro he
    subst x
    by_contra hn
    exact leaf_event_singleton D hx hy (by omega) h
  · intro he
    subst y
    by_contra hn
    exact leaf_event_singleton D hy hx (by omega) ((one_equiv H i).symm h)

theorem one_step {H : Ordered3Graph Nat} (D : RoleDiary H)
    (L : Finset Nat) (hL : ∀ x ∈ L, IsLeaf H x) (i x y : Nat)
    (hx : x ∈ L) (hy : y ∈ L) (hix : i < x) (hiy : i < y) :
    H.SameOneTypeBelow (i+1) x y ↔ H.SameOneTypeBelow i x y ∧
      ((i ∈ finiteOneMeetSupport H L ∧ H.edge 0 i x) ↔
        (i ∈ finiteOneMeetSupport H L ∧ H.edge 0 i y)) := by
  by_cases hi : i ∈ finiteOneMeetSupport H L
  · have hs := oneEvent_role D L hL i hi
    simpa only [hi,true_and] using
      D.sameOneTypeBelow_succ_iff_of_oneSplit i x y hs (hL x hx) (hL y hy)
  · constructor
    · intro h
      exact ⟨fun _ _ hab hb => h hab (hb.trans (Nat.lt_succ_self i)),
        iff_of_false (fun h => hi h.1) (fun h => hi h.1)⟩
    · rintro ⟨h,_⟩
      by_contra hn
      have hm := one_first_difference H i x y (le_min hix.le hiy.le) h hn
      have hne : x ≠ y := by
        intro he
        subst y
        exact hn ((one_equiv H _).refl _)
      exact hi ((mem_oneEvents H L i).mpr ⟨x,hx,y,hy,hne,hm⟩)

theorem singleton_split_count {H : Ordered3Graph Nat} (D : RoleDiary H)
    (L : Finset Nat) (hL : ∀ x ∈ L, IsLeaf H x) :
    (finiteOneMeetSupport H L).card = L.card - 1 := by
  classical
  by_cases hem : L.Nonempty
  · let R := frozen id H.SameOneTypeBelow
    let S := finiteOneMeetSupport H L
    let bit := fun i x => i ∈ S ∧ H.edge 0 i x
    have heq (i : Nat) : Equivalence (R i) := frozen_equivalence _ _ (one_equiv H) i
    have hcount := count_events L id R S 3 (endCut L) (endCut_ge L)
      (fun _ _ _ _ h => h) heq
    have hS : ∀ i ∈ S, 3 ≤ i ∧ i < endCut L := by
      intro i hi
      obtain ⟨x,hx,y,hy,_,hm⟩ := (mem_oneEvents H L i).mp hi
      have hh := H.oneMeetLevel_le_min x y
      rw [hm] at hh
      exact ⟨(oneEvent_role D L hL i hi).1,
        (hh.trans (min_le_left _ _)).trans_lt (lt_endCut L hx)⟩
    have hstep : ∀ i, 3 ≤ i → i < endCut L → ∀ x ∈ L, ∀ y ∈ L,
        R (i+1) x y ↔ R i x y ∧ (bit i x ↔ bit i y) := by
      intro i _ _ x hx y hy
      exact frozen_step L id H.SameOneTypeBelow i (bit i)
        (fun x hx y hy hix hiy h => one_separation D (hL x hx) (hL y hy) hix hiy h)
        (fun x hx y hy hix hiy => one_step D L hL i x y hx hy hix hiy)
        (fun x _ hle h => not_lt_of_ge hle (D.edge_ordered 0 i x h.2).2) x hx y hy
    have hpos : ∀ i ∈ S, ∀ x ∈ L, ∀ y ∈ L, bit i x → bit i y → R i x y := by
      intro i hi x hx y hy h g
      exact Or.inl ⟨(D.edge_ordered 0 i x h.2).2.le,(D.edge_ordered 0 i y g.2).2.le,
        D.one_split_coherent i x y (oneEvent_role D L hL i hi) (hL x hx) (hL y hy) h.2 g.2⟩
    have hwit : ∀ i ∈ S, ∃ a ∈ L, ∃ b ∈ L, R i a b ∧ bit i a ∧ ¬ bit i b := by
      intro i hi
      obtain ⟨x,hx,y,hy,_,hm⟩ := (mem_oneEvents H L i).mp hi
      have hr := oneEvent_role D L hL i hi
      have hb := SplitImages.one_split_before hr (hL x hx) (hL y hy) hm
      have hs : H.SameOneTypeBelow i x y := by rw [← hm]; exact H.oneMeetLevel_agree _ _
      have hd := D.oneSplit_witness_opposite_marker i x y hr (hL x hx) (hL y hy) hb.1 hb.2 hm
      by_cases he : H.edge 0 i x
      · exact ⟨x,hx,y,hy,Or.inl ⟨hb.1.le,hb.2.le,hs⟩,⟨hi,he⟩,
          fun h => hd (iff_of_true he h.2)⟩
      · have hp : H.edge 0 i y := by
          by_contra hn
          exact hd (iff_of_false he hn)
        exact ⟨y,hy,x,hx,Or.inl ⟨hb.2.le,hb.1.le,(one_equiv H i).symm hs⟩,
          ⟨hi,hp⟩,fun h => he h.2⟩
    have h := hcount hS bit hstep hpos hwit (fun i hi _ _ h => hi h.1)
    have hstart : (reps L id (R 3)).card = 1 :=
      reps_indiscrete_card L id (R 3) (fun _ _ _ _ h => h) (heq 3) hem
        (fun x hx y hy => Or.inl ⟨(hL x hx).1,(hL y hy).1,
          MarkerOrientation.leaf_sameOneTypeBelow_three D x y (hL x hx) (hL y hy)⟩)
    have hfinal : reps L id (R (endCut L)) = L := by
      apply reps_discrete
      intro x hx y hy h
      rcases h with ⟨hx',_,_⟩ | ⟨he,_,_⟩
      · exact (not_lt_of_ge hx' (lt_endCut L hx)).elim
      · exact he
    rw [hstart,hfinal] at h
    change L.card = 1 + (finiteOneMeetSupport H L).card at h
    omega
  · have h : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hem
    simp [h,finiteOneMeetSupport]

noncomputable def twoEvents (H : Ordered3Graph Nat) (L : Finset Nat) : Finset Nat := by
  classical
  exact (finiteTwoMeetSupport H L).filter (IsTwoSplit H)

theorem mem_pairs (L : Finset Nat) (p : Nat × Nat) :
    p ∈ finiteOrderedLeafPairs L ↔ p.1 ∈ L ∧ p.2 ∈ L ∧ p.1 < p.2 := by
  unfold finiteOrderedLeafPairs
  constructor
  · intro h
    obtain ⟨hp,ho⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_product.mp hp).1,(Finset.mem_product.mp hp).2,ho⟩
  · rintro ⟨hx,hy,ho⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,ho⟩

theorem mem_twoEvents (H : Ordered3Graph Nat) (L : Finset Nat) (i : Nat) :
    i ∈ twoEvents H L ↔ IsTwoSplit H i ∧
      ∃ p ∈ finiteOrderedLeafPairs L, ∃ q ∈ finiteOrderedLeafPairs L,
        H.twoMeetLevel p.1 p.2 q.1 q.2 = i := by
  classical
  unfold twoEvents finiteTwoMeetSupport
  constructor
  · intro h
    obtain ⟨hh,hr⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨p,q⟩,hpq,he⟩ := Finset.mem_image.mp hh
    exact ⟨hr,p,(Finset.mem_product.mp hpq).1,q,(Finset.mem_product.mp hpq).2,he⟩
  · rintro ⟨hr,p,hp,q,hq,he⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,he⟩,hr⟩

theorem pair_step {H : Ordered3Graph Nat} (D : RoleDiary H)
    (L : Finset Nat) (hL : ∀ x ∈ L, IsLeaf H x) (i : Nat) (hi : 3 ≤ i)
    (p q : Nat × Nat) (hp : p ∈ finiteOrderedLeafPairs L) (hq : q ∈ finiteOrderedLeafPairs L)
    (hip : i < p.1) (hiq : i < q.1) :
    pairRel H (i+1) p q ↔ pairRel H i p q ∧
      ((i ∈ twoEvents H L ∧ H.edge i p.1 p.2) ↔
        (i ∈ twoEvents H L ∧ H.edge i q.1 q.2)) := by
  have hp' := (mem_pairs L p).mp hp
  have hq' := (mem_pairs L q).mp hq
  by_cases he : i ∈ twoEvents H L
  · have hs := ((mem_twoEvents H L i).mp he).1
    simpa only [pairRel,he,true_and] using
      D.sameTwoTypeBelow_succ_iff_of_twoSplit i p.1 p.2 q.1 q.2 hs
  · constructor
    · intro h
      exact ⟨AbsorptionLabels.two_down h,iff_of_false (fun h => he h.1) (fun h => he h.1)⟩
    · rintro ⟨h,_⟩
      by_contra hn
      have hm := two_first_difference H i p.1 p.2 q.1 q.2 (le_min hip.le hiq.le) h hn
      have hs := D.pair_meets p.1 p.2 q.1 q.2 hp'.2.2 hq'.2.2
        (hL _ hp'.1) (hL _ hp'.2.1) (hL _ hq'.1) (hL _ hq'.2.1)
      have hr : IsTwoSplit H i := by
        rw [hm] at hs
        rcases hs with hs | hs | hs
        · omega
        · omega
        · exact hs
      exact he ((mem_twoEvents H L i).mpr ⟨hr,p,hp,q,hq,hm⟩)

/-- The number of genuine pair splits of a selected support is at
most the number of unordered pairs of its leaves. -/
theorem pair_split_bound_strong {H : Ordered3Graph Nat} (D : RoleDiary H)
    (L : Finset Nat) (hL : ∀ x ∈ L, IsLeaf H x) :
    (twoEvents H L).card ≤ L.card.choose 2 - 1 := by
  classical
  let P := finiteOrderedLeafPairs L
  let rank := fun p : Nat × Nat => Nat.pair p.1 p.2
  let R := frozen Prod.fst (pairRel H)
  let S := twoEvents H L
  let bit := fun i (p : Nat × Nat) => i ∈ S ∧ H.edge i p.1 p.2
  have hrank : Set.InjOn rank (↑P : Set (Nat × Nat)) := by
    intro p _ q _ he
    exact Nat.pairEquiv.injective he
  have heq (i : Nat) : Equivalence (R i) := frozen_equivalence _ _ (pair_equiv H) i
  have hS : ∀ i ∈ S, 3 ≤ i ∧ i < endCut L := by
    intro i hi
    obtain ⟨hr,p,hp,q,hq,hm⟩ := (mem_twoEvents H L i).mp hi
    have hh := H.twoMeetLevel_le_min p.1 p.2 q.1 q.2
    rw [hm] at hh
    exact ⟨hr.1,(hh.trans (min_le_left _ _)).trans_lt (lt_endCut L ((mem_pairs L p).mp hp).1)⟩
  have hstep : ∀ i, 3 ≤ i → i < endCut L → ∀ p ∈ P, ∀ q ∈ P,
      R (i+1) p q ↔ R i p q ∧ (bit i p ↔ bit i q) := by
    intro i hi _ p hp q hq
    exact frozen_step P Prod.fst (pairRel H) i (bit i)
      (fun p hp q hq hip hiq h =>
        one_separation D (hL _ ((mem_pairs L p).mp hp).1)
          (hL _ ((mem_pairs L q).mp hq).1) hip hiq h.1)
      (fun p hp q hq hip hiq => pair_step D L hL i hi p q hp hq hip hiq)
      (fun p _ hle h => not_lt_of_ge hle (D.edge_ordered i p.1 p.2 h.2).1) p hp q hq
  have hpos : ∀ i ∈ S, ∀ p ∈ P, ∀ q ∈ P, bit i p → bit i q → R i p q := by
    intro i hi p hp q hq h g
    have hr := ((mem_twoEvents H L i).mp hi).1
    have hp' := (mem_pairs L p).mp hp
    have hq' := (mem_pairs L q).mp hq
    exact Or.inl ⟨(D.edge_ordered i p.1 p.2 h.2).1.le,(D.edge_ordered i q.1 q.2 g.2).1.le,
      D.two_split_coherent i p.1 p.2 q.1 q.2 hr hp'.2.2 hq'.2.2
        (hL _ hp'.1) (hL _ hp'.2.1) (hL _ hq'.1) (hL _ hq'.2.1) h.2 g.2⟩
  have hwit : ∀ i ∈ S, ∃ p ∈ P, ∃ q ∈ P, R i p q ∧ bit i p ∧ ¬ bit i q := by
    intro i hi
    obtain ⟨hr,p,hp,q,hq,hm⟩ := (mem_twoEvents H L i).mp hi
    have hb := SplitImages.two_split_before hr (hL _ ((mem_pairs L p).mp hp).1)
      (hL _ ((mem_pairs L q).mp hq).1) hm
    have hs : pairRel H i p q := by
      change H.SameTwoTypeBelow i p.1 p.2 q.1 q.2
      rw [← hm]
      exact H.twoMeetLevel_agree _ _ _ _
    have hd := FlipPartitions.pair_bits_differ D i p.1 p.2 q.1 q.2 hr hb.1 hb.2 hm
    by_cases he : H.edge i p.1 p.2
    · exact ⟨p,hp,q,hq,Or.inl ⟨hb.1.le,hb.2.le,hs⟩,⟨hi,he⟩,fun h => hd (iff_of_true he h.2)⟩
    · have hp' : H.edge i q.1 q.2 := by
        by_contra hn
        exact hd (iff_of_false he hn)
      exact ⟨q,hq,p,hp,Or.inl ⟨hb.2.le,hb.1.le,(pair_equiv H i).symm hs⟩,
        ⟨hi,hp'⟩,fun h => he h.2⟩
  have h := count_events P rank R S 3 (endCut L) (endCut_ge L) hrank heq hS bit
    hstep hpos hwit (fun i hi _ _ h => hi h.1)
  have hc := Finset.card_le_card (reps_subset P rank (R (endCut L)))
  have hp : P.card = L.card.choose 2 := by
    exact Finset.card_product_filter_lt (s := L)
  rw [hp] at hc
  change (reps P rank (R (endCut L))).card =
    (reps P rank (R 3)).card + (twoEvents H L).card at h
  by_cases hP : P.Nonempty
  · obtain ⟨p,hp'⟩ := hP
    obtain ⟨r,hr,_⟩ := representative P rank (R 3) (heq 3) p hp'
    have hpos := Finset.card_pos.mpr (show (reps P rank (R 3)).Nonempty from ⟨r,hr⟩)
    omega
  · have hzero : P.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hP)
    have hz : L.card.choose 2 = 0 := hp.symm.trans hzero
    omega

theorem pair_split_bound {H : Ordered3Graph Nat} (D : RoleDiary H)
    (L : Finset Nat) (hL : ∀ x ∈ L, IsLeaf H x) :
    (twoEvents H L).card ≤ L.card.choose 2 :=
  (pair_split_bound_strong D L hL).trans (Nat.sub_le _ _)

end SharpSplitCounts
end ThreeUniformDiaries.DenseMatrix
