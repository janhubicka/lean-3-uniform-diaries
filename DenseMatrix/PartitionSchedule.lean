import DenseMatrix.DiaryTransitions
import DenseMatrix.DiaryEmbedding
import ThreeUniformDiaries.DiaryPreembeddingOneSplit

/-!
# Construction from partitions (lem:schedule)

The schedule specifies equivalences of active leaves and ordered
pairs, and the actual edge table constructed from the events.
Its hypotheses concern the prescribed classes, positive sides,
and deletion conditions, not actual type meets. The induction
below identifies those classes with actual full types. Then the
first disagreements prove all V/E/S conditions of RoleDiary.
This is independent of any Ramsey or stabilization theorem.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

structure PartitionSchedule (H : Ordered3Graph Nat) where
  one : Nat → Nat → Nat → Prop
  pair : Nat → Nat → Nat → Nat → Nat → Prop
  role_valid : ∀ i, 3 ≤ i → IsLeaf H i ∨ IsOneSplit H i ∨ IsTwoSplit H i
  ordered : ∀ x y z, H.edge x y z → x < y ∧ y < z
  permitted : ∀ x y z, H.edge x y z → PermittedDiaryEdge H x y z
  complement : ∀ x y, x < y → IsLeaf H x → IsLeaf H y →
    (H.edge 2 x y ↔ ¬ H.edge 1 x y)
  initial_one : ∀ x y, IsLeaf H x → IsLeaf H y → one 3 x y
  initial_pair : ∀ x y z w, x < y → z < w →
    IsLeaf H x → IsLeaf H y → IsLeaf H z → IsLeaf H w →
    (pair 3 x y z w ↔ (H.edge 1 x y ↔ H.edge 1 z w))
  coordinates : ∀ i x y z w, 3 ≤ i → i ≤ x → i ≤ z → x < y → z < w →
    IsLeaf H x → IsLeaf H y → IsLeaf H z → IsLeaf H w →
    pair i x y z w → one i x z ∧ one i y w
  one_next : ∀ i x y, 3 ≤ i → i < x → i < y →
    IsLeaf H x → IsLeaf H y →
    (one (i+1) x y ↔ one i x y ∧
      (IsOneSplit H i → (H.edge 0 i x ↔ H.edge 0 i y)))
  pair_next : ∀ i x y z w, 3 ≤ i → i < x → i < z → x < y → z < w →
    IsLeaf H x → IsLeaf H y → IsLeaf H z → IsLeaf H w →
    (pair (i+1) x y z w ↔ pair i x y z w ∧
      (IsTwoSplit H i → (H.edge i x y ↔ H.edge i z w)))
  leaf_isolated : ∀ i x, IsLeaf H i → IsLeaf H x → i < x → ¬ one i i x
  leaf_columns : ∀ i x y, IsLeaf H i → IsLeaf H x → IsLeaf H y →
    i < x → i < y → one i x y → pair i i x i y
  leaf_bits : ∀ i x y z w, IsLeaf H i →
    i < x → i < z → x < y → z < w →
    IsLeaf H x → IsLeaf H y → IsLeaf H z → IsLeaf H w →
    pair i x y z w → (H.edge i x y ↔ H.edge i z w)
  one_positive : ∀ i x y, IsOneSplit H i → IsLeaf H x → IsLeaf H y →
    H.edge 0 i x → H.edge 0 i y → one i x y
  one_witness : ∀ i, IsOneSplit H i →
    ∃ x y, IsLeaf H x ∧ IsLeaf H y ∧ i < x ∧ i < y ∧
      one i x y ∧ ¬ (H.edge 0 i x ↔ H.edge 0 i y)
  pair_positive : ∀ i x y z w, IsTwoSplit H i → x < y → z < w →
    IsLeaf H x → IsLeaf H y → IsLeaf H z → IsLeaf H w →
    H.edge i x y → H.edge i z w → pair i x y z w
  pair_witness : ∀ i, IsTwoSplit H i →
    ∃ x y z w, x < y ∧ z < w ∧ IsLeaf H x ∧ IsLeaf H y ∧
      IsLeaf H z ∧ IsLeaf H w ∧ i < x ∧ i < z ∧ pair i x y z w ∧
      ¬ (H.edge i x y ↔ H.edge i z w)
  orientation : ∀ i x y, IsOneSplit H i → IsLeaf H x → IsLeaf H y →
    i < x → x < y → one i x y →
    ¬ (H.edge 0 i x ↔ H.edge 0 i y) →
    (H.edge 1 x y ↔ H.edge 0 i y)

namespace PartitionSchedule
variable {H : Ordered3Graph Nat} (S : PartitionSchedule H)
include S

theorem early_leaf_zero (x a b : Nat) (hx : IsLeaf H x)
    (hab : a < b) (hb : b < 3) : ¬ H.edge a b x := by
  intro he
  rcases S.permitted a b x he with hr | ho | ht | hd | hn
  · rcases hr.2.1 with h | h
    · rw [hr.1,h] at he
      exact hx.2.1 he
    · rw [hr.1,h] at he
      exact hx.2.2 he
  · have h := ho.2.1.1
    omega
  · have h := ht.1.1
    omega
  · have h := hd.2.1.1
    omega
  · have h := hn.1.1
    omega

theorem marker_zero (x y : Nat) (hx : IsLeaf H x) : ¬ H.edge 0 x y := by
  intro he
  rcases S.permitted 0 x y he with hr | ho | ht | hd | hn
  · have h := hx.1
    rcases hr.2.1 with h' | h' <;> omega
  · exact hx.2.1 ho.2.1.2.1
  · have h := ht.1.1
    omega
  · rcases hd.1 with h | h <;> omega
  · have h := hn.1.1
    omega

theorem initial_one_actual (x y : Nat) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    H.SameOneTypeBelow 3 x y := by
  intro a b hab hb
  exact iff_of_false (S.early_leaf_zero x a b hx hab hb)
    (S.early_leaf_zero y a b hy hab hb)

theorem initial_pair_actual (x y z w : Nat) (hxy : x < y) (hzw : z < w)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) (hw : IsLeaf H w) :
    H.SameTwoTypeBelow 3 x y z w ↔ (H.edge 1 x y ↔ H.edge 1 z w) := by
  constructor
  · intro h
    have haux : H.SameAuxTypeBelow 3 x y z w := h.2.2
    exact haux (a := 1) (by decide)
  · intro h
    refine ⟨S.initial_one_actual x z hx hz,S.initial_one_actual y w hy hw,?_⟩
    intro a ha
    have hc : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases hc with rfl | rfl | rfl
    · exact iff_of_false (S.marker_zero x y hx) (S.marker_zero z w hz)
    · exact h
    · exact (S.complement x y hxy hx hy).trans
        ((not_congr h).trans (S.complement z w hzw hz hw).symm)

/-- At a nonleaf event above the markers, the only possible
new singleton test is marker 0 at a 1-split. -/
theorem nonleaf_test (i a x : Nat) (hi : 3 ≤ i) (ha : a < i)
    (hn : ¬ IsLeaf H i) (he : H.edge a i x) :
    a = 0 ∧ IsOneSplit H i := by
  rcases S.permitted a i x he with hr | ho | ht | hd | hh
  · rcases hr.2.1 with h | h <;> omega
  · exact ⟨ho.1,ho.2.1⟩
  · exact (hn ht.2.1).elim
  · exact (hn hd.2.1).elim
  · exact (hn hh.2.1).elim

/-- At a nonleaf event above the markers, only a 2-split can
supply a new edge on an active pair. -/
theorem nonleaf_pair_test (i x y : Nat) (hi : 3 ≤ i)
    (hn : ¬ IsLeaf H i) (he : H.edge i x y) :
    IsTwoSplit H i := by
  rcases S.permitted i x y he with hr | ho | ht | hd | hh
  · have h := hr.1; omega
  · have h := ho.1; omega
  · exact ht.1
  · rcases hd.1 with h | h <;> omega
  · exact (hn hh.1).elim

def CorrectAt (i : Nat) : Prop :=
  (∀ x y, i ≤ x → i ≤ y → IsLeaf H x → IsLeaf H y →
    (S.one i x y ↔ H.SameOneTypeBelow i x y)) ∧
  (∀ x y z w, i ≤ x → i ≤ z → x < y → z < w →
    IsLeaf H x → IsLeaf H y → IsLeaf H z → IsLeaf H w →
    (S.pair i x y z w ↔ H.SameTwoTypeBelow i x y z w))

theorem correct_initial : S.CorrectAt 3 := by
  refine ⟨?_,?_⟩
  · intro x y _ _ hx hy
    exact iff_of_true (S.initial_one x y hx hy) (S.initial_one_actual x y hx hy)
  · intro x y z w _ _ hxy hzw hx hy hz hw
    exact (S.initial_pair x y z w hxy hzw hx hy hz hw).trans
      (S.initial_pair_actual x y z w hxy hzw hx hy hz hw).symm

theorem correct_step (i : Nat) (hi : 3 ≤ i) (hc : S.CorrectAt i) :
    S.CorrectAt (i+1) := by
  have hon : ∀ x y, i+1 ≤ x → i+1 ≤ y → IsLeaf H x → IsLeaf H y →
      (S.one (i+1) x y ↔ H.SameOneTypeBelow (i+1) x y) := by
    intro x y hix hiy hx hy
    have hrec := S.one_next i x y hi hix hiy hx hy
    have hold := hc.1 x y (Nat.le_of_succ_le hix) (Nat.le_of_succ_le hiy) hx hy
    constructor
    · intro h
      obtain ⟨ho,hbit⟩ := hrec.mp h
      have hsame := hold.mp ho
      intro a b hab hb
      by_cases hbi : b < i
      · exact hsame hab hbi
      · have he : b = i := by omega
        subst b
        by_cases hli : IsLeaf H i
        · have hp := S.leaf_columns i x y hli hx hy hix hiy ho
          have ht := (hc.2 i x i y (le_refl _) (le_refl _) hix hiy hli hx hli hy).mp hp
          exact ht.2.2 hab
        · constructor
          · intro ht
            obtain ⟨rfl,hs⟩ := S.nonleaf_test i a x hi hab hli ht
            exact (hbit hs).mp ht
          · intro ht
            obtain ⟨rfl,hs⟩ := S.nonleaf_test i a y hi hab hli ht
            exact (hbit hs).mpr ht
    · intro h
      apply hrec.mpr
      refine ⟨hold.mpr (fun a b hab hb => h hab (hb.trans (Nat.lt_succ_self i))),?_⟩
      intro hs
      exact h (a := 0) (by omega) (Nat.lt_succ_self i)
  refine ⟨hon,?_⟩
  intro x y z w hix hiz hxy hzw hx hy hz hw
  have hrec := S.pair_next i x y z w hi hix hiz hxy hzw hx hy hz hw
  have hold := hc.2 x y z w (Nat.le_of_succ_le hix) (Nat.le_of_succ_le hiz)
    hxy hzw hx hy hz hw
  constructor
  · intro h
    obtain ⟨ho,hbit⟩ := hrec.mp h
    have hsame := hold.mp ho
    have hcoord := S.coordinates (i+1) x y z w (by omega) hix hiz hxy hzw hx hy hz hw h
    refine ⟨(hon x z hix hiz hx hz).mp hcoord.1,
      (hon y w (hix.trans hxy.le) (hiz.trans hzw.le) hy hw).mp hcoord.2,?_⟩
    intro a ha
    by_cases hai : a < i
    · exact hsame.2.2 hai
    · have he : a = i := by omega
      subst a
      by_cases hli : IsLeaf H i
      · exact S.leaf_bits i x y z w hli hix hiz hxy hzw hx hy hz hw ho
      · constructor
        · intro he
          exact (hbit (S.nonleaf_pair_test i x y hi hli he)).mp he
        · intro he
          exact (hbit (S.nonleaf_pair_test i z w hi hli he)).mpr he
  · intro h
    apply hrec.mpr
    refine ⟨hold.mpr ⟨fun _ _ hab hb => h.1 hab (by omega),
      fun _ _ hab hb => h.2.1 hab (by omega),fun _ ha => h.2.2 (by omega)⟩,?_⟩
    intro _
    exact h.2.2 (Nat.lt_succ_self i)

theorem correct (i : Nat) (hi : 3 ≤ i) : S.CorrectAt i := by
  induction i,hi using Nat.le_induction with
  | base => exact S.correct_initial
  | succ i hi ih => exact S.correct_step i hi ih

/-- Witnesses force the exact meet at the prescribed split. -/
theorem singleton_witness (i : Nat) (hi : IsOneSplit H i) :
    ∃ x y, IsLeaf H x ∧ IsLeaf H y ∧ i < x ∧ i < y ∧ H.oneMeetLevel x y = i := by
  obtain ⟨x,y,hx,hy,hix,hiy,he,hn⟩ := S.one_witness i hi
  have hsame := ((S.correct i hi.1).1 x y hix.le hiy.le hx hy).mp he
  have hfail : ¬ H.SameOneTypeBelow (i+1) x y := by
    intro ht
    exact hn (ht (a := 0) (by have hh := hi.1; omega) (Nat.lt_succ_self i))
  exact ⟨x,y,hx,hy,hix,hiy,one_first_difference H i x y (le_min hix.le hiy.le) hsame hfail⟩

theorem pair_split_witness (i : Nat) (hi : IsTwoSplit H i) :
    ∃ x y z w, x < y ∧ z < w ∧ IsLeaf H x ∧ IsLeaf H y ∧
      IsLeaf H z ∧ IsLeaf H w ∧ i < x ∧ i < z ∧ H.twoMeetLevel x y z w = i := by
  obtain ⟨x,y,z,w,hxy,hzw,hx,hy,hz,hw,hix,hiz,he,hn⟩ := S.pair_witness i hi
  have hsame := ((S.correct i hi.1).2 x y z w hix.le hiz.le hxy hzw hx hy hz hw).mp he
  have hfail : ¬ H.SameTwoTypeBelow (i+1) x y z w := by
    intro ht
    exact hn (ht.2.2 (Nat.lt_succ_self i))
  exact ⟨x,y,z,w,hxy,hzw,hx,hy,hz,hw,hix,hiz,
    two_first_difference H i x y z w (le_min hix.le hiz.le) hsame hfail⟩

theorem singleton_meet_lt (x y : Nat) (hxy : x < y) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    H.oneMeetLevel x y < x := by
  have hcap := H.oneMeetLevel_le_min x y
  by_contra hn
  have he : H.oneMeetLevel x y = x := by omega
  have ht : H.SameOneTypeBelow x x y := by simpa only [he] using H.oneMeetLevel_agree x y
  exact S.leaf_isolated x y hx hy hxy (((S.correct x hx.1).1 x y (le_refl _) hxy.le hx hy).mpr ht)

theorem singleton_meet_role_ordered (x y : Nat) (hxy : x < y) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    IsOneSplit H (H.oneMeetLevel x y) := by
  let i := H.oneMeetLevel x y
  have hi : 3 ≤ i := (oneAgreement_iff_le_meet H 3 x y (le_min hx.1 hy.1)).mp
    (S.initial_one_actual x y hx hy)
  have hix : i < x := S.singleton_meet_lt x y hxy hx hy
  have hiy : i < y := hix.trans hxy
  have hsame := H.oneMeetLevel_agree x y
  have h0 := ((S.correct i hi).1 x y hix.le hiy.le hx hy).mpr hsame
  by_contra hnot
  have hnext := (S.one_next i x y hi hix hiy hx hy).mpr ⟨h0,fun h => (hnot h).elim⟩
  have ht := ((S.correct (i+1) (by omega)).1 x y hix hiy hx hy).mp hnext
  have hbad : i+1 ≤ i := (oneAgreement_iff_le_meet H (i+1) x y (le_min hix hiy)).mp ht
  omega

theorem singleton_meet_role (x y : Nat) (hx : IsLeaf H x) (hy : IsLeaf H y) (hne : x ≠ y) :
    IsOneSplit H (H.oneMeetLevel x y) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact S.singleton_meet_role_ordered x y h hx hy
  · rw [H.oneMeetLevel_comm x y]
    exact S.singleton_meet_role_ordered y x h hy hx

theorem pair_meet_role (x y z w : Nat) (hxy : x < y) (hzw : z < w)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) (hw : IsLeaf H w) :
    H.twoMeetLevel x y z w = min x z ∨ H.twoMeetLevel x y z w = 1 ∨
      IsTwoSplit H (H.twoMeetLevel x y z w) := by
  let i := H.twoMeetLevel x y z w
  have hcap : i ≤ min x z := H.twoMeetLevel_le_min x y z w
  have h1 : 1 ≤ i := by
    apply (twoAgreement_iff_le_meet H 1 x y z w (by have h := hx.1; have h' := hz.1; omega)).mp
    refine ⟨?_,?_,?_⟩
    · intro a b hab hb; omega
    · intro a b hab hb; omega
    · intro a ha
      have he : a = 0 := by omega
      subst a
      exact iff_of_false (S.marker_zero x y hx) (S.marker_zero z w hz)
  by_cases he : i = min x z
  · exact Or.inl he
  by_cases hm : i = 1
  · exact Or.inr (Or.inl hm)
  have haux : H.SameAuxTypeBelow i x y z w := (H.twoMeetLevel_agree x y z w).2.2
  have hsign : H.edge 1 x y ↔ H.edge 1 z w := haux (a := 1) (by omega)
  have h3 : 3 ≤ i := (twoAgreement_iff_le_meet H 3 x y z w (le_min hx.1 hz.1)).mp
    ((S.initial_pair_actual x y z w hxy hzw hx hy hz hw).mpr hsign)
  have hix : i < x := by omega
  have hiz : i < z := by omega
  refine Or.inr (Or.inr ?_)
  by_contra hnot
  have h0 := ((S.correct i h3).2 x y z w hix.le hiz.le hxy hzw hx hy hz hw).mpr
    (H.twoMeetLevel_agree x y z w)
  have hnext := (S.pair_next i x y z w h3 hix hiz hxy hzw hx hy hz hw).mpr
    ⟨h0,fun h => (hnot h).elim⟩
  have ht := ((S.correct (i+1) (by omega)).2 x y z w hix hiz hxy hzw hx hy hz hw).mp hnext
  have hbad : i+1 ≤ i := (twoAgreement_iff_le_meet H (i+1) x y z w (le_min hix hiz)).mp ht
  omega

/-- The orientation at the actual first split gives the marker
sign. No circular use of RoleDiary's lex axiom is made. -/
theorem marker_lex (x y : Nat) (hxy : x < y) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    H.edge 1 x y ↔ LexEarlier H x y := by
  let i := H.oneMeetLevel x y
  have hs : IsOneSplit H i := S.singleton_meet_role_ordered x y hxy hx hy
  have hix : i < x := S.singleton_meet_lt x y hxy hx hy
  have hiy : i < y := hix.trans hxy
  have h0 := ((S.correct i hs.1).1 x y hix.le hiy.le hx hy).mpr (H.oneMeetLevel_agree x y)
  have hdiff : ¬ (H.edge 0 i x ↔ H.edge 0 i y) := by
    intro hb
    have hn := (S.one_next i x y hs.1 hix hiy hx hy).mpr ⟨h0,fun _ => hb⟩
    have ht := ((S.correct (i+1) (by have h := hs.1; omega)).1 x y hix hiy hx hy).mp hn
    have hbad : i+1 ≤ i := (oneAgreement_iff_le_meet H (i+1) x y (le_min hix hiy)).mp ht
    omega
  have hm : H.twoMeetLevel i x i y = 0 := by
    apply two_first_difference H 0 i x i y (Nat.zero_le _)
    · exact ⟨fun _ _ _ h => (Nat.not_lt_zero _ h).elim,
        fun _ _ _ h => (Nat.not_lt_zero _ h).elim,
        fun _ h => (Nat.not_lt_zero _ h).elim⟩
    · intro h
      have haux : H.SameAuxTypeBelow 1 i x i y := h.2.2
      exact hdiff (haux (a := 0) (by decide))
  have hsign := S.orientation i x y hs hx hy hix hxy h0 hdiff
  change H.edge 1 x y ↔ ((x < y ∧ i = x) ∨ (i < min x y ∧ H.edge (H.twoMeetLevel i x i y) i y))
  rw [hm]
  have hne : i ≠ x := ne_of_lt hix
  have hmin : i < min x y := lt_min hix hiy
  simpa [hne,hmin] using hsign

/-- The scheduled graph is a genuine diary. All premises of
RoleDiary not already edge-table data have been proved. -/
theorem roleDiary : RoleDiary H := by
  refine ⟨S.role_valid,?_,S.singleton_witness,?_,S.pair_split_witness,?_,?_,
    S.ordered,S.permitted,S.singleton_meet_role,S.pair_meet_role⟩
  · intro i x y hi hx hy he hf
    have hix := (S.ordered 0 i x he).2
    have hiy := (S.ordered 0 i y hf).2
    exact ((S.correct i hi.1).1 x y hix.le hiy.le hx hy).mp (S.one_positive i x y hi hx hy he hf)
  · intro i x y z w hi hxy hzw hx hy hz hw he hf
    have hix := (S.ordered i x y he).1
    have hiz := (S.ordered i z w hf).1
    exact ((S.correct i hi.1).2 x y z w hix.le hiz.le hxy hzw hx hy hz hw).mp
      (S.pair_positive i x y z w hi hxy hzw hx hy hz hw he hf)
  · exact S.marker_lex
  · intro x y hxy hx hy
    exact (S.complement x y hxy hx hy).trans (not_congr (S.marker_lex x y hxy hx hy))

end PartitionSchedule
end ThreeUniformDiaries.DenseMatrix
