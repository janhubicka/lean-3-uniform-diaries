import DenseMatrixAppendix.PaddingPhysicalPrefix

/-!
# Concrete padded-copy witness

Use the common initial schedule i+1, then two interleaved
schedules. The second copy has bit 3 set in the unused columns
beyond the common prefix. Common pair bits are always zero.
No additional absorption or Ramsey theorem is assumed.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority BlockLabels Projection Frontier
namespace Padding

def schedule (c s i : Nat) : Nat :=
  if i < 3 then i else if i < c then i+1 else c+1+s+2*(i-c)

theorem schedule_strict (c s : Nat) (hc : 3 < c) : StrictMono (schedule c s) := by
  intro i j hij
  unfold schedule
  split <;> split <;> try split <;> try split <;> omega

theorem schedule_zero (c s : Nat) : schedule c s 0 = 0 := rfl

theorem schedule_markers (c s : Nat) (i : Nat) (hi : i < 3) :
    schedule c s i = i := if_pos hi

theorem schedule_common (c i : Nat) (hi : i < c) :
    schedule c 0 i = schedule c 1 i := by
  unfold schedule
  split <;> simp [hi]

theorem schedule_before (c s i : Nat) (hi : 3 ≤ i) (hic : i < c) :
    schedule c s i = i+1 := by simp [schedule,not_lt_of_ge hi,hic]

theorem schedule_after (c s i : Nat) (hc : 3 < c) (hi : c ≤ i) :
    schedule c s i = c+1+s+2*(i-c) := by
  simp [schedule,show ¬ i < 3 by omega,not_lt_of_ge hi]

theorem schedule_gap_three (c s : Nat) (hc : 3 < c) :
    3 < schedule c s 3 := by rw [schedule_before c s 3 le_rfl hc]; omega

theorem schedule_interleaved (c x : Nat) (hc : 3 < c) (hx : c ≤ x) :
    schedule c 1 (x-1) < schedule c 0 x ∧ schedule c 0 x < schedule c 1 x := by
  rw [schedule_after c 0 x hc hx,schedule_after c 1 x hc hx]
  by_cases h : x = c
  · subst x
    rw [schedule_before c 1 (c-1) (by omega) (by omega)]
    omega
  · rw [schedule_after c 1 (x-1) hc (by omega)]
    omega

def zeroBit : Nat → Bool := fun _ => false
def zeroColumn : Nat → Nat → Bool := fun _ _ => false
def crossColumn (c : Nat) : Nat → Nat → Bool :=
  fun r a => decide (c+1 ≤ r ∧ a = 3)

theorem columns_common (c k r : Nat) (hk : k < c) (hr : r < schedule c 0 k) :
    zeroColumn r = crossColumn c r := by
  have hbound : schedule c 0 k ≤ c := by
    by_cases h : k < 3
    · rw [schedule_markers c 0 k h]
      omega
    · rw [schedule_before c 0 k (by omega) hk]
      omega
  funext a
  simp [zeroColumn,crossColumn,show ¬ c+1 ≤ r by omega]

section Copies
variable (H : Ordered3Graph Nat) (D : RoleDiary H) (c : Nat) (hc : 3 < c)
local notation "L0" => schedule c 0
local notation "L1" => schedule c 1
local notation "M0" => schedule_strict c 0 hc
local notation "M1" => schedule_strict c 1 hc
local notation "S0" => selection L0 M0 (schedule_zero c 0) zeroBit zeroColumn
local notation "S1" => selection L1 M1 (schedule_zero c 1) zeroBit (crossColumn c)
local notation "F0" => paddedAction L0 M0 (schedule_zero c 0) zeroBit zeroColumn H D (schedule_markers c 0)
local notation "F1" => paddedAction L1 M1 (schedule_zero c 1) zeroBit (crossColumn c) H D (schedule_markers c 1)

theorem copy0_exact : ExactTR H blockGraph 3 F0 :=
  paddedAction_exact L0 M0 (schedule_zero c 0) zeroBit zeroColumn H D (schedule_markers c 0)

theorem copy1_exact : ExactTR H blockGraph 3 F1 :=
  paddedAction_exact L1 M1 (schedule_zero c 1) zeroBit (crossColumn c) H D (schedule_markers c 1)

theorem common_leaf (i : Nat) (hi : i < c) (hl : IsLeaf H i) : F0 i = F1 i := by
  have he := mapOne_common L0 L1 M0 M1 (schedule_zero c 0) (schedule_zero c 1)
    zeroBit zeroBit zeroColumn (crossColumn c) i
    (fun j hj => schedule_common c j (hj.trans_lt hi))
    (fun _ _ => rfl) (fun r hr => columns_common c i r hi hr) (oneHistory H i i)
  exact (fullAction_leaf markerBase H S0
      (selection_extends L0 M0 (schedule_zero c 0) zeroBit zeroColumn)
      (schedule_markers c 0) D (markerBase_faithful H D) (markerBase_markers H D) i hl).trans
    ((raw_leaf_eq H S0 S1 i hl.1 (schedule_common c i hi) he).trans
      (fullAction_leaf markerBase H S1
        (selection_extends L1 M1 (schedule_zero c 1) zeroBit (crossColumn c))
        (schedule_markers c 1) D (markerBase_faithful H D) (markerBase_markers H D) i hl).symm)

/-- The physical end of a common source block. Its raw length is
one more than that of the selected block. -/
noncomputable def commonEnd (k : Nat) : Nat := BlockBoundary.start (L0 k+1-3)

theorem common_end_one (k x : Nat) (hk : 3 ≤ k) (hkc : k < c)
    (hix : k < x) (hx : IsLeaf H x) :
    blockGraph.SameOneTypeBelow (commonEnd c k) (F0 x) (F1 x) := by
  have hr : 3 ≤ L0 k+1 := by have h := strictMono_nat_ge L0 M0 k; omega
  have h0 : L0 k+1 ≤ L0 x := M0 hix
  have h1 : L0 k+1 ≤ L1 x := by
    rw [schedule_common c k hkc]
    exact M1 hix
  have he := one_child_common L0 L1 M0 M1 (schedule_zero c 0) (schedule_zero c 1)
    zeroBit zeroBit zeroColumn (crossColumn c) (show k+1 ≤ x from hix)
    (fun j hj => schedule_common c j (hj.trans_lt hkc))
    (fun _ _ => rfl) (fun r hr => columns_common c k r hkc hr)
    (oneHistory H x x) h0 h1
  rw [paddedAction_leaf L0 M0 (schedule_zero c 0) zeroBit zeroColumn H D (schedule_markers c 0) x hx,
    paddedAction_leaf L1 M1 (schedule_zero c 1) zeroBit (crossColumn c) H D (schedule_markers c 1) x hx]
  have ht := raw_one_type H S0 S1 (L0 k+1) x hr hx.1 h0 h1 he
  rw [label_action markerBase H S0 x hx.1,label_action markerBase H S1 x hx.1] at ht
  exact ht

theorem common_end_two (k x y : Nat) (hk : 3 ≤ k) (hkc : k < c)
    (hix : k < x) (hxy : x < y) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    blockGraph.SameTwoTypeBelow (commonEnd c k) (F0 x) (F0 y) (F1 x) (F1 y) := by
  have hr : 3 ≤ L0 k+1 := by have h := strictMono_nat_ge L0 M0 k; omega
  have h0 : L0 k+1 ≤ L0 x := M0 hix
  have h1 : L0 k+1 ≤ L1 x := by rw [schedule_common c k hkc]; exact M1 hix
  have hlev : ∀ j ≤ k, L0 j = L1 j := fun j hj => schedule_common c j (hj.trans_lt hkc)
  have hcol : ∀ r < L0 k, zeroColumn r = crossColumn c r :=
    fun r hr => columns_common c k r hkc hr
  have he0 := one_child_common L0 L1 M0 M1 (schedule_zero c 0) (schedule_zero c 1)
    zeroBit zeroBit zeroColumn (crossColumn c) (show k+1 ≤ x from hix)
    hlev (fun _ _ => rfl) hcol (oneHistory H x x) h0 h1
  have he1 := one_child_common L0 L1 M0 M1 (schedule_zero c 0) (schedule_zero c 1)
    zeroBit zeroBit zeroColumn (crossColumn c) (show k+1 ≤ y from hix.trans hxy)
    hlev (fun _ _ => rfl) hcol (oneHistory H y y)
    (h0.trans (M0.monotone hxy.le)) (h1.trans (M1.monotone hxy.le))
  have hep := pair_child_common L0 L1 M0 M1 (schedule_zero c 0) (schedule_zero c 1)
    zeroBit zeroBit zeroColumn (crossColumn c) (show k+1 ≤ x from hix)
    hlev (fun _ _ => rfl) (pairHistory H x x y) h0 h1
  have ht := raw_two_type H S0 S1
    (selection_extends L0 M0 (schedule_zero c 0) zeroBit zeroColumn)
    (selection_extends L1 M1 (schedule_zero c 1) zeroBit (crossColumn c))
    (schedule_markers c 0) (schedule_markers c 1) D (L0 k+1) x y hr hx.1 hxy hx hy h0 h1 he0 he1 hep
  rw [paddedAction_leaf L0 M0 (schedule_zero c 0) zeroBit zeroColumn H D (schedule_markers c 0) x hx,
    paddedAction_leaf L0 M0 (schedule_zero c 0) zeroBit zeroColumn H D (schedule_markers c 0) y hy,
    paddedAction_leaf L1 M1 (schedule_zero c 1) zeroBit (crossColumn c) H D (schedule_markers c 1) x hx,
    paddedAction_leaf L1 M1 (schedule_zero c 1) zeroBit (crossColumn c) H D (schedule_markers c 1) y hy]
  rw [label_action markerBase H S0 x hx.1,label_action markerBase H S0 y hy.1,
    label_action markerBase H S1 x hx.1,label_action markerBase H S1 y hy.1] at ht
  exact ht

theorem copy0_before_end (k : Nat) (hk : 3 ≤ k) : F0 k < commonEnd c k := by
  obtain ⟨e,he,hg⟩ := paddedAction_grade L0 M0 (schedule_zero c 0)
    zeroBit zeroColumn H D (schedule_markers c 0) k hk
  rw [he]
  exact (BlockBoundary.before_start_iff _ e).mpr (by omega)

theorem copy1_before_end (k : Nat) (hk : 3 ≤ k) (hkc : k < c) : F1 k < commonEnd c k := by
  obtain ⟨e,he,hg⟩ := paddedAction_grade L1 M1 (schedule_zero c 1)
    zeroBit (crossColumn c) H D (schedule_markers c 1) k hk
  rw [he]
  have h := schedule_common c k hkc
  exact (BlockBoundary.before_start_iff _ e).mpr (by omega)

theorem copy0_after_end (k x : Nat) (hk : 3 ≤ k) (hix : k < x) : commonEnd c k ≤ F0 x := by
  obtain ⟨e,he,hg⟩ := paddedAction_grade L0 M0 (schedule_zero c 0)
    zeroBit zeroColumn H D (schedule_markers c 0) x (hk.trans hix.le)
  rw [he]
  apply Nat.le_of_not_gt
  intro hh
  have hh' := (BlockBoundary.before_start_iff _ e).mp hh
  have h := M0 hix
  omega

theorem copy1_after_end (k x : Nat) (hk : 3 ≤ k) (hkc : k < c) (hix : k < x) :
    commonEnd c k ≤ F1 x := by
  obtain ⟨e,he,hg⟩ := paddedAction_grade L1 M1 (schedule_zero c 1)
    zeroBit (crossColumn c) H D (schedule_markers c 1) x (hk.trans hix.le)
  rw [he]
  apply Nat.le_of_not_gt
  intro hh
  have hh' := (BlockBoundary.before_start_iff _ e).mp hh
  have h := M1 hix
  have h' := schedule_common c k hkc
  omega

end Copies

/-- Equality of meet values can be read at any shared larger cut
at which all compared objects are still active. -/
theorem one_meet_from_common_types (K : Ordered3Graph Nat)
    (C a b a' b' : Nat) (ha : C ≤ a) (hb : C ≤ b) (ha' : C ≤ a') (hb' : C ≤ b')
    (hm : K.oneMeetLevel a b < C) (hm' : K.oneMeetLevel a' b' < C)
    (h1 : K.SameOneTypeBelow C a a') (h2 : K.SameOneTypeBelow C b b') :
    K.oneMeetLevel a b = K.oneMeetLevel a' b' := by
  apply le_antisymm
  · apply (oneAgreement_iff_le_meet K _ _ _ (by omega : K.oneMeetLevel a b ≤ min a' b')).mp
    intro x y hxy hy
    exact (h1 hxy (hy.trans hm)).symm.trans
      ((K.oneMeetLevel_agree a b hxy hy).trans (h2 hxy (hy.trans hm)))
  · apply (oneAgreement_iff_le_meet K _ _ _ (by omega : K.oneMeetLevel a' b' ≤ min a b)).mp
    intro x y hxy hy
    exact (h1 hxy (hy.trans hm')).trans
      ((K.oneMeetLevel_agree a' b' hxy hy).trans (h2 hxy (hy.trans hm')).symm)

theorem two_meet_from_common_types (K : Ordered3Graph Nat)
    (C a b d e a' b' d' e' : Nat)
    (ha : C ≤ a) (hd : C ≤ d) (ha' : C ≤ a') (hd' : C ≤ d')
    (hm : K.twoMeetLevel a b d e < C) (hm' : K.twoMeetLevel a' b' d' e' < C)
    (h1 : K.SameTwoTypeBelow C a b a' b') (h2 : K.SameTwoTypeBelow C d e d' e') :
    K.twoMeetLevel a b d e = K.twoMeetLevel a' b' d' e' := by
  apply le_antisymm
  · apply (twoAgreement_iff_le_meet K _ _ _ _ _ (by omega : K.twoMeetLevel a b d e ≤ min a' d')).mp
    have h := K.twoMeetLevel_agree a b d e
    exact ⟨fun x y hxy hy => (h1.1 hxy (hy.trans hm)).symm.trans
        ((h.1 hxy hy).trans (h2.1 hxy (hy.trans hm))),
      fun x y hxy hy => (h1.2.1 hxy (hy.trans hm)).symm.trans
        ((h.2.1 hxy hy).trans (h2.2.1 hxy (hy.trans hm))),
      fun x hx => (h1.2.2 (hx.trans hm)).symm.trans
        ((h.2.2 hx).trans (h2.2.2 (hx.trans hm)))⟩
  · apply (twoAgreement_iff_le_meet K _ _ _ _ _ (by omega : K.twoMeetLevel a' b' d' e' ≤ min a d)).mp
    have h := K.twoMeetLevel_agree a' b' d' e'
    exact ⟨fun x y hxy hy => (h1.1 hxy (hy.trans hm')).trans
        ((h.1 hxy hy).trans (h2.1 hxy (hy.trans hm')).symm),
      fun x y hxy hy => (h1.2.1 hxy (hy.trans hm')).trans
        ((h.2.1 hxy hy).trans (h2.2.1 hxy (hy.trans hm')).symm),
      fun x hx => (h1.2.2 (hx.trans hm')).trans
        ((h.2.2 hx).trans (h2.2.2 (hx.trans hm')).symm)⟩

end Padding
end ThreeUniformDiaries.DenseMatrix.Appendix
