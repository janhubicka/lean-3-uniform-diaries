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
  by_cases hi : i < 3 <;> by_cases hj : j < 3 <;> by_cases hic : i < c <;>
    by_cases hjc : j < c <;> simp [schedule,hi,hj,hic,hjc] <;> omega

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
    3 < schedule c s 3 := by simp [schedule,hc]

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
  have h0 : L0 k+1 ≤ L0 x := Nat.succ_le_of_lt (M0 hix)
  have h1 : L0 k+1 ≤ L1 x := by
    rw [schedule_common c k hkc]
    exact Nat.succ_le_of_lt (M1 hix)
  have he := one_child_common L0 L1 M0 M1 (schedule_zero c 0) (schedule_zero c 1)
    zeroBit zeroBit zeroColumn (crossColumn c) (Nat.succ_le_of_lt hix)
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
  have h0 : L0 k+1 ≤ L0 x := Nat.succ_le_of_lt (M0 hix)
  have h1 : L0 k+1 ≤ L1 x := by rw [schedule_common c k hkc]; exact Nat.succ_le_of_lt (M1 hix)
  have hlev : ∀ j ≤ k, L0 j = L1 j := fun j hj => schedule_common c j (hj.trans_lt hkc)
  have hcol : ∀ r < L0 k, zeroColumn r = crossColumn c r :=
    fun r hr => columns_common c k r hkc hr
  have he0 := one_child_common L0 L1 M0 M1 (schedule_zero c 0) (schedule_zero c 1)
    zeroBit zeroBit zeroColumn (crossColumn c) (Nat.succ_le_of_lt hix)
    hlev (fun _ _ => rfl) hcol (oneHistory H x x) h0 h1
  have he1 := one_child_common L0 L1 M0 M1 (schedule_zero c 0) (schedule_zero c 1)
    zeroBit zeroBit zeroColumn (crossColumn c) (Nat.succ_le_of_lt (hix.trans hxy))
    hlev (fun _ _ => rfl) hcol (oneHistory H y y)
    (h0.trans ((M0).monotone hxy.le)) (h1.trans ((M1).monotone hxy.le))
  have hep := pair_child_common L0 L1 M0 M1 (schedule_zero c 0) (schedule_zero c 1)
    zeroBit zeroBit zeroColumn (crossColumn c) (Nat.succ_le_of_lt hix)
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
  change F0 k < BlockBoundary.start (L0 k+1-3)
  obtain ⟨e,he,hg⟩ := paddedAction_grade L0 M0 (schedule_zero c 0)
    zeroBit zeroColumn H D (schedule_markers c 0) k hk
  rw [he]
  exact (BlockBoundary.before_start_iff _ e).mpr (by omega)

theorem copy1_before_end (k : Nat) (hk : 3 ≤ k) (hkc : k < c) : F1 k < commonEnd c k := by
  change F1 k < BlockBoundary.start (L0 k+1-3)
  obtain ⟨e,he,hg⟩ := paddedAction_grade L1 M1 (schedule_zero c 1)
    zeroBit (crossColumn c) H D (schedule_markers c 1) k hk
  rw [he]
  have h := schedule_common c k hkc
  exact (BlockBoundary.before_start_iff _ e).mpr (by omega)

theorem copy0_after_end (k x : Nat) (hk : 3 ≤ k) (hix : k < x) : commonEnd c k ≤ F0 x := by
  change BlockBoundary.start (L0 k+1-3) ≤ F0 x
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
  change BlockBoundary.start (L0 k+1-3) ≤ F1 x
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

section Certificate
variable (H : Ordered3Graph Nat) (D : RoleDiary H) (c : Nat) (hc : 3 < c)
local notation "L0" => schedule c 0
local notation "L1" => schedule c 1
local notation "M0" => schedule_strict c 0 hc
local notation "M1" => schedule_strict c 1 hc
local notation "S0" => selection L0 M0 (schedule_zero c 0) zeroBit zeroColumn
local notation "S1" => selection L1 M1 (schedule_zero c 1) zeroBit (crossColumn c)
local notation "F0" => paddedAction L0 M0 (schedule_zero c 0) zeroBit zeroColumn H D (schedule_markers c 0)
local notation "F1" => paddedAction L1 M1 (schedule_zero c 1) zeroBit (crossColumn c) H D (schedule_markers c 1)

/-- Recover the common split vertices from their witnessed meets.
No equality of arbitrary classical-choice witnesses is required. -/
theorem common_prefix (i : Nat) (hi : i < c) : F0 i = F1 i := by
  have h0 := copy0_exact H D c hc
  have h1 := copy1_exact H D c hc
  by_cases h3 : i < 3
  · exact (h0.2.1 i h3).trans (h1.2.1 i h3).symm
  have hi3 : 3 ≤ i := Nat.le_of_not_gt h3
  rcases D.role_valid i hi3 with hl | ho | ht
  · exact common_leaf H D c hc i hi hl
  · obtain ⟨a,b,ha,hb,hia,hib,hm⟩ := D.one_split_witness i ho
    have hm0 := h0.2.2.2.1 a b
    have hm1 := h1.2.2.2.1 a b
    rw [hm] at hm0 hm1
    have he := one_meet_from_common_types blockGraph (commonEnd c i)
      (F0 a) (F0 b) (F1 a) (F1 b)
      (copy0_after_end H D c hc i a hi3 hia) (copy0_after_end H D c hc i b hi3 hib)
      (copy1_after_end H D c hc i a hi3 hi hia) (copy1_after_end H D c hc i b hi3 hi hib)
      (hm0.trans_lt (copy0_before_end H D c hc i hi3))
      (hm1.trans_lt (copy1_before_end H D c hc i hi3 hi))
      (common_end_one H D c hc i a hi3 hi hia ha)
      (common_end_one H D c hc i b hi3 hi hib hb)
    exact hm0.symm.trans (he.trans hm1)
  · obtain ⟨a,b,d,e,hab,hde,ha,hb,hd,he,hia,hid,hm⟩ := D.two_split_witness i ht
    have hm0 := h0.2.2.2.2 a b d e hab hde
    have hm1 := h1.2.2.2.2 a b d e hab hde
    rw [hm] at hm0 hm1
    have heq := two_meet_from_common_types blockGraph (commonEnd c i)
      (F0 a) (F0 b) (F0 d) (F0 e) (F1 a) (F1 b) (F1 d) (F1 e)
      (copy0_after_end H D c hc i a hi3 hia) (copy0_after_end H D c hc i d hi3 hid)
      (copy1_after_end H D c hc i a hi3 hi hia) (copy1_after_end H D c hc i d hi3 hi hid)
      (hm0.trans_lt (copy0_before_end H D c hc i hi3))
      (hm1.trans_lt (copy1_before_end H D c hc i hi3 hi))
      (common_end_two H D c hc i a b hi3 hi hia hab ha hb)
      (common_end_two H D c hc i d e hi3 hi hid hde hd he)
    exact hm0.symm.trans (heq.trans hm1)

theorem physical_cut_le_end : cut F0 c ≤ commonEnd c (c-1) := by
  unfold cut
  exact Nat.succ_le_of_lt (copy0_before_end H D c hc (c-1) (by omega))

theorem common_future_one (x : Nat) (hx : c ≤ x) (hl : IsLeaf H x) :
    blockGraph.SameOneTypeBelow (cut F0 c) (F0 x) (F1 x) := by
  have ht := common_end_one H D c hc (c-1) x (by omega) (by omega) (by omega) hl
  intro a b hab hb
  exact ht hab (hb.trans_le (physical_cut_le_end H D c hc))

theorem common_future_two (x y : Nat) (hx : c ≤ x) (hxy : x < y)
    (hl : IsLeaf H x) (hl' : IsLeaf H y) :
    blockGraph.SameTwoTypeBelow (cut F0 c) (F0 x) (F0 y) (F1 x) (F1 y) := by
  have ht := common_end_two H D c hc (c-1) x y (by omega) (by omega) (by omega) hxy hl hl'
  exact ⟨fun a b hab hb => ht.1 hab (hb.trans_le (physical_cut_le_end H D c hc)),
    fun a b hab hb => ht.2.1 hab (hb.trans_le (physical_cut_le_end H D c hc)),
    fun a ha => ht.2.2 (ha.trans_le (physical_cut_le_end H D c hc))⟩

def spectatorLabel : Label :=
  ⟨3,zeroTable 3,le_rfl,fun _ => prefix_self 3 (zeroTable 3)⟩

theorem spectator_before_image (i : Nat) (hi : 3 ≤ i) :
    leafVertex spectatorLabel < F0 i := by
  obtain ⟨e,he,hg⟩ := paddedAction_grade L0 M0 (schedule_zero c 0)
    zeroBit zeroColumn H D (schedule_markers c 0) i hi
  have hL := (schedule_gap_three c 0 hc).trans_le ((M0).monotone hi)
  have hw := leafEvent_grade spectatorLabel
  change (leafEvent spectatorLabel).1+3 = 3 at hw
  rw [he]
  exact vertex_grade_lt (by omega : (leafEvent spectatorLabel).1 < e.1)

theorem cross_edge (x : Nat) (hx : c ≤ x) (hl : IsLeaf H x) :
    blockGraph.edge (leafVertex spectatorLabel) (F0 x) (F1 x) := by
  let a := label markerBase H S0 x hl.1
  let b := label markerBase H S1 x hl.1
  have ha : a.length = L0 x := padded_label_length L0 M0 (schedule_zero c 0)
    zeroBit zeroColumn H x hl.1
  have hb : b.length = L1 x := padded_label_length L1 M1 (schedule_zero c 1)
    zeroBit (crossColumn c) H x hl.1
  have hab := (schedule_interleaved c x hc hx).2
  have hwa : spectatorLabel.length < a.length := by
    rw [ha]
    exact (schedule_gap_three c 0 hc).trans_le ((M0).monotone hl.1)
  have hlt : a.length < b.length := by rw [ha,hb]; exact hab
  rw [paddedAction_leaf L0 M0 (schedule_zero c 0) zeroBit zeroColumn H D (schedule_markers c 0) x hl,
    paddedAction_leaf L1 M1 (schedule_zero c 1) zeroBit (crossColumn c) H D (schedule_markers c 1) x hl]
  apply (leaf_edge_iff spectatorLabel a b (Or.inl hwa) (Or.inl hlt)).mpr
  unfold normalEdge
  rw [if_pos ⟨hwa,hlt⟩,ha]
  change columnBit b.length b.data (L0 x) 3 = true
  have hgap := schedule_interleaved c x hc hx
  have hux : x-1+1 = x := by omega
  have hh := padded_label_column_gap L1 M1 (schedule_zero c 1) zeroBit (crossColumn c) H
    (u := x-1) (x := x) (r := L0 x) (a := 3) hl.1
    (by have h := strictMono_nat_ge L0 M0 x; omega) le_rfl
    (by rw [schedule_after c 0 x hc hx]; omega) hux.le hgap.1
    (by rw [hux]; exact hgap.2)
  exact hh.trans (by simp [crossColumn,schedule_after c 0 x hc hx])

theorem cross_order (x : Nat) (hx : c ≤ x) (hl : IsLeaf H x) : F0 x < F1 x := by
  rw [paddedAction_leaf L0 M0 (schedule_zero c 0) zeroBit zeroColumn H D (schedule_markers c 0) x hl,
    paddedAction_leaf L1 M1 (schedule_zero c 1) zeroBit (crossColumn c) H D (schedule_markers c 1) x hl]
  apply (leafVertex_lt_iff _ _).mpr
  left
  rw [padded_label_length L0 M0 (schedule_zero c 0) zeroBit zeroColumn H x hl.1,
    padded_label_length L1 M1 (schedule_zero c 1) zeroBit (crossColumn c) H x hl.1]
  exact (schedule_interleaved c x hc hx).2

theorem source_leaf_of_image {f : Nat → Nat} (hf : ExactTR H blockGraph 3 f)
    (i : Nat) (hi : IsLeaf blockGraph (f i)) : IsLeaf H i := by
  have hge : 3 ≤ i := by
    by_contra hn
    have h := hf.2.1 i (by omega)
    have h' := hi.1
    omega
  exact (leaf_role_iff hf.embedding hf.2.1 hge).mpr hi

/-- The actual padded witness, for every nonmarker initial cut
with a future source leaf. No assumption of a common approximation
or a cross-edge remains. -/
noncomputable def padded_certificate (x : Nat) (hx : c ≤ x) (hl : IsLeaf H x) :
    SpectatorCertificate H blockGraph c := by
  have h0 := copy0_exact H D c hc
  have h1 := copy1_exact H D c hc
  refine {
    f0 := F0
    f1 := F1
    exact0 := h0
    exact1 := h1
    prefix_agreement := common_prefix H D c hc
    one_agreement := common_future_one H D c hc
    two_agreement := common_future_two H D c hc
    v := leafVertex spectatorLabel
    p := F0 x
    q := F1 x
    spectator_before := ?_
    v_lt_p := spectator_before_image H D c hc x hl.1
    p_lt_q := cross_order H D c hc x hx hl
    p_leaf := (leaf_role_iff h0.embedding h0.2.1 hl.1).mp hl
    q_leaf := (leaf_role_iff h1.embedding h1.2.1 hl.1).mp hl
    p_range := ⟨x,rfl⟩
    q_range := ⟨x,rfl⟩
    cross_edge := cross_edge H D c hc x hx hl
    no_edge := ?_ }
  · unfold cut
    exact (spectator_before_image H D c hc (c-1) (by omega)).trans (Nat.lt_succ_self _)
  · rintro a b hva hab ⟨u,rfl⟩ ⟨v,rfl⟩ hu hv
    exact padded_no_spectator_edge L0 M0 (schedule_zero c 0) zeroBit zeroColumn H D
      (schedule_markers c 0) (schedule_gap_three c 0 hc) rfl spectatorLabel rfl u v
      (h0.1.lt_iff_lt.mp hab) (source_leaf_of_image H h0 u hu) (source_leaf_of_image H h0 v hv)

end Certificate

end Padding
end ThreeUniformDiaries.DenseMatrix.Appendix
