import DenseMatrixAppendix.ProjectedSplits
import DenseMatrixAppendix.PhysicalEvent

/-! The actual old prefix, including mixed pairs crossing the
anchor. These lemmas are deliberately about physical hypergraph
incidences, not just equality of projected state names. -/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority BlockLabels

namespace Projection

structure PastData (H : Ordered3Graph Nat) (c : Nat) (f : Nat → Nat) : Prop where
  prefix_agreement : SamePrefix H blockGraph c
  one : ∀ a b x, a < b → b < x → b < c → IsLeaf H x →
    (H.edge a b x ↔ blockGraph.edge a b (f x))
  pair : ∀ a x y, a < x → x < y → a < c → IsLeaf H x → IsLeaf H y →
    (H.edge a x y ↔ blockGraph.edge a (f x) (f y))

theorem block_tail_one (k : Nat) (S : HistorySelection) (hs : S.Extends)
    (hf : ∀ j < BlockBoundary.start k, S.level j = j)
    (x : Nat) (hx : BlockBoundary.start k ≤ x) (hl : IsLeaf blockGraph x) :
    blockGraph.SameOneTypeBelow (BlockBoundary.start k) x
      (leafAction (blockBase k) S blockGraph x) := by
  obtain ⟨a,rfl⟩ := every_leaf_label x hl
  let p : Active (k+3) := ⟨a,(BlockBoundary.active_iff k a).mp hx⟩
  let b := label (blockBase k) blockGraph S (leafVertex a) hx
  let q : Active (k+3) := ⟨b,by
    change k+3 ≤ mu (c := BlockBoundary.start k) (n := k+3) S (leafVertex a)
    unfold mu translate; omega⟩
  rw [label_action (blockBase k) blockGraph S _ hx]
  have he := label_initial (blockBase k) blockGraph S hs hf (leafVertex a) hx
  change oldClass (k+3) q =
    BlockBoundary.tableBase k (oneHistory blockGraph (BlockBoundary.start k) (leafVertex p.val)) at he
  rw [BlockBoundary.tableBase_realized k p] at he
  exact (BlockBoundary.one_types k p q).mpr he.symm

theorem block_tail_two (k : Nat) (S : HistorySelection) (hs : S.Extends)
    (hf : ∀ j < BlockBoundary.start k, S.level j = j)
    (x y : Nat) (hx : BlockBoundary.start k ≤ x) (hxy : x < y)
    (hl : IsLeaf blockGraph x) (hl' : IsLeaf blockGraph y) :
    blockGraph.SameTwoTypeBelow (BlockBoundary.start k) x y
      (leafAction (blockBase k) S blockGraph x) (leafAction (blockBase k) S blockGraph y) := by
  obtain ⟨a,rfl⟩ := every_leaf_label x hl
  obtain ⟨b,rfl⟩ := every_leaf_label y hl'
  let c := BlockBoundary.start k
  let A := label (blockBase k) blockGraph S (leafVertex a) hx
  let B := label (blockBase k) blockGraph S (leafVertex b) (hx.trans hxy.le)
  let p := activePairOf (k+3) a b ((BlockBoundary.active_iff k a).mp hx)
    ((leafVertex_lt_iff a b).mp hxy)
  let q := activePairOf (k+3) A B (by
    change k+3 ≤ mu (c := c) (n := k+3) S (leafVertex a)
    unfold mu translate; omega)
    (label_earlier (blockBase k) blockGraph S _ _ hx hxy)
  have hleft := label_initial (blockBase k) blockGraph S hs hf (leafVertex a) hx
  have hright := label_initial (blockBase k) blockGraph S hs hf (leafVertex b) (hx.trans hxy.le)
  change oldClass (k+3) q.left = BlockBoundary.tableBase k
    (oneHistory blockGraph c (leafVertex p.left.val)) at hleft
  change oldClass (k+3) q.right = BlockBoundary.tableBase k
    (oneHistory blockGraph c (leafVertex p.right.val)) at hright
  rw [BlockBoundary.tableBase_realized k p.left] at hleft
  rw [BlockBoundary.tableBase_realized k p.right] at hright
  have hword : pairWord (k+3) A B = pairWord (k+3) a b := by
    funext j
    have hj : j.val < mu (c := c) (n := k+3) S (leafVertex a) := by
      unfold mu translate
      have h := j.isLt
      omega
    have he := congrFun (label_word_at_code (blockBase k) blockGraph S hs hf blockDiary
      (blockBase_faithful k) (blockBase_markers k) _ _ hx hxy hl hl')
      ⟨j.val,hj⟩
    rw [selectedWord_initial (blockBase k) S blockGraph hs hf _ _ _ hx j.val j.isLt] at he
    change pairWordBit A B j.val = BlockBoundary.wordBase k
      (pairHistory blockGraph c (leafVertex p.left.val) (leafVertex p.right.val)) j at he
    rw [BlockBoundary.wordBase_realized k p] at he
    exact he
  rw [label_action (blockBase k) blockGraph S _ hx,
    label_action (blockBase k) blockGraph S _ (hx.trans hxy.le)]
  exact (BlockBoundary.pair_types k p q).mpr
    (Prod.ext hleft.symm (Prod.ext hright.symm hword.symm))

theorem block_past (k : Nat) (S : HistorySelection) (hs : S.Extends)
    (hf : ∀ j < BlockBoundary.start k, S.level j = j) :
    PastData blockGraph (BlockBoundary.start k) (leafAction (blockBase k) S blockGraph) := by
  let c := BlockBoundary.start k
  let f := leafAction (blockBase k) S blockGraph
  refine ⟨fun _ _ _ _ _ _ => Iff.rfl,?_,?_⟩
  · intro a b x hab hbx hb hl
    change blockGraph.edge a b x ↔ blockGraph.edge a b (f x)
    by_cases hx : x < c
    · rw [show f x = x from leafAction_fixed _ _ _ _ hx]
    · exact block_tail_one k S hs hf x (Nat.le_of_not_gt hx) hl hab hb
  · intro a x y hax hxy ha hl hl'
    change blockGraph.edge a x y ↔ blockGraph.edge a (f x) (f y)
    by_cases hx : x < c
    · rw [show f x = x from leafAction_fixed _ _ _ _ hx]
      by_cases hy : y < c
      · rw [show f y = y from leafAction_fixed _ _ _ _ hy]
      · exact block_tail_one k S hs hf y (Nat.le_of_not_gt hy) hl' hax hx
    · exact (block_tail_two k S hs hf x y (Nat.le_of_not_gt hx) hxy hl hl').2.2 ha

theorem no_early_edge {H : Ordered3Graph Nat} (D : RoleDiary H)
    (a b x : Nat) (hx : x < 3) : ¬ H.edge a b x := by
  intro he
  rcases D.permitted_edge a b x he with h | h | h | h | h
  · omega
  · have hh := h.2.2.1; omega
  · have hh := h.2.2.1; omega
  · have hh := h.2.2.1; omega
  · have hh := h.2.2.1; omega

theorem marker_past (H : Ordered3Graph Nat) (D : RoleDiary H)
    (S : HistorySelection) (hs : S.Extends) (hf : ∀ j < 3, S.level j = j) :
    PastData H 3 (leafAction markerBase S H) := by
  let f := leafAction markerBase S H
  refine ⟨?_,?_,?_⟩
  · intro a b x _ _ hx
    exact iff_of_false (no_early_edge D a b x hx) (no_early_edge blockDiary a b x hx)
  · intro a b x hab hbx hb hl
    have hlf : IsLeaf blockGraph (f x) := leafAction_tail_role markerBase S H x hl.1
    exact iff_of_false (MarkerOrientation.leaf_no_early_edge D x a b hl hab hb)
      (MarkerOrientation.leaf_no_early_edge blockDiary (f x) a b hlf hab hb)
  · intro a x y hax hxy ha hl hl'
    have hlf : IsLeaf blockGraph (f x) := leafAction_tail_role markerBase S H x hl.1
    have hlf' : IsLeaf blockGraph (f y) := leafAction_tail_role markerBase S H y hl'.1
    have horder : f x < f y := leafAction_tail_order markerBase S H x y hl.1 hxy
    have hsign : H.edge 1 x y ↔ blockGraph.edge 1 (f x) (f y) := by
      change H.edge 1 x y ↔ blockGraph.edge 1 (leafAction markerBase S H x) (leafAction markerBase S H y)
      rw [label_action markerBase H S x hl.1,label_action markerBase H S y hl'.1]
      exact (label_lex markerBase H S hs hf D (markerBase_faithful H D) x y hl.1 hxy hl hl').symm.trans
        (BlockLabels.marker_edge_iff _ _ (label_earlier markerBase H S x y hl.1 hxy)).symm
    have hcases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact iff_of_false (D.zero_leaf_pair_nonedge x y hl)
        (blockDiary.zero_leaf_pair_nonedge (f x) (f y) hlf)
    · exact hsign
    · exact (DiaryIncidenceEmbedding.marker_complement D x y hxy hl hl').trans
        ((not_congr hsign).trans
          (DiaryIncidenceEmbedding.marker_complement blockDiary (f x) (f y) horder hlf hlf').symm)

end Projection

namespace PastData
open Projection

variable {H : Ordered3Graph Nat} {c : Nat} {f : Nat → Nat}
variable (P : Projection.PastData H c f) (hmono : StrictMono f)

include P in
theorem one_agreement (i x y : Nat) (hi : i ≤ c) (hix : i ≤ x) (hiy : i ≤ y)
    (hl : IsLeaf H x) (hl' : IsLeaf H y) :
    H.SameOneTypeBelow i x y ↔ blockGraph.SameOneTypeBelow i (f x) (f y) := by
  constructor
  · intro h a b hab hb
    exact (P.one a b x hab (hb.trans_le hix) (hb.trans_le hi) hl).symm.trans
      ((h hab hb).trans (P.one a b y hab (hb.trans_le hiy) (hb.trans_le hi) hl'))
  · intro h a b hab hb
    exact (P.one a b x hab (hb.trans_le hix) (hb.trans_le hi) hl).trans
      ((h hab hb).trans (P.one a b y hab (hb.trans_le hiy) (hb.trans_le hi) hl').symm)

include P in
theorem pair_agreement (i x y z w : Nat) (hi : i ≤ c)
    (hix : i ≤ x) (hiz : i ≤ z) (hxy : x < y) (hzw : z < w)
    (hl : IsLeaf H x) (hl' : IsLeaf H y) (hl'' : IsLeaf H z) (hl''' : IsLeaf H w) :
    H.SameTwoTypeBelow i x y z w ↔
      blockGraph.SameTwoTypeBelow i (f x) (f y) (f z) (f w) := by
  refine and_congr (one_agreement P i x z hi hix hiz hl hl'')
    (and_congr (one_agreement P i y w hi (hix.trans hxy.le) (hiz.trans hzw.le) hl' hl''') ?_)
  constructor
  · intro h a ha
    exact (P.pair a x y (ha.trans_le hix) hxy (ha.trans_le hi) hl hl').symm.trans
      ((h ha).trans (P.pair a z w (ha.trans_le hiz) hzw (ha.trans_le hi) hl'' hl'''))
  · intro h a ha
    exact (P.pair a x y (ha.trans_le hix) hxy (ha.trans_le hi) hl hl').trans
      ((h ha).trans (P.pair a z w (ha.trans_le hiz) hzw (ha.trans_le hi) hl'' hl''').symm)

include P hmono in
/-- Early meets are preserved even when one or more endpoints
are already in the fixed prefix. This covers all marker and
old capped-meet cases, not only active future pairs. -/
theorem early_one (hfix : ∀ j < c, f j = j)
    (x y : Nat) (hl : IsLeaf H x) (hl' : IsLeaf H y)
    (hm : H.oneMeetLevel x y < c) :
    blockGraph.oneMeetLevel (f x) (f y) = H.oneMeetLevel x y := by
  let m := H.oneMeetLevel x y
  have hcap := H.oneMeetLevel_le_min x y
  have hx : m ≤ x := hcap.trans (min_le_left _ _)
  have hy : m ≤ y := hcap.trans (min_le_right _ _)
  have hfx : x ≤ f x := strictMono_nat_ge f hmono x
  have hfy : y ≤ f y := strictMono_nat_ge f hmono y
  have ht := (one_agreement P m x y hm.le hx hy hl hl').mp (H.oneMeetLevel_agree x y)
  have hge := (oneAgreement_iff_le_meet blockGraph m _ _ (le_min (hx.trans hfx) (hy.trans hfy))).mp ht
  by_cases h : m = min x y
  · have hle := blockGraph.oneMeetLevel_le_min (f x) (f y)
    rcases le_total x y with hxy | hyx
    · have he : m = x := h.trans (min_eq_left hxy)
      have hf := hfix x (he.symm.trans_lt hm)
      have hmin : min (f x) (f y) = m :=
        (min_eq_left (hmono.monotone hxy)).trans (hf.trans he.symm)
      exact le_antisymm (hle.trans hmin.le) hge
    · have he : m = y := h.trans (min_eq_right hyx)
      have hf := hfix y (he.symm.trans_lt hm)
      have hmin : min (f x) (f y) = m :=
        (min_eq_right (hmono.monotone hyx)).trans (hf.trans he.symm)
      exact le_antisymm (hle.trans hmin.le) hge
  · have hix : m+1 ≤ x := by omega
    have hiy : m+1 ≤ y := by omega
    have hn : ¬ blockGraph.SameOneTypeBelow (m+1) (f x) (f y) := by
      intro he
      have hh := (one_agreement P (m+1) x y hm hix hiy hl hl').mpr he
      have hbad := (oneAgreement_iff_le_meet H (m+1) x y (le_min hix hiy)).mp hh
      omega
    exact one_first_difference blockGraph m _ _ (le_min (hx.trans hfx) (hy.trans hfy)) ht hn

include P hmono in
theorem early_two (hfix : ∀ j < c, f j = j)
    (x y z w : Nat) (hxy : x < y) (hzw : z < w)
    (hl : IsLeaf H x) (hl' : IsLeaf H y) (hl'' : IsLeaf H z) (hl''' : IsLeaf H w)
    (hm : H.twoMeetLevel x y z w < c) :
    blockGraph.twoMeetLevel (f x) (f y) (f z) (f w) = H.twoMeetLevel x y z w := by
  let m := H.twoMeetLevel x y z w
  have hcap := H.twoMeetLevel_le_min x y z w
  have hx : m ≤ x := hcap.trans (min_le_left _ _)
  have hz : m ≤ z := hcap.trans (min_le_right _ _)
  have hfx := strictMono_nat_ge f hmono x
  have hfz := strictMono_nat_ge f hmono z
  have ht := (pair_agreement P m x y z w hm.le hx hz hxy hzw hl hl' hl'' hl''').mp
    (H.twoMeetLevel_agree x y z w)
  have hge := (twoAgreement_iff_le_meet blockGraph m _ _ _ _
    (le_min (hx.trans hfx) (hz.trans hfz))).mp ht
  by_cases h : m = min x z
  · have hle := blockGraph.twoMeetLevel_le_min (f x) (f y) (f z) (f w)
    rcases le_total x z with hxz | hzx
    · have he : m = x := h.trans (min_eq_left hxz)
      have hf := hfix x (he.symm.trans_lt hm)
      have hmin : min (f x) (f z) = m :=
        (min_eq_left (hmono.monotone hxz)).trans (hf.trans he.symm)
      exact le_antisymm (hle.trans hmin.le) hge
    · have he : m = z := h.trans (min_eq_right hzx)
      have hf := hfix z (he.symm.trans_lt hm)
      have hmin : min (f x) (f z) = m :=
        (min_eq_right (hmono.monotone hzx)).trans (hf.trans he.symm)
      exact le_antisymm (hle.trans hmin.le) hge
  · have hix : m+1 ≤ x := by omega
    have hiz : m+1 ≤ z := by omega
    have hn : ¬ blockGraph.SameTwoTypeBelow (m+1) (f x) (f y) (f z) (f w) := by
      intro he
      have hh := (pair_agreement P (m+1) x y z w hm hix hiz hxy hzw hl hl' hl'' hl''').mpr he
      have hbad := (twoAgreement_iff_le_meet H (m+1) x y z w (le_min hix hiz)).mp hh
      omega
    exact two_first_difference blockGraph m _ _ _ _ (le_min (hx.trans hfx) (hz.trans hfz)) ht hn

end PastData
end ThreeUniformDiaries.DenseMatrix.Appendix
