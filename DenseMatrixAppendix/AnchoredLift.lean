import DenseMatrixAppendix.AnchoredPast
import DenseMatrix.DiaryIncidenceEmbedding

/-! Assemble the actual full diary embedding from its selected
block events and fixed prefix. The only uses of the old absorption
proof are generic verified local block-geometry lemmas. -/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority BlockLabels BinaryRefinement

namespace Projection

variable {c n : Nat} (B : Base c n) (H : Ordered3Graph Nat)
variable (S : HistorySelection)

structure TailChoice (i : Nat) (hi : c ≤ i) where
  event : AllEvents
  grade : event.1 + 3 = mu (c := c) (n := n) S i
  leaf : IsLeaf H i → vertex event = leafAction B S H i
  one : IsOneSplit H i →
    IsOneSplit blockGraph (vertex event) ∧
    (∀ x, i < x → IsLeaf H x →
      (H.edge 0 i x ↔ blockGraph.edge 0 (vertex event) (leafAction B S H x))) ∧
    (∀ x y, IsLeaf H x → IsLeaf H y → i < x → i < y →
      H.oneMeetLevel x y = i →
      blockGraph.oneMeetLevel (leafAction B S H x) (leafAction B S H y) = vertex event)
  two : IsTwoSplit H i →
    IsTwoSplit blockGraph (vertex event) ∧
    (∀ x y, i < x → x < y → IsLeaf H x → IsLeaf H y →
      (H.edge i x y ↔ blockGraph.edge (vertex event) (leafAction B S H x) (leafAction B S H y))) ∧
    (∀ x y z w, x < y → z < w → IsLeaf H x → IsLeaf H y →
      IsLeaf H z → IsLeaf H w → i < x → i < z → H.twoMeetLevel x y z w = i →
      blockGraph.twoMeetLevel (leafAction B S H x) (leafAction B S H y)
        (leafAction B S H z) (leafAction B S H w) = vertex event)

set_option maxHeartbeats 2000000 in
theorem exists_tailChoice (hs : S.Extends) (hf : ∀ j < c, S.level j = j)
    (D : RoleDiary H) (C : BaseFaithful B H) (M : BaseMarkers B H)
    (i : Nat) (hi : c ≤ i) : Nonempty (TailChoice B H S i hi) := by
  let m := mu (c := c) (n := n) S i
  have hm : 3 ≤ m := by
    have h := B.n_ge
    unfold m mu translate
    omega
  have hi3 : 3 ≤ i := B.c_ge.trans hi
  rcases D.role_valid i hi3 with hl | ho | ht
  · let a := label B H S i hi
    refine ⟨⟨leafEvent a,leafEvent_grade a,?_,?_,?_⟩⟩
    · intro _
      exact (label_action B H S i hi).symm
    · intro h
      exact (hl.2.1 h.2.1).elim
    · intro h
      exact (hl.2.2 h.2.2).elim
  · obtain ⟨e,hzero,hclass,hbit⟩ := select_one B H S hs hf D C i hi ho
    let v := PhysicalEvent.atLength m hm (.one e)
    refine ⟨⟨v,PhysicalEvent.atLength_grade m hm _,?_,?_,?_⟩⟩
    · intro h
      exact (h.2.1 ho.2.1).elim
    · intro _
      refine ⟨PhysicalEvent.one_role_at m hm e,?_,?_⟩
      · intro x hx hxL
        rw [label_action B H S x (hi.trans hx.le)]
        exact (hbit x hx hxL).symm.trans
          (PhysicalEvent.one_edge_at m hm e (activeLabel B H S i x hi hx.le)).symm
      · intro x y hxL hyL hx hy hmeet
        have hmemX := (FlipPartitions.oneClass_of_meet D i x y x ho hxL hyL hx hy hmeet).mpr
          (by rw [← hmeet]; exact H.oneMeetLevel_agree x y)
        have hmemY := (FlipPartitions.oneClass_of_meet D i x y y ho hxL hyL hx hy hmeet).mpr
          (fun _ _ _ _ => Iff.rfl)
        have hd := D.oneSplit_witness_opposite_marker i x y ho hxL hyL hx hy hmeet
        have hdiff : ¬ (Positive (oldClass m) (m+1) (oneFeature m) e.val
            (activeLabel B H S i x hi hx.le) ↔
            Positive (oldClass m) (m+1) (oneFeature m) e.val
            (activeLabel B H S i y hi hy.le)) :=
          fun h => hd ((hbit x hx hxL).symm.trans (h.trans (hbit y hy hyL)))
        rw [label_action B H S x (hi.trans hx.le),label_action B H S y (hi.trans hy.le)]
        exact PhysicalEvent.one_meet_at m hm e
          (activeLabel B H S i x hi hx.le) (activeLabel B H S i y hi hy.le) hzero
          ((hclass x hx hxL).mpr hmemX) ((hclass y hy hyL).mpr hmemY) hdiff
    · intro h
      exact (ho.2.2 h.2.2).elim
  · obtain ⟨e,hkey,hclass,hbit⟩ := select_pair B H S hs hf D C M i hi ht
    let v := PhysicalEvent.atLength m hm (.pair e)
    refine ⟨⟨v,PhysicalEvent.atLength_grade m hm _,?_,?_,?_⟩⟩
    · intro h
      exact (h.2.2 ht.2.2).elim
    · intro h
      exact (h.2.2 ht.2.2).elim
    · intro _
      refine ⟨PhysicalEvent.pair_role_at m hm e,?_,?_⟩
      · intro x y hx hxy hxL hyL
        rw [label_action B H S x (hi.trans hx.le),
          label_action B H S y (hi.trans (hx.le.trans hxy.le))]
        exact (hbit x y hx hxy hxL hyL).symm.trans
          (PhysicalEvent.pair_edge_at m hm e (activePair B H S i x y hi hx.le hxy)).symm
      · intro x y z w hxy hzw hxL hyL hzL hwL hx hz hmeet
        have hsame : H.SameTwoTypeBelow i x y z w := by
          rw [← hmeet]
          exact H.twoMeetLevel_agree x y z w
        have hd := FlipPartitions.pair_bits_differ D i x y z w ht hx hz hmeet
        have hmem : AbsorptionLabels.inPairClass H i x y ∧ AbsorptionLabels.inPairClass H i z w := by
          by_cases h : H.edge i x y
          · have hp := AbsorptionLabels.positive_pair_member hxy hxL hyL h
            exact ⟨hp,(AbsorptionLabels.pair_member_congr hsame).mp hp⟩
          · have h' : H.edge i z w := by
              by_contra hn
              exact hd (iff_of_false h hn)
            have hq := AbsorptionLabels.positive_pair_member hzw hzL hwL h'
            exact ⟨(AbsorptionLabels.pair_member_congr hsame).mpr hq,hq⟩
        have hzero : e.val.atBit.val = 0 := by rw [hkey]; rfl
        have hdiff : ¬ (Positive (oldPair m) (pairWidth m) (pairFeature m) e.val
            (activePair B H S i x y hi hx.le hxy) ↔
            Positive (oldPair m) (pairWidth m) (pairFeature m) e.val
            (activePair B H S i z w hi hz.le hzw)) :=
          fun h => hd ((hbit x y hx hxy hxL hyL).symm.trans
            (h.trans (hbit z w hz hzw hzL hwL)))
        rw [label_action B H S x (hi.trans hx.le),
          label_action B H S y (hi.trans (hx.le.trans hxy.le)),
          label_action B H S z (hi.trans hz.le),
          label_action B H S w (hi.trans (hz.le.trans hzw.le))]
        exact PhysicalEvent.pair_meet_at m hm e
          (activePair B H S i x y hi hx.le hxy) (activePair B H S i z w hi hz.le hzw) hzero
          ((hclass x y hx hxy hxL hyL).mpr hmem.1)
          ((hclass z w hz hzw hzL hwL).mpr hmem.2) hdiff

variable (hs : S.Extends) (hf : ∀ j < c, S.level j = j)
variable (D : RoleDiary H) (C : BaseFaithful B H) (M : BaseMarkers B H)

noncomputable def chosen (i : Nat) (hi : c ≤ i) : TailChoice B H S i hi :=
  Classical.choice (exists_tailChoice B H S hs hf D C M i hi)

noncomputable def fullAction (i : Nat) : Nat :=
  if hi : c ≤ i then vertex (chosen B H S hs hf D C M i hi).event else i

theorem fullAction_fixed (i : Nat) (hi : i < c) :
    fullAction B H S hs hf D C M i = i := by
  unfold fullAction
  rw [dif_neg (not_le_of_gt hi)]

theorem fullAction_tail (i : Nat) (hi : c ≤ i) :
    fullAction B H S hs hf D C M i =
      vertex (chosen B H S hs hf D C M i hi).event := by
  unfold fullAction
  rw [dif_pos hi]

theorem fullAction_leaf (i : Nat) (hl : IsLeaf H i) :
    fullAction B H S hs hf D C M i = leafAction B S H i := by
  by_cases hi : c ≤ i
  · rw [fullAction_tail B H S hs hf D C M i hi]
    exact (chosen B H S hs hf D C M i hi).leaf hl
  · rw [fullAction_fixed B H S hs hf D C M i (by omega),
      leafAction_fixed B S H i (by omega)]

/-- Both anchor modes have the actual complete block cut for
the initial table length. -/
def CorrectCut (B : Base c n) : Prop := c = BlockBoundary.start (n-3)

theorem marker_correctCut : CorrectCut markerBase := by
  unfold CorrectCut
  exact BlockBoundary.start_zero.symm

theorem block_correctCut (k : Nat) : CorrectCut (blockBase k) := by
  unfold CorrectCut
  congr 1

theorem fullAction_mono (hc : CorrectCut B) :
    StrictMono (fullAction B H S hs hf D C M) := by
  intro i j hij
  by_cases hj : c ≤ j
  · rw [fullAction_tail B H S hs hf D C M j hj]
    let b := chosen B H S hs hf D C M j hj
    by_cases hi : c ≤ i
    · rw [fullAction_tail B H S hs hf D C M i hi]
      let a := chosen B H S hs hf D C M i hi
      have hlt := mu_strict (n := n) S hi hij
      have ha := a.grade
      have hb := b.grade
      exact vertex_grade_lt (by omega : a.event.1 < b.event.1)
    · rw [fullAction_fixed B H S hs hf D C M i (by omega)]
      have hgrade := b.grade
      have hn : n ≤ mu (c := c) (n := n) S j := by unfold mu translate; omega
      have hcut : c ≤ vertex b.event := by
        by_contra hn'
        have hbad : vertex b.event < c := Nat.lt_of_not_ge hn'
        have hbad' : vertex b.event < BlockBoundary.start (n-3) := hbad.trans_eq hc
        have h := (BlockBoundary.before_start_iff (n-3) b.event).mp hbad'
        omega
      exact (Nat.lt_of_not_ge hi).trans_le hcut
  · rw [fullAction_fixed B H S hs hf D C M j (by omega),
      fullAction_fixed B H S hs hf D C M i (by omega)]
    exact hij

theorem full_past (P : PastData H c (leafAction B S H)) :
    PastData H c (fullAction B H S hs hf D C M) := by
  refine ⟨P.prefix_agreement,?_,?_⟩
  · intro a b x hab hbx hb hl
    rw [fullAction_leaf B H S hs hf D C M x hl]
    exact P.one a b x hab hbx hb hl
  · intro a x y hax hxy ha hl hl'
    rw [fullAction_leaf B H S hs hf D C M x hl,fullAction_leaf B H S hs hf D C M y hl']
    exact P.pair a x y hax hxy ha hl hl'

theorem fullAction_data (hc : CorrectCut B) (P : PastData H c (leafAction B S H)) :
    DiaryIncidenceEmbedding.Data H blockGraph (fullAction B H S hs hf D C M) := by
  let f := fullAction B H S hs hf D C M
  have hmono := fullAction_mono B H S hs hf D C M hc
  have hfix : ∀ i < c, f i = i := fullAction_fixed B H S hs hf D C M
  have hmark : ∀ i < 3, f i = i := fun i hi => hfix i (hi.trans_le B.c_ge)
  have P' := full_past B H S hs hf D C M P
  have hpast (i : Nat) (hi : i < c) (hi3 : 3 ≤ i) :
      (H.edge 0 1 i ↔ blockGraph.edge 0 1 i) ∧
      (H.edge 0 2 i ↔ blockGraph.edge 0 2 i) :=
    ⟨P.prefix_agreement 0 1 i (by omega) (by omega) hi,
      P.prefix_agreement 0 2 i (by omega) (by omega) hi⟩
  have hl (i : Nat) (h : IsLeaf H i) : IsLeaf blockGraph (f i) := by
    by_cases hi : c ≤ i
    · rw [show f i = leafAction B S H i from fullAction_leaf B H S hs hf D C M i h]
      exact leafAction_tail_role B S H i hi
    · rw [hfix i (by omega)]
      have hp := hpast i (by omega) h.1
      exact ⟨h.1,fun e => h.2.1 (hp.1.mpr e),fun e => h.2.2 (hp.2.mpr e)⟩
  have ho (i : Nat) (h : IsOneSplit H i) : IsOneSplit blockGraph (f i) := by
    by_cases hi : c ≤ i
    · rw [show f i = _ from fullAction_tail B H S hs hf D C M i hi]
      exact ((chosen B H S hs hf D C M i hi).one h).1
    · rw [hfix i (by omega)]
      have hp := hpast i (by omega) h.1
      exact ⟨h.1,hp.1.mp h.2.1,fun e => h.2.2 (hp.2.mpr e)⟩
  have ht (i : Nat) (h : IsTwoSplit H i) : IsTwoSplit blockGraph (f i) := by
    by_cases hi : c ≤ i
    · rw [show f i = _ from fullAction_tail B H S hs hf D C M i hi]
      exact ((chosen B H S hs hf D C M i hi).two h).1
    · rw [hfix i (by omega)]
      have hp := hpast i (by omega) h.1
      exact ⟨h.1,fun e => h.2.1 (hp.1.mpr e),hp.2.mp h.2.2⟩
  obtain ⟨hL,hO,hT⟩ := DiaryIncidenceEmbedding.role_iff_of_forward D f hmono hmark hl ho ht
  refine ⟨hmono,hmark,hL,hO,hT,?_,?_,?_,?_⟩
  · intro i x hix hi hx
    change H.edge 0 i x ↔ blockGraph.edge 0 (f i) (f x)
    by_cases hic : c ≤ i
    · rw [show f i = _ from fullAction_tail B H S hs hf D C M i hic,
        show f x = _ from fullAction_leaf B H S hs hf D C M x hx]
      exact ((chosen B H S hs hf D C M i hic).one hi).2.1 x hix hx
    · rw [hfix i (by omega)]
      exact P'.one 0 i x (by have h := hi.1; omega) hix (by omega) hx
  · intro i x y hix hxy hi hx hy
    change H.edge i x y ↔ blockGraph.edge (f i) (f x) (f y)
    by_cases hic : c ≤ i
    · rw [show f i = _ from fullAction_tail B H S hs hf D C M i hic,
        show f x = _ from fullAction_leaf B H S hs hf D C M x hx,
        show f y = _ from fullAction_leaf B H S hs hf D C M y hy]
      exact ((chosen B H S hs hf D C M i hic).two hi).2.1 x y hix hxy hx hy
    · rw [hfix i (by omega)]
      exact P'.pair i x y hix hxy (by omega) hx hy
  · intro x y hxy hx hy
    exact P'.pair 1 x y (by have h := hx.1; omega) hxy
      (by have h := B.c_ge; omega) hx hy
  · intro x y z hxy hyz hx hy hz
    change H.edge x y z ↔ blockGraph.edge (f x) (f y) (f z)
    by_cases hxc : c ≤ x
    · have hyc := hxc.trans hxy.le
      have hzc := hyc.trans hyz.le
      rw [show f x = _ from fullAction_leaf B H S hs hf D C M x hx,
        show f y = _ from fullAction_leaf B H S hs hf D C M y hy,
        show f z = _ from fullAction_leaf B H S hs hf D C M z hz,
        label_action B H S x hxc,label_action B H S y hyc,label_action B H S z hzc]
      have he := BlockLabels.leaf_edge_iff (label B H S x hxc)
        (label B H S y hyc) (label B H S z hzc)
        (label_earlier B H S x y hxc hxy) (label_earlier B H S y z hyc hyz)
      rw [label_normalEdge B H S hs x y z hxc hxy hyz] at he
      exact (FlipPartitions.edgeBit_true H x y z).symm.trans he.symm
    · rw [hfix x (by omega)]
      by_cases hyc : y < c
      · rw [hfix y hyc]
        exact P'.one x y z hxy hyz hyc hz
      · exact P'.pair x y z hxy hyz (by omega) hy hz

theorem fullAction_one_meets (hc : CorrectCut B) (P : PastData H c (leafAction B S H))
    (x y : Nat) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    blockGraph.oneMeetLevel (fullAction B H S hs hf D C M x)
      (fullAction B H S hs hf D C M y) =
        fullAction B H S hs hf D C M (H.oneMeetLevel x y) := by
  let f := fullAction B H S hs hf D C M
  let i := H.oneMeetLevel x y
  change blockGraph.oneMeetLevel (f x) (f y) = f i
  by_cases hi : i < c
  · rw [show f i = i from fullAction_fixed B H S hs hf D C M i hi]
    exact PastData.early_one (full_past B H S hs hf D C M P)
      (fullAction_mono B H S hs hf D C M hc)
      (fullAction_fixed B H S hs hf D C M) x y hx hy hi
  · by_cases hxy : x = y
    · subst y
      rw [SplitImages.self_oneMeet]
      exact congrArg f (SplitImages.self_oneMeet H x).symm
    · have hrole := D.singleton_meets x y hx hy hxy
      have hbefore := SplitImages.one_split_before hrole hx hy rfl
      have hic : c ≤ i := by omega
      rw [show f x = _ from fullAction_leaf B H S hs hf D C M x hx,
        show f y = _ from fullAction_leaf B H S hs hf D C M y hy,
        show f i = _ from fullAction_tail B H S hs hf D C M i hic]
      exact ((chosen B H S hs hf D C M i hic).one hrole).2.2 x y hx hy hbefore.1 hbefore.2 rfl

theorem fullAction_two_meets (hc : CorrectCut B) (P : PastData H c (leafAction B S H))
    (x y z w : Nat) (hxy : x < y) (hzw : z < w)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) (hw : IsLeaf H w) :
    blockGraph.twoMeetLevel (fullAction B H S hs hf D C M x)
      (fullAction B H S hs hf D C M y) (fullAction B H S hs hf D C M z)
      (fullAction B H S hs hf D C M w) =
        fullAction B H S hs hf D C M (H.twoMeetLevel x y z w) := by
  let f := fullAction B H S hs hf D C M
  let i := H.twoMeetLevel x y z w
  change blockGraph.twoMeetLevel (f x) (f y) (f z) (f w) = f i
  by_cases hi : i < c
  · rw [show f i = i from fullAction_fixed B H S hs hf D C M i hi]
    exact PastData.early_two (full_past B H S hs hf D C M P)
      (fullAction_mono B H S hs hf D C M hc) (fullAction_fixed B H S hs hf D C M)
      x y z w hxy hzw hx hy hz hw hi
  · have hic : c ≤ i := by omega
    rcases diary_pair_cases D hxy hzw hx hy hz hw with h | ⟨he,h⟩ | h
    · change i = 1 at h
      have h3 := B.c_ge
      omega
    · subst z
      change H.twoMeetLevel x y x w = x at h
      have hxc : c ≤ x := by change c ≤ H.twoMeetLevel x y x w at hic; omega
      change blockGraph.twoMeetLevel (f x) (f y) (f x) (f w) = f (H.twoMeetLevel x y x w)
      rw [h,show f x = _ from fullAction_leaf B H S hs hf D C M x hx,
        show f y = _ from fullAction_leaf B H S hs hf D C M y hy,
        show f w = _ from fullAction_leaf B H S hs hf D C M w hw,
        label_action B H S x hxc,
        label_action B H S y (hxc.trans hxy.le),
        label_action B H S w (hxc.trans hzw.le)]
      have ht : H.SameTwoTypeBelow x x y x w := by
        simpa only [h] using H.twoMeetLevel_agree x y x w
      exact PhysicalEvent.capped_meet _ (by have hn := B.n_ge; unfold mu translate; omega)
        (activePair B H S x x y hxc le_rfl hxy)
        (activePair B H S x x w hxc le_rfl hzw) rfl rfl
        (capped_end_state B H S hs hf D C M x y w hxc hxy hzw hx hy hw ht)
    · have hb := SplitImages.two_split_before h hx hz rfl
      rw [show f x = _ from fullAction_leaf B H S hs hf D C M x hx,
        show f y = _ from fullAction_leaf B H S hs hf D C M y hy,
        show f z = _ from fullAction_leaf B H S hs hf D C M z hz,
        show f w = _ from fullAction_leaf B H S hs hf D C M w hw,
        show f i = _ from fullAction_tail B H S hs hf D C M i hic]
      exact ((chosen B H S hs hf D C M i hic).two h).2.2
        x y z w hxy hzw hx hy hz hw hb.1 hb.2 rfl

/-- The anchored history map is an actual full type-respecting
diary embedding, with no lost capped meet and all old vertices
fixed. This is the exact infinite-domain core of lem:app-map. -/
theorem fullAction_exact (hc : CorrectCut B) (P : PastData H c (leafAction B S H)) :
    ExactTR H blockGraph c (fullAction B H S hs hf D C M) := by
  let f := fullAction B H S hs hf D C M
  have C' := fullAction_data B H S hs hf D C M hc P
  let emb : H.Embedding blockGraph :=
    ⟨f,C'.strictMono,fun _ _ _ hab hbc => DiaryIncidenceEmbedding.induced D blockDiary f C' _ _ _ hab hbc⟩
  have hmeets := diary_embedding_of_leaf_meets D blockDiary emb C'.markers
    (fullAction_one_meets B H S hs hf D C M hc P)
    (fullAction_two_meets B H S hs hf D C M hc P)
  exact ⟨C'.strictMono,fullAction_fixed B H S hs hf D C M,
    (fun i x y hix hxy => emb.edge_iff hix hxy),hmeets.1,hmeets.2⟩

end Projection
end ThreeUniformDiaries.DenseMatrix.Appendix
