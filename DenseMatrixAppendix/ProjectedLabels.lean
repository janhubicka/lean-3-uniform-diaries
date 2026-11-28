import DenseMatrixAppendix.ProjectionFaithfulness
import DenseMatrix.DiaryIncidenceEmbedding

/-!
# Actual projected labels and normalized pair words

The selected-state invariant becomes a statement about the literal
labels in the block diary. No arbitrary raw-history injectivity is
assumed. The lexicographic sign is proved from the first singleton
separation, including the case in the fixed anchor.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority BlockLabels

namespace Projection

variable {c n : Nat} (B : Base c n) (H : Ordered3Graph Nat)
variable (S : HistorySelection)

noncomputable def label (x : Nat) (hx : c ≤ x) : Label :=
  tailLabel B S H x (hx.trans (S.level_ge_index x))

theorem label_length (x : Nat) (hx : c ≤ x) :
    (label B H S x hx).length = mu (c := c) (n := n) S x := rfl

theorem label_earlier (x y : Nat) (hx : c ≤ x) (hxy : x < y) :
    Earlier (label B H S x hx) (label B H S y (hx.trans hxy.le)) :=
  Or.inl (mu_strict S hx hxy)

theorem label_action (x : Nat) (hx : c ≤ x) :
    leafAction B S H x = leafVertex (label B H S x hx) :=
  leafAction_tail B S H x hx

theorem label_prefix (hs : S.Extends) (i x : Nat) (hi : c ≤ i) (hix : i ≤ x) :
    (label B H S x (hi.trans hix)).truncate (mu (c := c) (n := n) S i)
      (mu_mono S hix) = selectedTable B S H i x hi :=
  selectedTable_restrict B S H hs i x x hi hix

theorem label_initial (hs : S.Extends) (hf : ∀ j < c, S.level j = j)
    (x : Nat) (hx : c ≤ x) :
    (label B H S x hx).truncate n (by
      change n ≤ mu (c := c) (n := n) S x
      unfold mu translate; omega) = initialTable B H x :=
  selectedTable_initial B S H hs hf x x hx

theorem label_column (hs : S.Extends) (i x : Nat) (hi : c ≤ i) (hix : i < x)
    (a : Nat) (ha : a < mu (c := c) (n := n) S i) :
    columnBit (label B H S x (hi.trans hix.le)).length
      (label B H S x (hi.trans hix.le)).data (mu (c := c) (n := n) S i) a =
      selectedWord B S H i i x hi ⟨a,ha⟩ :=
  selectedColumn B S H hs x i x hi hix a ha

theorem label_column_zero (hs : S.Extends) (hf : ∀ j < c, S.level j = j)
    (i x : Nat) (hi : c ≤ i) (hix : i < x) :
    columnBit (label B H S x (hi.trans hix.le)).length
      (label B H S x (hi.trans hix.le)).data (mu (c := c) (n := n) S i) 0 =
        edgeBit H 0 i x := by
  have h0 : 0 < mu (c := c) (n := n) S i := by
    unfold mu translate
    have hn := B.n_ge
    omega
  rw [label_column B H S hs i x hi hix 0 h0]
  exact selectedWord_zero B S H hs (hf 0 (by have h := B.c_ge; omega)) i i x hi

/-- Sign preservation at the initial cut or at the first later
singleton separation. In the latter case only bit zero of the
first new column is needed. -/
theorem label_lex (hs : S.Extends) (hf : ∀ j < c, S.level j = j)
    (D : RoleDiary H) (C : BaseFaithful B H)
    (x y : Nat) (hx : c ≤ x) (hxy : x < y) (hl : IsLeaf H x) (hl' : IsLeaf H y) :
    (label B H S x hx).lex (label B H S y (hx.trans hxy.le)) ↔ H.edge 1 x y := by
  let a := label B H S x hx
  let b := label B H S y (hx.trans hxy.le)
  let m := H.oneMeetLevel x y
  have hm := D.singleton_meets x y hl hl' (ne_of_lt hxy)
  have hb := SplitImages.one_split_before hm hl hl' (show H.oneMeetLevel x y = m from rfl)
  change a.lex b ↔ _
  by_cases hmc : m < c
  · have ha : n ≤ a.length := by change n ≤ mu (c := c) (n := n) S x; unfold mu translate; omega
    have hb' : n ≤ b.length := by change n ≤ mu (c := c) (n := n) S y; unfold mu translate; omega
    have hn : initialTable B H x ≠ initialTable B H y := by
      intro he
      have ht := C.one x y hx (hx.trans hxy.le) hl hl' he
      have hle := (oneAgreement_iff_le_meet H c x y (le_min hx (hx.trans hxy.le))).mp ht
      omega
    have heA : a.truncate n ha = initialTable B H x := label_initial B H S hs hf x hx
    have heB : b.truncate n hb' = initialTable B H y := label_initial B H S hs hf y (hx.trans hxy.le)
    have hne : a.truncate n ha ≠ b.truncate n hb' := by rwa [heA,heB]
    rw [labelLex_of_distinct_cut a b n ha hb' hne,heA,heB]
    exact C.lex x y hx hxy hl hl' hn
  · have hc : c ≤ m := by omega
    let d := mu (c := c) (n := n) S m
    have hax : d < a.length := mu_strict S hc hb.1
    have hby : d < b.length := mu_strict S hc hb.2
    have h0 : 0 < d := by
      change 0 < mu (c := c) (n := n) S m
      unfold mu translate
      have h := B.n_ge
      omega
    let u : Fin d → Bool := fun j => columnBit a.length a.data d j.val
    let v : Fin d → Bool := fun j => columnBit b.length b.data d j.val
    have he : a.truncate d hax.le = b.truncate d hby.le := by
      exact (label_prefix B H S hs m x hc hb.1.le).trans
        ((selectedTable_same B S H m x y hc (H.oneMeetLevel_agree x y)).trans
          (label_prefix B H S hs m y hc hb.2.le).symm)
    have hu : u ⟨0,h0⟩ = edgeBit H 0 m x :=
      label_column_zero B H S hs hf m x hc hb.1
    have hv : v ⟨0,h0⟩ = edgeBit H 0 m y :=
      label_column_zero B H S hs hf m y hc hb.2
    have hd := D.oneSplit_witness_opposite_marker m x y hm hl hl' hb.1 hb.2 rfl
    have huv : u ⟨0,h0⟩ ≠ v ⟨0,h0⟩ := by
      rw [hu,hv]
      exact fun hh => hd ((edgeBit_eq_iff H 0 m x 0 m y).mp hh)
    have hpreA : a.truncate (d+1) hax = append d (a.truncate d hax.le) u :=
      next_prefix_column a d hax
    have hpreB : b.truncate (d+1) hby = append d (b.truncate d hby.le) v :=
      next_prefix_column b d hby
    have hne : a.truncate (d+1) hax ≠ b.truncate (d+1) hby := by
      rw [hpreA,hpreB]
      intro hh
      have ht : u = v := congrArg (fun t : Table (d+1) => t.2) hh
      exact huv (congrFun ht ⟨0,h0⟩)
    rw [labelLex_of_distinct_cut a b (d+1) hax hby hne,hpreA,hpreB,tableLex_append,he]
    have hlex := AbsorptionLabels.columnLex_first h0 u v huv
    have hsign := (D.leaf_marker_one x y hxy hl hl').trans
      (D.lexEarlier_iff_right_split_marker m x y hm hl hl' hxy hb.1 rfl)
    rw [hv] at hlex
    have hbit := (FlipPartitions.edgeBit_true H 0 m y).trans hsign.symm
    simpa [tableLex_irrefl d (b.truncate d hby.le)] using hlex.trans hbit

/-- Normalized marker bits of the initial word. This property is
needed only on actual increasing future pairs. -/
def BaseMarkers : Prop :=
  ∀ x y, c ≤ x → x < y → IsLeaf H x → IsLeaf H y →
    ∀ j : Fin n, j.val < 3 →
      initialWord B H x y j =
        (if j.val = 0 then false else if j.val = 1 then edgeBit H 1 x y
          else !(edgeBit H 1 x y))

theorem markerBase_markers (D : RoleDiary H) : BaseMarkers markerBase H := by
  intro x y hx hxy hl hl' j hj
  change markerWord (pairHistory H 3 x y) j = _
  have hz : edgeBit H 0 x y = false := by
    classical
    simp [edgeBit,D.zero_leaf_pair_nonedge x y hl]
  unfold markerWord
  rw [pairBit_pairHistory H 3 0 x y (by decide),pairBit_pairHistory H 3 1 x y (by decide),hz]

theorem blockBase_markers (k : Nat) : BaseMarkers (blockBase k) blockGraph := by
  intro x y hx hxy hl hl' j hj
  obtain ⟨a,rfl⟩ := every_leaf_label x hl
  obtain ⟨b,rfl⟩ := every_leaf_label y hl'
  let p := activePairOf (k+3) a b ((BlockBoundary.active_iff k a).mp hx)
    ((leafVertex_lt_iff a b).mp hxy)
  have he := congrFun (BlockBoundary.wordBase_realized k p) j
  change initialWord (blockBase k) blockGraph (leafVertex a) (leafVertex b) j =
    pairWordBit a b j.val at he
  rw [he]
  have hs : a.sign b = edgeBit blockGraph 1 (leafVertex a) (leafVertex b) := by
    classical
    unfold Label.sign edgeBit
    rw [BlockLabels.marker_edge_iff a b ((leafVertex_lt_iff a b).mp hxy)]
  unfold pairWordBit
  rw [hs]
  have hcases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases hcases with h | h | h <;> simp [h]

theorem label_sign (hs : S.Extends) (hf : ∀ j < c, S.level j = j)
    (D : RoleDiary H) (C : BaseFaithful B H)
    (x y : Nat) (hx : c ≤ x) (hxy : x < y) (hl : IsLeaf H x) (hl' : IsLeaf H y) :
    (label B H S x hx).sign (label B H S y (hx.trans hxy.le)) = edgeBit H 1 x y := by
  classical
  unfold Label.sign edgeBit
  rw [label_lex B H S hs hf D C x y hx hxy hl hl']

/-- At the coding length of the first endpoint, the actual normalized
pair word is exactly the selected projected word, including markers. -/
theorem label_word_at_code (hs : S.Extends) (hf : ∀ j < c, S.level j = j)
    (D : RoleDiary H) (C : BaseFaithful B H) (M : BaseMarkers B H)
    (x y : Nat) (hx : c ≤ x) (hxy : x < y) (hl : IsLeaf H x) (hl' : IsLeaf H y) :
    pairWord (mu (c := c) (n := n) S x) (label B H S x hx)
      (label B H S y (hx.trans hxy.le)) = selectedWord B S H x x y hx := by
  funext j
  by_cases hj : j.val < 3
  · have hjn : j.val < n := hj.trans_le B.n_ge
    have hm := M x y hx hxy hl hl' ⟨j.val,hjn⟩ hj
    rw [selectedWord_initial B S H hs hf x x y hx j.val hjn]
    change pairWordBit (label B H S x hx) (label B H S y (hx.trans hxy.le)) j.val = _
    change B.word (pairHistory H c x y) ⟨j.val,hjn⟩ = _ at hm
    rw [hm]
    have hsign := label_sign B H S hs hf D C x y hx hxy hl hl'
    have hcases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hcases with h | h | h <;> simp [pairWordBit,h,hsign]
  · change pairWordBit (label B H S x hx) (label B H S y (hx.trans hxy.le)) j.val = _
    have hlen : (label B H S x hx).length < (label B H S y (hx.trans hxy.le)).length :=
      mu_strict S hx hxy
    simp only [pairWordBit,show j.val ≠ 0 by omega,show j.val ≠ 1 by omega,
      show j.val ≠ 2 by omega,if_false,label_length]
    rw [if_pos (show mu (c := c) (n := n) S x < mu (c := c) (n := n) S y from
      mu_strict S hx hxy)]
    exact label_column B H S hs x y hx hxy j.val j.isLt

theorem label_word_at_cut (hs : S.Extends) (hf : ∀ j < c, S.level j = j)
    (D : RoleDiary H) (C : BaseFaithful B H) (M : BaseMarkers B H)
    (i x y : Nat) (hi : c ≤ i) (hix : i ≤ x) (hxy : x < y)
    (hl : IsLeaf H x) (hl' : IsLeaf H y) :
    pairWord (mu (c := c) (n := n) S i) (label B H S x (hi.trans hix))
      (label B H S y (hi.trans (hix.trans hxy.le))) = selectedWord B S H i x y hi := by
  funext j
  have he := congrFun (label_word_at_code B H S hs hf D C M x y (hi.trans hix) hxy hl hl')
    ⟨j.val,j.isLt.trans_le (mu_mono S hix)⟩
  exact he.trans (selectedWord_restrict B S H hs i x x y hi hix j.val j.isLt).symm

/-- The next pair bit at a strictly earlier source event is the
actual continuation bit in the selected block. -/
theorem label_continuation (hs : S.Extends) (hf : ∀ j < c, S.level j = j)
    (D : RoleDiary H) (C : BaseFaithful B H) (M : BaseMarkers B H)
    (i x y : Nat) (hi : c ≤ i) (hix : i < x) (hxy : x < y)
    (hl : IsLeaf H x) (hl' : IsLeaf H y) :
    continuationBit (mu (c := c) (n := n) S i)
      (label B H S x (hi.trans hix.le)) (label B H S y (hi.trans (hix.le.trans hxy.le))) =
        edgeBit H i x y := by
  have hlt := mu_strict (n := n) S hi hix
  unfold continuationBit
  rw [if_neg (show (label B H S x (hi.trans hix.le)).length ≠ mu (c := c) (n := n) S i from ne_of_gt hlt)]
  have hh := congrFun (label_word_at_code B H S hs hf D C M x y (hi.trans hix.le) hxy hl hl')
    ⟨mu (c := c) (n := n) S i,hlt⟩
  exact hh.trans (selectedWord_bit B S H hs x i x y hi hix)

/-- Ordinary edges on three tail leaves are read from the same
selected incidence bit, with no role assumption on earlier columns. -/
theorem label_normalEdge (hs : S.Extends) (i x y : Nat)
    (hi : c ≤ i) (hix : i < x) (hxy : x < y) :
    normalEdge (label B H S i hi) (label B H S x (hi.trans hix.le))
      (label B H S y (hi.trans (hix.le.trans hxy.le))) = edgeBit H i x y := by
  have h1 := mu_strict (n := n) S hi hix
  have h2 := mu_strict (n := n) S (hi.trans hix.le) hxy
  unfold normalEdge
  change (if mu (c := c) (n := n) S i < mu (c := c) (n := n) S x ∧
      mu (c := c) (n := n) S x < mu (c := c) (n := n) S y then _ else false) = _
  rw [if_pos ⟨h1,h2⟩]
  exact (label_column B H S hs x y (hi.trans hix.le) hxy
    (mu (c := c) (n := n) S i) h1).trans
      (selectedWord_bit B S H hs x i x y hi hix)

end Projection
end ThreeUniformDiaries.DenseMatrix.Appendix
