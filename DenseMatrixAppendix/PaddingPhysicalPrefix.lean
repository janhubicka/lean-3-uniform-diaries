import DenseMatrixAppendix.PaddingCommonPrefix
import DenseMatrixAppendix.PaddingProjection

/-! Translate common raw prefixes to actual physical ambient types.
Both tables and normalized pair words must agree; comparing
only the pair bits is insufficient. -/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority BlockLabels Projection
namespace Padding

variable (H : Ordered3Graph Nat) (S T : HistorySelection)

/-- Truncating the completed marker-projection label at an
arbitrary raw cut is projection of the restricted history. -/
theorem raw_table_prefix_heq (R : HistorySelection) (x r : Nat) (hx : 3 ≤ x)
    (hr : 3 ≤ r) (hR : r ≤ R.level x)
    (h : r ≤ (label markerBase H R x hx).length) :
    HEq ((label markerBase H R x hx).truncate r h)
      (tableAt markerBase r hr (restrictOne r (R.level x) hR
        (R.mapOne x (oneHistory H x x)))) := by
  have he := tableAt_prefix markerBase hr hR (R.mapOne x (oneHistory H x x))
  have hcut : r = Projection.translate (c := 3) (n := 3) r := (marker_translate r hr).symm
  have h' := restrictHistory_cut_heq BlockLabels.parent hcut h
    (translate_mono (c := 3) (n := 3) hR) (label markerBase H R x hx).data
  exact h'.trans (heq_of_eq he)

theorem raw_table_agree (x r : Nat) (hx : 3 ≤ x) (hr : 3 ≤ r)
    (hS : r ≤ S.level x) (hT : r ≤ T.level x)
    (hs : r ≤ (label markerBase H S x hx).length)
    (ht : r ≤ (label markerBase H T x hx).length)
    (he : restrictOne r (S.level x) hS (S.mapOne x (oneHistory H x x)) =
      restrictOne r (T.level x) hT (T.mapOne x (oneHistory H x x))) :
    (label markerBase H S x hx).truncate r hs =
      (label markerBase H T x hx).truncate r ht := by
  exact eq_of_heq ((raw_table_prefix_heq H S x r hx hr hS hs).trans
    ((heq_of_eq (congrArg (tableAt markerBase r hr) he)).trans
      (raw_table_prefix_heq H T x r hx hr hT ht).symm))

/-- All initial normalized pair-word bits, including marker bits,
are the projection of the common restricted full pair history. -/
theorem raw_word_readout (R : HistorySelection) (hR : R.Extends)
    (hf : ∀ j < 3, R.level j = j) (D : RoleDiary H)
    (r x y : Nat) (hr : 3 ≤ r) (hx : 3 ≤ x) (hxy : x < y)
    (hl : IsLeaf H x) (hl' : IsLeaf H y) (hcut : r ≤ R.level x)
    (j : Fin r) :
    pairWord r (label markerBase H R x hx)
      (label markerBase H R y (hx.trans hxy.le)) j =
    wordAt markerBase r hr
      (restrictPair r (R.level x) hcut (R.mapPair x (pairHistory H x x y)))
      ⟨j.val,by rw [marker_translate r hr]; exact j.isLt⟩ := by
  have hlt : j.val < Projection.translate (c := 3) (n := 3) r := by
    rw [marker_translate r hr]
    exact j.isLt
  have hle := translate_mono (c := 3) (n := 3) hcut
  have he := congrFun (label_word_at_code markerBase H R hR hf D
    (markerBase_faithful H D) (markerBase_markers H D) x y hx hxy hl hl')
    ⟨j.val,hlt.trans_le hle⟩
  exact he.trans (wordAt_prefix markerBase hr hcut (R.mapPair x (pairHistory H x x y))
    j.val hlt).symm

theorem raw_word_agree (hS : S.Extends) (hT : T.Extends)
    (hfS : ∀ j < 3, S.level j = j) (hfT : ∀ j < 3, T.level j = j)
    (D : RoleDiary H) (r x y : Nat) (hr : 3 ≤ r) (hx : 3 ≤ x) (hxy : x < y)
    (hl : IsLeaf H x) (hl' : IsLeaf H y) (hs : r ≤ S.level x) (ht : r ≤ T.level x)
    (he : restrictPair r (S.level x) hs (S.mapPair x (pairHistory H x x y)) =
      restrictPair r (T.level x) ht (T.mapPair x (pairHistory H x x y))) :
    pairWord r (label markerBase H S x hx) (label markerBase H S y (hx.trans hxy.le)) =
      pairWord r (label markerBase H T x hx) (label markerBase H T y (hx.trans hxy.le)) := by
  funext j
  rw [raw_word_readout H S hS hfS D r x y hr hx hxy hl hl' hs j,
    raw_word_readout H T hT hfT D r x y hr hx hxy hl hl' ht j,he]

/-- Read the true singleton type at the physical start of the
target block, not merely a source-restricted type. -/
theorem raw_one_type (r x : Nat) (hr : 3 ≤ r) (hx : 3 ≤ x)
    (hS : r ≤ S.level x) (hT : r ≤ T.level x)
    (he : restrictOne r (S.level x) hS (S.mapOne x (oneHistory H x x)) =
      restrictOne r (T.level x) hT (T.mapOne x (oneHistory H x x))) :
    blockGraph.SameOneTypeBelow (BlockBoundary.start (r-3))
      (leafAction markerBase S H x) (leafAction markerBase T H x) := by
  obtain ⟨k,rfl⟩ : ∃ k, r = k+3 := ⟨r-3,by omega⟩
  let a : Active (k+3) := ⟨label markerBase H S x hx,by
    rw [label_length]
    exact hS.trans_eq (marker_translate (S.level x) (hx.trans (S.level_ge_index x))).symm⟩
  let b : Active (k+3) := ⟨label markerBase H T x hx,by
    rw [label_length]
    exact hT.trans_eq (marker_translate (T.level x) (hx.trans (T.level_ge_index x))).symm⟩
  rw [label_action markerBase H S x hx,label_action markerBase H T x hx]
  change blockGraph.SameOneTypeBelow (BlockBoundary.start k) (leafVertex a.val) (leafVertex b.val)
  apply (BlockBoundary.one_types k a b).mpr
  exact raw_table_agree H S T x (k+3) hx (by omega) hS hT a.property b.property he

theorem raw_two_type (hS : S.Extends) (hT : T.Extends)
    (hfS : ∀ j < 3, S.level j = j) (hfT : ∀ j < 3, T.level j = j)
    (D : RoleDiary H) (r x y : Nat) (hr : 3 ≤ r) (hx : 3 ≤ x) (hxy : x < y)
    (hl : IsLeaf H x) (hl' : IsLeaf H y) (hs : r ≤ S.level x) (ht : r ≤ T.level x)
    (h1 : restrictOne r (S.level x) hs (S.mapOne x (oneHistory H x x)) =
      restrictOne r (T.level x) ht (T.mapOne x (oneHistory H x x)))
    (h2 : restrictOne r (S.level y) (hs.trans (S.increasing.monotone hxy.le))
        (S.mapOne y (oneHistory H y y)) =
      restrictOne r (T.level y) (ht.trans (T.increasing.monotone hxy.le))
        (T.mapOne y (oneHistory H y y)))
    (hp : restrictPair r (S.level x) hs (S.mapPair x (pairHistory H x x y)) =
      restrictPair r (T.level x) ht (T.mapPair x (pairHistory H x x y))) :
    blockGraph.SameTwoTypeBelow (BlockBoundary.start (r-3))
      (leafAction markerBase S H x) (leafAction markerBase S H y)
      (leafAction markerBase T H x) (leafAction markerBase T H y) := by
  obtain ⟨k,rfl⟩ : ∃ k, r = k+3 := ⟨r-3,by omega⟩
  have hsy := hs.trans (S.increasing.monotone hxy.le)
  have hty := ht.trans (T.increasing.monotone hxy.le)
  let a : Active (k+3) := ⟨label markerBase H S x hx,by
    rw [label_length]
    exact hs.trans_eq (marker_translate (S.level x) (hx.trans (S.level_ge_index x))).symm⟩
  let b : Active (k+3) := ⟨label markerBase H S y (hx.trans hxy.le),by
    rw [label_length]
    exact hsy.trans_eq (marker_translate (S.level y) ((hx.trans hxy.le).trans (S.level_ge_index y))).symm⟩
  let a' : Active (k+3) := ⟨label markerBase H T x hx,by
    rw [label_length]
    exact ht.trans_eq (marker_translate (T.level x) (hx.trans (T.level_ge_index x))).symm⟩
  let b' : Active (k+3) := ⟨label markerBase H T y (hx.trans hxy.le),by
    rw [label_length]
    exact hty.trans_eq (marker_translate (T.level y) ((hx.trans hxy.le).trans (T.level_ge_index y))).symm⟩
  let p : ActivePair (k+3) := ⟨a,b,label_earlier markerBase H S x y hx hxy⟩
  let q : ActivePair (k+3) := ⟨a',b',label_earlier markerBase H T x y hx hxy⟩
  rw [label_action markerBase H S x hx,label_action markerBase H S y (hx.trans hxy.le),
    label_action markerBase H T x hx,label_action markerBase H T y (hx.trans hxy.le)]
  change blockGraph.SameTwoTypeBelow (BlockBoundary.start k)
    (leafVertex p.left.val) (leafVertex p.right.val) (leafVertex q.left.val) (leafVertex q.right.val)
  apply (BlockBoundary.pair_types k p q).mpr
  exact Prod.ext (raw_table_agree H S T x (k+3) hx (by omega) hs ht a.property a'.property h1)
    (Prod.ext (raw_table_agree H S T y (k+3) (hx.trans hxy.le) (by omega) hsy hty
      b.property b'.property h2)
      (raw_word_agree H S T hS hT hfS hfT D (k+3) x y (by omega) hx hxy hl hl' hs ht hp))

theorem label_ext_heq (a b : Label) (h : a.length = b.length) (hd : HEq a.data b.data) :
    a = b := by
  cases a
  cases b
  cases h
  cases hd
  rfl

theorem tableAt_heq {i j : Nat} (hi : 3 ≤ i) (hj : 3 ≤ j)
    {p : OneHistory i} {q : OneHistory j} (h : i = j) (hp : HEq p q) :
    HEq (tableAt markerBase i hi p) (tableAt markerBase j hj q) := by
  subst j
  have he := eq_of_heq hp
  subst q
  rfl

/-- A common selected singleton history fixes the physical leaf
itself, not just its type at the next block. -/
theorem raw_leaf_eq (x : Nat) (hx : 3 ≤ x) (he : S.level x = T.level x)
    (h : HEq (S.mapOne x (oneHistory H x x)) (T.mapOne x (oneHistory H x x))) :
    leafAction markerBase S H x = leafAction markerBase T H x := by
  rw [label_action markerBase H S x hx,label_action markerBase H T x hx]
  apply congrArg leafVertex
  apply label_ext_heq
  · exact congrArg (Projection.translate (c := 3) (n := 3)) he
  · exact tableAt_heq (hx.trans (S.level_ge_index x)) (hx.trans (T.level_ge_index x)) he h

end Padding
end ThreeUniformDiaries.DenseMatrix.Appendix
