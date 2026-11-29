import DenseMatrixAppendix.PaddingHistories

/-!
# Physical padding readout at the marker anchor

Specialize to the marker anchor, where a selected raw level is
exactly the length of its label. A skipped pair bit controls all
within-copy spectator incidences, whereas a skipped column
controls the cross-copy incidence. These are different inputs.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority BlockLabels Projection
namespace Padding

theorem marker_translate (j : Nat) (hj : 3 ≤ j) :
    Projection.translate (c := 3) (n := 3) j = j := by
  unfold Projection.translate
  omega

theorem marker_wordAt_bit (i a : Nat) (ha : 3 ≤ a) (hai : a < i)
    (p : PairHistory i) (h : a < Projection.translate (c := 3) (n := 3) i) :
    wordAt markerBase i (ha.trans hai.le) p ⟨a,h⟩ = pairBit i p a := by
  have he : (⟨a,h⟩ : Fin (Projection.translate (c := 3) (n := 3) i)) =
      ⟨Projection.translate (c := 3) (n := 3) a,translate_strict ha hai⟩ :=
    Fin.ext (marker_translate a ha).symm
  rw [he]
  exact wordAt_new markerBase ha hai p

variable (l : Nat → Nat) (hl : StrictMono l) (h0 : l 0 = 0)
variable (b : Nat → Bool) (col : Nat → Nat → Bool)
local notation "S" => selection l hl h0 b col

theorem padded_label_length (H : Ordered3Graph Nat) (x : Nat) (hx : 3 ≤ x) :
    (label markerBase H S x hx).length = l x :=
  marker_translate (l x) (hx.trans (strictMono_nat_ge l hl x))

theorem padded_label_column_gap (H : Ordered3Graph Nat) {u x r a : Nat}
    (hx : 3 ≤ x) (hr : 3 ≤ r) (ha : 3 ≤ a) (har : a < r)
    (hux : u+1 ≤ x) (hur : l u < r) (hru : r < l (u+1)) :
    columnBit (label markerBase H S x hx).length (label markerBase H S x hx).data r a =
      col r a := by
  have hrl : r < l x := hru.trans_le (hl.monotone hux)
  have hlt : a < Projection.translate (c := 3) (n := 3) r := by
    rw [marker_translate r hr]
    exact har
  have hentry := mappedOne_gap_entry l hl h0 b col hux hur hru
    (oneHistory H x x)
  have hh := tableAt_column markerBase hr hrl ((S).mapOne x (oneHistory H x x)) a hlt
  change columnBit (label markerBase H S x hx).length (label markerBase H S x hx).data
    (Projection.translate (c := 3) (n := 3) r) a = _ at hh
  rw [hentry] at hh
  have hbit := marker_wordAt_bit r a ha har (bitHistory (col r) r) hlt
  calc
    _ = columnBit (label markerBase H S x hx).length (label markerBase H S x hx).data
        (Projection.translate (c := 3) (n := 3) r) a := by rw [marker_translate r hr]
    _ = _ := hh
    _ = _ := hbit
    _ = _ := bitHistory_bit (col r) r a har

theorem padded_pair_column_gap (H : Ordered3Graph Nat) {u x y a : Nat}
    (hx : 3 ≤ x) (hxy : x < y) (ha : 3 ≤ a)
    (hux : u+1 ≤ x) (hua : l u < a) (hau : a < l (u+1)) :
    columnBit (label markerBase H S y (hx.trans hxy.le)).length
      (label markerBase H S y (hx.trans hxy.le)).data (l x) a = b a := by
  have hxl : 3 ≤ l x := hx.trans (strictMono_nat_ge l hl x)
  have hal : a < l x := hau.trans_le (hl.monotone hux)
  have hlt : a < mu (c := 3) (n := 3) S x := by
    change a < Projection.translate (c := 3) (n := 3) (l x)
    rwa [marker_translate (l x) hxl]
  have hh := label_column markerBase H S (selection_extends l hl h0 b col)
    x y hx hxy a hlt
  have hbit := marker_wordAt_bit (l x) a ha hal
    ((S).mapPair x (pairHistory H x x y)) hlt
  calc
    _ = columnBit (label markerBase H S y (hx.trans hxy.le)).length
        (label markerBase H S y (hx.trans hxy.le)).data
        (mu (c := 3) (n := 3) S x) a := by
          rw [show mu (c := 3) (n := 3) S x = l x from marker_translate (l x) hxl]
    _ = _ := hh
    _ = _ := hbit
    _ = _ := mappedPair_gap_bit l hl h0 b col hux hua hau (pairHistory H x x y)

/-- Arbitrary prescribed selected levels yield an actual exact diary
embedding, not just a raw picture. The marker prefix is held fixed. -/
noncomputable def paddedAction (H : Ordered3Graph Nat) (D : RoleDiary H)
    (hf : ∀ j < 3, l j = j) : Nat → Nat :=
  fullAction markerBase H S (selection_extends l hl h0 b col) hf D
    (markerBase_faithful H D) (markerBase_markers H D)

theorem paddedAction_exact (H : Ordered3Graph Nat) (D : RoleDiary H)
    (hf : ∀ j < 3, l j = j) :
    ExactTR H blockGraph 3 (paddedAction l hl h0 b col H D hf) :=
  fullAction_exact markerBase H S (selection_extends l hl h0 b col) hf D
    (markerBase_faithful H D) (markerBase_markers H D) marker_correctCut
    (marker_past H D S (selection_extends l hl h0 b col) hf)

theorem paddedAction_leaf (H : Ordered3Graph Nat) (D : RoleDiary H)
    (hf : ∀ j < 3, l j = j) (x : Nat) (hx : IsLeaf H x) :
    paddedAction l hl h0 b col H D hf x = leafVertex (label markerBase H S x hx.1) :=
  (fullAction_leaf markerBase H S (selection_extends l hl h0 b col) hf D
    (markerBase_faithful H D) (markerBase_markers H D) x hx).trans
    (label_action markerBase H S x hx.1)

theorem paddedAction_grade (H : Ordered3Graph Nat) (D : RoleDiary H)
    (hf : ∀ j < 3, l j = j) (x : Nat) (hx : 3 ≤ x) :
    ∃ e : AllEvents, paddedAction l hl h0 b col H D hf x = vertex e ∧ e.1+3 = l x := by
  let e := chosen markerBase H S (selection_extends l hl h0 b col) hf D
    (markerBase_faithful H D) (markerBase_markers H D) x hx
  exact ⟨e.event,fullAction_tail markerBase H S (selection_extends l hl h0 b col) hf D
    (markerBase_faithful H D) (markerBase_markers H D) x hx,
    e.grade.trans (marker_translate (l x) (hx.trans (strictMono_nat_ge l hl x)))⟩

/-- A fixed first omitted block has no incidence with two leaves
from the padded copy when its common pair bit is zero. -/
theorem padded_no_spectator_edge (H : Ordered3Graph Nat) (D : RoleDiary H)
    (hf : ∀ j < 3, l j = j) (hgap : 3 < l 3) (hb : b 3 = false)
    (w : Label) (hw : w.length = 3)
    (x y : Nat) (hxy : x < y) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    ¬ blockGraph.edge (leafVertex w) (paddedAction l hl h0 b col H D hf x)
      (paddedAction l hl h0 b col H D hf y) := by
  rw [paddedAction_leaf l hl h0 b col H D hf x hx,
    paddedAction_leaf l hl h0 b col H D hf y hy]
  let a := label markerBase H S x hx.1
  let d := label markerBase H S y hy.1
  have hal : a.length = l x := padded_label_length l hl h0 b col H x hx.1
  have hdl : d.length = l y := padded_label_length l hl h0 b col H y hy.1
  have hwa : w.length < a.length := by rw [hw,hal]; exact hgap.trans_le (hl.monotone hx.1)
  have had : a.length < d.length := by rw [hal,hdl]; exact hl hxy
  have he := (leaf_edge_iff w a d (Or.inl hwa) (Or.inl had)).mp
  intro h
  have hnorm := he h
  have hcol := padded_pair_column_gap l hl h0 b col H (u := 2) (x := x) (y := y) (a := 3)
    hx.1 hxy (by decide) hx.1 (by rw [hf 2 (by decide)]; decide) hgap
  have hc : columnBit d.length d.data a.length w.length = false := by
    rw [hal,hw]
    exact hcol.trans hb
  unfold normalEdge at hnorm
  rw [if_pos ⟨hwa,had⟩,hc] at hnorm
  contradiction

end Padding
end ThreeUniformDiaries.DenseMatrix.Appendix
