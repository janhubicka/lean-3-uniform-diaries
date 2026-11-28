import DenseMatrix.BlockScheduleOrientation
import DenseMatrix.DesignatedSplits
import DenseMatrix.MarkerOrientation
import DenseMatrix.Histories
import DenseMatrix.FlipPartitions

/-! The ordinary leaf reduct is universal by an explicit column
assignment. The three-leaf zigzag is an actual triple of labels
of lengths 4, 5 and 6, as required in the manuscript. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority BinaryRefinement

namespace BlockLabels

noncomputable def universalTable (H : Ordered3Graph Nat) (x : Nat) : (n : Nat) → Table (n+3)
  | 0 => zeroTable 3
  | n+1 => append (n+3) (universalTable H x n)
      (fun i => if 3 ≤ i.val then edgeBit H (i.val-3) n x else false)

theorem universalTable_permitted (H : Ordered3Graph Nat) (x n : Nat) :
    Permitted (n+3) (universalTable H x n) := by
  induction n with
  | zero => exact zero_permitted 3
  | succ n ih => exact permitted_append (n+3) (by omega) _ ih _

theorem universalTable_read (H : Ordered3Graph Nat) (x n i j : Nat)
    (hij : i < j) (hjn : j < n) :
    columnBit (n+3) (universalTable H x n) (j+3) (i+3) = edgeBit H i j x := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : j = n
    · subst j
      change columnBit (n+3+1)
        (append (n+3) (universalTable H x n)
          (fun t => if 3 ≤ t.val then edgeBit H (t.val-3) n x else false)) (n+3) (i+3) = _
      rw [columnBit_append_new _ _ _ _ (by omega)]
      simp [show 3 ≤ i+3 by omega]
    · have hlt : j < n := by omega
      change columnBit (n+3+1)
        (append (n+3) (universalTable H x n)
          (fun t => if 3 ≤ t.val then edgeBit H (t.val-3) n x else false)) (j+3) (i+3) = _
      rw [columnBit_append_old _ _ _ _ _ (by omega)]
      exact ih hlt

noncomputable def universalLabel (H : Ordered3Graph Nat) (x : Nat) : Label :=
  ⟨x+3,universalTable H x x,by omega,universalTable_permitted H x x⟩

noncomputable def universalLeaf (H : Ordered3Graph Nat) (x : Nat) : Nat :=
  leafVertex (universalLabel H x)

theorem universalLeaf_mono (H : Ordered3Graph Nat) : StrictMono (universalLeaf H) := by
  intro x y h
  exact (leafVertex_lt_iff _ _).mpr (Or.inl (show x+3 < y+3 by omega))

theorem universalLeaf_role (H : Ordered3Graph Nat) (x : Nat) :
    IsLeaf blockGraph (universalLeaf H x) := leaf_role _

theorem universalLeaf_edges (H : Ordered3Graph Nat) (x y z : Nat) (hxy : x < y) (hyz : y < z) :
    H.edge x y z ↔ blockGraph.edge (universalLeaf H x) (universalLeaf H y) (universalLeaf H z) := by
  have h1 : Earlier (universalLabel H x) (universalLabel H y) :=
    Or.inl (show x+3 < y+3 by omega)
  have h2 : Earlier (universalLabel H y) (universalLabel H z) :=
    Or.inl (show y+3 < z+3 by omega)
  change H.edge x y z ↔ blockGraph.edge (leafVertex (universalLabel H x))
    (leafVertex (universalLabel H y)) (leafVertex (universalLabel H z))
  rw [leaf_edge_iff _ _ _ h1 h2]
  have he : normalEdge (universalLabel H x) (universalLabel H y) (universalLabel H z) =
      edgeBit H x y z := by
    unfold normalEdge
    rw [if_pos (show (universalLabel H x).length < (universalLabel H y).length ∧
      (universalLabel H y).length < (universalLabel H z).length from
        ⟨show x+3 < y+3 by omega,show y+3 < z+3 by omega⟩)]
    exact universalTable_read H z z x y hxy hyz
  rw [he]
  classical
  simp [edgeBit]

/-- Ordinary induced universality, with every image a leaf. -/
theorem universalLeaf_embedding (H : Ordered3Graph Nat) :
    ∃ f : H.Embedding blockGraph, ∀ x, IsLeaf blockGraph (f x) :=
  ⟨⟨universalLeaf H,universalLeaf_mono H,by
    intro x y z hxy hyz; exact universalLeaf_edges H x y z hxy hyz⟩,universalLeaf_role H⟩

/-- A first-bit singleton key gives an exact meet whenever
two members of its prefix class disagree on that bit. -/
theorem meet_at_one_event (n : Nat) (e : OneEvent (n+3)) (a b : Active (n+3))
    (ha : InClass (oldClass (n+3)) (n+4) (oneFeature (n+3)) e.val a)
    (hb : InClass (oldClass (n+3)) (n+4) (oneFeature (n+3)) e.val b)
    (hbit : oneFeature (n+3) a e.val.atBit ≠ oneFeature (n+3) b e.val.atBit) :
    blockGraph.oneMeetLevel (leafVertex a.val) (leafVertex b.val) = vertex ⟨n,.one e⟩ := by
  have hbefore := same_class_before (oldClass (n+3)) (n+4) (oneFeature (n+3)) keyCode
    (fun _ _ h => keyCode_bit_lt h) e.val e.property a b ha hb
  have ht := (block_one_types n (.one e) a b
    (split_one_before_active n e a).le (split_one_before_active n e b).le).mpr
      ((partialOne_at_split n e a b).mpr hbefore)
  apply one_first_difference _ _ _ _ (le_min (split_one_before_active n e a).le
    (split_one_before_active n e b).le) ht
  intro h
  have he := h (a := 0) (b := vertex ⟨n,.one e⟩)
    (by have h := vertex_ge_three ⟨n,.one e⟩; omega) (Nat.lt_succ_self _)
  have hpos := (one_edge_iff n e a).symm.trans (he.trans (one_edge_iff n e b))
  have hh : (oneFeature (n+3) a e.val.atBit = true) ↔
      (oneFeature (n+3) b e.val.atBit = true) :=
    ⟨fun h => (hpos.mp ⟨ha,h⟩).2,fun h => (hpos.mpr ⟨hb,h⟩).2⟩
  exact hbit ((FlipPartitions.bool_eq_iff _ _).mpr hh)

noncomputable def zigzagKey : OneEvent 3 :=
  ⟨designatedOneKey 3 (zeroTable 3),designatedOne_present 3 (by decide) _ (zero_permitted 3)⟩

def zigzagA : Label := ⟨4,zeroTable 4,by decide,zero_permitted 4⟩

def zigzagBTable : Table 4 :=
  append 3 (zeroTable 3) (fun i => i.val == 0)

def zigzagB : Label :=
  ⟨5,append 4 zigzagBTable (fun _ => false),by decide,
    permitted_append 4 (by decide) _ (permitted_append 3 (by decide) _ (zero_permitted 3) _) _⟩

def zigzagC : Label := ⟨6,zeroTable 6,by decide,zero_permitted 6⟩

theorem zero_columnBit (n j i : Nat) :
    columnBit n (zeroTable n) j i = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : j = n
    · subst j
      by_cases hi : i < n <;> simp [columnBit,zeroTable,hi]
    · simp [columnBit,zeroTable,h,ih]

theorem zigzag : MarkerOrientation.HasZigzag blockGraph := by
  let e := zigzagKey
  let a : Active 3 := ⟨zigzagA,by decide⟩
  let b : Active 3 := ⟨zigzagB,by decide⟩
  let c : Active 3 := ⟨zigzagC,by decide⟩
  let m := vertex ⟨0,.one e⟩
  have hclass (p : Active 3) : InClass (oldClass 3) 4 (oneFeature 3) e.val p := by
    refine ⟨p.val.permitted p.property,?_⟩
    intro j hj
    have h : j.val < 0 := hj
    omega
  have ha : oneFeature 3 a e.val.atBit = false := by
    change endBits 3 zigzagA ⟨0,by decide⟩ = false
    rw [endBits_column 3 zigzagA (by decide) ⟨0,by decide⟩]
    exact zero_columnBit 4 3 0
  have hc : oneFeature 3 c e.val.atBit = false := by
    change endBits 3 zigzagC ⟨0,by decide⟩ = false
    rw [endBits_column 3 zigzagC (by decide) ⟨0,by decide⟩]
    exact zero_columnBit 6 3 0
  have hb : oneFeature 3 b e.val.atBit = true := by
    change endBits 3 zigzagB ⟨0,by decide⟩ = true
    rw [endBits_column 3 zigzagB (by decide) ⟨0,by decide⟩]
    rfl
  have hab : blockGraph.oneMeetLevel (leafVertex a.val) (leafVertex b.val) = m :=
    meet_at_one_event 0 e a b (hclass a) (hclass b) (by rw [ha,hb]; decide)
  have hbc : blockGraph.oneMeetLevel (leafVertex b.val) (leafVertex c.val) = m :=
    meet_at_one_event 0 e b c (hclass b) (hclass c) (by rw [hb,hc]; decide)
  have hbefore := same_class_before (oldClass 3) 4 (oneFeature 3) keyCode
    (fun _ _ h => keyCode_bit_lt h) e.val e.property a c (hclass a) (hclass c)
  have htype := (block_one_types 0 (.one e) a c (split_one_before_active 0 e a).le
    (split_one_before_active 0 e c).le).mpr ((partialOne_at_split 0 e a c).mpr hbefore)
  have hsig := (physical_one_iff 0 (.one e) a c).mpr ((partialOne_at_split 0 e a c).mpr hbefore)
  have hnotA : ¬ Positive (oldClass 3) 4 (oneFeature 3) e.val a :=
    fun h => Bool.false_ne_true (ha.symm.trans h.2)
  have hnotC : ¬ Positive (oldClass 3) 4 (oneFeature 3) e.val c :=
    fun h => Bool.false_ne_true (hc.symm.trans h.2)
  have hsig' := (ScheduleSignatures.one_succ blockGraph m _ _).mpr
    ⟨hsig,fun _ => (one_edge_iff 0 e a).trans
      ((iff_of_false hnotA hnotC).trans (one_edge_iff 0 e c).symm)⟩
  have hac := ((blockSchedule.correct (m+1) (by have h := vertex_ge_three ⟨0,.one e⟩; omega)).1
    _ _ (split_one_before_active 0 e a) (split_one_before_active 0 e c)
    (leaf_role _) (leaf_role _)).mp hsig'
  have hgt := (oneAgreement_iff_le_meet blockGraph (m+1) _ _
    (le_min (split_one_before_active 0 e a) (split_one_before_active 0 e c))).mp hac
  exact ⟨leafVertex a.val,leafVertex b.val,leafVertex c.val,m,
    (leafVertex_lt_iff _ _).mpr (Or.inl (by decide)),
    (leafVertex_lt_iff _ _).mpr (Or.inl (by decide)),
    leaf_role _,leaf_role _,leaf_role _,hab,hbc,hgt⟩

end BlockLabels
end ThreeUniformDiaries.DenseMatrix
