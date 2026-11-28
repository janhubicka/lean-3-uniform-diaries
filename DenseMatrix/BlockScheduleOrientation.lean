import DenseMatrix.BlockScheduleLocal

/-!
# Lexicographic orientation and the assembled universal diary

The arbitrary order of coding within a length is harmless.
The two sides of a singleton split are determined by their
first differing end-column bit, and the terminal flag handles
the case where one of the labels ends in this block.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority BinaryRefinement

namespace BlockLabels

theorem columnLex_at_first {n : Nat} (c d : Fin n → Bool) (j : Fin n)
    (hprev : ∀ i : Fin n, i < j → c i = d i) (hne : c j ≠ d j) :
    ColumnLex c d ↔ d j = true := by
  constructor
  · rintro ⟨i,hc,hd,he⟩
    have hij : i = j := by
      rcases lt_trichotomy i j with h | h | h
      · have hh := hprev i h
        rw [hc,hd] at hh
        contradiction
      · exact h
      · exact (hne (he j h)).elim
    rw [← hij]
    exact hd
  · intro hd
    have hc : c j = false := by
      cases he : c j
      · rfl
      · exact (hne (he.trans hd.symm)).elim
    exact ⟨j,hc,hd,hprev⟩

theorem endBits_lex (n : Nat) (a b : Active n) (hab : Earlier a.val b.val)
    (hold : oldClass n a = oldClass n b) (j : Fin (n+1))
    (hprev : ∀ i : Fin (n+1), i < j → endBits n a.val i = endBits n b.val i)
    (hne : endBits n a.val j ≠ endBits n b.val j) :
    a.val.lex b.val ↔ endBits n b.val j = true := by
  by_cases ha : a.val.length = n
  · have hb : b.val.length ≠ n := by
      intro hb
      have h1 := congrFun (endBits_terminal n a.val ha) j
      have h2 := congrFun (endBits_terminal n b.val hb) j
      exact hne (h1.trans h2.symm)
    have hblt : n < b.val.length := lt_of_le_of_ne b.property (Ne.symm hb)
    have hlex : a.val.lex b.val := by
      have hle : a.val.length ≤ b.val.length := hab.length_le
      have he : a.val.data = b.val.truncate a.val.length hle := by
        rcases a with ⟨⟨l,s,hl,hp⟩,hactive⟩
        change l = n at ha
        subst l
        change restrictTable n n hactive s = b.val.truncate n b.property at hold
        rw [prefix_self] at hold
        exact hold
      unfold Label.lex
      rw [dif_pos hle]
      exact Or.inr ⟨he,ha.trans_lt hblt⟩
    have hzero : endBits n a.val j = false := congrFun (endBits_terminal n a.val ha) j
    have ht : endBits n b.val j = true := by
      cases he : endBits n b.val j
      · exact (hne (hzero.trans he.symm)).elim
      · rfl
    exact iff_of_true hlex ht
  · have hal : n < a.val.length := lt_of_le_of_ne a.property (Ne.symm ha)
    have hbl := hal.trans_le hab.length_le
    have hj : j.val < n := by
      by_contra hn
      have hje : j = ⟨n,Nat.lt_succ_self n⟩ := Fin.ext (show j.val = n from by have hh := j.isLt; omega)
      rw [hje,endBits_flag,endBits_flag,if_neg ha,if_neg (ne_of_gt hbl)] at hne
      exact hne rfl
    let k : Fin n := ⟨j.val,hj⟩
    let c : Fin n → Bool := fun i => columnBit a.val.length a.val.data n i.val
    let d : Fin n → Bool := fun i => columnBit b.val.length b.val.data n i.val
    have hc : endBits n a.val j = c k := endBits_column n a.val hal k
    have hd : endBits n b.val j = d k := endBits_column n b.val hbl k
    have hdiff : c k ≠ d k := fun h => hne (hc.trans (h.trans hd.symm))
    have hcd : c ≠ d := fun h => hdiff (congrFun h k)
    have hp : ∀ i : Fin n, i < k → c i = d i := by
      intro i hi
      have hh := hprev ⟨i.val,by have h := i.isLt; omega⟩ (show i.val < j.val from hi)
      exact (endBits_column n a.val hal i).symm.trans (hh.trans (endBits_column n b.val hbl i))
    have hpa := next_prefix_column a.val n hal
    have hpb := next_prefix_column b.val n hbl
    have he : a.val.truncate (n+1) hal ≠ b.val.truncate (n+1) hbl := by
      intro he
      rw [hpa,hpb] at he
      exact hcd (congrArg (fun t : Table (n+1) => t.2) he)
    have hlex := labelLex_of_distinct_cut a.val b.val (n+1) hal hbl he
    rw [hpa,hpb] at hlex
    have htab : a.val.truncate n a.property = b.val.truncate n b.property := hold
    change (a.val.lex b.val ↔ tableLex (n+1)
      (append n (a.val.truncate n a.property) c)
      (append n (b.val.truncate n b.property) d)) at hlex
    rw [tableLex_append,htab] at hlex
    have hir := tableLex_irrefl n (b.val.truncate n b.property)
    have hlex' : a.val.lex b.val ↔ ColumnLex c d := by
      simpa only [hir,false_or,true_and,eq_self_iff_true] using hlex
    exact hlex'.trans ((columnLex_at_first c d k hp hdiff).trans
      (by rw [hd]))

theorem block_orientation (i x y : Nat) (hi : IsOneSplit blockGraph i)
    (hx : IsLeaf blockGraph x) (hy : IsLeaf blockGraph y)
    (hix : i < x) (hxy : x < y)
    (h : ScheduleSignatures.one blockGraph i x y)
    (hne : ¬ (blockGraph.edge 0 i x ↔ blockGraph.edge 0 i y)) :
    blockGraph.edge 1 x y ↔ blockGraph.edge 0 i y := by
  obtain ⟨n,e,rfl⟩ := every_one_event i hi
  obtain ⟨a,rfl⟩ := every_leaf_label x hx
  obtain ⟨b,rfl⟩ := every_leaf_label y hy
  let p : Active (n+3) := ⟨a,active_at_cut n (.one e) a hix.le⟩
  let q : Active (n+3) := ⟨b,active_at_cut n (.one e) b (hix.trans hxy).le⟩
  have hold := (partialOne_at_split n e p q).mp ((physical_one_iff n (.one e) p q).mp h)
  have hd : ¬ (Positive (oldClass (n+3)) (n+4) (oneFeature (n+3)) e.val p ↔
      Positive (oldClass (n+3)) (n+4) (oneFeature (n+3)) e.val q) := by
    intro he
    exact hne ((one_edge_iff n e p).trans (he.trans (one_edge_iff n e q).symm))
  have hh := disagree_at_cut (oldClass (n+3)) (n+4) (oneFeature (n+3)) keyCode
    (fun _ _ h => keyCode_bit_lt h) e.val p q hold hd
  have hab := (leafVertex_lt_iff a b).mp hxy
  have hl := endBits_lex (n+3) p q hab hold.1 e.val.atBit hh.1 hh.2.2
  exact (marker_edge_iff a b hab).trans
    (hl.trans (hh.2.1.symm.trans (one_edge_iff n e q).symm))

/-- The actual infinite graph has every required schedule field.
The verified schedule construction theorem now gives V/E/S. -/
theorem block_conditions : ScheduleSignatures.Conditions blockGraph where
  coordinates := block_coordinates
  leaf_isolated := block_leaf_isolated
  leaf_columns := block_leaf_columns
  leaf_bits := block_leaf_bits
  one_positive := block_one_positive
  one_witness := block_one_witness
  pair_positive := block_pair_positive
  pair_witness := block_pair_witness
  orientation := block_orientation

noncomputable def blockSchedule : PartitionSchedule blockGraph :=
  ScheduleSignatures.schedule blockGraph blockTable.role_valid blockTable.ordered
    blockTable.permitted blockTable.complement block_conditions

theorem blockDiary : RoleDiary blockGraph := blockSchedule.roleDiary

theorem block_one_types (n : Nat) (e : Event (n+3)) (a b : Active (n+3))
    (ha : vertex ⟨n,e⟩ ≤ leafVertex a.val) (hb : vertex ⟨n,e⟩ ≤ leafVertex b.val) :
    blockGraph.SameOneTypeBelow (vertex ⟨n,e⟩) (leafVertex a.val) (leafVertex b.val) ↔
      partialOne n e a b :=
  ((blockSchedule.correct (vertex ⟨n,e⟩) (vertex_ge_three _)).1 _ _ ha hb
    (leaf_role _) (leaf_role _)).symm.trans (physical_one_iff n e a b)

theorem block_pair_types (n : Nat) (e : Event (n+3)) (p q : ActivePair (n+3))
    (hp : vertex ⟨n,e⟩ ≤ leafVertex p.left.val)
    (hq : vertex ⟨n,e⟩ ≤ leafVertex q.left.val) :
    blockGraph.SameTwoTypeBelow (vertex ⟨n,e⟩)
      (leafVertex p.left.val) (leafVertex p.right.val)
      (leafVertex q.left.val) (leafVertex q.right.val) ↔ partialPair n e p q :=
  ((blockSchedule.correct (vertex ⟨n,e⟩) (vertex_ge_three _)).2 _ _ _ _ hp hq
    ((leafVertex_lt_iff _ _).mpr p.ordered) ((leafVertex_lt_iff _ _).mpr q.ordered)
    (leaf_role _) (leaf_role _) (leaf_role _) (leaf_role _)).symm.trans
    (physical_pair_iff n e p q)

end BlockLabels
end ThreeUniformDiaries.DenseMatrix
