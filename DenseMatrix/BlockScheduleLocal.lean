import DenseMatrix.BlockPhysicalCuts

/-!
# The concrete block schedule: deletion, coherence, witnesses

At a coding event the physical partitions are the complete end
classes. At a split event the two nonempty sides agree precisely
on the earlier tests. Each statement concerns the actual graph,
not an assumed schedule.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority BinaryRefinement

namespace BlockLabels

theorem every_leaf_event (i : Nat) (hi : IsLeaf blockGraph i) :
    ∃ n, ∃ t : Terminal (n+3), i = vertex ⟨n,.leaf t⟩ := by
  have hr := ((blockTable.leaf_iff i).mp hi).2
  have he := vertex_eventAt i hi.1
  rcases hat : eventAt i with ⟨n,e⟩
  rw [hat] at he
  change eventRole (eventAt i).2 = .leaf at hr
  rw [hat] at hr
  cases e with
  | leaf t => exact ⟨n,t,he.symm⟩
  | one e => cases hr
  | pair e => cases hr

def codingLabel (n : Nat) (t : Terminal (n+3)) : Label :=
  terminalAsLabel ⟨n,t⟩

theorem codingVertex (n : Nat) (t : Terminal (n+3)) :
    leafVertex (codingLabel n t) = vertex ⟨n,.leaf t⟩ :=
  congrArg vertex (leafEvent_eq ⟨n,t⟩)

theorem block_leaf_isolated (i x : Nat) (hi : IsLeaf blockGraph i)
    (hx : IsLeaf blockGraph x) (hix : i < x) :
    ¬ ScheduleSignatures.one blockGraph i i x := by
  obtain ⟨n,t,rfl⟩ := every_leaf_event i hi
  obtain ⟨a,rfl⟩ := every_leaf_label x hx
  let s := codingLabel n t
  have hs : leafVertex s = vertex ⟨n,.leaf t⟩ := codingVertex n t
  let p : Active (n+3) := ⟨s,show n+3 ≤ s.length from le_refl (n+3)⟩
  let q : Active (n+3) := ⟨a,active_at_cut n (.leaf t) a hix.le⟩
  intro h
  have hsig : ScheduleSignatures.one blockGraph (vertex ⟨n,.leaf t⟩)
      (leafVertex p.val) (leafVertex q.val) := by
    change ScheduleSignatures.one blockGraph (vertex ⟨n,.leaf t⟩) (leafVertex s) (leafVertex a)
    rw [hs]
    exact h
  have hend := (partialOne_at_leaf n t p q).mp ((physical_one_iff n (.leaf t) p q).mp hsig)
  have he := endClass_terminal_unique (n+3) p q rfl hend
  have hsa : s = a := congrArg Subtype.val he
  have hv := congrArg leafVertex hsa
  rw [hs] at hv
  exact (ne_of_lt hix) hv

theorem block_leaf_columns (i x y : Nat) (hi : IsLeaf blockGraph i)
    (hx : IsLeaf blockGraph x) (hy : IsLeaf blockGraph y)
    (hix : i < x) (hiy : i < y)
    (h : ScheduleSignatures.one blockGraph i x y) :
    ScheduleSignatures.pair blockGraph i i x i y := by
  obtain ⟨n,t,rfl⟩ := every_leaf_event i hi
  obtain ⟨a,rfl⟩ := every_leaf_label x hx
  obtain ⟨b,rfl⟩ := every_leaf_label y hy
  let s := codingLabel n t
  have hs : leafVertex s = vertex ⟨n,.leaf t⟩ := codingVertex n t
  have hsa : Earlier s a := (leafVertex_lt_iff s a).mp (hs.trans_lt hix)
  have hsb : Earlier s b := (leafVertex_lt_iff s b).mp (hs.trans_lt hiy)
  let p : Active (n+3) := ⟨s,show n+3 ≤ s.length from le_refl (n+3)⟩
  let q : Active (n+3) := ⟨a,active_at_cut n (.leaf t) a hix.le⟩
  let r : Active (n+3) := ⟨b,active_at_cut n (.leaf t) b hiy.le⟩
  have hend := (partialOne_at_leaf n t q r).mp ((physical_one_iff n (.leaf t) q r).mp h)
  have he := endPair_leaf_columns (n+3) (by omega) p rfl q r hsa hsb hend
  have hsig := (physical_pair_iff n (.leaf t) ⟨p,q,hsa⟩ ⟨p,r,hsb⟩).mpr
    ((partialPair_at_leaf n t ⟨p,q,hsa⟩ ⟨p,r,hsb⟩).mpr he)
  change ScheduleSignatures.pair blockGraph (vertex ⟨n,.leaf t⟩)
    (leafVertex s) (leafVertex a) (leafVertex s) (leafVertex b) at hsig
  rw [hs] at hsig
  exact hsig

theorem block_leaf_bits (i x y z w : Nat) (hi : IsLeaf blockGraph i)
    (hix : i < x) (hiz : i < z) (hxy : x < y) (hzw : z < w)
    (hx : IsLeaf blockGraph x) (hy : IsLeaf blockGraph y)
    (hz : IsLeaf blockGraph z) (hw : IsLeaf blockGraph w)
    (h : ScheduleSignatures.pair blockGraph i x y z w) :
    blockGraph.edge i x y ↔ blockGraph.edge i z w := by
  obtain ⟨n,t,rfl⟩ := every_leaf_event i hi
  obtain ⟨a,rfl⟩ := every_leaf_label x hx
  obtain ⟨b,rfl⟩ := every_leaf_label y hy
  obtain ⟨c,rfl⟩ := every_leaf_label z hz
  obtain ⟨d,rfl⟩ := every_leaf_label w hw
  let s := codingLabel n t
  have hs : leafVertex s = vertex ⟨n,.leaf t⟩ := codingVertex n t
  have hab := (leafVertex_lt_iff a b).mp hxy
  have hcd := (leafVertex_lt_iff c d).mp hzw
  have hsa := (leafVertex_lt_iff s a).mp (hs.trans_lt hix)
  have hsc := (leafVertex_lt_iff s c).mp (hs.trans_lt hiz)
  let p := activePairOf (n+3) a b (active_at_cut n (.leaf t) a hix.le) hab
  let q := activePairOf (n+3) c d (active_at_cut n (.leaf t) c hiz.le) hcd
  have hend := (partialPair_at_leaf n t p q).mp ((physical_pair_iff n (.leaf t) p q).mp h)
  have he := endPair_leaf_bits (n+3) (by omega) s rfl p q hend
  change normalEdge s a b = normalEdge s c d at he
  rw [← hs,leaf_edge_iff s a b hsa hab,leaf_edge_iff s c d hsc hcd,he]

theorem partialOne_at_split (n : Nat) (e : OneEvent (n+3)) (a b : Active (n+3)) :
    partialOne n (.one e) a b ↔
      Before (oldClass (n+3)) (n+4) (oneFeature (n+3)) keyCode (keyCode e.val) a b := by
  constructor
  · rintro ⟨h,hp⟩
    refine ⟨h,?_⟩
    intro k hk hlt
    exact hp ⟨k,hk⟩ (by
      change pairCap (n+3)+keyCode k < pairCap (n+3)+keyCode e.val
      omega)
  · rintro ⟨h,hp⟩
    refine ⟨h,?_⟩
    intro k hk
    change pairCap (n+3)+keyCode k.val < pairCap (n+3)+keyCode e.val at hk
    exact hp k.val k.property (by omega)

theorem partialPair_at_split (n : Nat) (e : PairEvent (n+3)) (p q : ActivePair (n+3)) :
    partialPair n (.pair e) p q ↔
      Before (oldPair (n+3)) (pairWidth (n+3)) (pairFeature (n+3))
        keyCode (keyCode e.val) p q := by
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨h,fun k hk hlt => hp ⟨k,hk⟩ hlt⟩
  · rintro ⟨h,hp⟩
    exact ⟨h,fun k hk => hp k.val k.property hk⟩

theorem block_one_positive (i x y : Nat) (hi : IsOneSplit blockGraph i)
    (hx : IsLeaf blockGraph x) (hy : IsLeaf blockGraph y)
    (he : blockGraph.edge 0 i x) (hf : blockGraph.edge 0 i y) :
    ScheduleSignatures.one blockGraph i x y := by
  have hix := (blockTable.ordered 0 i x he).2
  have hiy := (blockTable.ordered 0 i y hf).2
  obtain ⟨n,k,rfl⟩ := every_one_event i hi
  obtain ⟨a,rfl⟩ := every_leaf_label x hx
  obtain ⟨b,rfl⟩ := every_leaf_label y hy
  let p : Active (n+3) := ⟨a,active_at_cut n (.one k) a hix.le⟩
  let q : Active (n+3) := ⟨b,active_at_cut n (.one k) b hiy.le⟩
  have hp := (one_edge_iff n k p).mp he
  have hq := (one_edge_iff n k q).mp hf
  exact (physical_one_iff n (.one k) p q).mpr
    ((partialOne_at_split n k p q).mpr
      (positive_before (oldClass (n+3)) (n+4) (oneFeature (n+3)) keyCode
        (fun _ _ h => keyCode_bit_lt h) k.val k.property p q hp hq))

theorem block_pair_positive (i x y z w : Nat) (hi : IsTwoSplit blockGraph i)
    (hxy : x < y) (hzw : z < w)
    (hx : IsLeaf blockGraph x) (hy : IsLeaf blockGraph y)
    (hz : IsLeaf blockGraph z) (hw : IsLeaf blockGraph w)
    (he : blockGraph.edge i x y) (hf : blockGraph.edge i z w) :
    ScheduleSignatures.pair blockGraph i x y z w := by
  have hix := (blockTable.ordered i x y he).1
  have hiz := (blockTable.ordered i z w hf).1
  obtain ⟨n,k,rfl⟩ := every_pair_event i hi
  obtain ⟨a,rfl⟩ := every_leaf_label x hx
  obtain ⟨b,rfl⟩ := every_leaf_label y hy
  obtain ⟨c,rfl⟩ := every_leaf_label z hz
  obtain ⟨d,rfl⟩ := every_leaf_label w hw
  let p := activePairOf (n+3) a b (active_at_cut n (.pair k) a hix.le) ((leafVertex_lt_iff a b).mp hxy)
  let q := activePairOf (n+3) c d (active_at_cut n (.pair k) c hiz.le) ((leafVertex_lt_iff c d).mp hzw)
  have hp := (pair_edge_iff n k p).mp he
  have hq := (pair_edge_iff n k q).mp hf
  exact (physical_pair_iff n (.pair k) p q).mpr
    ((partialPair_at_split n k p q).mpr
      (positive_before (oldPair (n+3)) (pairWidth (n+3)) (pairFeature (n+3)) keyCode
        (fun _ _ h => keyCode_bit_lt h) k.val k.property p q hp hq))

theorem block_one_witness (i : Nat) (hi : IsOneSplit blockGraph i) :
    ∃ x y, IsLeaf blockGraph x ∧ IsLeaf blockGraph y ∧ i < x ∧ i < y ∧
      ScheduleSignatures.one blockGraph i x y ∧
      ¬ (blockGraph.edge 0 i x ↔ blockGraph.edge 0 i y) := by
  obtain ⟨n,k,rfl⟩ := every_one_event i hi
  obtain ⟨a,b,hs,ha,hb⟩ := witness_before (oldClass (n+3)) (n+4) (oneFeature (n+3))
    keyCode (fun _ _ h => keyCode_bit_lt h) k.val k.property
  refine ⟨leafVertex a.val,leafVertex b.val,leaf_role a.val,leaf_role b.val,
    split_one_before_active n k a,split_one_before_active n k b,
    (physical_one_iff n (.one k) a b).mpr ((partialOne_at_split n k a b).mpr hs),?_⟩
  intro he
  exact ha ((one_edge_iff n k a).mp (he.mpr ((one_edge_iff n k b).mpr hb)))

theorem block_pair_witness (i : Nat) (hi : IsTwoSplit blockGraph i) :
    ∃ x y z w, x < y ∧ z < w ∧ IsLeaf blockGraph x ∧ IsLeaf blockGraph y ∧
      IsLeaf blockGraph z ∧ IsLeaf blockGraph w ∧ i < x ∧ i < z ∧
      ScheduleSignatures.pair blockGraph i x y z w ∧
      ¬ (blockGraph.edge i x y ↔ blockGraph.edge i z w) := by
  obtain ⟨n,k,rfl⟩ := every_pair_event i hi
  obtain ⟨p,q,hs,hp,hq⟩ := witness_before (oldPair (n+3)) (pairWidth (n+3)) (pairFeature (n+3))
    keyCode (fun _ _ h => keyCode_bit_lt h) k.val k.property
  refine ⟨leafVertex p.left.val,leafVertex p.right.val,leafVertex q.left.val,leafVertex q.right.val,
    (leafVertex_lt_iff _ _).mpr p.ordered,(leafVertex_lt_iff _ _).mpr q.ordered,
    leaf_role _,leaf_role _,leaf_role _,leaf_role _,
    split_pair_before_active n k p.left,split_pair_before_active n k q.left,
    (physical_pair_iff n (.pair k) p q).mpr ((partialPair_at_split n k p q).mpr hs),?_⟩
  intro he
  exact hp ((pair_edge_iff n k p).mp (he.mpr ((pair_edge_iff n k q).mpr hq)))

end BlockLabels
end ThreeUniformDiaries.DenseMatrix
