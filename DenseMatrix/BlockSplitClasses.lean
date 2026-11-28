import DenseMatrix.BlockScheduleOrientation
import DenseMatrix.AbsorptionLabels

/-! At a real split vertex, the affected class is its actual
prefix-key class. This is a consequence of the exact physical
cut classification and existence of both sides, not an
extra assumption on the target diary. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority BinaryRefinement AbsorptionLabels
namespace BlockLabels

theorem oneClass_at_event (n : Nat) (e : OneEvent (n+3)) (a : Active (n+3)) :
    inOneClass blockGraph (vertex ⟨n,.one e⟩) (leafVertex a.val) ↔
      InClass (oldClass (n+3)) (n+4) (oneFeature (n+3)) e.val a := by
  constructor
  · rintro ⟨x,hx,he,hs⟩
    have hix := (blockTable.ordered 0 (vertex ⟨n,.one e⟩) x he).2
    obtain ⟨b,rfl⟩ := every_leaf_label x hx
    let q : Active (n+3) := ⟨b,active_at_cut n (.one e) b hix.le⟩
    have hp := (one_edge_iff n e q).mp he
    have hbefore := (partialOne_at_split n e a q).mp
      ((block_one_types n (.one e) a q (split_one_before_active n e a).le hix.le).mp hs)
    have hprefix := before_prefix (oldClass (n+3)) (n+4) (oneFeature (n+3))
      keyCode (fun _ _ h => keyCode_bit_lt h) e.val a q hbefore
    exact ⟨hbefore.1.trans hp.1.1,fun j hj => (hprefix j hj).trans (hp.1.2 j hj)⟩
  · intro ha
    obtain ⟨_,_,⟨b,hb,hbit⟩⟩ := e.property
    have hp : Positive (oldClass (n+3)) (n+4) (oneFeature (n+3)) e.val b := ⟨hb,hbit⟩
    have hbefore := same_class_before (oldClass (n+3)) (n+4) (oneFeature (n+3))
      keyCode (fun _ _ h => keyCode_bit_lt h) e.val e.property a b ha hb
    exact ⟨leafVertex b.val,leaf_role _,(one_edge_iff n e b).mpr hp,
      (block_one_types n (.one e) a b (split_one_before_active n e a).le
        (split_one_before_active n e b).le).mpr ((partialOne_at_split n e a b).mpr hbefore)⟩

theorem pairClass_at_event (n : Nat) (e : PairEvent (n+3)) (p : ActivePair (n+3)) :
    inPairClass blockGraph (vertex ⟨n,.pair e⟩)
      (leafVertex p.left.val) (leafVertex p.right.val) ↔
      InClass (oldPair (n+3)) (pairWidth (n+3)) (pairFeature (n+3)) e.val p := by
  constructor
  · rintro ⟨x,y,hxy,hx,hy,he,hs⟩
    have hix := (blockTable.ordered (vertex ⟨n,.pair e⟩) x y he).1
    obtain ⟨a,rfl⟩ := every_leaf_label x hx
    obtain ⟨b,rfl⟩ := every_leaf_label y hy
    let q := activePairOf (n+3) a b (active_at_cut n (.pair e) a hix.le)
      ((leafVertex_lt_iff a b).mp hxy)
    have hp := (pair_edge_iff n e q).mp he
    have hbefore := (partialPair_at_split n e p q).mp
      ((block_pair_types n (.pair e) p q (split_pair_before_active n e p.left).le hix.le).mp hs)
    have hprefix := before_prefix (oldPair (n+3)) (pairWidth (n+3)) (pairFeature (n+3))
      keyCode (fun _ _ h => keyCode_bit_lt h) e.val p q hbefore
    exact ⟨hbefore.1.trans hp.1.1,fun j hj => (hprefix j hj).trans (hp.1.2 j hj)⟩
  · intro hp
    obtain ⟨_,_,⟨q,hq,hbit⟩⟩ := e.property
    have hpos : Positive (oldPair (n+3)) (pairWidth (n+3)) (pairFeature (n+3)) e.val q := ⟨hq,hbit⟩
    have hbefore := same_class_before (oldPair (n+3)) (pairWidth (n+3)) (pairFeature (n+3))
      keyCode (fun _ _ h => keyCode_bit_lt h) e.val e.property p q hp hq
    exact ⟨leafVertex q.left.val,leafVertex q.right.val,(leafVertex_lt_iff _ _).mpr q.ordered,
      leaf_role _,leaf_role _,(pair_edge_iff n e q).mpr hpos,
      (block_pair_types n (.pair e) p q (split_pair_before_active n e p.left).le
        (split_pair_before_active n e q.left).le).mpr ((partialPair_at_split n e p q).mpr hbefore)⟩

theorem oneClass_at_designated (n : Nat) (e : OneEvent (n+3)) (a : Active (n+3))
    (hzero : e.val.atBit.val = 0) :
    inOneClass blockGraph (vertex ⟨n,.one e⟩) (leafVertex a.val) ↔
      oldClass (n+3) a = e.val.cls := by
  rw [oneClass_at_event]
  exact ⟨fun h => h.1,fun h => ⟨h,fun j hj => by
    have hh : j.val < e.val.atBit.val := hj
    omega⟩⟩

theorem pairClass_at_designated (n : Nat) (e : PairEvent (n+3)) (p : ActivePair (n+3))
    (hkey : e.val = designatedKey (n+3) e.val.cls) :
    inPairClass blockGraph (vertex ⟨n,.pair e⟩)
      (leafVertex p.left.val) (leafVertex p.right.val) ↔ oldPair (n+3) p = e.val.cls := by
  have hzero : e.val.atBit.val = 0 := by rw [hkey]; rfl
  rw [pairClass_at_event]
  exact ⟨fun h => h.1,fun h => ⟨h,fun j hj => by
    have hh : j.val < e.val.atBit.val := hj
    omega⟩⟩

end BlockLabels
end ThreeUniformDiaries.DenseMatrix
