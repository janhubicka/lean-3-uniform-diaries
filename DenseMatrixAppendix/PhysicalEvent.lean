import DenseMatrix.BlockScheduleOrientation
import DenseMatrix.BlockScheduleLocal
import DenseMatrix.DiaryTransitions
import DenseMatrix.DesignatedSplits

/-!
# Physical block geometry at arbitrary label lengths

The original block proof indexes events by k+3. Here we expose
the same geometry at a variable length m >= 3, without mixing
physical vertex indices with label lengths. The generic meet
lemmas are independent of the history projection and reusable.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority BlockLabels BinaryRefinement

namespace PhysicalEvent

def atLength (m : Nat) (hm : 3 ≤ m) (e : Event m) : AllEvents :=
  ⟨m-3,(show m = (m-3)+3 by omega) ▸ e⟩

theorem atLength_grade (m : Nat) (hm : 3 ≤ m) (e : Event m) :
    (atLength m hm e).1 + 3 = m := by
  change m-3+3 = m
  omega

@[simp] theorem atLength_add (k : Nat) (e : Event (k+3)) :
    atLength (k+3) (by omega) e = ⟨k,e⟩ := by
  have aux (j : Nat) (h : k+3 = j+3) : (⟨j,h ▸ e⟩ : AllEvents) = ⟨k,e⟩ := by
    have he : j = k := by omega
    subst j
    rfl
  exact aux (k+3-3) (by omega)

noncomputable def oneVertex (m : Nat) (hm : 3 ≤ m) (e : OneEvent m) : Nat :=
  vertex (atLength m hm (.one e))

noncomputable def pairVertex (m : Nat) (hm : 3 ≤ m) (e : PairEvent m) : Nat :=
  vertex (atLength m hm (.pair e))

theorem one_role_at (m : Nat) (hm : 3 ≤ m) (e : OneEvent m) :
    IsOneSplit blockGraph (oneVertex m hm e) := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+3 := ⟨m-3,by omega⟩
  simpa [oneVertex] using one_role k e

theorem pair_role_at (m : Nat) (hm : 3 ≤ m) (e : PairEvent m) :
    IsTwoSplit blockGraph (pairVertex m hm e) := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+3 := ⟨m-3,by omega⟩
  simpa [pairVertex] using pair_role k e

theorem one_edge_at (m : Nat) (hm : 3 ≤ m) (e : OneEvent m) (a : Active m) :
    blockGraph.edge 0 (oneVertex m hm e) (leafVertex a.val) ↔
      Positive (oldClass m) (m+1) (oneFeature m) e.val a := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+3 := ⟨m-3,by omega⟩
  simpa [oneVertex] using one_edge_iff k e a

theorem pair_edge_at (m : Nat) (hm : 3 ≤ m) (e : PairEvent m) (p : ActivePair m) :
    blockGraph.edge (pairVertex m hm e) (leafVertex p.left.val) (leafVertex p.right.val) ↔
      Positive (oldPair m) (pairWidth m) (pairFeature m) e.val p := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+3 := ⟨m-3,by omega⟩
  simpa [pairVertex] using pair_edge_iff k e p

/-- Two members of the same designated singleton class with
opposite incidence bits first separate at this exact vertex. -/
theorem one_meet_at (m : Nat) (hm : 3 ≤ m) (e : OneEvent m) (a b : Active m)
    (hzero : e.val.atBit.val = 0)
    (ha : oldClass m a = e.val.cls) (hb : oldClass m b = e.val.cls)
    (hd : ¬ (Positive (oldClass m) (m+1) (oneFeature m) e.val a ↔
      Positive (oldClass m) (m+1) (oneFeature m) e.val b)) :
    blockGraph.oneMeetLevel (leafVertex a.val) (leafVertex b.val) = oneVertex m hm e := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+3 := ⟨m-3,by omega⟩
  have ha' : InClass (oldClass (k+3)) (k+4) (oneFeature (k+3)) e.val a :=
    ⟨ha,fun j hj => by have h : j.val < e.val.atBit.val := hj; omega⟩
  have hb' : InClass (oldClass (k+3)) (k+4) (oneFeature (k+3)) e.val b :=
    ⟨hb,fun j hj => by have h : j.val < e.val.atBit.val := hj; omega⟩
  have hbefore := same_class_before (oldClass (k+3)) (k+4) (oneFeature (k+3)) keyCode
    (fun _ _ h => keyCode_bit_lt h) e.val e.property a b ha' hb'
  have ht := (block_one_types k (.one e) a b
    (split_one_before_active k e a).le (split_one_before_active k e b).le).mpr
      ((partialOne_at_split k e a b).mpr hbefore)
  have hn : ¬ blockGraph.SameOneTypeBelow (vertex ⟨k,.one e⟩+1)
      (leafVertex a.val) (leafVertex b.val) := by
    intro h
    have hh := h (a := 0) (b := vertex ⟨k,.one e⟩)
      (by have h' := vertex_ge_three ⟨k,.one e⟩; omega) (Nat.lt_succ_self _)
    exact hd ((one_edge_iff k e a).symm.trans (hh.trans (one_edge_iff k e b)))
  simpa [oneVertex] using one_first_difference blockGraph _ _ _
    (le_min (split_one_before_active k e a).le (split_one_before_active k e b).le) ht hn

theorem pair_meet_at (m : Nat) (hm : 3 ≤ m) (e : PairEvent m) (p q : ActivePair m)
    (hzero : e.val.atBit.val = 0)
    (hp : oldPair m p = e.val.cls) (hq : oldPair m q = e.val.cls)
    (hd : ¬ (Positive (oldPair m) (pairWidth m) (pairFeature m) e.val p ↔
      Positive (oldPair m) (pairWidth m) (pairFeature m) e.val q)) :
    blockGraph.twoMeetLevel (leafVertex p.left.val) (leafVertex p.right.val)
      (leafVertex q.left.val) (leafVertex q.right.val) = pairVertex m hm e := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+3 := ⟨m-3,by omega⟩
  have hp' : InClass (oldPair (k+3)) (pairWidth (k+3)) (pairFeature (k+3)) e.val p :=
    ⟨hp,fun j hj => by have h : j.val < e.val.atBit.val := hj; omega⟩
  have hq' : InClass (oldPair (k+3)) (pairWidth (k+3)) (pairFeature (k+3)) e.val q :=
    ⟨hq,fun j hj => by have h : j.val < e.val.atBit.val := hj; omega⟩
  have hbefore := same_class_before (oldPair (k+3)) (pairWidth (k+3)) (pairFeature (k+3)) keyCode
    (fun _ _ h => keyCode_bit_lt h) e.val e.property p q hp' hq'
  have ht := (block_pair_types k (.pair e) p q
    (split_pair_before_active k e p.left).le (split_pair_before_active k e q.left).le).mpr
      ((partialPair_at_split k e p q).mpr hbefore)
  have hn : ¬ blockGraph.SameTwoTypeBelow (vertex ⟨k,.pair e⟩+1)
      (leafVertex p.left.val) (leafVertex p.right.val)
      (leafVertex q.left.val) (leafVertex q.right.val) := by
    intro h
    have hh : blockGraph.edge (vertex ⟨k,.pair e⟩) (leafVertex p.left.val) (leafVertex p.right.val) ↔
        blockGraph.edge (vertex ⟨k,.pair e⟩) (leafVertex q.left.val) (leafVertex q.right.val) :=
      h.2.2 (Nat.lt_succ_self _)
    exact hd ((pair_edge_iff k e p).symm.trans (hh.trans (pair_edge_iff k e q)))
  simpa [pairVertex] using two_first_difference blockGraph _ _ _ _ _
    (le_min (split_pair_before_active k e p.left).le (split_pair_before_active k e q.left).le) ht hn

/-- Capping at an actual common terminal, not at the end of the
whole block. Equal endPair suffices, so no spectator refinement
inside this block can separate the two pairs. -/
theorem capped_meet (m : Nat) (hm : 3 ≤ m) (p q : ActivePair m)
    (hfirst : p.left = q.left) (hlen : p.left.val.length = m)
    (he : endPair m p = endPair m q) :
    blockGraph.twoMeetLevel (leafVertex p.left.val) (leafVertex p.right.val)
      (leafVertex q.left.val) (leafVertex q.right.val) = leafVertex p.left.val := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+3 := ⟨m-3,by omega⟩
  obtain ⟨j,t,ht⟩ := every_leaf_event (leafVertex p.left.val) (leaf_role _)
  have hgrade := leafEvent_grade p.left.val
  have hj : j = k := by
    have hE : leafEvent p.left.val = ⟨j,.leaf t⟩ := vertex_inj ht
    rw [hE,hlen] at hgrade
    change j+3 = k+3 at hgrade
    omega
  subst j
  have ht' : vertex ⟨k,.leaf t⟩ = leafVertex q.left.val := ht.symm.trans
    (congrArg (fun a : Active (k+3) => leafVertex a.val) hfirst)
  have hlo := (block_pair_types k (.leaf t) p q ht.symm.le ht'.le).mpr
    ((partialPair_at_leaf k t p q).mpr he)
  have hcap : vertex ⟨k,.leaf t⟩ ≤ min (leafVertex p.left.val) (leafVertex q.left.val) :=
    le_min ht.symm.le ht'.le
  have hge := (twoAgreement_iff_le_meet blockGraph _ _ _ _ _ hcap).mp hlo
  have hle := blockGraph.twoMeetLevel_le_min (leafVertex p.left.val) (leafVertex p.right.val)
    (leafVertex q.left.val) (leafVertex q.right.val)
  rw [← ht] at hge
  exact le_antisymm (hle.trans (min_le_left _ _)) hge

end PhysicalEvent
end ThreeUniformDiaries.DenseMatrix.Appendix
