import DenseMatrix.BlockScheduleOrientation
import DenseMatrix.Histories

/-! Actual complete block cuts and their initial history projections. -/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority BlockLabels

namespace BlockBoundary

theorem exists_event (n : Nat) : ∃ v : Nat, ∃ e : Event (n+3), vertex ⟨n,e⟩ = v :=
  ⟨vertex ⟨n,blockCode.witness n⟩,blockCode.witness n,rfl⟩

noncomputable def start (n : Nat) : Nat := by
  classical
  exact Nat.find (exists_event n)

noncomputable def firstEvent (n : Nat) : Event (n+3) := by
  classical
  exact Classical.choose (Nat.find_spec (exists_event n))

theorem firstEvent_eq (n : Nat) : vertex ⟨n,firstEvent n⟩ = start n := by
  classical
  exact Classical.choose_spec (Nat.find_spec (exists_event n))

theorem start_le (n : Nat) (e : Event (n+3)) :
    start n ≤ vertex ⟨n,e⟩ := by
  classical
  exact Nat.find_min' (exists_event n) ⟨e,rfl⟩

theorem start_ge_three (n : Nat) : 3 ≤ start n := by
  rw [← firstEvent_eq]
  exact vertex_ge_three _

theorem start_strictMono : StrictMono start := by
  intro n m h
  rw [← firstEvent_eq n,← firstEvent_eq m]
  exact vertex_grade_lt h

theorem before_start_iff (n : Nat) (e : AllEvents) :
    vertex e < start n ↔ e.1 < n := by
  constructor
  · intro h
    by_contra hn
    have hle : n ≤ e.1 := Nat.le_of_not_gt hn
    rcases eq_or_lt_of_le hle with he | he
    · rcases e with ⟨k,e⟩
      change n = k at he
      subst k
      exact (not_lt_of_ge (start_le n e)) h
    · have hh : start n < vertex e := by
        rw [← firstEvent_eq n]
        exact vertex_grade_lt he
      omega
  · intro h
    rw [← firstEvent_eq n]
    exact vertex_grade_lt h

theorem start_zero : start 0 = 3 := by
  have he : vertex (eventAt 3) = 3 := vertex_eventAt 3 le_rfl
  have hl : start 0 ≤ 3 := by
    by_contra hn
    have hh : vertex (eventAt 3) < start 0 := by omega
    have h := (before_start_iff 0 (eventAt 3)).mp hh
    omega
  exact le_antisymm hl (start_ge_three 0)

theorem active_iff (n : Nat) (a : Label) :
    start n ≤ leafVertex a ↔ n+3 ≤ a.length := by
  have hg := leafEvent_grade a
  change start n ≤ vertex (leafEvent a) ↔ _
  have hh := before_start_iff n (leafEvent a)
  omega

theorem first_one_no_earlier (n : Nat) (e : OneEvent (n+3)) :
    ¬ eventCode (n+3) (.one e) < eventCode (n+3) (firstEvent n) := by
  intro h
  have h' := (vertex_same_block (.one e) (firstEvent n)).mpr h
  rw [firstEvent_eq] at h'
  exact (not_lt_of_ge (start_le n (.one e))) h'

theorem first_pair_no_earlier (n : Nat) (e : PairEvent (n+3)) :
    ¬ eventCode (n+3) (.pair e) < eventCode (n+3) (firstEvent n) := by
  intro h
  have h' := (vertex_same_block (.pair e) (firstEvent n)).mpr h
  rw [firstEvent_eq] at h'
  exact (not_lt_of_ge (start_le n (.pair e))) h'

theorem one_types (n : Nat) (a b : Active (n+3)) :
    blockGraph.SameOneTypeBelow (start n) (leafVertex a.val) (leafVertex b.val) ↔
      oldClass (n+3) a = oldClass (n+3) b := by
  have ha := (active_iff n a.val).mpr a.property
  have hb := (active_iff n b.val).mpr b.property
  rw [← firstEvent_eq n] at ha hb ⊢
  rw [block_one_types n (firstEvent n) a b ha hb]
  exact ⟨And.left,fun h => ⟨h,fun e he => (first_one_no_earlier n e he).elim⟩⟩

theorem pair_types (n : Nat) (p q : ActivePair (n+3)) :
    blockGraph.SameTwoTypeBelow (start n)
      (leafVertex p.left.val) (leafVertex p.right.val)
      (leafVertex q.left.val) (leafVertex q.right.val) ↔
      oldPair (n+3) p = oldPair (n+3) q := by
  have hp := (active_iff n p.left.val).mpr p.left.property
  have hq := (active_iff n q.left.val).mpr q.left.property
  rw [← firstEvent_eq n] at hp hq ⊢
  rw [block_pair_types n (firstEvent n) p q hp hq]
  exact ⟨And.left,fun h => ⟨h,fun e he => (first_pair_no_earlier n e he).elim⟩⟩

noncomputable def tableBase (n : Nat) (p : OneHistory (start n)) : Table (n+3) := by
  classical
  exact if h : ∃ a : Active (n+3), oneHistory blockGraph (start n) (leafVertex a.val) = p then
    oldClass (n+3) (Classical.choose h) else zeroTable (n+3)

theorem tableBase_realized (n : Nat) (a : Active (n+3)) :
    tableBase n (oneHistory blockGraph (start n) (leafVertex a.val)) =
      oldClass (n+3) a := by
  classical
  unfold tableBase
  let p := oneHistory blockGraph (start n) (leafVertex a.val)
  have h : ∃ b : Active (n+3), oneHistory blockGraph (start n) (leafVertex b.val) = p :=
    ⟨a,rfl⟩
  rw [dif_pos h]
  exact (one_types n _ _).mp ((oneHistory_eq_iff blockGraph _ _ _).mp
    (Classical.choose_spec h))

theorem tableBase_permitted (n : Nat) (p : OneHistory (start n)) :
    Permitted (n+3) (tableBase n p) := by
  classical
  unfold tableBase
  split
  · rename_i h
    let a : Active (n+3) := Classical.choose h
    intro h3
    change restrictTable 3 (n+3) h3 (a.val.truncate (n+3) a.property) = zeroTable 3
    rw [Label.truncate,prefix_trans]
    exact a.val.permitted (h3.trans a.property)
  · exact zero_permitted _

noncomputable def rawWordBase (n : Nat) (p : PairHistory (start n)) : Fin (n+3) → Bool := by
  classical
  exact if h : ∃ a : ActivePair (n+3),
    pairHistory blockGraph (start n) (leafVertex a.left.val) (leafVertex a.right.val) = p then
    pairWord (n+3) (Classical.choose h).left.val (Classical.choose h).right.val
  else fun _ => false

theorem rawWordBase_realized (n : Nat) (a : ActivePair (n+3)) :
    rawWordBase n
      (pairHistory blockGraph (start n) (leafVertex a.left.val) (leafVertex a.right.val)) =
      pairWord (n+3) a.left.val a.right.val := by
  classical
  unfold rawWordBase
  let p := pairHistory blockGraph (start n) (leafVertex a.left.val) (leafVertex a.right.val)
  have h : ∃ b : ActivePair (n+3),
      pairHistory blockGraph (start n) (leafVertex b.left.val) (leafVertex b.right.val) = p :=
    ⟨a,rfl⟩
  rw [dif_pos h]
  have he := (pair_types n _ _).mp ((pairHistory_eq_iff blockGraph _ _ _ _ _).mp
    (Classical.choose_spec h))
  exact congrArg (fun R : PairState (n+3) => R.2.2) he

/-- Preserve bit zero even on unrealized raw pair histories. -/
noncomputable def wordBase (n : Nat) (p : PairHistory (start n)) : Fin (n+3) → Bool :=
  fun i => if i.val = 0 then pairBit (start n) p 0 else rawWordBase n p i

theorem wordBase_zero (n : Nat) (p : PairHistory (start n)) :
    wordBase n p ⟨0,by omega⟩ = pairBit (start n) p 0 := rfl

theorem wordBase_realized (n : Nat) (a : ActivePair (n+3)) :
    wordBase n
      (pairHistory blockGraph (start n) (leafVertex a.left.val) (leafVertex a.right.val)) =
      pairWord (n+3) a.left.val a.right.val := by
  funext j
  unfold wordBase
  by_cases hj : j.val = 0
  · rw [if_pos hj,pairBit_pairHistory blockGraph _ _ _ _ (by have h := start_ge_three n; omega)]
    have hxy : leafVertex a.left.val < leafVertex a.right.val :=
      (leafVertex_lt_iff _ _).mpr a.ordered
    have hn : ¬ blockGraph.edge 0 (leafVertex a.left.val) (leafVertex a.right.val) := by
      intro he
      rcases blockDiary.permitted_edge _ _ _ he with h | h | h | h | h
      · have h3 := leafVertex_ge a.left.val
        omega
      · exact (leaf_role a.left.val).2.1 h.2.1.2.1
      · have h3 := h.1.1
        omega
      · omega
      · have h3 := h.1.1
        omega
    simp [edgeBit,hn,pairWord,pairWordBit,hj]
  · rw [if_neg hj,rawWordBase_realized]

end BlockBoundary
end ThreeUniformDiaries.DenseMatrix.Appendix
