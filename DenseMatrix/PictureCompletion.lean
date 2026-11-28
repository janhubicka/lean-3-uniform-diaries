import Milliken.GeneralTree.ChosenStrong
import Milliken.GeneralTree.ThinningPrefix

/-!
# Complete a meet-closed picture on selected levels

This is Observation obs:completion, in the root-fixed form sufficient
for the scalar wedge. It works inside any genuine strong subtree B.
The picture may even be infinite; its nodes must have selected levels.
We retain its ancestors on every chosen level and use the existing
LevelChoice constructor to fill the missing child cones.
-/

namespace ThreeUniformDiaries.DenseMatrix
open Milliken Milliken.GeneralTree

namespace PictureCompletion
variable {U : AmbientTree} (B : StrongSubtree U)
variable (f : Nat → Nat) (hf : StrictMono f) (hf0 : f 0 = 0)
variable (D : Set U)
variable (hD : ∀ z ∈ D, ∃ k, z ∈ B.sourceLevel (f k))
variable (hm : ∀ x ∈ D, ∀ y ∈ D, x ⊓ y ∈ D)

def Required (k : Nat) (x : U) : Prop :=
  x ∈ B.sourceLevel (f k) ∧ ∃ z ∈ D, x ≤ z

/-- Two ancestors of the same node are comparable; their levels
determine the direction of comparison. -/
theorem ancestor_le_of_level {x y z : U} (hx : x ≤ z) (hy : y ≤ z)
    (h : U.level x ≤ U.level y) : x ≤ y := by
  rcases le_total_of_directed hx hy with hyx | hxy
  · have he : U.level x = U.level y := le_antisymm h (U.level_mono hyx)
    exact (U.eq_of_le_of_level_eq hyx he.symm).symm.le
  · exact hxy

include hf hD hm in
/-- A child cone contains at most one required node at the next
selected frontier. Otherwise the meet of the two witnesses is
strictly between the chosen levels, contrary to meet closure. -/
theorem required_unique_in_cone (k : Nat) {x y a b : U}
    (hx : x ∈ B.sourceLevel (f k)) (hxy : x ⋖ y)
    (ha : Required B f D (k+1) a) (hb : Required B f D (k+1) b)
    (hya : y ≤ a) (hyb : y ≤ b) : a = b := by
  obtain ⟨d,hd,had⟩ := ha.2
  obtain ⟨e,he,hbe⟩ := hb.2
  let m := d ⊓ e
  have hmd : m ≤ d := inf_le_left
  have hme : m ≤ e := inf_le_right
  have hym : y ≤ m := le_inf (hya.trans had) (hyb.trans hbe)
  obtain ⟨j,hj⟩ := hD m (hm d hd e he)
  have hjk : k < j := by
    by_contra hn
    have hle := B.levels_strictMono.monotone (hf.monotone (Nat.le_of_not_gt hn))
    have h1 := U.level_covBy hxy
    have h2 := U.level_mono hym
    have h3 : U.level x = B.levels (f k) := hx.2
    have h4 : U.level m = B.levels (f j) := hj.2
    omega
  have hnext : B.levels (f (k+1)) ≤ U.level m := by
    rw [hj.2]
    exact B.levels_strictMono.monotone (hf.monotone (by omega))
  have ham : a ≤ m := ancestor_le_of_level had hmd (ha.1.2.trans_le hnext)
  have hbm : b ≤ m := ancestor_le_of_level hbe hme (hb.1.2.trans_le hnext)
  exact U.eq_of_common_descendant_of_level_eq ham hbm (ha.1.2.trans hb.1.2.symm)

/-- In a cone with a required next-level node, retain it. Otherwise
choose any available node supplied by the ambient strong tree. -/
noncomputable def next (k : Nat) (x : U)
    (hx : x ∈ B.sourceLevel (f k)) (y : ChildIndex U x) : U := by
  classical
  exact if h : ∃ a, Required B f D (k+1) a ∧ (y : U) ≤ a
    then Classical.choose h
    else B.longConeRepresentative (hf (Nat.lt_succ_self k)) hx y

theorem next_spec (k : Nat) (x : U)
    (hx : x ∈ B.sourceLevel (f k)) (y : ChildIndex U x) :
    next B f hf D k x hx y ∈ B.sourceLevel (f (k+1)) ∧
      (y : U) ≤ next B f hf D k x hx y := by
  classical
  unfold next
  split
  · rename_i h
    have hh := Classical.choose_spec h
    exact ⟨hh.1.1,hh.2⟩
  · exact B.longConeRepresentative_spec (hf (Nat.lt_succ_self k)) hx y

include hD hm in
theorem next_eq_required (k : Nat) (x : U)
    (hx : x ∈ B.sourceLevel (f k)) (y : ChildIndex U x)
    (a : U) (ha : Required B f D (k+1) a) (hy : (y : U) ≤ a) :
    next B f hf D k x hx y = a := by
  classical
  unfold next
  have h : ∃ a, Required B f D (k+1) a ∧ (y : U) ≤ a := ⟨a,ha,hy⟩
  rw [dif_pos h]
  have hh := Classical.choose_spec h
  exact required_unique_in_cone B f hf D hD hm k hx y.2 hh.1 ha hh.2 hy

noncomputable def choice : StrongSubtree.LevelChoice B f where
  root := B.root
  root_mem := by rw [hf0]; exact ⟨B.root_mem,B.root_level⟩
  next := next B f hf D
  next_mem := fun k x hx y => (next_spec B f hf D k x hx y).1
  next_above := fun k x hx y => (next_spec B f hf D k x hx y).2

include hD hm in
/-- The completed picture contains the required ancestors on every
selected frontier, not merely the prescribed nodes themselves. -/
theorem required_mem (k : Nat) (a : U) (ha : Required B f D k a) :
    a ∈ (choice B f hf hf0 D).level k := by
  induction k generalizing a with
  | zero =>
    rw [(choice B f hf hf0 D).level_zero]
    have hh : a ∈ B.sourceLevel 0 := by simpa only [hf0] using ha.1
    rw [B.sourceLevel_zero_eq_singleton] at hh
    exact hh
  | succ k ih =>
    obtain ⟨x,hx,hxa⟩ := B.exists_sourceLevel_ancestor
      (hf.monotone (Nat.le_succ k)) ha.1
    have hxreq : Required B f D k x := by
      obtain ⟨d,hd,had⟩ := ha.2
      exact ⟨hx,d,hd,hxa.trans had⟩
    have hxm := ih x hxreq
    have hlt : x < a := lt_of_le_of_ne hxa (by
      intro he
      have hlev := congrArg U.level he
      have h1 := hx.2
      have h2 := ha.1.2
      have h3 : B.levels (f k) < B.levels (f (k+1)) :=
        B.levels_strictMono (hf (Nat.lt_succ_self k))
      omega)
    obtain ⟨y,hxy,hya⟩ := U.exists_child_le_of_lt hlt
    apply ((choice B f hf hf0 D).level_succ_iff k a).mpr
    refine ⟨⟨x,hxm⟩,⟨y,hxy⟩,?_⟩
    exact (next_eq_required B f hf D hD hm k x hx ⟨y,hxy⟩ a ha hya).symm

include hf hf0 hD hm in
/-- Completion on an arbitrary infinite chosen level sequence,
inside an arbitrary reservoir, with its root retained. -/
theorem exists_strong_completion :
    ∃ S : StrongSubtree U, S.Refines B ∧
      S.levels = (fun k => B.levels (f k)) ∧ D ⊆ S.carrier := by
  let C := choice B f hf hf0 D
  refine ⟨C.toStrongSubtree hf,C.toStrongSubtree_refines hf,rfl,?_⟩
  intro a ha
  obtain ⟨k,hk⟩ := hD a ha
  have hreq : Required B f D k a := ⟨hk,a,ha,le_rfl⟩
  have ham := required_mem B f hf hf0 D hD hm k a hreq
  exact Set.mem_iUnion.mpr ⟨k,ham⟩

end PictureCompletion
end ThreeUniformDiaries.DenseMatrix
