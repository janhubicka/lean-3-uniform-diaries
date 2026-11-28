import DenseMatrix.WedgeRamsey
import DenseMatrix.TowerSelectors
import Milliken.GeneralTree.FrontierUniqueness
import Milliken.GeneralTree.Vector

/-!
# Read coordinates from an actual root-fixed wedge subtree

Keep the Milliken reservoir in the scalar wedge. Only extract its
three coordinate strong subtrees when forming the history maps.
The added root is always fixed; original selected levels are shifted
by one, including when the original fixed stem is empty.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Milliken Milliken.GeneralTree

namespace WedgeCoordinates
variable (T : Fin 3 → AmbientTree)

theorem tag_injective (i : Fin 3) :
    Function.Injective (WedgeNode.embed T i) := by
  intro x y h
  have hs : (⟨i,x⟩ : Σ j, T j) = ⟨i,y⟩ := WithBot.coe_injective h
  cases hs
  rfl

theorem tag_ne_bot (i : Fin 3) (x : T i) :
    WedgeNode.embed T i x ≠ (⊥ : wedge3 T) := WithBot.coe_ne_bot

theorem tag_root_child (i : Fin 3) :
    (⊥ : wedge3 T) ⋖ WedgeNode.embed T i (⊥ : T i) := by
  have hn := tag_ne_bot T i (⊥ : T i)
  have hc : Order.pred (WedgeNode.embed T i (⊥ : T i)) ⋖
      WedgeNode.embed T i (⊥ : T i) :=
    Order.pred_covBy_of_not_isMin ((not_isMin_iff_ne_bot).mpr hn)
  change WedgeNode.parent T (WedgeNode.embed T i (⊥ : T i)) ⋖ _ at hc
  rw [WedgeNode.parent_embed_root] at hc
  exact hc

theorem tag_child (i : Fin 3) {x y : T i} (h : x ⋖ y) :
    WedgeNode.embed T i x ⋖ WedgeNode.embed T i y := by
  have hn : y ≠ (⊥ : T i) := by
    intro he
    rw [he] at h
    exact (not_lt_of_ge bot_le) h.lt
  have hc : Order.pred (WedgeNode.embed T i y) ⋖ WedgeNode.embed T i y :=
    Order.pred_covBy_of_not_isMin
      ((not_isMin_iff_ne_bot).mpr (tag_ne_bot T i y))
  change WedgeNode.parent T (WedgeNode.embed T i y) ⋖ _ at hc
  rw [WedgeNode.parent_embed_nonroot T i y hn,Order.pred_eq_of_covBy h] at hc
  exact hc

theorem tag_above (i : Fin 3) (x : T i) (z : wedge3 T)
    (h : WedgeNode.embed T i x ≤ z) :
    ∃ y : T i, WedgeNode.embed T i y = z := by
  rcases z with _ | ⟨j,y⟩
  · exact (WithBot.not_coe_le_bot _ h).elim
  · have he : i = j := (Sigma.le_def.mp (WithBot.coe_le_coe.mp h)).1
    subst j
    exact ⟨y,rfl⟩

theorem tag_below (i : Fin 3) (x : T i) (z : wedge3 T)
    (h : z ≤ WedgeNode.embed T i x) (hn : z ≠ ⊥) :
    ∃ y : T i, WedgeNode.embed T i y = z := by
  rcases z with _ | ⟨j,y⟩
  · exact (hn rfl).elim
  · have he : j = i := (Sigma.le_def.mp (WithBot.coe_le_coe.mp h)).1
    subst j
    exact ⟨y,rfl⟩

variable (S : StrongSubtree (wedge3 T)) (hroot : S.root = ⊥)

include hroot in
theorem level_zero : S.levels 0 = 0 := by
  rw [← S.root_level,hroot]
  exact (wedge3 T).level_root

include hroot in
theorem level_succ_pos (k : Nat) : 0 < S.levels (k+1) := by
  have h := S.levels_strictMono (show 0 < k+1 by omega)
  rw [level_zero T S hroot] at h
  exact h

include hroot in
/-- The unique selected node on the first positive level in each
coordinate cone. -/
theorem coordRoot_exists (i : Fin 3) :
    ∃ x : T i, WedgeNode.embed T i x ∈ S.sourceLevel 1 := by
  have hr : (⊥ : wedge3 T) ∈ S.carrier := by
    rw [← hroot]
    exact S.root_mem
  obtain ⟨z,hz,_⟩ := S.successor_unique 0 ⊥ hr
    (by rw [level_zero T S hroot]; exact (wedge3 T).level_root)
    (WedgeNode.embed T i (⊥ : T i)) (tag_root_child T i)
  obtain ⟨x,hx⟩ := tag_above T i ⊥ z hz.2.2
  exact ⟨x, by rw [hx]; exact ⟨hz.1,hz.2.1⟩⟩

noncomputable def coordRoot (i : Fin 3) : T i :=
  Classical.choose (coordRoot_exists T S hroot i)

theorem coordRoot_spec (i : Fin 3) :
    WedgeNode.embed T i (coordRoot T S hroot i) ∈ S.sourceLevel 1 :=
  Classical.choose_spec (coordRoot_exists T S hroot i)

theorem coordRoot_unique (i : Fin 3) (x : T i)
    (hx : WedgeNode.embed T i x ∈ S.sourceLevel 1) :
    x = coordRoot T S hroot i := by
  have hr : (⊥ : wedge3 T) ∈ S.carrier := by
    rw [← hroot]
    exact S.root_mem
  obtain ⟨z,hz,hu⟩ := S.successor_unique 0 ⊥ hr
    (by rw [level_zero T S hroot]; exact (wedge3 T).level_root)
    (WedgeNode.embed T i (⊥ : T i)) (tag_root_child T i)
  have hle (w : T i) : WedgeNode.embed T i (⊥ : T i) ≤ WedgeNode.embed T i w :=
    (WedgeNode.embed_le_embed_iff T i _ _).mpr bot_le
  have hxz := hu (WedgeNode.embed T i x) ⟨hx.1,hx.2,hle x⟩
  have hs := coordRoot_spec T S hroot i
  have hsz := hu (WedgeNode.embed T i (coordRoot T S hroot i))
    ⟨hs.1,hs.2,hle _⟩
  exact tag_injective T i (hxz.trans hsz.symm)

include hroot in
theorem tag_has_positive_sourceLevel (i : Fin 3) (x : T i)
    (hx : WedgeNode.embed T i x ∈ S.carrier) :
    ∃ k : Nat, WedgeNode.embed T i x ∈ S.sourceLevel (k+1) := by
  obtain ⟨k,hk⟩ := S.carrier_levels _ hx
  cases k with
  | zero =>
    rw [wedge3_rank T i x,level_zero T S hroot] at hk
    omega
  | succ k => exact ⟨k,hx,hk⟩

theorem coordRoot_below (i : Fin 3) (x : T i)
    (hx : WedgeNode.embed T i x ∈ S.carrier) :
    coordRoot T S hroot i ≤ x := by
  obtain ⟨k,hk⟩ := tag_has_positive_sourceLevel T S hroot i x hx
  obtain ⟨z,hz,hzx⟩ := S.exists_sourceLevel_ancestor
    (show 1 ≤ k+1 by omega) hk
  have hne : z ≠ (⊥ : wedge3 T) := by
    intro he
    have hlev := hz.2
    rw [he,(wedge3 T).level_root] at hlev
    have hp : 0 < S.levels 1 := level_succ_pos T S hroot 0
    omega
  obtain ⟨y,hy⟩ := tag_below T i x z hzx hne
  have hys : WedgeNode.embed T i y ∈ S.sourceLevel 1 := by rw [hy]; exact hz
  have hyx : y ≤ x := (WedgeNode.embed_le_embed_iff T i y x).mp (by rw [hy]; exact hzx)
  rwa [coordRoot_unique T S hroot i y hys] at hyx

/-- Pull back the positive selected wedge levels to the original
coordinate. Both directions of strongness are proved here. -/
noncomputable def coordinate (i : Fin 3) : StrongSubtree (T i) where
  carrier := {x | WedgeNode.embed T i x ∈ S.carrier}
  levels := fun k => S.levels (k+1)-1
  levels_strictMono := by
    intro k l hkl
    have hp := level_succ_pos T S hroot k
    have h : S.levels (k+1) < S.levels (l+1) :=
      S.levels_strictMono (by omega)
    change S.levels (k+1)-1 < S.levels (l+1)-1
    omega
  root := coordRoot T S hroot i
  root_mem := (coordRoot_spec T S hroot i).1
  root_level := by
    have h := (coordRoot_spec T S hroot i).2
    rw [wedge3_rank T i] at h
    change (T i).level (coordRoot T S hroot i) = S.levels 1 - 1
    omega
  root_below := fun x hx => coordRoot_below T S hroot i x hx
  carrier_levels := by
    intro x hx
    obtain ⟨k,hk⟩ := tag_has_positive_sourceLevel T S hroot i x hx
    have h := hk.2
    rw [wedge3_rank T i x] at h
    exact ⟨k,by omega⟩
  predecessor_exists := by
    intro k z hz hlev
    have hpos := level_succ_pos T S hroot (k+1)
    have ht : (wedge3 T).level (WedgeNode.embed T i z) = S.levels ((k+1)+1) := by
      rw [wedge3_rank T i]
      omega
    obtain ⟨w,hw,hl,hwz⟩ := S.predecessor_exists (k+1) _ hz ht
    have hn : w ≠ (⊥ : wedge3 T) := by
      intro he
      rw [he,(wedge3 T).level_root] at hl
      have hp := level_succ_pos T S hroot k
      omega
    obtain ⟨x,hx⟩ := tag_below T i z w hwz hn
    refine ⟨x,by change WedgeNode.embed T i x ∈ S.carrier; rw [hx]; exact hw,?_,(WedgeNode.embed_le_embed_iff T i x z).mp (by rw [hx]; exact hwz)⟩
    rw [← hx,wedge3_rank T i] at hl
    omega
  successor_unique := by
    intro k x hx hl y hxy
    have hp := level_succ_pos T S hroot k
    have hl' : (wedge3 T).level (WedgeNode.embed T i x) = S.levels (k+1) := by
      rw [wedge3_rank T i]
      omega
    obtain ⟨z,hz,hu⟩ := S.successor_unique (k+1)
      (WedgeNode.embed T i x) hx hl' (WedgeNode.embed T i y) (tag_child T i hxy)
    obtain ⟨w,hw⟩ := tag_above T i y z hz.2.2
    have hwl := hz.2.1
    rw [← hw,wedge3_rank T i] at hwl
    refine ⟨w,⟨by change WedgeNode.embed T i w ∈ S.carrier; rw [hw]; exact hz.1,by omega,
      (WedgeNode.embed_le_embed_iff T i y w).mp (by rw [hw]; exact hz.2.2)⟩,?_⟩
    intro v hv
    have hp' := level_succ_pos T S hroot (k+1)
    have hvl : (wedge3 T).level (WedgeNode.embed T i v) = S.levels ((k+1)+1) := by
      rw [wedge3_rank T i]
      have h := hv.2.1
      omega
    have hvz := hu (WedgeNode.embed T i v)
      ⟨hv.1,hvl,(WedgeNode.embed_le_embed_iff T i y v).mpr hv.2.2⟩
    exact tag_injective T i (hvz.trans hw.symm)

theorem coordinate_sourceLevel (i : Fin 3) (k : Nat) (x : T i) :
    x ∈ (coordinate T S hroot i).sourceLevel k ↔
      WedgeNode.embed T i x ∈ S.sourceLevel (k+1) := by
  change (_ ∧ (T i).level x = S.levels (k+1)-1) ↔
    (_ ∧ (wedge3 T).level (WedgeNode.embed T i x) = S.levels (k+1))
  rw [wedge3_rank T i x]
  have hp := level_succ_pos T S hroot k
  constructor
  · rintro ⟨h,hlev⟩
    exact ⟨h,by omega⟩
  · rintro ⟨h,hlev⟩
    exact ⟨h,by omega⟩

noncomputable def vector : StrongVectorSubtree T where
  coordinate := coordinate T S hroot
  levels := fun k => S.levels (k+1)-1
  levels_strictMono := (coordinate T S hroot 0).levels_strictMono
  synchronized := fun _ => rfl
  dimension_pos := by decide

theorem coordinate_refines (R : StrongSubtree (wedge3 T)) (hr : R.root = ⊥)
    (h : R.Refines S) (i : Fin 3) :
    (coordinate T R hr i).Refines (coordinate T S hroot i) :=
  fun _ hx => h hx

/-- An equality of scalar stems gives equality of all retained
coordinate frontiers, with the exact one-level offset. -/
theorem stem_sourceLevel_eq (R : StrongSubtree (wedge3 T)) (k m : Nat)
    (h : r m R = r m S) (hk : k+1 ≤ m) :
    R.sourceLevel k = S.sourceLevel k := by
  have he := r_coherent_le R S m h (k+1) hk
  rw [← maxLevel_r_succ R k,← maxLevel_r_succ S k,he]

theorem root_of_fixedStem (R : StrongSubtree (wedge3 T)) (m : Nat)
    (h : r (m+1) R = r (m+1) (identityStrongSubtree (wedge3 T))) :
    R.root = ⊥ := by
  have hf := stem_sourceLevel_eq T (identityStrongSubtree (wedge3 T)) R 0 (m+1) h (by omega)
  rw [R.sourceLevel_zero_eq_singleton,
    (identityStrongSubtree (wedge3 T)).sourceLevel_zero_eq_singleton] at hf
  exact Set.singleton_injective hf

end WedgeCoordinates

/-- Fix the artificial root and use the real synchronized strong
subtrees for the history recursion; no synthetic vector axiom. -/
noncomputable abbrev historyFactors : Fin 3 → AmbientTree :=
  ![pairTower.ambient,oneTower.ambient,enumTower.ambient]

noncomputable def selectionOfWedge (S : StrongSubtree (wedge3 historyFactors))
    (hroot : S.root = ⊥) : HistorySelection :=
  selectionOfStrong
    (WedgeCoordinates.coordinate historyFactors S hroot 0)
    (WedgeCoordinates.coordinate historyFactors S hroot 1)
    (WedgeCoordinates.coordinate historyFactors S hroot 2) rfl rfl

theorem selectionOfWedge_extends (S : StrongSubtree (wedge3 historyFactors))
    (hroot : S.root = ⊥) : (selectionOfWedge S hroot).Extends :=
  selectionOfStrong_extends
    (WedgeCoordinates.coordinate historyFactors S hroot 0)
    (WedgeCoordinates.coordinate historyFactors S hroot 1)
    (WedgeCoordinates.coordinate historyFactors S hroot 2) rfl rfl

end ThreeUniformDiaries.DenseMatrix
