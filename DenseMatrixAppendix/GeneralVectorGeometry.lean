import DenseMatrix.WedgeCoordinates
import Milliken.GeneralTree.ApproximationSystem

/-!
# Positive finite dimension vector geometry

Generalize the previously checked three-coordinate correspondence
by replacing Fin 3 with Fin (d+1). All geometric arguments are
unchanged except the choice of an existing coordinate at index zero.
Keep this adapter independent of the three-history finite baseline.
Once the generic geometry is checked, the specialized appendix
can be reduced to aliases rather than maintaining two proofs.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Milliken Milliken.GeneralTree RamseySpace

noncomputable abbrev generalWedge {d : Nat} (T : Fin (d+1) → AmbientTree) :
    AmbientTree := WedgeNode.ambientTree T (Nat.zero_lt_succ d)

theorem generalWedge_rank {d : Nat} (T : Fin (d+1) → AmbientTree)
    (i : Fin (d+1)) (x : T i) :
    (generalWedge T).level (WedgeNode.embed T i x) = (T i).level x + 1 :=
  WedgeNode.ambient_level_embed T (Nat.zero_lt_succ d) i x

namespace GeneralWedgeCoordinates
variable {d : Nat}
variable (T : Fin (d+1) → AmbientTree)

theorem tag_injective (i : Fin (d+1)) :
    Function.Injective (WedgeNode.embed T i) := by
  intro x y h
  have hs : (⟨i,x⟩ : Σ j, T j) = ⟨i,y⟩ := WithBot.coe_injective h
  cases hs
  rfl

theorem tag_ne_bot (i : Fin (d+1)) (x : T i) :
    WedgeNode.embed T i x ≠ (⊥ : generalWedge T) := WithBot.coe_ne_bot

theorem tag_root_child (i : Fin (d+1)) :
    (⊥ : generalWedge T) ⋖ WedgeNode.embed T i (⊥ : T i) := by
  have hn := tag_ne_bot T i (⊥ : T i)
  have hc : Order.pred (WedgeNode.embed T i (⊥ : T i)) ⋖
      WedgeNode.embed T i (⊥ : T i) :=
    Order.pred_covBy_of_not_isMin ((not_isMin_iff_ne_bot).mpr hn)
  change WedgeNode.parent T (WedgeNode.embed T i (⊥ : T i)) ⋖ _ at hc
  rw [WedgeNode.parent_embed_root] at hc
  exact hc

theorem tag_child (i : Fin (d+1)) {x y : T i} (h : x ⋖ y) :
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

theorem tag_above (i : Fin (d+1)) (x : T i) (z : generalWedge T)
    (h : WedgeNode.embed T i x ≤ z) :
    ∃ y : T i, WedgeNode.embed T i y = z := by
  rcases z with _ | ⟨j,y⟩
  · exact (WithBot.not_coe_le_bot _ h).elim
  · have he : i = j := (Sigma.le_def.mp (WithBot.coe_le_coe.mp h)).1
    subst j
    exact ⟨y,rfl⟩

theorem tag_below (i : Fin (d+1)) (x : T i) (z : generalWedge T)
    (h : z ≤ WedgeNode.embed T i x) (hn : z ≠ ⊥) :
    ∃ y : T i, WedgeNode.embed T i y = z := by
  rcases z with _ | ⟨j,y⟩
  · exact (hn rfl).elim
  · have he : j = i := (Sigma.le_def.mp (WithBot.coe_le_coe.mp h)).1
    subst j
    exact ⟨y,rfl⟩

variable (S : StrongSubtree (generalWedge T)) (hroot : S.root = ⊥)

include hroot in
theorem level_zero : S.levels 0 = 0 := by
  rw [← S.root_level,hroot]
  exact (generalWedge T).level_root

include hroot in
theorem level_succ_pos (k : Nat) : 0 < S.levels (k+1) := by
  have h := S.levels_strictMono (show 0 < k+1 by omega)
  rw [level_zero T S hroot] at h
  exact h

include hroot in
/-- The unique selected node on the first positive level in each
coordinate cone. -/
theorem coordRoot_exists (i : Fin (d+1)) :
    ∃ x : T i, WedgeNode.embed T i x ∈ S.sourceLevel 1 := by
  have hr : (⊥ : generalWedge T) ∈ S.carrier := by
    rw [← hroot]
    exact S.root_mem
  obtain ⟨z,hz,_⟩ := S.successor_unique 0 ⊥ hr
    (by rw [level_zero T S hroot]; exact (generalWedge T).level_root)
    (WedgeNode.embed T i (⊥ : T i)) (tag_root_child T i)
  obtain ⟨x,hx⟩ := tag_above T i ⊥ z hz.2.2
  exact ⟨x, by rw [hx]; exact ⟨hz.1,hz.2.1⟩⟩

noncomputable def coordRoot (i : Fin (d+1)) : T i :=
  Classical.choose (coordRoot_exists T S hroot i)

theorem coordRoot_spec (i : Fin (d+1)) :
    WedgeNode.embed T i (coordRoot T S hroot i) ∈ S.sourceLevel 1 :=
  Classical.choose_spec (coordRoot_exists T S hroot i)

theorem coordRoot_unique (i : Fin (d+1)) (x : T i)
    (hx : WedgeNode.embed T i x ∈ S.sourceLevel 1) :
    x = coordRoot T S hroot i := by
  have hr : (⊥ : generalWedge T) ∈ S.carrier := by
    rw [← hroot]
    exact S.root_mem
  obtain ⟨z,hz,hu⟩ := S.successor_unique 0 ⊥ hr
    (by rw [level_zero T S hroot]; exact (generalWedge T).level_root)
    (WedgeNode.embed T i (⊥ : T i)) (tag_root_child T i)
  have hle (w : T i) : WedgeNode.embed T i (⊥ : T i) ≤ WedgeNode.embed T i w :=
    (WedgeNode.embed_le_embed_iff T i _ _).mpr bot_le
  have hxz := hu (WedgeNode.embed T i x) ⟨hx.1,hx.2,hle x⟩
  have hs := coordRoot_spec T S hroot i
  have hsz := hu (WedgeNode.embed T i (coordRoot T S hroot i))
    ⟨hs.1,hs.2,hle _⟩
  exact tag_injective T i (hxz.trans hsz.symm)

include hroot in
theorem tag_has_positive_sourceLevel (i : Fin (d+1)) (x : T i)
    (hx : WedgeNode.embed T i x ∈ S.carrier) :
    ∃ k : Nat, WedgeNode.embed T i x ∈ S.sourceLevel (k+1) := by
  obtain ⟨k,hk⟩ := S.carrier_levels _ hx
  cases k with
  | zero =>
    rw [generalWedge_rank T i x,level_zero T S hroot] at hk
    omega
  | succ k => exact ⟨k,hx,hk⟩

theorem coordRoot_below (i : Fin (d+1)) (x : T i)
    (hx : WedgeNode.embed T i x ∈ S.carrier) :
    coordRoot T S hroot i ≤ x := by
  obtain ⟨k,hk⟩ := tag_has_positive_sourceLevel T S hroot i x hx
  obtain ⟨z,hz,hzx⟩ := S.exists_sourceLevel_ancestor
    (show 1 ≤ k+1 by omega) hk
  have hne : z ≠ (⊥ : generalWedge T) := by
    intro he
    have hlev := hz.2
    rw [he,(generalWedge T).level_root] at hlev
    have hp : 0 < S.levels 1 := level_succ_pos T S hroot 0
    omega
  obtain ⟨y,hy⟩ := tag_below T i x z hzx hne
  have hys : WedgeNode.embed T i y ∈ S.sourceLevel 1 := by rw [hy]; exact hz
  have hyx : y ≤ x := (WedgeNode.embed_le_embed_iff T i y x).mp (by rw [hy]; exact hzx)
  rwa [coordRoot_unique T S hroot i y hys] at hyx

/-- Pull back the positive selected wedge levels to the original
coordinate. Both directions of strongness are proved here. -/
noncomputable def coordinate (i : Fin (d+1)) : StrongSubtree (T i) where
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
    rw [generalWedge_rank T i] at h
    change (T i).level (coordRoot T S hroot i) = S.levels 1 - 1
    omega
  root_below := fun x hx => coordRoot_below T S hroot i x hx
  carrier_levels := by
    intro x hx
    obtain ⟨k,hk⟩ := tag_has_positive_sourceLevel T S hroot i x hx
    have h := hk.2
    rw [generalWedge_rank T i x] at h
    exact ⟨k,by omega⟩
  predecessor_exists := by
    intro k z hz hlev
    have hpos := level_succ_pos T S hroot (k+1)
    have ht : (generalWedge T).level (WedgeNode.embed T i z) = S.levels ((k+1)+1) := by
      rw [generalWedge_rank T i]
      omega
    obtain ⟨w,hw,hl,hwz⟩ := S.predecessor_exists (k+1) _ hz ht
    have hn : w ≠ (⊥ : generalWedge T) := by
      intro he
      rw [he,(generalWedge T).level_root] at hl
      have hp := level_succ_pos T S hroot k
      omega
    obtain ⟨x,hx⟩ := tag_below T i z w hwz hn
    refine ⟨x,by change WedgeNode.embed T i x ∈ S.carrier; rw [hx]; exact hw,?_,(WedgeNode.embed_le_embed_iff T i x z).mp (by rw [hx]; exact hwz)⟩
    rw [← hx,generalWedge_rank T i] at hl
    omega
  successor_unique := by
    intro k x hx hl y hxy
    have hp := level_succ_pos T S hroot k
    have hl' : (generalWedge T).level (WedgeNode.embed T i x) = S.levels (k+1) := by
      rw [generalWedge_rank T i]
      omega
    obtain ⟨z,hz,hu⟩ := S.successor_unique (k+1)
      (WedgeNode.embed T i x) hx hl' (WedgeNode.embed T i y) (tag_child T i hxy)
    obtain ⟨w,hw⟩ := tag_above T i y z hz.2.2
    have hwl := hz.2.1
    rw [← hw,generalWedge_rank T i] at hwl
    refine ⟨w,⟨by change WedgeNode.embed T i w ∈ S.carrier; rw [hw]; exact hz.1,by omega,
      (WedgeNode.embed_le_embed_iff T i y w).mp (by rw [hw]; exact hz.2.2)⟩,?_⟩
    intro v hv
    have hp' := level_succ_pos T S hroot (k+1)
    have hvl : (generalWedge T).level (WedgeNode.embed T i v) = S.levels ((k+1)+1) := by
      rw [generalWedge_rank T i]
      have h := hv.2.1
      omega
    have hvz := hu (WedgeNode.embed T i v)
      ⟨hv.1,hvl,(WedgeNode.embed_le_embed_iff T i y v).mpr hv.2.2⟩
    exact tag_injective T i (hvz.trans hw.symm)

theorem coordinate_sourceLevel (i : Fin (d+1)) (k : Nat) (x : T i) :
    x ∈ (coordinate T S hroot i).sourceLevel k ↔
      WedgeNode.embed T i x ∈ S.sourceLevel (k+1) := by
  change (_ ∧ (T i).level x = S.levels (k+1)-1) ↔
    (_ ∧ (generalWedge T).level (WedgeNode.embed T i x) = S.levels (k+1))
  rw [generalWedge_rank T i x]
  have hp := level_succ_pos T S hroot k
  constructor
  · rintro ⟨h,hlev⟩
    exact ⟨h,by omega⟩
  · rintro ⟨h,hlev⟩
    exact ⟨h,by omega⟩

noncomputable def vector : StrongVectorSubtree T where
  coordinate := coordinate T S hroot
  levels := fun k => S.levels (k+1)-1
  levels_strictMono := (coordinate T S hroot ⟨0,Nat.zero_lt_succ d⟩).levels_strictMono
  synchronized := fun _ => rfl
  dimension_pos := Nat.zero_lt_succ d

theorem coordinate_refines (R : StrongSubtree (generalWedge T)) (hr : R.root = ⊥)
    (h : R.Refines S) (i : Fin (d+1)) :
    (coordinate T R hr i).Refines (coordinate T S hroot i) :=
  fun _ hx => h hx

/-- An equality of scalar stems gives equality of all retained
coordinate frontiers, with the exact one-level offset. -/
theorem stem_sourceLevel_eq (R : StrongSubtree (generalWedge T)) (k m : Nat)
    (h : r m R = r m S) (hk : k+1 ≤ m) :
    R.sourceLevel k = S.sourceLevel k := by
  have he := r_coherent_le R S m h (k+1) hk
  rw [← maxLevel_r_succ R k,← maxLevel_r_succ S k,he]

theorem root_of_fixedStem (R : StrongSubtree (generalWedge T)) (m : Nat)
    (h : r (m+1) R = r (m+1) (identityStrongSubtree (generalWedge T))) :
    R.root = ⊥ := by
  have hf := stem_sourceLevel_eq T (identityStrongSubtree (generalWedge T)) R 0 (m+1) h (by omega)
  rw [R.sourceLevel_zero_eq_singleton,
    (identityStrongSubtree (generalWedge T)).sourceLevel_zero_eq_singleton] at hf
  exact Set.singleton_injective hf

end GeneralWedgeCoordinates

namespace GeneralVectorWedge
variable {d : Nat}
variable (T : Fin (d+1) → AmbientTree)

theorem tag_lt (i : Fin (d+1)) {x y : T i} (h : x < y) :
    WedgeNode.embed T i x < WedgeNode.embed T i y :=
  lt_of_le_of_ne ((WedgeNode.embed_le_embed_iff T i x y).mpr h.le)
    (fun he => h.ne (GeneralWedgeCoordinates.tag_injective T i he))

theorem tag_cover_reflect (i : Fin (d+1)) {x y : T i}
    (h : WedgeNode.embed T i x ⋖ WedgeNode.embed T i y) : x ⋖ y := by
  refine ⟨lt_of_le_of_ne ((WedgeNode.embed_le_embed_iff T i x y).mp h.le)
    (fun he => h.lt.ne (congrArg (WedgeNode.embed T i) he)),?_⟩
  intro z hx hz
  exact h.2 (tag_lt T i hx) (tag_lt T i hz)

theorem bot_cover_tag_root (i : Fin (d+1)) (y : T i)
    (h : (⊥ : generalWedge T) ⋖ WedgeNode.embed T i y) : y = ⊥ := by
  by_contra hy
  have hp := Order.pred_eq_of_covBy h
  change WedgeNode.parent T (WedgeNode.embed T i y) = ⊥ at hp
  rw [WedgeNode.parent_embed_nonroot T i y hy] at hp
  exact GeneralWedgeCoordinates.tag_ne_bot T i (Order.pred y) hp

variable (V : StrongVectorSubtree T)

def gluedCarrier : Set (generalWedge T) :=
  {z | match z with
    | none => True
    | some ⟨i,x⟩ => x ∈ (V.coordinate i).carrier}

@[simp] theorem bot_mem_glued : (⊥ : generalWedge T) ∈ gluedCarrier T V := by
  trivial

@[simp] theorem tag_mem_glued (i : Fin (d+1)) (x : T i) :
    WedgeNode.embed T i x ∈ gluedCarrier T V ↔ x ∈ (V.coordinate i).carrier :=
  Iff.rfl

def gluedLevels : Nat → Nat
  | 0 => 0
  | k+1 => V.levels k + 1

theorem gluedLevels_strict : StrictMono (gluedLevels T V) := by
  intro k l h
  cases k with
  | zero =>
    cases l with
    | zero => omega
    | succ l => simp [gluedLevels]
  | succ k =>
    cases l with
    | zero => omega
    | succ l =>
      have h' := V.levels_strictMono (show k < l by omega)
      simp only [gluedLevels]
      omega

/-- Reassemble the given vector under the new common root. Check
predecessor completeness and unique successors, including the three
new-root cones. -/
noncomputable def glue : StrongSubtree (generalWedge T) where
  carrier := gluedCarrier T V
  levels := gluedLevels T V
  levels_strictMono := gluedLevels_strict T V
  root := ⊥
  root_mem := bot_mem_glued T V
  root_level := (generalWedge T).level_root
  root_below := fun _ _ => bot_le
  carrier_levels := by
    intro z hz
    rcases z with _ | ⟨i,x⟩
    · exact ⟨0,(generalWedge T).level_root⟩
    · change WedgeNode.embed T i x ∈ gluedCarrier T V at hz
      obtain ⟨k,hk⟩ := (V.coordinate i).carrier_levels x
        ((tag_mem_glued T V i x).mp hz)
      refine ⟨k+1,?_⟩
      change (generalWedge T).level (WedgeNode.embed T i x) = V.levels k+1
      rw [generalWedge_rank T i x,hk,V.synchronized i]
  predecessor_exists := by
    intro k z hz hlev
    cases k with
    | zero =>
      exact ⟨⊥,bot_mem_glued T V,(generalWedge T).level_root,bot_le⟩
    | succ k =>
      rcases z with _ | ⟨i,x⟩
      · change (generalWedge T).level (⊥ : generalWedge T) = V.levels (k+1)+1 at hlev
        rw [(generalWedge T).level_root] at hlev
        omega
      · change WedgeNode.embed T i x ∈ gluedCarrier T V at hz
        change (generalWedge T).level (WedgeNode.embed T i x) = V.levels (k+1)+1 at hlev
        rw [generalWedge_rank T i x] at hlev
        have hx : (T i).level x = (V.coordinate i).levels (k+1) := by
          rw [V.synchronized i]
          omega
        obtain ⟨y,hy,hl,hyx⟩ := (V.coordinate i).predecessor_exists k x
          ((tag_mem_glued T V i x).mp hz) hx
        refine ⟨WedgeNode.embed T i y,(tag_mem_glued T V i y).mpr hy,?_,
          (WedgeNode.embed_le_embed_iff T i y x).mpr hyx⟩
        change (generalWedge T).level (WedgeNode.embed T i y) = V.levels k+1
        rw [generalWedge_rank T i y,hl,V.synchronized i]
  successor_unique := by
    intro k x hx hl y hxy
    cases k with
    | zero =>
      have hroot : x = (⊥ : generalWedge T) := by
        symm
        apply (generalWedge T).eq_of_le_of_level_eq bot_le
        rw [(generalWedge T).level_root]
        exact hl.symm
      subst x
      rcases y with _ | ⟨i,y⟩
      · exact (lt_irrefl _ hxy.lt).elim
      · change (⊥ : generalWedge T) ⋖ WedgeNode.embed T i y at hxy
        have hy := bot_cover_tag_root T i y hxy
        subst y
        let R := V.coordinate i
        refine ⟨WedgeNode.embed T i R.root,⟨
          (tag_mem_glued T V i R.root).mpr R.root_mem,?_,
          (WedgeNode.embed_le_embed_iff T i ⊥ R.root).mpr bot_le⟩,?_⟩
        · change (generalWedge T).level (WedgeNode.embed T i R.root) = V.levels 0+1
          rw [generalWedge_rank T i R.root,R.root_level]
          exact congrArg (fun k : Nat => k+1) (congrFun (V.synchronized i) 0)
        · intro z hz
          obtain ⟨w,hw⟩ := GeneralWedgeCoordinates.tag_above T i ⊥ z hz.2.2
          have hmem : w ∈ R.carrier := (tag_mem_glued T V i w).mp
            (by rw [hw]; exact hz.1)
          have hlev := hz.2.1
          change (generalWedge T).level z = V.levels 0+1 at hlev
          rw [← hw,generalWedge_rank T i w] at hlev
          have hEq : R.root = w := by
            apply (T i).eq_of_le_of_level_eq (R.root_below w hmem)
            rw [R.root_level]
            change (V.coordinate i).levels 0 = (T i).level w
            rw [V.synchronized i]
            omega
          rw [← hw,hEq]
    | succ k =>
      rcases x with _ | ⟨i,x⟩
      · change (generalWedge T).level (⊥ : generalWedge T) = V.levels k+1 at hl
        rw [(generalWedge T).level_root] at hl
        omega
      · change WedgeNode.embed T i x ∈ gluedCarrier T V at hx
        change (generalWedge T).level (WedgeNode.embed T i x) = V.levels k+1 at hl
        change WedgeNode.embed T i x ⋖ y at hxy
        obtain ⟨u,rfl⟩ := GeneralWedgeCoordinates.tag_above T i x y hxy.le
        let R := V.coordinate i
        have hxl : (T i).level x = R.levels k := by
          rw [generalWedge_rank T i x] at hl
          change (T i).level x = (V.coordinate i).levels k
          rw [V.synchronized i]
          omega
        obtain ⟨w,hw,hu⟩ := R.successor_unique k x
          ((tag_mem_glued T V i x).mp hx) hxl u (tag_cover_reflect T i hxy)
        refine ⟨WedgeNode.embed T i w,⟨(tag_mem_glued T V i w).mpr hw.1,?_,
          (WedgeNode.embed_le_embed_iff T i u w).mpr hw.2.2⟩,?_⟩
        · change (generalWedge T).level (WedgeNode.embed T i w) = V.levels (k+1)+1
          rw [generalWedge_rank T i w,hw.2.1]
          exact congrArg (fun j : Nat => j+1) (congrFun (V.synchronized i) (k+1))
        · intro z hz
          obtain ⟨v,hv⟩ := GeneralWedgeCoordinates.tag_above T i u z hz.2.2
          have hlev := hz.2.1
          change (generalWedge T).level z = V.levels (k+1)+1 at hlev
          rw [← hv,generalWedge_rank T i v] at hlev
          have hlv : (T i).level v = R.levels (k+1) := by
            change (T i).level v = (V.coordinate i).levels (k+1)
            rw [V.synchronized i]
            omega
          have he := hu v ⟨(tag_mem_glued T V i v).mp (by rw [hv]; exact hz.1),
            hlv,(WedgeNode.embed_le_embed_iff T i u v).mp (by rw [hv]; exact hz.2.2)⟩
          rw [← hv,he]

@[simp] theorem glue_root : (glue T V).root = ⊥ := rfl

theorem vector_glue : GeneralWedgeCoordinates.vector T (glue T V) (glue_root T V) = V := by
  apply StrongVectorSubtree.ext_coordinate
  intro i
  apply StrongSubtree.ext_carrier
  rfl

theorem glue_vector (S : StrongSubtree (generalWedge T)) (hr : S.root = ⊥) :
    glue T (GeneralWedgeCoordinates.vector T S hr) = S := by
  apply StrongSubtree.ext_carrier
  ext z
  rcases z with _ | ⟨i,x⟩
  · constructor
    · intro _
      change (⊥ : generalWedge T) ∈ S.carrier
      exact hr ▸ S.root_mem
    · intro _
      exact bot_mem_glued _ _
  · rfl

noncomputable def rootedEquiv :
    StrongVectorSubtree T ≃ {S : StrongSubtree (generalWedge T) // S.root = ⊥} where
  toFun V := ⟨glue T V,glue_root T V⟩
  invFun S := GeneralWedgeCoordinates.vector T S.val S.property
  left_inv := vector_glue T
  right_inv := fun S => Subtype.ext (glue_vector T S.val S.property)

theorem glue_refines_iff (W : StrongVectorSubtree T) :
    (glue T V).Refines (glue T W) ↔ V.Refines W := by
  constructor
  · intro h i x hx
    exact (tag_mem_glued T W i x).mp (h ((tag_mem_glued T V i x).mpr hx))
  · intro h z hz
    rcases z with _ | ⟨i,x⟩
    · exact bot_mem_glued _ _
    · exact h i hz

theorem glue_tag_initialPart (n : Nat) (i : Fin (d+1)) (x : T i) :
    WedgeNode.embed T i x ∈ (glue T V).initialPart (n+1) ↔
      x ∈ (V.coordinate i).initialPart n := by
  constructor
  · rintro ⟨hx,k,hk,hl⟩
    cases k with
    | zero =>
      change (generalWedge T).level (WedgeNode.embed T i x) = 0 at hl
      rw [generalWedge_rank T i x] at hl
      omega
    | succ k =>
      change (generalWedge T).level (WedgeNode.embed T i x) = V.levels k+1 at hl
      rw [generalWedge_rank T i x] at hl
      refine ⟨(tag_mem_glued T V i x).mp hx,k,by omega,?_⟩
      rw [V.synchronized i]
      omega
  · rintro ⟨hx,k,hk,hl⟩
    refine ⟨(tag_mem_glued T V i x).mpr hx,k+1,by omega,?_⟩
    change (generalWedge T).level (WedgeNode.embed T i x) = V.levels k+1
    rw [generalWedge_rank T i x,hl,V.synchronized i]

theorem glue_bot_initialPart (n : Nat) :
    (⊥ : generalWedge T) ∈ (glue T V).initialPart (n+1) :=
  ⟨bot_mem_glued T V,0,Nat.zero_lt_succ n,(generalWedge T).level_root⟩

theorem glue_approx_iff (W : StrongVectorSubtree T) (n : Nat) :
    r (n+1) (glue T V) = r (n+1) (glue T W) ↔
      vectorApprox n V = vectorApprox n W := by
  constructor
  · intro he
    apply FiniteVectorApprox.ext_carriers
    intro i
    ext x
    change x ∈ (V.coordinate i).initialPart n ↔ x ∈ (W.coordinate i).initialPart n
    rw [← glue_tag_initialPart T V n i x,← glue_tag_initialPart T W n i x]
    have h := congrArg FiniteApprox.carrier he
    change (glue T V).initialPart (n+1) = (glue T W).initialPart (n+1) at h
    rw [h]
  · intro he
    apply FiniteApprox.ext_carrier
    ext z
    rcases z with _ | ⟨i,x⟩
    · exact iff_of_true (glue_bot_initialPart T V n) (glue_bot_initialPart T W n)
    · change WedgeNode.embed T i x ∈ (glue T V).initialPart (n+1) ↔
        WedgeNode.embed T i x ∈ (glue T W).initialPart (n+1)
      rw [glue_tag_initialPart,glue_tag_initialPart]
      have h := congrArg (fun a : FiniteVectorApprox T n => a.carriers i) he
      change (V.coordinate i).initialPart n = (W.coordinate i).initialPart n at h
      rw [h]

/-- Vector neighborhoods correspond to scalar ones with one
additional fixed level. -/
theorem glue_neighborhood_iff (W A : StrongVectorSubtree T) (n : Nat) :
    glue T V ∈ BasicNeighborhood (r (n+1) (glue T A)) (glue T W) ↔
      V ∈ VectorBasicNeighborhood (vectorApprox n A) W := by
  exact and_congr (glue_refines_iff T V W) (glue_approx_iff T V A n)

end GeneralVectorWedge

end ThreeUniformDiaries.DenseMatrix.Appendix
