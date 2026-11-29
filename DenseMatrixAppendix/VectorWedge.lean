import DenseMatrix.WedgeCoordinates
import DenseMatrixAppendix.SouslinField
import Milliken.GeneralTree.ApproximationSystem

/-!
# Literal vector reservoirs as fixed-root scalar wedges

The reverse map to WedgeCoordinates.vector installs the coordinate
trees without thinning levels or changing branching. The empty vector
approximation corresponds to the singleton artificial root, not the
empty scalar approximation.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Milliken Milliken.GeneralTree RamseySpace
namespace VectorWedge
variable (T : Fin 3 → AmbientTree)

theorem tag_lt (i : Fin 3) {x y : T i} (h : x < y) :
    WedgeNode.embed T i x < WedgeNode.embed T i y :=
  lt_of_le_of_ne ((WedgeNode.embed_le_embed_iff T i x y).mpr h.le)
    (fun he => h.ne (WedgeCoordinates.tag_injective T i he))

theorem tag_cover_reflect (i : Fin 3) {x y : T i}
    (h : WedgeNode.embed T i x ⋖ WedgeNode.embed T i y) : x ⋖ y := by
  refine ⟨lt_of_le_of_ne ((WedgeNode.embed_le_embed_iff T i x y).mp h.le)
    (fun he => h.lt.ne (congrArg (WedgeNode.embed T i) he)),?_⟩
  intro z hx hz
  exact h.2 (tag_lt T i hx) (tag_lt T i hz)

theorem bot_cover_tag_root (i : Fin 3) (y : T i)
    (h : (⊥ : wedge3 T) ⋖ WedgeNode.embed T i y) : y = ⊥ := by
  by_contra hy
  have hp := Order.pred_eq_of_covBy h
  change WedgeNode.parent T (WedgeNode.embed T i y) = ⊥ at hp
  rw [WedgeNode.parent_embed_nonroot T i y hy] at hp
  exact WedgeCoordinates.tag_ne_bot T i (Order.pred y) hp

variable (V : StrongVectorSubtree T)

def gluedCarrier : Set (wedge3 T) :=
  {z | match z with
    | none => True
    | some ⟨i,x⟩ => x ∈ (V.coordinate i).carrier}

@[simp] theorem bot_mem_glued : (⊥ : wedge3 T) ∈ gluedCarrier T V := by
  trivial

@[simp] theorem tag_mem_glued (i : Fin 3) (x : T i) :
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
noncomputable def glue : StrongSubtree (wedge3 T) where
  carrier := gluedCarrier T V
  levels := gluedLevels T V
  levels_strictMono := gluedLevels_strict T V
  root := ⊥
  root_mem := bot_mem_glued T V
  root_level := (wedge3 T).level_root
  root_below := fun _ _ => bot_le
  carrier_levels := by
    intro z hz
    rcases z with _ | ⟨i,x⟩
    · exact ⟨0,(wedge3 T).level_root⟩
    · change WedgeNode.embed T i x ∈ gluedCarrier T V at hz
      obtain ⟨k,hk⟩ := (V.coordinate i).carrier_levels x
        ((tag_mem_glued T V i x).mp hz)
      refine ⟨k+1,?_⟩
      change (wedge3 T).level (WedgeNode.embed T i x) = V.levels k+1
      rw [wedge3_rank T i x,hk,V.synchronized i]
  predecessor_exists := by
    intro k z hz hlev
    cases k with
    | zero =>
      exact ⟨⊥,bot_mem_glued T V,(wedge3 T).level_root,bot_le⟩
    | succ k =>
      rcases z with _ | ⟨i,x⟩
      · change (wedge3 T).level (⊥ : wedge3 T) = V.levels (k+1)+1 at hlev
        rw [(wedge3 T).level_root] at hlev
        omega
      · change WedgeNode.embed T i x ∈ gluedCarrier T V at hz
        change (wedge3 T).level (WedgeNode.embed T i x) = V.levels (k+1)+1 at hlev
        rw [wedge3_rank T i x] at hlev
        have hx : (T i).level x = (V.coordinate i).levels (k+1) := by
          rw [V.synchronized i]
          omega
        obtain ⟨y,hy,hl,hyx⟩ := (V.coordinate i).predecessor_exists k x
          ((tag_mem_glued T V i x).mp hz) hx
        refine ⟨WedgeNode.embed T i y,(tag_mem_glued T V i y).mpr hy,?_,
          (WedgeNode.embed_le_embed_iff T i y x).mpr hyx⟩
        change (wedge3 T).level (WedgeNode.embed T i y) = V.levels k+1
        rw [wedge3_rank T i y,hl,V.synchronized i]
  successor_unique := by
    intro k x hx hl y hxy
    cases k with
    | zero =>
      have hroot : x = (⊥ : wedge3 T) := by
        symm
        apply (wedge3 T).eq_of_le_of_level_eq bot_le
        rw [(wedge3 T).level_root]
        exact hl.symm
      subst x
      rcases y with _ | ⟨i,y⟩
      · exact (lt_irrefl _ hxy.lt).elim
      · change (⊥ : wedge3 T) ⋖ WedgeNode.embed T i y at hxy
        have hy := bot_cover_tag_root T i y hxy
        subst y
        let R := V.coordinate i
        refine ⟨WedgeNode.embed T i R.root,⟨
          (tag_mem_glued T V i R.root).mpr R.root_mem,?_,
          (WedgeNode.embed_le_embed_iff T i ⊥ R.root).mpr bot_le⟩,?_⟩
        · change (wedge3 T).level (WedgeNode.embed T i R.root) = V.levels 0+1
          rw [wedge3_rank T i R.root,R.root_level]
          exact congrArg (fun k : Nat => k+1) (congrFun (V.synchronized i) 0)
        · intro z hz
          obtain ⟨w,hw⟩ := WedgeCoordinates.tag_above T i ⊥ z hz.2.2
          have hmem : w ∈ R.carrier := (tag_mem_glued T V i w).mp
            (by rw [hw]; exact hz.1)
          have hlev := hz.2.1
          change (wedge3 T).level z = V.levels 0+1 at hlev
          rw [← hw,wedge3_rank T i w] at hlev
          have hEq : R.root = w := by
            apply (T i).eq_of_le_of_level_eq (R.root_below w hmem)
            rw [R.root_level]
            change (V.coordinate i).levels 0 = (T i).level w
            rw [V.synchronized i]
            omega
          rw [← hw,hEq]
    | succ k =>
      rcases x with _ | ⟨i,x⟩
      · change (wedge3 T).level (⊥ : wedge3 T) = V.levels k+1 at hl
        rw [(wedge3 T).level_root] at hl
        omega
      · change WedgeNode.embed T i x ∈ gluedCarrier T V at hx
        change (wedge3 T).level (WedgeNode.embed T i x) = V.levels k+1 at hl
        change WedgeNode.embed T i x ⋖ y at hxy
        obtain ⟨u,rfl⟩ := WedgeCoordinates.tag_above T i x y hxy.le
        let R := V.coordinate i
        have hxl : (T i).level x = R.levels k := by
          rw [wedge3_rank T i x] at hl
          change (T i).level x = (V.coordinate i).levels k
          rw [V.synchronized i]
          omega
        obtain ⟨w,hw,hu⟩ := R.successor_unique k x
          ((tag_mem_glued T V i x).mp hx) hxl u (tag_cover_reflect T i hxy)
        refine ⟨WedgeNode.embed T i w,⟨(tag_mem_glued T V i w).mpr hw.1,?_,
          (WedgeNode.embed_le_embed_iff T i u w).mpr hw.2.2⟩,?_⟩
        · change (wedge3 T).level (WedgeNode.embed T i w) = V.levels (k+1)+1
          rw [wedge3_rank T i w,hw.2.1]
          exact congrArg (fun j : Nat => j+1) (congrFun (V.synchronized i) (k+1))
        · intro z hz
          obtain ⟨v,hv⟩ := WedgeCoordinates.tag_above T i u z hz.2.2
          have hlev := hz.2.1
          change (wedge3 T).level z = V.levels (k+1)+1 at hlev
          rw [← hv,wedge3_rank T i v] at hlev
          have hlv : (T i).level v = R.levels (k+1) := by
            change (T i).level v = (V.coordinate i).levels (k+1)
            rw [V.synchronized i]
            omega
          have he := hu v ⟨(tag_mem_glued T V i v).mp (by rw [hv]; exact hz.1),
            hlv,(WedgeNode.embed_le_embed_iff T i u v).mp (by rw [hv]; exact hz.2.2)⟩
          rw [← hv,he]

@[simp] theorem glue_root : (glue T V).root = ⊥ := rfl

theorem vector_glue : WedgeCoordinates.vector T (glue T V) (glue_root T V) = V := by
  apply StrongVectorSubtree.ext_coordinate
  intro i
  apply StrongSubtree.ext_carrier
  rfl

theorem glue_vector (S : StrongSubtree (wedge3 T)) (hr : S.root = ⊥) :
    glue T (WedgeCoordinates.vector T S hr) = S := by
  apply StrongSubtree.ext_carrier
  ext z
  rcases z with _ | ⟨i,x⟩
  · constructor
    · intro _
      change (⊥ : wedge3 T) ∈ S.carrier
      exact hr ▸ S.root_mem
    · intro _
      exact bot_mem_glued _ _
  · rfl

noncomputable def rootedEquiv :
    StrongVectorSubtree T ≃ {S : StrongSubtree (wedge3 T) // S.root = ⊥} where
  toFun V := ⟨glue T V,glue_root T V⟩
  invFun S := WedgeCoordinates.vector T S.val S.property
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

theorem glue_tag_initialPart (n : Nat) (i : Fin 3) (x : T i) :
    WedgeNode.embed T i x ∈ (glue T V).initialPart (n+1) ↔
      x ∈ (V.coordinate i).initialPart n := by
  constructor
  · rintro ⟨hx,k,hk,hl⟩
    cases k with
    | zero =>
      change (wedge3 T).level (WedgeNode.embed T i x) = 0 at hl
      rw [wedge3_rank T i x] at hl
      omega
    | succ k =>
      change (wedge3 T).level (WedgeNode.embed T i x) = V.levels k+1 at hl
      rw [wedge3_rank T i x] at hl
      refine ⟨(tag_mem_glued T V i x).mp hx,k,by omega,?_⟩
      rw [V.synchronized i]
      omega
  · rintro ⟨hx,k,hk,hl⟩
    refine ⟨(tag_mem_glued T V i x).mpr hx,k+1,by omega,?_⟩
    change (wedge3 T).level (WedgeNode.embed T i x) = V.levels k+1
    rw [wedge3_rank T i x,hl,V.synchronized i]

theorem glue_bot_initialPart (n : Nat) :
    (⊥ : wedge3 T) ∈ (glue T V).initialPart (n+1) :=
  ⟨bot_mem_glued T V,0,Nat.zero_lt_succ n,(wedge3 T).level_root⟩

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

end VectorWedge
end ThreeUniformDiaries.DenseMatrix.Appendix
