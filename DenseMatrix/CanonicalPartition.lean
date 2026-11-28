import DenseMatrix.CanonicalLeafSets
import DenseMatrix.UniformTRRamsey

/-! The new canonical partition for finite subsets of leaves.
Uniform full-TR homogenization acts on literal finite support
shapes. The refined colours record both the original colour
and the OUTPUT support shape. Finite unavoidability then
turns the induced map on realized shapes into a permutation. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

namespace CanonicalPartition

variable {K : Ordered3Graph Nat} (D : RoleDiary K)
variable (m colors : Nat) [NeZero colors]
variable (χ : LeafSets K m → Fin colors)

abbrev Shapes (m : Nat) := BoundedShape (supportBound m)
abbrev Refined (m colors : Nat) := Fin colors × Shapes m

noncomputable def totalColour (L : Finset Nat) : Refined m colors := by
  classical
  exact if h : L.card = m ∧ ∀ x ∈ L, IsLeaf K x then
    (χ ⟨L,h⟩,leafShape K m ⟨L,h⟩)
  else (⟨0,Nat.pos_of_ne_zero (NeZero.ne colors)⟩,⟨⟨0,by omega⟩,fun _ _ _ => false⟩)

theorem totalColour_valid (L : LeafSets K m) :
    totalColour m colors χ L.val = (χ L,leafShape K m L) := by
  classical
  unfold totalColour
  rw [dif_pos L.property]

noncomputable def tupleLeaves (F : Nat → Nat) (c : Shapes m)
    (v : Fin c.1.val → Nat) : Finset Nat := by
  classical
  exact (frameLeaves (boundedShapeGraph c) c.1.val).image
    (fun i => if hi : i < c.1.val then F (v ⟨i,hi⟩) else 0)

include D in
/-- On an actual finite support tuple the colour domain
recovers precisely the selected leaves, not all support
vertices. -/
theorem tupleLeaves_actual (L : LeafSets K m) (F g : Nat → Nat)
    (c : Shapes m) (hc : c = leafShape K m L) :
    tupleLeaves m F c (fun i => g (finiteSupportIndexTotal (finiteLeafMeetSupport K L.val) i.val)) =
      L.val.image (F ∘ g) := by
  classical
  subst c
  let S := finiteLeafMeetSupport K L.val
  have hc : boundedShapeGraph (leafShape K m L) = finiteSupportGraph K S :=
    shapeGraph_support K L.val _ _
  change (frameLeaves (boundedShapeGraph (leafShape K m L)) S.card).image
      (fun i => if hi : i < S.card then F (g (finiteSupportIndexTotal S i)) else 0) = _
  rw [hc]
  have he : (frameLeaves (finiteSupportGraph K S) S.card).image
      (fun i => if hi : i < S.card then F (g (finiteSupportIndexTotal S i)) else 0) =
      (frameLeaves (finiteSupportGraph K S) S.card).image
        ((F ∘ g) ∘ finiteSupportIndexTotal S) := by
    apply Finset.image_congr
    intro i hi
    have hh := (mem_frameLeaves (finiteSupportGraph K S) S.card i).mp hi
    simp [hh.2.1,Function.comp_def]
  rw [he,← Finset.image_image,frameLeaves_image_support D L.val L.property.2]

include D in
theorem refined_homogeneous (F : markerGeneric.graph.Embedding K)
    (hF : ∀ i, IsLeaf K (F i)) :
    ∃ w : K.Embedding K, (∀ i, IsLeaf K (w i)) ∧
      ∀ L M : LeafSets K m, leafShape K m L = leafShape K m M →
        totalColour m colors χ (L.val.image w.toFun) =
          totalColour m colors χ (M.val.image w.toFun) := by
  classical
  obtain ⟨p,hp⟩ := generic_exactTR markerGeneric K 3 (diary_same_marker_prefix D)
  let I := Shapes m
  let J : Finset I := Finset.univ.filter (fun c => 3 ≤ c.1.val)
  let N := Fintype.card (Refined m colors)
  let e := Fintype.equivFin (Refined m colors)
  have hN : 0 < N := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨(⟨0,Nat.pos_of_ne_zero (NeZero.ne colors)⟩,⟨⟨0,by omega⟩,fun _ _ _ => false⟩)⟩
  letI : NeZero N := ⟨ne_of_gt hN⟩
  let colour (c : I) (v : Fin c.1.val → Nat) : Fin N :=
    e (totalColour m colors χ (tupleLeaves m F.toFun c v))
  obtain ⟨g,hg,hm⟩ := finite_family_fullTR markerGeneric 3 N J
    (fun c => c.1.val) boundedShapeGraph
    (fun c hc => (Finset.mem_filter.mp hc).2) colour
  let w : K.Embedding K :=
    ⟨fun i => F (g (p i)),F.strictMono.comp (hg.1.comp hp.1),by
      intro a b c hab hbc
      exact (hp.2.2.1 a b c hab hbc).trans
        ((hg.2.2.1 _ _ _ (hp.1 hab) (hp.1 hbc)).trans
          (F.edge_iff (hg.1 (hp.1 hab)) (hg.1 (hp.1 hbc))))⟩
  refine ⟨w,fun i => hF (g (p i)),?_⟩
  intro L M hLM
  let c := leafShape K m L
  have hMc : leafShape K m M = c := hLM.symm
  let S := finiteLeafMeetSupport K L.val
  let T := finiteLeafMeetSupport K M.val
  have hsize : c.1.val = S.card := rfl
  have hsize' : c.1.val = T.card := by rw [← hMc]; rfl
  have hG : boundedShapeGraph c = finiteSupportGraph K S :=
    shapeGraph_support K L.val _ _
  have hG' : boundedShapeGraph c = finiteSupportGraph K T := by
    rw [← hMc]
    exact shapeGraph_support K M.val _ _
  have hc : c ∈ J := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,(finiteLeafMeetSupport_reindex_markers K L.val).1⟩
  let a := p ∘ finiteSupportIndexTotal S
  let b := p ∘ finiteSupportIndexTotal T
  have ha : FiniteTR (boundedShapeGraph c) markerGeneric.graph c.1.val 3 a := by
    rw [hG,hsize]
    exact FiniteTR.postcomp hp (finite_support_fullTR D L.val L.property.2).2
  have hb : FiniteTR (boundedShapeGraph c) markerGeneric.graph c.1.val 3 b := by
    rw [hG',hsize']
    exact FiniteTR.postcomp hp (finite_support_fullTR D M.val M.property.2).2
  have he := e.injective (hm c hc a b ha hb)
  change totalColour m colors χ (tupleLeaves m F.toFun c
    (fun t => (g ∘ p) (finiteSupportIndexTotal S t.val))) =
    totalColour m colors χ (tupleLeaves m F.toFun c
    (fun t => (g ∘ p) (finiteSupportIndexTotal T t.val))) at he
  rw [tupleLeaves_actual D m L F.toFun (g ∘ p) c rfl,
    tupleLeaves_actual D m M F.toFun (g ∘ p) c hMc.symm] at he
  exact he

include D in
/-- Canonical partition on the actual diary self-embedding
range, for all m-element leaf subsets simultaneously. -/
theorem canonical (hu : UniversalRange K {x | IsLeaf K x}) :
    ∃ h : Nat → Nat, ∃ hh : ExactTR K K 3 h,
      ∃ hl : ∀ x, IsLeaf K x → IsLeaf K (h x),
      ∀ L M : LeafSets K m,
        leafShape K m (LeafSets.map h hh.1.injective hl L) =
          leafShape K m (LeafSets.map h hh.1.injective hl M) →
        χ (LeafSets.map h hh.1.injective hl L) =
          χ (LeafSets.map h hh.1.injective hl M) := by
  obtain ⟨F,hF⟩ := ordered_generic_leaf_range {x | IsLeaf K x} (fun _ h => h) hu
  obtain ⟨w,hw,hm⟩ := refined_homogeneous D m colors χ F hF
  let R := w.toFun '' {x | IsLeaf K x}
  have hR : ∀ x ∈ R, IsLeaf K x := by
    rintro x ⟨y,hy,rfl⟩
    exact hw y
  have huR := ordered_image_universal w (fun i _ => hw i) hu
  let W : LeafSets K m → LeafSets K m := LeafSets.map w.toFun w.strictMono.injective (fun i _ => hw i)
  have hconst : ∀ L M : LeafSets K m, leafShape K m L = leafShape K m M →
      (χ (W L),leafShape K m (W L)) = (χ (W M),leafShape K m (W M)) := by
    intro L M he
    have h := hm L M he
    change totalColour m colors χ (W L).val = totalColour m colors χ (W M).val at h
    rwa [totalColour_valid,totalColour_valid] at h
  have hsurj : ∀ L : LeafSets K m, ∃ M, leafShape K m (W M) = leafShape K m L := by
    intro L
    obtain ⟨M,hMr,hshape⟩ := leafShape_unavoidable D m L R hR huR
    obtain ⟨P,hP⟩ := leafSet_preimage w.toFun w.strictMono.injective (fun i _ => hw i)
      M hMr
    exact ⟨P,by change leafShape K m (W P) = _; rw [show W P = M from hP]; exact hshape⟩
  have hcanon := canonical_of_refined_colour (leafShape K m) χ W hconst hsurj
  obtain ⟨h,hh,hr⟩ := countable_unavoidability D D R hR huR
  have hl : ∀ x, IsLeaf K x → IsLeaf K (h x) := fun x hx => hR _ (hr x hx)
  refine ⟨h,hh,hl,?_⟩
  intro L M he
  let L' := LeafSets.map h hh.1.injective hl L
  let M' := LeafSets.map h hh.1.injective hl M
  have hL : ∀ x ∈ L'.val, x ∈ R := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact hr y (L.property.2 y hy)
  have hM : ∀ x ∈ M'.val, x ∈ R := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact hr y (M.property.2 y hy)
  obtain ⟨A,hA⟩ := leafSet_preimage w.toFun w.strictMono.injective (fun i _ => hw i) L' hL
  obtain ⟨B,hB⟩ := leafSet_preimage w.toFun w.strictMono.injective (fun i _ => hw i) M' hM
  have ha : W A = L' := hA
  have hb : W B = M' := hB
  have hc : leafShape K m (W A) = leafShape K m (W B) := by rw [ha,hb]; exact he
  have hc' := hcanon A B hc
  rw [ha,hb] at hc'
  exact hc'

end CanonicalPartition
end ThreeUniformDiaries.DenseMatrix
