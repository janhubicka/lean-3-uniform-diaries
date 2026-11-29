import DenseMatrixAppendix.AnchoredLift
import DenseMatrixAppendix.IntrinsicLocal
import DenseMatrix.CountableUnavoidability

/-! The full Souslin diary theorem from the actual anchored maps.

Both anchor modes use the same proof: arbitrary diaries at the
marker cut, and the block diary at a complete block boundary.
The colour lives on the literal subtype of exact TR maps. The
reservoir theorem is the checked full Abstract Ramsey theorem,
not a Borel-only theorem or a separate pigeonhole assumption.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Milliken Milliken.GeneralTree RamseySpace Ordered3Graph DiaryLeafPriority BlockLabels

namespace Projection

structure Anchor {c n : Nat} (B : Base c n) (H : Ordered3Graph Nat) where
  diary : RoleDiary H
  faithful : BaseFaithful B H
  markers : BaseMarkers B H
  cut : CorrectCut B
  past : ∀ (S : HistorySelection), S.Extends → (∀ j < c, S.level j = j) →
    PastData H c (leafAction B S H)

def markerAnchor (H : Ordered3Graph Nat) (D : RoleDiary H) : Anchor markerBase H :=
  ⟨D,markerBase_faithful H D,markerBase_markers H D,marker_correctCut,marker_past H D⟩

noncomputable def blockAnchor (k : Nat) : Anchor (blockBase k) blockGraph :=
  ⟨blockDiary,blockBase_faithful k,blockBase_markers k,block_correctCut k,block_past k⟩

def Stem (c : Nat) (U : Reservoir) : Prop :=
  r (c+1) U = r (c+1) (identityStrongSubtree (wedge3 historyFactors))

variable {c n : Nat} {B : Base c n} {H : Ordered3Graph Nat} (A : Anchor B H)

noncomputable def onStem (U : Reservoir) (hu : Stem c U) : Nat → Nat :=
  let hr := WedgeCoordinates.root_of_fixedStem historyFactors U c hu
  let R := HistoryRealization.ofWedge U hr
  fullAction B H R.S R.extension
    (HistoryRealization.wedge_selection_fixed U hr c hu)
    A.diary A.faithful A.markers

theorem onStem_exact (U : Reservoir) (hu : Stem c U) :
    ExactTR H blockGraph c (onStem A U hu) := by
  let hr := WedgeCoordinates.root_of_fixedStem historyFactors U c hu
  let R := HistoryRealization.ofWedge U hr
  have hfixed := HistoryRealization.wedge_selection_fixed U hr c hu
  exact fullAction_exact B H R.S R.extension hfixed A.diary A.faithful A.markers A.cut
    (A.past R.S R.extension hfixed)

theorem onStem_leaf (U : Reservoir) (hu : Stem c U) (x : Nat) (hx : IsLeaf H x) :
    onStem A U hu x =
      leafAction B (HistoryRealization.ofWedge U
        (WedgeCoordinates.root_of_fixedStem historyFactors U c hu)).S H x := by
  let hr := WedgeCoordinates.root_of_fixedStem historyFactors U c hu
  let R := HistoryRealization.ofWedge U hr
  exact fullAction_leaf B H R.S R.extension
    (HistoryRealization.wedge_selection_fixed U hr c hu) A.diary A.faithful A.markers x hx

theorem onStem_same_leaf (U V : Reservoir) (hu : Stem c U) (hv : Stem c V)
    (h : Nat) (he : r (h+1) U = r (h+1) V)
    (x : Nat) (hx : x < h) (hl : IsLeaf H x) :
    onStem A U hu x = onStem A V hv x := by
  rw [onStem_leaf A U hu x hl,onStem_leaf A V hv x hl]
  exact leafAction_prefix B H U V _ _ h he x hx

/-- A split is determined by finitely many witnessing leaves.
This proves finite-coordinate dependence of the actual lift,
even though the event was selected using classical choice. -/
theorem onStem_pointwise_bound (x : Nat) :
    ∃ h : Nat, ∀ U V : Reservoir, ∀ hu : Stem c U, ∀ hv : Stem c V,
      r (h+1) U = r (h+1) V → onStem A U hu x = onStem A V hv x := by
  by_cases hx : x < c
  · exact ⟨0,fun U V hu hv _ =>
      ((onStem_exact A U hu).2.1 x hx).trans ((onStem_exact A V hv).2.1 x hx).symm⟩
  · have hx3 : 3 ≤ x := B.c_ge.trans (Nat.le_of_not_gt hx)
    rcases A.diary.role_valid x hx3 with hl | ho | ht
    · exact ⟨x+1,fun U V hu hv he => onStem_same_leaf A U V hu hv _ he x (by omega) hl⟩
    · obtain ⟨a,b,ha,hb,_,_,hm⟩ := A.diary.one_split_witness x ho
      refine ⟨max a b+1,?_⟩
      intro U V hu hv he
      have h1 := onStem_same_leaf A U V hu hv _ he a (by omega) ha
      have h2 := onStem_same_leaf A U V hu hv _ he b (by omega) hb
      have hU := (onStem_exact A U hu).2.2.2.1 a b
      have hV := (onStem_exact A V hv).2.2.2.1 a b
      rw [hm] at hU hV
      rw [← hU,← hV,h1,h2]
    · obtain ⟨a,b,d,e,hab,hde,ha,hb,hd,he',_,_,hm⟩ := A.diary.two_split_witness x ht
      refine ⟨max b e+1,?_⟩
      intro U V hu hv he
      have h1 := onStem_same_leaf A U V hu hv _ he a (by omega) ha
      have h2 := onStem_same_leaf A U V hu hv _ he b (by omega) hb
      have h3 := onStem_same_leaf A U V hu hv _ he d (by omega) hd
      have h4 := onStem_same_leaf A U V hu hv _ he e (by omega) he'
      have hU := (onStem_exact A U hu).2.2.2.2 a b d e hab hde
      have hV := (onStem_exact A V hv).2.2.2.2 a b d e hab hde
      rw [hm] at hU hV
      rw [← hU,← hV,h1,h2,h3,h4]

/-- Extend by the identity outside the clopen fixed-stem region.
The extension is only used to pull back total-function sets;
the actual maps in the Ramsey conclusion are all in the region. -/
noncomputable def totalAction (U : Reservoir) : Nat → Nat := by
  classical
  exact if hu : Stem c U then onStem A U hu else id

theorem totalAction_stem (U : Reservoir) (hu : Stem c U) :
    totalAction A U = onStem A U hu := by
  classical
  simp [totalAction,hu]

theorem totalAction_exact (U : Reservoir) (hu : Stem c U) :
    ExactTR H blockGraph c (totalAction A U) := by
  rw [totalAction_stem A U hu]
  exact onStem_exact A U hu

theorem totalAction_prefix_bound (N : Nat) :
    ∃ h, ∀ U V : Reservoir, r (h+1) U = r (h+1) V →
      ∀ x < N, totalAction A U x = totalAction A V x := by
  classical
  choose m hm using onStem_pointwise_bound A
  let h := max c ((Finset.range N).sup m)
  refine ⟨h,?_⟩
  intro U V he x hx
  have hstem : r (c+1) U = r (c+1) V :=
    r_coherent_le U V (h+1) he (c+1) (by unfold h; omega)
  by_cases hu : Stem c U
  · have hv : Stem c V := hstem.symm.trans hu
    rw [totalAction_stem A U hu,totalAction_stem A V hv]
    have hxm : m x ≤ h := (Finset.le_sup (f := m) (Finset.mem_range.mpr hx)).trans
      (le_max_right _ _)
    exact hm x U V hu hv (r_coherent_le U V (h+1) he (m x+1) (by omega))
  · have hv : ¬ Stem c V := fun hv => hu (hstem.trans hv)
    simp [totalAction,hu,hv]

theorem totalAction_preimage_open (X : Set (Nat → Nat)) (hX : FunctionOpen X) :
    PrefixOpen (S := reservoirSystem) (totalAction A ⁻¹' X) := by
  intro U hU
  obtain ⟨N,hN⟩ := hX (totalAction A U) hU
  obtain ⟨h,hh⟩ := totalAction_prefix_bound A N
  refine ⟨h+1,?_⟩
  intro V he
  exact hN (totalAction A V) (hh U V he.symm)

theorem totalAction_preimage_souslin (X : Set (Nat → Nat)) (hX : FunctionSouslin X) :
    MetricSouslin (S := reservoirSystem) (totalAction A ⁻¹' X) :=
  hX.preimage (totalAction A) (fun X h => .generator (totalAction_preimage_open A X h))

/-- Full relative factorization on all vertices, obtained from
factorization on leaves and exact uniqueness of diary lifts. -/
theorem totalAction_factorization (E : Anchor B blockGraph)
    (a : Nat → Nat) (ha : ExactTR H blockGraph c a)
    (U : Reservoir) (hu : Stem c U) :
    ∃ V : Reservoir, V.Refines U ∧ Stem c V ∧
      totalAction A V = totalAction E U ∘ a := by
  have hr := WedgeCoordinates.root_of_fixedStem historyFactors U c hu
  obtain ⟨V,hv,hVU,hstem,hfactor⟩ :=
    leafAction_factorization B H blockGraph a ha U hr hu
  refine ⟨V,hVU,hstem,?_⟩
  apply lift_factorization A.diary c B.c_ge _ _ a
    (totalAction_exact E U hu) (totalAction_exact A V hstem) ha
  intro x hx
  have hax : IsLeaf blockGraph (a x) :=
    (leaf_role_iff ha.embedding (fun i hi => ha.2.1 i (hi.trans_le B.c_ge)) hx.1).mp hx
  change totalAction A V x = totalAction E U (a x)
  rw [totalAction_stem A V hstem,totalAction_stem E U hu,
    onStem_leaf A V hstem x hx,onStem_leaf E U hu (a x) hax]
  exact congrFun hfactor x

/-- The entire iterated metric Souslin field of genuine anchored
diary embeddings is Ramsey. The fixed prefix is never discarded. -/
theorem anchored_diary_souslin (sourceAnchor : Anchor B H) (E : Anchor B blockGraph) (colors : Nat)
    (χ : TRDomain H blockGraph c → Fin colors)
    (hχ : ∀ k, FunctionSouslinOn (TRDomain H blockGraph c) {a | χ a = k}) :
    ∃ f : Nat → Nat, ∃ hf : ExactTR blockGraph blockGraph c f,
      ∃ k : Fin colors, ∀ a : TRDomain H blockGraph c,
        χ ⟨f ∘ a.val,hf.comp a.property⟩ = k := by
  classical
  let Y := TRDomain H blockGraph c
  choose F hF htrace using fun k : Fin colors =>
    functionSouslin_trace Y {a | χ a = k} (hχ k)
  let I := identityStrongSubtree (wedge3 historyFactors)
  let stem := r (c+1) I
  let sets : Fin colors → Set Reservoir := fun k => totalAction sourceAnchor ⁻¹' F k
  have hram (k : Fin colors) :
      IsRamseyOnBasicNeighborhoods (S := reservoirSystem) (sets k) :=
    metric_souslin_ramsey (generalRamsey (wedge3 historyFactors))
      (generalIsMetricallyClosed (wedge3 historyFactors))
      (totalAction_preimage_souslin sourceAnchor _ (hF k))
  have hne : (reservoirSystem.neighborhood stem I).Nonempty :=
    ⟨I,reservoirSystem.self_mem_levelNeighborhood (c+1) I⟩
  obtain ⟨U,hU,hmono⟩ := decide_family (S := reservoirSystem) sets
    (Finset.univ : Finset (Fin colors)) (fun k _ => hram k) stem I hne
  have hu : Stem c U := hU.2
  let f := totalAction E U
  have hf := totalAction_exact E U hu
  let a₀ : Y := ⟨totalAction sourceAnchor U,totalAction_exact sourceAnchor U hu⟩
  let k := χ a₀
  have hmem : U ∈ sets k := by
    change a₀.val ∈ F k
    have h : a₀ ∈ (Subtype.val : Y → (Nat → Nat)) ⁻¹' F k := by
      rw [htrace k]
      rfl
    exact h
  have hsub : reservoirSystem.neighborhood stem U ⊆ sets k := by
    rcases hmono k (Finset.mem_univ _) with h | h
    · exact h
    · exact ((Set.disjoint_left.mp h) ⟨reservoirSystem.le_refl U,hu⟩ hmem).elim
  refine ⟨f,hf,k,?_⟩
  intro a
  obtain ⟨V,hVU,hstem,hfactor⟩ := totalAction_factorization sourceAnchor E a.val a.property U hu
  have hvB := hsub (show V ∈ reservoirSystem.neighborhood stem U from ⟨hVU,hstem⟩)
  change totalAction sourceAnchor V ∈ F k at hvB
  rw [hfactor] at hvB
  have ht : (⟨f ∘ a.val,hf.comp a.property⟩ : Y) ∈
      (Subtype.val : Y → (Nat → Nat)) ⁻¹' F k := hvB
  rw [htrace k] at ht
  exact ht

end Projection

/-- Countable-domain part of thm:app-diaries on an arbitrary
universal diary, using the previously checked unavoidability
theorem in both directions. The finite-domain part is already
covered by FiniteDiaryRamsey.diaries_ramsey. -/
theorem countable_diary_souslin {H K : Ordered3Graph Nat}
    (D : RoleDiary H) (E : RoleDiary K)
    (hu : UniversalRange K {x | IsLeaf K x}) (colors : Nat)
    (χ : TRDomain H K 3 → Fin colors)
    (hχ : ∀ k, FunctionSouslinOn (TRDomain H K 3) {a | χ a = k}) :
    ∃ f : Nat → Nat, ∃ hf : ExactTR K K 3 f,
      ∃ k : Fin colors, ∀ a : TRDomain H K 3,
        χ ⟨f ∘ a.val,hf.comp a.property⟩ = k := by
  obtain ⟨i,hi,_⟩ := countable_unavoidability E blockDiary _
    (fun _ h => h) block_universal_range
  obtain ⟨j,hj,_⟩ := countable_unavoidability blockDiary E _ (fun _ h => h) hu
  let X := TRDomain H blockGraph 3
  let Y := TRDomain H K 3
  have hmap (a : Nat → Nat) (ha : a ∈ X) : j ∘ a ∈ Y := hj.comp ha
  let p : X → Y := fun a => ⟨j ∘ a.val,hmap a.val a.property⟩
  let χ' := χ ∘ p
  have hχ' (k : Fin colors) : FunctionSouslinOn X {a | χ' a = k} :=
    (hχ k).preimage p (fun A hA => .generator (comp_preimage_open j hmap A hA))
  obtain ⟨g,hg,k,hmono⟩ := Projection.anchored_diary_souslin
    (Projection.markerAnchor H D) (Projection.markerAnchor blockGraph blockDiary) colors χ' hχ'
  refine ⟨j ∘ g ∘ i,hj.comp (hg.comp hi),k,?_⟩
  intro a
  have hh := hmono ⟨i ∘ a.val,hi.comp a.property⟩
  exact hh

theorem block_relative_souslin (k : Nat) :
    RelativeSelfRamsey blockGraph (BlockBoundary.start k) := by
  intro colors _ χ hχ
  exact Projection.anchored_diary_souslin
    (Projection.blockAnchor k) (Projection.blockAnchor k) colors χ hχ

/-- Intrinsic local theorem on the actual block-diary copy space,
for every complete cut, including the marker cut start 0 = 3.
No intrinsic A.3(2) assumption occurs. -/
theorem block_intrinsic_local_souslin {K : Ordered3Graph Nat}
    (k : Nat) (f : Nat → Nat) (hf : ExactTR blockGraph K 3 f)
    (colors : Nat) (hcolors : 0 < colors)
    (χ : IntrinsicNeighborhood blockGraph K (BlockBoundary.start k) f → Fin colors)
    (hχ : ∀ j, FunctionSouslinOn (IntrinsicNeighborhood blockGraph K (BlockBoundary.start k) f)
      {g | χ g = j}) :
    ∃ g : Nat → Nat, ∃ hg : g ∈ IntrinsicNeighborhood blockGraph K (BlockBoundary.start k) f,
      ∃ j : Fin colors,
        ∀ t : IntrinsicNeighborhood blockGraph K (BlockBoundary.start k) f,
          Set.range t.val ⊆ Set.range g → χ t = j :=
  intrinsic_local_of_relative (BlockBoundary.start k) (BlockBoundary.start_ge_three k)
    (block_relative_souslin k) f hf colors hcolors χ hχ

end ThreeUniformDiaries.DenseMatrix.Appendix
