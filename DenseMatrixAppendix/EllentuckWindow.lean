import DenseMatrixAppendix.SouslinField

/-!
# Full Ellentuck theorem on an approximation window

A shift of approximation indices is harmless only when every point
with the shifted initial approximation lies in the image. This is
the precise condition used for a fixed-stem vector reservoir in
the root-adjoined scalar wedge. Transport actual topological Baire
and meagre sets, not just metric-open generators.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open RamseySpace
open scoped Topology

universe u v w z

structure WindowEmbedding (S : ApproximationSystem.{u,v})
    (A : ApproximationSystem.{w,z}) (d : Nat) where
  map : S.Point → A.Point
  injective : Function.Injective map
  order_iff : ∀ x y, A.le (map x) (map y) ↔ S.le x y
  approx_iff : ∀ n x y, A.approx (d+n) (map x) = A.approx (d+n) (map y) ↔
    S.approx n x = S.approx n y
  range_of_approx : ∀ y x, A.approx d y = A.approx d (map x) →
    y ∈ Set.range map

namespace WindowEmbedding
variable {S : ApproximationSystem.{u,v}} {A : ApproximationSystem.{w,z}}
variable {d : Nat} (e : WindowEmbedding S A d)

theorem approx_le (P : ApproximationSystem) {x y : P.Point} {m n : Nat}
    (h : P.approx n x = P.approx n y) (hm : m ≤ n) :
    P.approx m x = P.approx m y := by
  by_cases he : m = n
  · subst m
    exact h
  · exact P.coherent h m (lt_of_le_of_ne hm he)

/-- A whole source neighborhood maps onto a whole scalar neighborhood,
not merely into a homogeneous scalar set. -/
theorem neighborhood_image (n : Nat) (x B : S.Point) :
    e.map '' S.neighborhood (S.approx n x) B =
      A.neighborhood (A.approx (d+n) (e.map x)) (e.map B) := by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨(e.order_iff t B).mpr ht.1,(e.approx_iff n t x).mpr ht.2⟩
  · intro hy
    obtain ⟨t,rfl⟩ := e.range_of_approx y x (approx_le A hy.2 (by omega))
    exact ⟨t,⟨(e.order_iff t B).mp hy.1,(e.approx_iff n t x).mp hy.2⟩,rfl⟩

theorem closed_range :
    @IsClosed A.Point A.ellentuckTopology (Set.range e.map) := by
  letI : TopologicalSpace A.Point := A.ellentuckTopology
  constructor
  apply (A.isOpen_ellentuck_iff _).mpr
  intro y hy
  refine ⟨d,A.approx d y,y,A.self_mem_levelNeighborhood d y,?_⟩
  intro t ht htr
  obtain ⟨x,rfl⟩ := htr
  exact hy (e.range_of_approx y x ht.2.symm)

theorem open_map :
    @IsOpenMap S.Point A.Point S.ellentuckTopology A.ellentuckTopology e.map := by
  letI : TopologicalSpace S.Point := S.ellentuckTopology
  letI : TopologicalSpace A.Point := A.ellentuckTopology
  intro U hU
  apply (A.isOpen_ellentuck_iff _).mpr
  rintro y ⟨x,hx,rfl⟩
  obtain ⟨n,a,B,hxB,hsub⟩ := (S.isOpen_ellentuck_iff U).mp hU hx
  have hnb := e.neighborhood_image n x B
  refine ⟨d+n,A.approx (d+n) (e.map x),e.map B,?_,?_⟩
  · exact ⟨(e.order_iff x B).mpr hxB.1,rfl⟩
  · rw [← hnb,hxB.2]
    exact Set.image_mono hsub

theorem continuous :
    @Continuous S.Point A.Point S.ellentuckTopology A.ellentuckTopology e.map := by
  letI : TopologicalSpace S.Point := S.ellentuckTopology
  letI : TopologicalSpace A.Point := A.ellentuckTopology
  apply continuous_def.mpr
  intro U hU
  apply (S.isOpen_ellentuck_iff _).mpr
  intro x hx
  obtain ⟨n,a,B,hxB,hsub⟩ := (A.isOpen_ellentuck_iff U).mp hU hx
  refine ⟨n,S.approx n x,x,S.self_mem_levelNeighborhood n x,?_⟩
  intro t ht
  apply hsub
  exact ⟨A.le_trans ((e.order_iff t x).mpr ht.1) hxB.1,
    (approx_le A ((e.approx_iff n t x).mpr ht.2) (by omega)).trans hxB.2⟩

theorem open_embedding :
    @Topology.IsOpenEmbedding S.Point A.Point S.ellentuckTopology A.ellentuckTopology e.map := by
  letI : TopologicalSpace S.Point := S.ellentuckTopology
  letI : TopologicalSpace A.Point := A.ellentuckTopology
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    e.continuous e.injective e.open_map

/-- The closed image makes the category transfer particularly simple:
the closure of an image cannot acquire points outside the window. -/
theorem image_nowhereDense {X : Set S.Point}
    (h : @IsNowhereDense S.Point S.ellentuckTopology X) :
    @IsNowhereDense A.Point A.ellentuckTopology (e.map '' X) := by
  letI : TopologicalSpace S.Point := S.ellentuckTopology
  letI : TopologicalSpace A.Point := A.ellentuckTopology
  change interior (closure (e.map '' X)) = ∅
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hcl : closure (e.map '' X) ⊆ Set.range e.map :=
    closure_minimal (by rintro t ⟨x,_,rfl⟩; exact ⟨x,rfl⟩) e.closed_range
  obtain ⟨x,rfl⟩ := hcl (interior_subset hy)
  have hpre : e.map ⁻¹' interior (closure (e.map '' X)) ⊆ closure X := by
    intro t ht
    have hh : e.map t ∈ closure (e.map '' X) :=
      interior_subset (show e.map t ∈ interior (closure (e.map '' X)) from ht)
    have hh' : t ∈ e.map ⁻¹' closure (e.map '' X) := hh
    rw [← e.open_embedding.isEmbedding.closure_eq_preimage_closure_image X] at hh'
    exact hh'
  have hsub := interior_maximal hpre (isOpen_interior.preimage e.continuous)
  have hx : x ∈ interior (closure X) := hsub hy
  change interior (closure X) = ∅ at h
  rw [h] at hx
  exact hx

theorem image_meagre {X : Set S.Point}
    (h : @IsMeagre S.Point S.ellentuckTopology X) :
    @IsMeagre A.Point A.ellentuckTopology (e.map '' X) := by
  letI : TopologicalSpace S.Point := S.ellentuckTopology
  letI : TopologicalSpace A.Point := A.ellentuckTopology
  obtain ⟨F,hF,hFc,hEq⟩ := isMeagre_iff_eq_countable_union_isNowhereDense.mp h
  refine isMeagre_iff_eq_countable_union_isNowhereDense.mpr
    ⟨(fun s : Set S.Point => e.map '' s) '' F,?_,hFc.image _,?_⟩
  · rintro Z ⟨s,hs,rfl⟩
    exact e.image_nowhereDense (hF s hs)
  · rw [hEq]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨s,hs,hxs⟩ := Set.mem_sUnion.mp hx
      exact Set.mem_sUnion.mpr ⟨_,⟨s,hs,rfl⟩,⟨x,hxs,rfl⟩⟩
    · intro hy
      obtain ⟨Z,⟨s,hs,rfl⟩,x,hx,rfl⟩ := Set.mem_sUnion.mp hy
      exact ⟨x,Set.mem_sUnion.mpr ⟨s,hs,hx⟩,rfl⟩

theorem image_baire {X : Set S.Point}
    (h : @BaireMeasurableSet S.Point S.ellentuckTopology X) :
    @BaireMeasurableSet A.Point A.ellentuckTopology (e.map '' X) := by
  letI : TopologicalSpace S.Point := S.ellentuckTopology
  letI : TopologicalSpace A.Point := A.ellentuckTopology
  obtain ⟨U,hU,hEq⟩ := h.residualEq_isOpen
  let M : Set S.Point := {x | ¬ (x ∈ X ↔ x ∈ U)}
  have hm : IsMeagre M := by
    unfold IsMeagre
    rw [Filter.eventuallyEqSet_iff] at hEq
    have he : Mᶜ = {x : S.Point | x ∈ X ↔ x ∈ U} := by
      ext x
      simp [M]
    rwa [he]
  have hm' : IsMeagre (e.map '' M) := e.image_meagre hm
  apply (e.open_map U hU).baireMeasurableSet.congr
  rw [Filter.eventuallyEqSet_iff]
  unfold IsMeagre at hm'
  apply Filter.mem_of_superset hm'
  intro y hy
  change y ∉ e.map '' M at hy
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hn : x ∉ M := fun h => hy ⟨x,h,rfl⟩
    have ha : x ∈ X ↔ x ∈ U := by simpa [M] using hn
    exact ⟨x,ha.mpr hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    have hn : x ∉ M := fun h => hy ⟨x,h,rfl⟩
    have ha : x ∈ X ↔ x ∈ U := by simpa [M] using hn
    exact ⟨x,ha.mp hx,rfl⟩

theorem pullback_ramsey {X : Set A.Point}
    (h : IsRamseyOnBasicNeighborhoods (S := A) X) :
    IsRamseyOnBasicNeighborhoods (S := S) (e.map ⁻¹' X) := by
  intro n a B hne
  obtain ⟨x,hx⟩ := hne
  have hnb := e.neighborhood_image n x B
  have hne' : (A.neighborhood (A.approx (d+n) (e.map x)) (e.map B)).Nonempty :=
    ⟨e.map x,(e.order_iff x B).mpr hx.1,rfl⟩
  obtain ⟨y,hy,hhom⟩ := h _ _ hne'
  have hy' : y ∈ e.map '' S.neighborhood (S.approx n x) B := by
    rwa [hnb]
  obtain ⟨z,hz,rfl⟩ := hy'
  refine ⟨z,?_,?_⟩
  · rwa [hx.2] at hz
  · rw [← hx.2]
    rcases hhom with hsub | hdis
    · left
      intro t ht
      exact hsub ⟨(e.order_iff t z).mpr ht.1,(e.approx_iff n t x).mpr ht.2⟩
    · right
      rw [Set.disjoint_left] at hdis ⊢
      intro t ht htX
      exact hdis ⟨(e.order_iff t z).mpr ht.1,(e.approx_iff n t x).mpr ht.2⟩ htX

theorem pullback_null {X : Set A.Point}
    (h : IsRamseyNullOnBasicNeighborhoods (S := A) X) :
    IsRamseyNullOnBasicNeighborhoods (S := S) (e.map ⁻¹' X) := by
  intro n a B hne
  obtain ⟨x,hx⟩ := hne
  have hnb := e.neighborhood_image n x B
  have hne' : (A.neighborhood (A.approx (d+n) (e.map x)) (e.map B)).Nonempty :=
    ⟨e.map x,(e.order_iff x B).mpr hx.1,rfl⟩
  obtain ⟨y,hy,hdis⟩ := h _ _ hne'
  have hy' : y ∈ e.map '' S.neighborhood (S.approx n x) B := by
    rwa [hnb]
  obtain ⟨z,hz,rfl⟩ := hy'
  refine ⟨z,?_,?_⟩
  · rwa [hx.2] at hz
  · rw [← hx.2,Set.disjoint_left]
    intro t ht htX
    exact (Set.disjoint_left.mp hdis)
      ⟨(e.order_iff t z).mpr ht.1,(e.approx_iff n t x).mpr ht.2⟩ htX

include e in
theorem window_baire_iff (R : AbstractRamseySpace A) (hc : A.IsMetricallyClosed)
    (X : Set S.Point) :
    @BaireMeasurableSet S.Point S.ellentuckTopology X ↔
      IsRamseyOnBasicNeighborhoods (S := S) X := by
  refine ⟨?_,baire_of_basicRamsey⟩
  intro h
  have hr : IsRamseyOnBasicNeighborhoods (S := S) (e.map ⁻¹' (e.map '' X)) :=
    e.pullback_ramsey ((full_baire_iff R hc (e.map '' X)).mp (e.image_baire h))
  rwa [Set.preimage_image_eq _ e.injective] at hr

include e in
theorem window_meagre_iff (R : AbstractRamseySpace A) (hc : A.IsMetricallyClosed)
    (X : Set S.Point) :
    @IsMeagre S.Point S.ellentuckTopology X ↔
      IsRamseyNullOnBasicNeighborhoods (S := S) X := by
  letI : TopologicalSpace S.Point := S.ellentuckTopology
  refine ⟨?_,fun h => (nowhereDense_of_basicNull h).isMeagre⟩
  intro h
  have hr : IsRamseyNullOnBasicNeighborhoods (S := S) (e.map ⁻¹' (e.map '' X)) :=
    e.pullback_null ((full_meagre_iff R hc (e.map '' X)).mp (e.image_meagre h))
  rwa [Set.preimage_image_eq _ e.injective] at hr

include e in
theorem window_souslin (R : AbstractRamseySpace A) (hc : A.IsMetricallyClosed)
    (F : Souslin.Scheme S.Point) (h : ∀ s, IsRamseyOnBasicNeighborhoods (S := S) (F s)) :
    IsRamseyOnBasicNeighborhoods (S := S) (Souslin.operation F) := by
  have hA (s) : IsRamseyOnBasicNeighborhoods (S := A) (e.map '' F s) :=
    (full_baire_iff R hc _).mp (e.image_baire (baire_of_basicRamsey (h s)))
  have hr : IsRamseyOnBasicNeighborhoods (S := S)
      (e.map ⁻¹' Souslin.operation (fun s => e.map '' F s)) :=
    e.pullback_ramsey (basic_souslin R hc (fun s => e.map '' F s) hA)
  rw [souslin_preimage] at hr
  have he : (fun s => e.map ⁻¹' (e.map '' F s)) = F :=
    funext (fun s => Set.preimage_image_eq _ e.injective)
  rwa [he] at hr

include e in
theorem window_metric_souslin (R : AbstractRamseySpace A) (hc : A.IsMetricallyClosed)
    {X : Set S.Point} (h : MetricSouslin (S := S) X) :
    IsRamseyOnBasicNeighborhoods (S := S) X := by
  letI : TopologicalSpace S.Point := S.ellentuckTopology
  induction h with
  | generator h =>
    exact (e.window_baire_iff R hc _).mp
      (((S.isOpen_ellentuck_iff _).mpr (prefixOpen_ellentuck h)).baireMeasurableSet)
  | compl h ih =>
    exact (e.window_baire_iff R hc _).mp ((baire_of_basicRamsey ih).compl)
  | iUnion F h ih =>
    exact (e.window_baire_iff R hc _).mp
      (BaireMeasurableSet.iUnion (fun i => baire_of_basicRamsey (ih i)))
  | operation F h ih =>
    exact e.window_souslin R hc F ih

end WindowEmbedding
end ThreeUniformDiaries.DenseMatrix.Appendix
