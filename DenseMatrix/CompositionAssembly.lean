import DenseMatrix.CompositionRecursion
import DenseMatrix.ConverseAssembly

/-!
# The actual composite strong reservoir

Complete the images of the three inner strong carriers under the
outer canonical tower maps, with the selected-level map measured
in the outer scalar reservoir. This is the full composition
lemma, for infinite reservoirs; finite approximations are
handled by finite-stem independence.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Milliken Milliken.GeneralTree

namespace HistoryRealization

theorem wedge_level_fixed (U : StrongSubtree (wedge3 historyFactors))
    (n : Nat) (hu : r (n+1) U = r (n+1) (identityStrongSubtree (wedge3 historyFactors)))
    (i : Nat) (hi : i < n+1) : U.levels i = i := by
  have he := WedgeCoordinates.stem_sourceLevel_eq historyFactors
    (identityStrongSubtree (wedge3 historyFactors)) U i (n+1) hu (by omega)
  obtain ⟨x,hx⟩ := U.sourceLevel_nonempty i
  have hx' : x ∈ (identityStrongSubtree (wedge3 historyFactors)).sourceLevel i := by rw [← he]; exact hx
  exact hx.2.symm.trans hx'.2

theorem wedge_selection_fixed (U : StrongSubtree (wedge3 historyFactors))
    (hr : U.root = ⊥) (n : Nat)
    (hu : r (n+1) U = r (n+1) (identityStrongSubtree (wedge3 historyFactors)))
    (i : Nat) (hi : i < n) : (ofWedge U hr).S.level i = i := by
  rw [ofWedge_level,wedge_level_fixed U n hu (i+1) (by omega)]
  omega

theorem tower_carrier_rank {T : HistoryTower} (M : T.TowerMap)
    (B : StrongSubtree T.ambient) (x : T.Node) (hx : x ∈ B.carrier) :
    ∃ i, M.node x ∈ M.target.sourceLevel (B.levels i) := by
  obtain ⟨i,hi⟩ := B.carrier_levels x hx
  have hr : x.rank = B.levels i := (T.ambient_rank x).symm.trans hi
  exact ⟨i,by rw [← hr]; exact M.node_mem x⟩

theorem composition_reservoir
    (U S : StrongSubtree (wedge3 historyFactors))
    (hu : U.root = ⊥) (hs : S.root = ⊥) (n : Nat)
    (hU : r (n+1) U = r (n+1) (identityStrongSubtree (wedge3 historyFactors)))
    (hS : r (n+1) S = r (n+1) (identityStrongSubtree (wedge3 historyFactors))) :
    ∃ V : StrongSubtree (wedge3 historyFactors), ∃ hv : V.root = ⊥,
      V.Refines U ∧ r (n+1) V = r (n+1) (identityStrongSubtree (wedge3 historyFactors)) ∧
      CompositePicture (ofWedge U hu) (ofWedge S hs) (ofWedge V hv) := by
  let R := ofWedge U hu
  let A := ofWedge S hs
  let P := R.pairMap.node '' A.P.carrier
  let Q := R.oneMap.node '' A.Q.carrier
  let B := R.enumMap.node '' A.B.carrier
  let D := WedgePicture.join historyFactors P Q B
  let a := A.S.level
  let l := WedgePicture.shift a
  have hm : ∀ x ∈ D, ∀ y ∈ D, x ⊓ y ∈ D :=
    WedgePicture.meet_closed historyFactors P Q B
      (R.pairMap.image_meet_closed A.P.carrier (fun _ hx _ hy => StrongGeometry.inf_mem A.P hx hy))
      (R.oneMap.image_meet_closed A.Q.carrier (fun _ hx _ hy => StrongGeometry.inf_mem A.Q hx hy))
      (R.enumMap.image_meet_closed A.B.carrier (fun _ hx _ hy => StrongGeometry.inf_mem A.B hx hy))
  have hD : ∀ z ∈ D, ∃ k, z ∈ U.sourceLevel (l k) := by
    intro z hz
    change z ∈ WedgePicture.join historyFactors P Q B at hz
    simp only [WedgePicture.join,Set.mem_union,Set.mem_singleton_iff,Set.mem_image] at hz
    rcases hz with rfl | ⟨x,⟨p,hp,rfl⟩,rfl⟩ | ⟨x,⟨q,hq,rfl⟩,rfl⟩ | ⟨x,⟨b,hb,rfl⟩,rfl⟩
    · exact ⟨0,by rw [← hu]; exact ⟨U.root_mem,U.root_level⟩⟩
    · obtain ⟨i,hi⟩ := tower_carrier_rank R.pairMap A.P p hp
      have hi' : R.pairMap.node p ∈ R.P.sourceLevel (a i) := by
        change R.pairMap.node p ∈ R.P.sourceLevel (A.P.levels i) at hi
        rw [A.pLevels] at hi
        exact hi
      exact ⟨i+1,(ofWedge_pair_source U hu (a i) _).mp hi'⟩
    · obtain ⟨i,hi⟩ := tower_carrier_rank R.oneMap A.Q q hq
      have hi' : R.oneMap.node q ∈ R.Q.sourceLevel (a i) := by
        change R.oneMap.node q ∈ R.Q.sourceLevel (A.Q.levels i) at hi
        rw [A.qLevels] at hi
        exact hi
      exact ⟨i+1,(ofWedge_one_source U hu (a i) _).mp hi'⟩
    · obtain ⟨i,hi⟩ := tower_carrier_rank R.enumMap A.B b hb
      have hi' : R.enumMap.node b ∈ R.B.sourceLevel (a i) := by
        change R.enumMap.node b ∈ R.B.sourceLevel (A.B.levels i) at hi
        rw [A.bLevels] at hi
        exact hi
      exact ⟨i+1,(ofWedge_enum_source U hu (a i) _).mp hi'⟩
  obtain ⟨V,hVU,hlev,hcontain⟩ :=
    PictureCompletion.exists_strong_completion U l (WedgePicture.shift_strictMono a A.S.increasing)
      rfl D hD hm
  have hlevel (i : Nat) : V.levels i = U.levels (l i) := congrFun hlev i
  have hv : V.root = ⊥ :=
    (StrongGeometry.root_eq_of_refines_of_level_eq V U hVU (hlevel 0)).trans hu
  have hstem : r (n+1) V = r (n+1) U := by
    apply StrongGeometry.stem_eq_of_refines_of_levels V U hVU
    intro i hi
    have he := WedgePicture.shift_fixes a n (wedge_selection_fixed S hs n hS) i hi
    rw [hlevel]
    exact congrArg U.levels he
  refine ⟨V,hv,hVU,hstem.trans hU,?_,?_,?_⟩
  · intro i p
    let z := R.pairMap.node (A.S.pairNode i p)
    apply (ofWedge_pair_source V hv i z).mpr
    refine ⟨hcontain (WedgePicture.pair_mem historyFactors (show z ∈ P from
      ⟨A.S.pairNode i p,(A.pair_mem i p).1,rfl⟩)),?_⟩
    have hz : z ∈ R.P.sourceLevel (a i) := R.pairMap.node_mem (A.S.pairNode i p)
    have hh := ((ofWedge_pair_source U hu (a i) z).mp hz).2
    exact hh.trans (hlevel (i+1)).symm
  · intro i p
    let z := R.oneMap.node (A.S.oneNode i p)
    apply (ofWedge_one_source V hv i z).mpr
    refine ⟨hcontain (WedgePicture.one_mem historyFactors (show z ∈ Q from
      ⟨A.S.oneNode i p,(A.one_mem i p).1,rfl⟩)),?_⟩
    have hz : z ∈ R.Q.sourceLevel (a i) := R.oneMap.node_mem (A.S.oneNode i p)
    have hh := ((ofWedge_one_source U hu (a i) z).mp hz).2
    exact hh.trans (hlevel (i+1)).symm
  · intro i p
    let z := R.enumMap.node (A.S.enumNode i p)
    apply (ofWedge_enum_source V hv i z).mpr
    refine ⟨hcontain (WedgePicture.enum_mem historyFactors (show z ∈ B from
      ⟨A.S.enumNode i p,(A.enum_mem i p).1,rfl⟩)),?_⟩
    have hz : z ∈ R.B.sourceLevel (a i) := R.enumMap.node_mem (A.S.enumNode i p)
    have hh := ((ofWedge_enum_source U hu (a i) z).mp hz).2
    exact hh.trans (hlevel (i+1)).symm

/-- Literal composition of canonical hat maps, with actual
rooted scalar reservoirs and no assumed composition axiom. -/
theorem wedge_composition
    (U S : StrongSubtree (wedge3 historyFactors))
    (hu : U.root = ⊥) (hs : S.root = ⊥) (n : Nat)
    (hU : r (n+1) U = r (n+1) (identityStrongSubtree (wedge3 historyFactors)))
    (hS : r (n+1) S = r (n+1) (identityStrongSubtree (wedge3 historyFactors))) :
    ∃ V : StrongSubtree (wedge3 historyFactors), ∃ hv : V.root = ⊥,
      V.Refines U ∧ r (n+1) V = r (n+1) (identityStrongSubtree (wedge3 historyFactors)) ∧
      (∀ i p, (ofWedge V hv).S.hatNode i p =
        (ofWedge U hu).S.hatNode ((ofWedge S hs).S.level i)
          ((ofWedge S hs).S.mapVertex i p)) := by
  obtain ⟨V,hv,hVU,hstem,h⟩ := composition_reservoir U S hu hs n hU hS
  exact ⟨V,hv,hVU,hstem,composition_hat (ofWedge U hu) (ofWedge S hs) (ofWedge V hv) h⟩

end HistoryRealization
end ThreeUniformDiaries.DenseMatrix
