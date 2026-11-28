import DenseMatrix.ConverseRecursion
import DenseMatrix.WedgePicture

/-!
# The genuine converse reservoir

For a finite or infinite initial segment of the source, the
prescribed histories form actual meet-closed pictures. Complete
their tagged union inside the identity wedge on the shifted
level map. Fixed initial levels follow from refinement geometry,
so they need not be added by hand to the picture.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Milliken Milliken.GeneralTree Ordered3Graph

namespace HistoryRealization

theorem ofWedge_level (V : StrongSubtree (wedge3 historyFactors))
    (hroot : V.root = ⊥) (i : Nat) :
    (ofWedge V hroot).S.level i = V.levels (i+1)-1 := rfl

theorem ofWedge_pair_source (V : StrongSubtree (wedge3 historyFactors))
    (hroot : V.root = ⊥) (i : Nat) (p : pairTower.Node) :
    p ∈ (ofWedge V hroot).P.sourceLevel i ↔
      WedgeNode.embed historyFactors 0 p ∈ V.sourceLevel (i+1) :=
  WedgeCoordinates.coordinate_sourceLevel historyFactors V hroot 0 i p

theorem ofWedge_one_source (V : StrongSubtree (wedge3 historyFactors))
    (hroot : V.root = ⊥) (i : Nat) (p : oneTower.Node) :
    p ∈ (ofWedge V hroot).Q.sourceLevel i ↔
      WedgeNode.embed historyFactors 1 p ∈ V.sourceLevel (i+1) :=
  WedgeCoordinates.coordinate_sourceLevel historyFactors V hroot 1 i p

theorem ofWedge_enum_source (V : StrongSubtree (wedge3 historyFactors))
    (hroot : V.root = ⊥) (i : Nat) (p : enumTower.Node) :
    p ∈ (ofWedge V hroot).B.sourceLevel i ↔
      WedgeNode.embed historyFactors 2 p ∈ V.sourceLevel (i+1) :=
  WedgeCoordinates.coordinate_sourceLevel historyFactors V hroot 2 i p

theorem converse_reservoir (H K : Ordered3Graph Nat) (a : Nat → Nat)
    (ha : StrictMono a) (I : Set Nat) (hd : ConversePicture.Downward I)
    (hOne : ∀ x ∈ I, ∀ y ∈ I,
      K.oneMeetLevel (a x) (a y) = a (H.oneMeetLevel x y))
    (hTwo : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, ∀ w ∈ I, x < y → z < w →
      K.twoMeetLevel (a x) (a y) (a z) (a w) = a (H.twoMeetLevel x y z w))
    (n : Nat) (hfix : ∀ i < n, a i = i) :
    ∃ V : StrongSubtree (wedge3 historyFactors), ∃ hroot : V.root = ⊥,
      r (n+1) V = r (n+1) (identityStrongSubtree (wedge3 historyFactors)) ∧
      (∀ i, (ofWedge V hroot).S.level i = a i) ∧
      Prescribed (ofWedge V hroot) K a I := by
  let T := historyFactors
  let A := identityStrongSubtree (wedge3 T)
  let P := ConversePicture.pair K a I
  let Q := ConversePicture.one K a I
  let B := ConversePicture.enumeration K a I
  let D := WedgePicture.join T P Q B
  have hm : ∀ x ∈ D, ∀ y ∈ D, x ⊓ y ∈ D :=
    WedgePicture.meet_closed T P Q B
      (ConversePicture.pair_meet_closed H K a ha.monotone I hd hTwo)
      (ConversePicture.one_meet_closed H K a ha.monotone I hd hOne)
      (ConversePicture.enum_meet_closed K a ha.monotone I hd)
  have hD : ∀ z ∈ D, ∃ k, z ∈ A.sourceLevel (WedgePicture.shift a k) := by
    apply WedgePicture.identity_selected T a P Q B
    · intro x hx
      obtain ⟨i,_,hi⟩ := ConversePicture.pair_selected_rank K a I x hx
      exact ⟨i,(pairTower.ambient_rank x).trans hi⟩
    · intro x hx
      obtain ⟨i,_,hi⟩ := ConversePicture.one_selected_rank K a I x hx
      exact ⟨i,(oneTower.ambient_rank x).trans hi⟩
    · intro x hx
      obtain ⟨i,_,hi⟩ := ConversePicture.enum_selected_rank K a I x hx
      exact ⟨i,(enumTower.ambient_rank x).trans hi⟩
  obtain ⟨V,hVA,hlev,hcontain⟩ := PictureCompletion.exists_strong_completion
    A (WedgePicture.shift a) (WedgePicture.shift_strictMono a ha) rfl D hD hm
  have hlevel (i : Nat) : V.levels i = WedgePicture.shift a i :=
    congrFun hlev i
  have hroot : V.root = ⊥ := by
    have hh : (wedge3 T).level (⊥ : wedge3 T) = (wedge3 T).level V.root := by
      rw [(wedge3 T).level_root,V.root_level,hlevel 0]
      rfl
    exact ((wedge3 T).eq_of_le_of_level_eq bot_le hh).symm
  have hstem : r (n+1) V = r (n+1) A :=
    StrongGeometry.stem_eq_of_refines_of_levels V A hVA (n+1)
      (fun i hi => (hlevel i).trans (WedgePicture.shift_fixes a n hfix i hi))
  refine ⟨V,hroot,hstem,?_,?_⟩
  · intro i
    rw [ofWedge_level,hlevel]
    change a i+1-1 = a i
    omega
  · refine ⟨?_,?_,?_⟩
    · intro i x y hi hx hy hix hxy
      let p := pairTower.nodeAt (a i) (pairHistory K (a i) (a x) (a y))
      apply (ofWedge_pair_source V hroot i p).mpr
      refine ⟨hcontain (WedgePicture.pair_mem T (show p ∈ P from
        ⟨i,x,y,hi,hx,hy,hix,hxy,rfl⟩)),?_⟩
      change (wedge3 T).level (WedgeNode.embed T 0 p) = V.levels (i+1)
      exact (wedge3_rank T 0 p).trans
        ((congrArg (fun k : Nat => k+1)
          (show (T 0).level p = a i from pairTower.nodeAt_ambient_rank _ _)).trans
          (hlevel (i+1)).symm)
    · intro i x hi hx hix
      let p := oneTower.nodeAt (a i) (oneHistory K (a i) (a x))
      apply (ofWedge_one_source V hroot i p).mpr
      refine ⟨hcontain (WedgePicture.one_mem T (show p ∈ Q from
        ⟨i,x,hi,hx,hix,rfl⟩)),?_⟩
      change (wedge3 T).level (WedgeNode.embed T 1 p) = V.levels (i+1)
      exact (wedge3_rank T 1 p).trans
        ((congrArg (fun k : Nat => k+1)
          (show (T 1).level p = a i from oneTower.nodeAt_ambient_rank _ _)).trans
          (hlevel (i+1)).symm)
    · intro i hi
      let p := enumTower.nodeAt (a i) (enumHistory K (a i))
      apply (ofWedge_enum_source V hroot i p).mpr
      refine ⟨hcontain (WedgePicture.enum_mem T (show p ∈ B from ⟨i,hi,rfl⟩)),?_⟩
      change (wedge3 T).level (WedgeNode.embed T 2 p) = V.levels (i+1)
      exact (wedge3_rank T 2 p).trans
        ((congrArg (fun k : Nat => k+1)
          (show (T 2).level p = a i from enumTower.nodeAt_ambient_rank _ _)).trans
          (hlevel (i+1)).symm)

/-- The actual finite/infinite converse: no completion or
prescribed-membership hypothesis remains. -/
theorem converse_factorization (H K : Ordered3Graph Nat) (a : Nat → Nat)
    (ha : StrictMono a) (I : Set Nat) (hd : ConversePicture.Downward I)
    (hEdge : ∀ i x y, i ∈ I → x ∈ I → y ∈ I → i < x → x < y →
      (H.edge i x y ↔ K.edge (a i) (a x) (a y)))
    (hOne : ∀ x ∈ I, ∀ y ∈ I,
      K.oneMeetLevel (a x) (a y) = a (H.oneMeetLevel x y))
    (hTwo : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, ∀ w ∈ I, x < y → z < w →
      K.twoMeetLevel (a x) (a y) (a z) (a w) = a (H.twoMeetLevel x y z w))
    (n : Nat) (hfix : ∀ i < n, a i = i) :
    ∃ V : StrongSubtree (wedge3 historyFactors), ∃ hroot : V.root = ⊥,
      r (n+1) V = r (n+1) (identityStrongSubtree (wedge3 historyFactors)) ∧
      (∀ i, (ofWedge V hroot).S.level i = a i) ∧
      (∀ i ∈ I, (ofWedge V hroot).S.hatNode i (enumHistory H (i+1)) =
        enumTower.nodeAt (a i+1) (enumHistory K (a i+1))) := by
  obtain ⟨V,hr,hs,hl,hp⟩ :=
    converse_reservoir H K a ha I hd hOne hTwo n hfix
  exact ⟨V,hr,hs,hl,fun i hi =>
    (ofWedge V hr).converse_hat H K a I hd ha hEdge hp i hi⟩

end HistoryRealization
end ThreeUniformDiaries.DenseMatrix
