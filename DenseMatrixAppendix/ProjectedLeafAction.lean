import DenseMatrixAppendix.HistoryProjection
import DenseMatrixAppendix.RelativeTR
import DenseMatrix.DiaryEmbedding
import DenseMatrix.FiniteTailAvoidance

/-! Candidate leaf images for the history projection and exact
relative factorization on leaves. Extension to genuine diary maps
is a separate geometric theorem. Once that extension is established,
the checked uniqueness of diary maps supplies full factorization.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Milliken Milliken.GeneralTree Ordered3Graph DiaryLeafPriority BlockLabels

namespace Projection

variable {c n : Nat} (B : Base c n)

/-- Read a history node using the anchored initial frontier. The
default below c is never used by the tail of a stem-fixed map. -/
noncomputable def projectNode (p : oneTower.Node) : Nat := by
  classical
  exact if h : c ≤ p.rank then
    leafVertex ⟨translate (c := c) (n := n) p.rank,
      tableAt B p.rank h p.data,by have h' := B.n_ge; unfold translate; omega,
      tableAt_permitted B p.rank h p.data⟩
  else 0

theorem projectNode_isLeaf (p : oneTower.Node) (h : c ≤ p.rank) :
    IsLeaf blockGraph (projectNode B p) := by
  classical
  unfold projectNode
  rw [dif_pos h]
  exact leaf_role _

noncomputable def tailLabel (S : HistorySelection) (H : Ordered3Graph Nat) (x : Nat)
    (hx : c ≤ S.level x) : Label :=
  ⟨translate (c := c) (n := n) (S.level x),
    tableAt B (S.level x) hx (S.mapOne x (oneHistory H x x)),
    by have h := B.n_ge; unfold translate; omega,
    tableAt_permitted B _ _ _⟩

theorem projectNode_tailLabel (S : HistorySelection) (H : Ordered3Graph Nat) (x : Nat)
    (hx : c ≤ S.level x) :
    projectNode B (S.oneNode x (oneHistory H x x)) = leafVertex (tailLabel B S H x hx) := by
  classical
  unfold projectNode tailLabel HistorySelection.oneNode
  rw [dif_pos hx]
  rfl

noncomputable def leafAction (S : HistorySelection) (H : Ordered3Graph Nat) (x : Nat) : Nat :=
  if x < c then x else projectNode B (S.oneNode x (oneHistory H x x))

theorem leafAction_fixed (S : HistorySelection) (H : Ordered3Graph Nat) (x : Nat)
    (hx : x < c) : leafAction B S H x = x := if_pos hx

theorem leafAction_tail (S : HistorySelection) (H : Ordered3Graph Nat) (x : Nat)
    (hx : c ≤ x) :
    leafAction B S H x = leafVertex
      (tailLabel B S H x (hx.trans (strictMono_nat_ge S.level S.increasing x))) := by
  rw [leafAction,if_neg (not_lt_of_ge hx),projectNode_tailLabel]

theorem leafAction_tail_order (S : HistorySelection) (H : Ordered3Graph Nat) (x y : Nat)
    (hx : c ≤ x) (hxy : x < y) :
    leafAction B S H x < leafAction B S H y := by
  rw [leafAction_tail B S H x hx,leafAction_tail B S H y (hx.trans hxy.le)]
  apply (leafVertex_lt_iff _ _).mpr
  apply Or.inl
  exact translate_strict (n := n) (hx.trans (strictMono_nat_ge S.level S.increasing x))
    (S.increasing hxy)

/-- Leaf images on the tail are actual block leaves. -/
theorem leafAction_tail_role (S : HistorySelection) (H : Ordered3Graph Nat) (x : Nat)
    (hx : c ≤ x) : IsLeaf blockGraph (leafAction B S H x) := by
  rw [leafAction_tail B S H x hx]
  exact leaf_role _

/-- The projection has finite-stem dependence before extending it
to split images. The value of each actual split image will then
depend on finitely many witnessing leaf images. -/
theorem leafAction_prefix (H : Ordered3Graph Nat) (U V : Reservoir)
    (hu : U.root = ⊥) (hv : V.root = ⊥)
    (h : Nat) (he : r (h+1) U = r (h+1) V) (x : Nat) (hx : x < h) :
    leafAction B (HistoryRealization.ofWedge U hu).S H x =
      leafAction B (HistoryRealization.ofWedge V hv).S H x := by
  unfold leafAction
  split
  · rfl
  · apply congrArg (projectNode B)
    exact HistoryRealization.same_one _ _ h
      (HistoryRealization.sameFrontiers_of_stem U V hu hv h he)
      x (oneHistory H x x) hx

/-- The genuine infinite converse and composition imply exact
factorization of the candidate projected leaf maps. Unlike a
mere padding argument, this uses the SAME projection base on
both sides of the composition, for arbitrary inner exact TR maps. -/
theorem leafAction_factorization (H K : Ordered3Graph Nat)
    (a : Nat → Nat) (ha : ExactTR H K c a)
    (U : Reservoir) (hu : U.root = ⊥)
    (hU : r (c+1) U = r (c+1) (identityStrongSubtree (wedge3 historyFactors))) :
    ∃ V : Reservoir, ∃ hv : V.root = ⊥,
      V.Refines U ∧ r (c+1) V = r (c+1) (identityStrongSubtree (wedge3 historyFactors)) ∧
      leafAction B (HistoryRealization.ofWedge V hv).S H =
        leafAction B (HistoryRealization.ofWedge U hu).S K ∘ a := by
  let I : Set Nat := Set.univ
  have hd : ConversePicture.Downward I := fun _ _ _ _ => Set.mem_univ _
  obtain ⟨S,hs,hstem,hlev,hpres⟩ :=
    HistoryRealization.converse_reservoir H K a ha.1 I hd
      (fun x _ y _ => ha.2.2.2.1 x y)
      (fun x _ y _ z _ w _ => ha.2.2.2.2 x y z w)
      c ha.2.1
  obtain ⟨V,hv,hVU,hVstem,hcomp⟩ :=
    HistoryRealization.composition_reservoir U S hu hs c hU hstem
  refine ⟨V,hv,hVU,hVstem,?_⟩
  funext x
  change leafAction B (HistoryRealization.ofWedge V hv).S H x =
    leafAction B (HistoryRealization.ofWedge U hu).S K (a x)
  by_cases hx : x < c
  · rw [ha.2.1 x hx,leafAction_fixed B _ _ x hx,leafAction_fixed B _ _ x hx]
  · have hx' : c ≤ a x := (Nat.le_of_not_gt hx).trans (strictMono_nat_ge a ha.1 x)
    unfold leafAction
    rw [if_neg hx,if_neg (not_lt_of_ge hx')]
    apply congrArg (projectNode B)
    have hone := HistoryRealization.oneRecursion (HistoryRealization.ofWedge S hs)
      H K a I hd ha.1 (fun i j k _ _ _ hij hjk => ha.2.2.1 i j k hij hjk)
      hpres x x (Set.mem_univ x) (Set.mem_univ x) le_rfl
    rw [HistoryRealization.composition_one _ _ _ hcomp,hone]
    rfl

/-- Once the projected leaf actions lift to exact diary maps,
their equality on leaves implies equality everywhere. This is
the final algebraic step of lem:app-factor. -/
theorem lift_factorization {H K L : Ordered3Graph Nat} (D : RoleDiary H)
    (c : Nat) (hc : 3 ≤ c) (f g a : Nat → Nat)
    (hf : ExactTR K L c f) (hg : ExactTR H L c g) (ha : ExactTR H K c a)
    (h : ∀ x, IsLeaf H x → g x = f (a x)) :
    g = f ∘ a := by
  have hfa := hf.comp ha
  exact diary_embedding_unique D g (f ∘ a)
    (fun i hi => hg.2.1 i (hi.trans_le hc))
    (fun i hi => hfa.2.1 i (hi.trans_le hc))
    (fun x y _ _ => (hg.2.2.2.1 x y).symm)
    (fun x y _ _ => (hfa.2.2.2.1 x y).symm)
    (fun x y z w hxy hzw _ _ _ _ => (hg.2.2.2.2 x y z w hxy hzw).symm)
    (fun x y z w hxy hzw _ _ _ _ => (hfa.2.2.2.2 x y z w hxy hzw).symm)
    h

end Projection
end ThreeUniformDiaries.DenseMatrix.Appendix
