import DenseMatrixAppendix.IntrinsicLocal

/-!
# Spectator obstruction: the independent amalgamation argument

Separate the padded-copy construction from the finite contradiction.
The statements below use literal ambient histories, not just counts
or isomorphism classes of the frontiers. They do not assume any
amalgamation axiom or the anchored infinite Ramsey theorem.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority

namespace Frontier

/-- The approximation at a fixed nonempty source cut, including
the two realized ambient frontiers at the physical image cut. -/
def SameApprox (H K : Ordered3Graph Nat) (c : Nat) (f g : Nat → Nat) : Prop :=
  (∀ i < c, f i = g i) ∧
  oneFrontier H K f c (cut f c) = oneFrontier H K g c (cut f c) ∧
  twoFrontier H K f c (cut f c) = twoFrontier H K g c (cut f c)

theorem sameApprox_cut {H K : Ordered3Graph Nat} {c : Nat} {f g : Nat → Nat}
    (hc : 0 < c) (h : SameApprox H K c f g) : cut f c = cut g c := by
  unfold cut
  rw [h.1 _ (by omega)]

theorem sameApprox_trans {H K : Ordered3Graph Nat} {c : Nat} {f g t : Nat → Nat}
    (hc : 0 < c) (h : SameApprox H K c f g) (h' : SameApprox H K c g t) :
    SameApprox H K c f t := by
  have hcut := sameApprox_cut hc h
  refine ⟨fun i hi => (h.1 i hi).trans (h'.1 i hi),h.2.1.trans ?_,h.2.2.trans ?_⟩
  · rw [hcut]
    exact h'.2.1
  · rw [hcut]
    exact h'.2.2

/-- The padding construction only has to show agreement of the
corresponding active objects. Surjectivity onto each frontier is
then automatic, since the two embeddings have the same source. -/
theorem sameApprox_of_corresponding_types {H K : Ordered3Graph Nat}
    (c : Nat) (f g : Nat → Nat) (hp : ∀ i < c, f i = g i)
    (h1 : ∀ x, c ≤ x → IsLeaf H x →
      K.SameOneTypeBelow (cut f c) (f x) (g x))
    (h2 : ∀ x y, c ≤ x → x < y → IsLeaf H x → IsLeaf H y →
      K.SameTwoTypeBelow (cut f c) (f x) (f y) (g x) (g y)) :
    SameApprox H K c f g := by
  refine ⟨hp,?_,?_⟩
  · ext p
    constructor
    · rintro ⟨x,hx,hl,he⟩
      exact ⟨x,hx,hl,((oneHistory_eq_iff K _ _ _).mpr (h1 x hx hl)).symm.trans he⟩
    · rintro ⟨x,hx,hl,he⟩
      exact ⟨x,hx,hl,((oneHistory_eq_iff K _ _ _).mpr (h1 x hx hl)).trans he⟩
  · ext p
    constructor
    · rintro ⟨x,y,hx,hxy,hl,hl',he⟩
      exact ⟨x,y,hx,hxy,hl,hl',((pairHistory_eq_iff K _ _ _ _ _).mpr
        (h2 x y hx hxy hl hl')).symm.trans he⟩
    · rintro ⟨x,y,hx,hxy,hl,hl',he⟩
      exact ⟨x,y,hx,hxy,hl,hl',((pairHistory_eq_iff K _ _ _ _ _).mpr
        (h2 x y hx hxy hl hl')).trans he⟩

/-- Postcomposition by a map fixing the entire physical cut,
including omitted spectators, preserves the intrinsic approximation.
This differs from prefix-fixing PREcomposition in fixed_frontiers. -/
theorem postcompose_fixed_sameApprox {H K : Ordered3Graph Nat} {f j : Nat → Nat}
    (hf : StrictMono f) (c : Nat) (hc : 0 < c)
    (hj : ExactTR K K (cut f c) j) :
    SameApprox H K c f (j ∘ f) := by
  apply sameApprox_of_corresponding_types c f (j ∘ f)
  · intro i hi
    exact (hj.2.1 (f i) (before_cut hf c i hi)).symm
  · intro x hx _
    exact one_fixed (cut f c) hj (f x) ((cut_le hf c hc).trans (hf.monotone hx))
  · intro x y hx hxy _ _
    exact two_fixed (cut f c) hj (f x) (f y)
      ((cut_le hf c hc).trans (hf.monotone hx)) (hf hxy)

end Frontier

open Frontier

/-- The intrinsic neighborhood [a,Y] in enumeration coordinates.
The chosen representative a need not be a subcopy of Y. -/
def IntrinsicAt (H : Ordered3Graph Nat) (c : Nat) (a Y : Nat → Nat) :
    Set (Nat → Nat) :=
  {g | ExactTR H H 3 g ∧ Set.range g ⊆ Set.range Y ∧ SameApprox H H c a g}

theorem intrinsicAt_self {H : Ordered3Graph Nat} {a : Nat → Nat}
    (ha : ExactTR H H 3 a) (c : Nat) : a ∈ IntrinsicAt H c a a :=
  ⟨ha,Set.Subset.rfl,fun _ _ => rfl,rfl,rfl⟩

/-- Once the two padded copies and their spectator are constructed,
no exact self-copy fixing the physical cut can be an amalgamation.
The two copies need agree only at the recorded approximation.
All assumptions here are exposed; this is not the existence of the
padded copies, nor the full A.3(2)-ideal impossibility theorem. -/
theorem spectator_no_amalgamation {H : Ordered3Graph Nat} {c v p q : Nat}
    {f0 f1 j : Nat → Nat}
    (hc : 3 ≤ c) (hf0 : ExactTR H H 3 f0) (hf1 : ExactTR H H 3 f1)
    (hA : SameApprox H H c f0 f1)
    (hv : v < cut f0 c) (hvp : v < p) (hpq : p < q)
    (hp : IsLeaf H p) (hq : IsLeaf H q)
    (hp0 : p ∈ Set.range f0) (hq1 : q ∈ Set.range f1)
    (hcross : H.edge v p q)
    (hno : ∀ x y, v < x → x < y → x ∈ Set.range f0 → y ∈ Set.range f0 →
      IsLeaf H x → IsLeaf H y → ¬ H.edge v x y)
    (hj : ExactTR H H (cut f0 c) j) :
    ¬ IntrinsicAt H c f0 j ⊆ IntrinsicAt H c f0 f0 := by
  have hc' : 0 < c := by omega
  have hC : 3 ≤ cut f0 c := by
    have h := strictMono_nat_ge f0 hf0.1 (c-1)
    unfold cut
    omega
  have hj3 := hj.weaken hC
  have hj1 : ExactTR H H (cut f1 c) j := by
    rw [← sameApprox_cut hc' hA]
    exact hj
  have h0 : j ∘ f0 ∈ IntrinsicAt H c f0 j :=
    ⟨hj3.comp hf0,by rintro y ⟨x,rfl⟩; exact ⟨f0 x,rfl⟩,
      postcompose_fixed_sameApprox hf0.1 c hc' hj⟩
  have h1 : j ∘ f1 ∈ IntrinsicAt H c f0 j :=
    ⟨hj3.comp hf1,by rintro y ⟨x,rfl⟩; exact ⟨f1 x,rfl⟩,
      sameApprox_trans hc' hA (postcompose_fixed_sameApprox hf1.1 c hc' hj1)⟩
  intro hsub
  have hr0 := (hsub h0).2.1
  have hr1 := (hsub h1).2.1
  have hp' : j p ∈ Set.range f0 := by
    obtain ⟨x,hx⟩ := hp0
    exact hr0 ⟨x,congrArg j hx⟩
  have hq' : j q ∈ Set.range f0 := by
    obtain ⟨x,hx⟩ := hq1
    exact hr1 ⟨x,congrArg j hx⟩
  have hvj : j v = v := hj.2.1 v hv
  have hlt : v < j p := by simpa only [hvj] using hj.1 hvp
  have hpL : IsLeaf H (j p) :=
    (leaf_role_iff hj3.embedding (fun i hi => hj3.2.1 i hi) hp.1).mp hp
  have hqL : IsLeaf H (j q) :=
    (leaf_role_iff hj3.embedding (fun i hi => hj3.2.1 i hi) hq.1).mp hq
  have he := (hj.2.2.1 v p q hvp hpq).mp hcross
  rw [hvj] at he
  exact hno (j p) (j q) hlt (hj.1 hpq) hp' hq' hpL hqL he

end ThreeUniformDiaries.DenseMatrix.Appendix
