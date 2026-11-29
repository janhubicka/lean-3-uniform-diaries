import DenseMatrixAppendix.SpectatorTransport

/-!
# Branching and the prefix-depth obstruction

Exact diary maps reflect equality of intrinsic approximations,
including the realized ambient frontiers. This is needed because
branching can involve different frontiers with the same vertex
prefix. Once the padded certificate exists, the A.2/A.3(2) and
ideal contradictions are purely structural.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority Frontier

namespace Frontier

theorem range_eq_iff_matches {I A B : Type*}
    (f0 f1 : I → A) (g0 g1 : I → B)
    (h : ∀ i j, f0 i = f1 j ↔ g0 i = g1 j) :
    Set.range f0 = Set.range f1 ↔ Set.range g0 = Set.range g1 := by
  constructor
  · intro he
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      have hm : f0 i ∈ Set.range f1 := by rw [← he]; exact ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := hm
      exact ⟨j,((h i j).mp hj.symm).symm⟩
    · rintro ⟨j,rfl⟩
      have hm : f1 j ∈ Set.range f0 := by rw [he]; exact ⟨j,rfl⟩
      obtain ⟨i,hi⟩ := hm
      exact ⟨i,(h i j).mp hi⟩
  · intro he
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      have hm : g0 i ∈ Set.range g1 := by rw [← he]; exact ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := hm
      exact ⟨j,((h i j).mpr hj.symm).symm⟩
    · rintro ⟨j,rfl⟩
      have hm : g1 j ∈ Set.range g0 := by rw [he]; exact ⟨j,rfl⟩
      obtain ⟨i,hi⟩ := hm
      exact ⟨i,(h i j).mpr hi⟩

abbrev FutureLeaf (H : Ordered3Graph Nat) (c : Nat) :=
  {x : Nat // c ≤ x ∧ IsLeaf H x}

abbrev FuturePair (H : Ordered3Graph Nat) (c : Nat) :=
  {p : Nat × Nat // c ≤ p.1 ∧ p.1 < p.2 ∧ IsLeaf H p.1 ∧ IsLeaf H p.2}

theorem oneFrontier_range (H K : Ordered3Graph Nat) (f : Nat → Nat) (c C : Nat) :
    oneFrontier H K f c C =
      Set.range (fun x : FutureLeaf H c => oneHistory K C (f x.val)) := by
  ext p
  constructor
  · rintro ⟨x,hx,hl,he⟩
    exact ⟨⟨x,hx,hl⟩,he⟩
  · rintro ⟨x,he⟩
    exact ⟨x.val,x.property.1,x.property.2,he⟩

theorem twoFrontier_range (H K : Ordered3Graph Nat) (f : Nat → Nat) (c C : Nat) :
    twoFrontier H K f c C =
      Set.range (fun x : FuturePair H c => pairHistory K C (f x.val.1) (f x.val.2)) := by
  ext p
  constructor
  · rintro ⟨x,y,hx,hxy,hl,hl',he⟩
    exact ⟨⟨(x,y),hx,hxy,hl,hl'⟩,he⟩
  · rintro ⟨x,he⟩
    exact ⟨x.val.1,x.val.2,x.property.1,x.property.2.1,x.property.2.2.1,x.property.2.2.2,he⟩

/-- Reflect and preserve the entire intrinsic approximation under
postcomposition, not just its finite diary prefix. -/
theorem sameApprox_postcompose_iff {H K L : Ordered3Graph Nat} {c : Nat}
    {f0 f1 g : Nat → Nat} (hc : 0 < c)
    (hf0 : StrictMono f0) (hf1 : StrictMono f1) (hg : ExactTR K L 3 g) :
    SameApprox H K c f0 f1 ↔ SameApprox H L c (g ∘ f0) (g ∘ f1) := by
  have hp : (∀ i < c, f0 i = f1 i) ↔ (∀ i < c, (g ∘ f0) i = (g ∘ f1) i) :=
    ⟨fun h i hi => congrArg g (h i hi),fun h i hi => hg.1.injective (h i hi)⟩
  have fronts (h : ∀ i < c, f0 i = f1 i) :
      (oneFrontier H K f0 c (cut f0 c) = oneFrontier H K f1 c (cut f0 c) ↔
        oneFrontier H L (g ∘ f0) c (cut (g ∘ f0) c) =
          oneFrontier H L (g ∘ f1) c (cut (g ∘ f0) c)) ∧
      (twoFrontier H K f0 c (cut f0 c) = twoFrontier H K f1 c (cut f0 c) ↔
        twoFrontier H L (g ∘ f0) c (cut (g ∘ f0) c) =
          twoFrontier H L (g ∘ f1) c (cut (g ∘ f0) c)) := by
    have hcut : cut f0 c = cut f1 c := by unfold cut; rw [h _ (by omega)]
    have hC : 0 < cut f0 c := by unfold cut; omega
    have h0 (x : Nat) (hx : c ≤ x) : cut f0 c ≤ f0 x :=
      (cut_le hf0 c hc).trans (hf0.monotone hx)
    have h1 (x : Nat) (hx : c ≤ x) : cut f0 c ≤ f1 x :=
      hcut ▸ ((cut_le hf1 c hc).trans (hf1.monotone hx))
    constructor
    · rw [cut_comp,oneFrontier_range,oneFrontier_range,oneFrontier_range,oneFrontier_range]
      apply range_eq_iff_matches
      intro x y
      exact (oneHistory_eq_iff K _ _ _).trans
        ((sameOne_at_cut hg (cut f0 c) (f0 x.val) (f1 y.val) hC
          (h0 _ x.property.1) (h1 _ y.property.1)).trans
          (oneHistory_eq_iff L _ _ _).symm)
    · rw [cut_comp,twoFrontier_range,twoFrontier_range,twoFrontier_range,twoFrontier_range]
      apply range_eq_iff_matches
      intro x y
      exact (pairHistory_eq_iff K _ _ _ _ _).trans
        ((sameTwo_at_cut hg (cut f0 c) (f0 x.val.1) (f0 x.val.2)
          (f1 y.val.1) (f1 y.val.2) hC (h0 _ x.property.1) (h1 _ y.property.1)
          (hf0 x.property.2.1) (hf1 y.property.2.1)).trans
          (pairHistory_eq_iff L _ _ _ _ _).symm)
  constructor
  · intro h
    exact ⟨hp.mp h.1,(fronts h.1).1.mp h.2.1,(fronts h.1).2.mp h.2.2⟩
  · intro h
    have h' := hp.mpr h.1
    exact ⟨h',(fronts h').1.mpr h.2.1,(fronts h').2.mpr h.2.2⟩

end Frontier

/-- Two genuine extensions of the approximation represented by a,
inside Y, with distinct full approximations at the next cut d. -/
def IntrinsicBranching (H : Ordered3Graph Nat) (c d : Nat) (a Y : Nat → Nat) : Prop :=
  ∃ u v, u ∈ IntrinsicAt H c a Y ∧ v ∈ IntrinsicAt H c a Y ∧
    ¬ SameApprox H H d u v

theorem branching_in_self_copy {H : Ordered3Graph Nat} {c d : Nat}
    (hc : 0 < c) (hd : 0 < d) {f : Nat → Nat} (hf : ExactTR H H 3 f)
    (hb : IntrinsicBranching H c d id id) :
    IntrinsicBranching H c d f f := by
  obtain ⟨u,v,hu,hv,hne⟩ := hb
  have hcomp (e : Nat → Nat) (he : e ∈ IntrinsicAt H c id id) :
      f ∘ e ∈ IntrinsicAt H c f f := by
    have hA := (sameApprox_postcompose_iff hc strictMono_id he.1.1 hf).mp he.2.2
    exact ⟨hf.comp he.1,by rintro y ⟨x,rfl⟩; exact ⟨e x,rfl⟩,hA⟩
  exact ⟨f ∘ u,f ∘ v,hcomp u hu,hcomp v hv,
    fun h => hne ((sameApprox_postcompose_iff hd hu.1.1 hv.1.1 hf).mpr h)⟩

/-- The needed depth consequences of A.2 and prefix containment,
restricted to a fixed nonempty approximation index and Y=id.
No particular finitisation formula is presupposed. -/
structure PrefixDepth (H : Ordered3Graph Nat) (c : Nat) where
  cuts : Nat → Nat
  depth : (Nat → Nat) → Option Nat
  finite_depth : ∀ f, ExactTR H H 3 f → ∃ m, depth f = some m
  contains_prefix : ∀ f m, ExactTR H H 3 f → depth f = some m → cut f c ≤ cuts m

/-- The relevant consequences of an A.3(2)-ideal, on its fiber
over the ambient diary. Good copies are downward closed, and
branching approximations admit a depth-preserving amalgamation. -/
structure PrefixIdeal (H : Ordered3Graph Nat) (c d : Nat) (P : PrefixDepth H c) where
  good : (Nat → Nat) → Prop
  exists_good : ∃ f, ExactTR H H 3 f ∧ good f
  downward : ∀ f g, ExactTR H H 3 f → ExactTR H H 3 g →
    Set.range f ⊆ Set.range g → good g → good f
  amalgamate : ∀ f m, ExactTR H H 3 f → good f → P.depth f = some m →
    IntrinsicBranching H c d f f →
    ∃ j, ExactTR H H (P.cuts m) j ∧ IntrinsicAt H c f j ⊆ IntrinsicAt H c f f

/-- Conditional on padded-copy existence, the ordinary A.3(2)
axiom is already impossible for every prefix-respecting depth. -/
theorem certificate_no_depth_amalgamation {H K : Ordered3Graph Nat} {c : Nat}
    (W : SpectatorCertificate H K c) (hc : 3 ≤ c)
    {b : Nat → Nat} (hb : ExactTR K H 3 b)
    (P : PrefixDepth H c) :
    ∃ f m, ExactTR H H 3 f ∧ P.depth f = some m ∧
      ∀ j, ExactTR H H (P.cuts m) j →
        ¬ IntrinsicAt H c f j ⊆ IntrinsicAt H c f f := by
  obtain ⟨f,hf,_,hno⟩ := spectator_certificate_obstruction W hc hb
  obtain ⟨m,hm⟩ := P.finite_depth f hf
  exact ⟨f,m,hf,hm,fun j hj => hno j (hj.weaken (P.contains_prefix f m hf hm))⟩

/-- The ideal weakening also fails once the padded certificate is
constructed and the indicated source approximation is branching.
The proof transports the obstruction INTO an arbitrary good copy. -/
theorem certificate_no_ideal {H K : Ordered3Graph Nat} {c d : Nat}
    (W : SpectatorCertificate H K c) (hc : 3 ≤ c) (hd : 0 < d)
    {b : Nat → Nat} (hb : ExactTR K H 3 b)
    (hbranch : IntrinsicBranching H c d id id) (P : PrefixDepth H c) :
    IsEmpty (PrefixIdeal H c d P) := by
  constructor
  intro I
  obtain ⟨g,hg,hgood⟩ := I.exists_good
  obtain ⟨f,hf,hsub,hno⟩ := spectator_certificate_obstruction W hc (hg.comp hb)
  have hsub' : Set.range f ⊆ Set.range g := by
    intro y hy
    obtain ⟨x,hx⟩ := hsub hy
    exact ⟨b x,hx⟩
  have hfGood := I.downward f g hf hg hsub' hgood
  have hbr := branching_in_self_copy (by omega : 0 < c) hd hf hbranch
  obtain ⟨m,hm⟩ := P.finite_depth f hf
  obtain ⟨j,hj,hinc⟩ := I.amalgamate f m hf hfGood hm hbr
  exact hno j (hj.weaken (P.contains_prefix f m hf hm)) hinc

end ThreeUniformDiaries.DenseMatrix.Appendix
