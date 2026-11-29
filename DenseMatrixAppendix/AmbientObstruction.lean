import DenseMatrixAppendix.SpectatorIdeal

/-!
# External ambient diary copies

The entire intrinsic approximation, including both realized
frontiers, is transported by an exact diary embedding. In a fiber
below a fixed ambient copy p, every exact map factors through p.
Consequently the depth and ideal obstruction may be proved in
enumeration coordinates, without assuming that an ambient
refinement extends to a self-map of the ambient diary.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority Frontier

/-- Literal neighborhood in the ambient diary K. -/
def AmbientAt (H K : Ordered3Graph Nat) (c : Nat) (a Y : Nat → Nat) :
    Set (Nat → Nat) :=
  {g | ExactTR H K 3 g ∧ Set.range g ⊆ Set.range Y ∧ SameApprox H K c a g}

theorem ambientAt_self {H K : Ordered3Graph Nat} {f : Nat → Nat}
    (hf : ExactTR H K 3 f) (c : Nat) : f ∈ AmbientAt H K c f f :=
  ⟨hf,Set.Subset.rfl,fun _ _ => rfl,rfl,rfl⟩

/-- Composition with an injective enumeration reflects containment. -/
theorem range_comp_subset_iff {p : Nat → Nat} (hp : Function.Injective p)
    (f g : Nat → Nat) :
    Set.range (p ∘ f) ⊆ Set.range (p ∘ g) ↔ Set.range f ⊆ Set.range g := by
  constructor
  · intro h
    rintro y ⟨x,rfl⟩
    obtain ⟨i,hi⟩ := h (show p (f x) ∈ Set.range (p ∘ f) from ⟨x,rfl⟩)
    exact ⟨i,hp hi⟩
  · intro h
    rintro y ⟨x,rfl⟩
    obtain ⟨i,hi⟩ := h (show f x ∈ Set.range f from ⟨x,rfl⟩)
    exact ⟨i,congrArg p hi⟩

theorem ambientAt_comp_iff {H K : Ordered3Graph Nat} {p a Y f : Nat → Nat}
    {c : Nat} (hc : 0 < c) (hp : ExactTR H K 3 p)
    (ha : StrictMono a) (hf : ExactTR H H 3 f) :
    p ∘ f ∈ AmbientAt H K c (p ∘ a) (p ∘ Y) ↔
      f ∈ IntrinsicAt H c a Y := by
  constructor
  · intro h
    exact ⟨hf,(range_comp_subset_iff hp.1.injective f Y).mp h.2.1,
      (sameApprox_postcompose_iff hc ha hf.1 hp).mpr h.2.2⟩
  · intro h
    exact ⟨hp.comp hf,(range_comp_subset_iff hp.1.injective f Y).mpr h.2.1,
      (sameApprox_postcompose_iff hc ha hf.1 hp).mp h.2.2⟩

/-- The neighborhood is an exact image, not just a subset of the
ambient neighborhood. In particular no additional ambient
extensions can enter the fiber of a fixed containing copy. -/
theorem ambientAt_image {H K : Ordered3Graph Nat} {p a Y : Nat → Nat}
    {c : Nat} (hc : 0 < c) (hp : ExactTR H K 3 p)
    (ha : StrictMono a) :
    (fun f : Nat → Nat => p ∘ f) '' IntrinsicAt H c a Y =
      AmbientAt H K c (p ∘ a) (p ∘ Y) := by
  ext t
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact (ambientAt_comp_iff hc hp ha hf.1).mpr hf
  · intro ht
    have hsub : Set.range t ⊆ Set.range p := by
      intro x hx
      obtain ⟨i,hi⟩ := ht.2.1 hx
      exact ⟨Y i,hi⟩
    obtain ⟨f,hf,rfl⟩ := factor_of_range_subset hp ht.1 hsub
    exact ⟨f,(ambientAt_comp_iff hc hp ha hf).mp ht,rfl⟩

theorem ambientAt_subset_iff {H K : Ordered3Graph Nat} {p a X Y : Nat → Nat}
    {c : Nat} (hc : 0 < c) (hp : ExactTR H K 3 p)
    (ha : StrictMono a) :
    AmbientAt H K c (p ∘ a) (p ∘ X) ⊆ AmbientAt H K c (p ∘ a) (p ∘ Y) ↔
      IntrinsicAt H c a X ⊆ IntrinsicAt H c a Y := by
  constructor
  · intro h f hf
    exact (ambientAt_comp_iff hc hp ha hf.1).mp
      (h ((ambientAt_comp_iff hc hp ha hf.1).mpr hf))
  · intro h
    rw [← ambientAt_image hc hp ha,← ambientAt_image hc hp ha]
    exact Set.image_mono h

/-- Factoring a contained copy with the same entire approximation
as the ambient copy forces exactly the fixed-source prefix. -/
theorem factor_same_approx {H K : Ordered3Graph Nat} {p z : Nat → Nat}
    (hp : ExactTR H K 3 p) (hz : ExactTR H K 3 z) (c : Nat) (hc : 3 ≤ c)
    (hsub : Set.range z ⊆ Set.range p) :
    SameApprox H K c p z ↔ ∃ j, ExactTR H H c j ∧ z = p ∘ j := by
  constructor
  · intro ha
    exact factor_fixes_prefix hp hz c hsub (fun i hi => (ha.1 i hi).symm)
  · rintro ⟨j,hj,rfl⟩
    have hj3 := hj.weaken hc
    have hfix : SameApprox H H c id j := by
      apply sameApprox_of_corresponding_types c id j
      · intro i hi
        exact (hj.2.1 i hi).symm
      · intro x hx _
        have he : cut id c = c := by change c-1+1 = c; omega
        rw [he]
        exact one_fixed c hj x hx
      · intro x y hx hxy _ _
        have he : cut id c = c := by change c-1+1 = c; omega
        rw [he]
        exact two_fixed c hj x y hx hxy
    exact (sameApprox_postcompose_iff (by omega : 0 < c) strictMono_id hj3.1 hp).mp hfix

/-- The prefix of a is contained in the distinguished prefix of
p at depth m only if the source cut of its preimage is at most m.
This uses injectivity, not preservation of physical consecutive
indices by p. -/
theorem contained_prefix_cut {p f : Nat → Nat} (hp : Function.Injective p)
    (c m : Nat) (hc : 0 < c)
    (h : ∀ i < c, ∃ j < m, (p ∘ f) i = p j) : cut f c ≤ m := by
  obtain ⟨j,hj,he⟩ := h (c-1) (by omega)
  have he' : f (c-1) = j := hp he
  unfold cut
  omega

/-- Transport the obstruction to an arbitrary ambient copy p[H].
Only the relative refinements of p[H] are considered. -/
theorem ambient_certificate_obstruction {H K L : Ordered3Graph Nat}
    {c : Nat} (W : SpectatorCertificate H K c) (hc : 3 ≤ c)
    {b p : Nat → Nat} (hb : ExactTR K H 3 b) (hp : ExactTR H L 3 p) :
    ∃ a, ExactTR H L 3 a ∧ Set.range a ⊆ Set.range p ∧
      ∀ m, 3 ≤ m → (∀ i < c, ∃ j < m, a i = p j) →
        ∀ z, ExactTR H L 3 z → Set.range z ⊆ Set.range p →
          SameApprox H L m p z →
          ¬ AmbientAt H L c a z ⊆ AmbientAt H L c a a := by
  obtain ⟨f,hf,_,hno⟩ := spectator_certificate_obstruction W hc hb
  refine ⟨p ∘ f,hp.comp hf,?_,?_⟩
  · rintro x ⟨i,rfl⟩
    exact ⟨f i,rfl⟩
  · intro m hm hprefix z hz hsub hA
    have hcut := contained_prefix_cut hp.1.injective c m (by omega) hprefix
    obtain ⟨j,hj,rfl⟩ := (factor_same_approx hp hz m hm hsub).mp hA
    intro h
    exact hno j (hj.weaken hcut)
      ((ambientAt_subset_iff (by omega : 0 < c) hp hf.1).mp h)

/-- The source-side depth data are exactly what A.2 and prefix
containment give after pulling back through p. -/
structure AmbientPrefixDepth (H L : Ordered3Graph Nat) (p : Nat → Nat) (c : Nat) where
  cuts : Nat → Nat
  cuts_ge_three : ∀ m, 3 ≤ cuts m
  depth : (Nat → Nat) → Option Nat
  finite_depth : ∀ a, ExactTR H L 3 a → Set.range a ⊆ Set.range p →
    ∃ m, depth a = some m
  contains_prefix : ∀ a m, ExactTR H L 3 a → Set.range a ⊆ Set.range p →
    depth a = some m → ∀ i < c, ∃ j < cuts m, a i = p j

theorem ambient_no_depth_amalgamation {H K L : Ordered3Graph Nat}
    {c : Nat} (W : SpectatorCertificate H K c) (hc : 3 ≤ c)
    {b p : Nat → Nat} (hb : ExactTR K H 3 b) (hp : ExactTR H L 3 p)
    (P : AmbientPrefixDepth H L p c) :
    ∃ a m, ExactTR H L 3 a ∧ Set.range a ⊆ Set.range p ∧ P.depth a = some m ∧
      ∀ z, ExactTR H L 3 z → Set.range z ⊆ Set.range p →
        SameApprox H L (P.cuts m) p z →
        ¬ AmbientAt H L c a z ⊆ AmbientAt H L c a a := by
  obtain ⟨a,ha,hsub,hno⟩ := ambient_certificate_obstruction W hc hb hp
  obtain ⟨m,hm⟩ := P.finite_depth a ha hsub
  exact ⟨a,m,ha,hsub,hm,hno (P.cuts m) (P.cuts_ge_three m)
    (P.contains_prefix a m ha hsub hm)⟩

/-- A fixed ambient fiber has the same branching and ideal
obstruction as its source fiber, using exact image neighborhoods. -/
def AmbientBranching (H L : Ordered3Graph Nat) (c d : Nat) (a Y : Nat → Nat) : Prop :=
  ∃ u v, u ∈ AmbientAt H L c a Y ∧ v ∈ AmbientAt H L c a Y ∧
    ¬ SameApprox H L d u v

theorem ambient_branching_iff {H L : Ordered3Graph Nat} {p a Y : Nat → Nat}
    {c d : Nat} (hc : 0 < c) (hd : 0 < d) (hp : ExactTR H L 3 p)
    (ha : StrictMono a) :
    AmbientBranching H L c d (p ∘ a) (p ∘ Y) ↔ IntrinsicBranching H c d a Y := by
  constructor
  · rintro ⟨u,v,hu,hv,hn⟩
    rw [← ambientAt_image hc hp ha] at hu hv
    obtain ⟨u',hu',rfl⟩ := hu
    obtain ⟨v',hv',rfl⟩ := hv
    exact ⟨u',v',hu',hv',fun h => hn ((sameApprox_postcompose_iff hd hu'.1.1 hv'.1.1 hp).mp h)⟩
  · rintro ⟨u,v,hu,hv,hn⟩
    exact ⟨p ∘ u,p ∘ v,(ambientAt_comp_iff hc hp ha hu.1).mpr hu,
      (ambientAt_comp_iff hc hp ha hv.1).mpr hv,
      fun h => hn ((sameApprox_postcompose_iff hd hu.1.1 hv.1.1 hp).mpr h)⟩

structure AmbientPrefixIdeal (H L : Ordered3Graph Nat) (p : Nat → Nat)
    (c d : Nat) (P : AmbientPrefixDepth H L p c) where
  good : (Nat → Nat) → Prop
  exists_good : ∃ a, ExactTR H L 3 a ∧ Set.range a ⊆ Set.range p ∧ good a
  downward : ∀ a b, ExactTR H L 3 a → ExactTR H L 3 b →
    Set.range a ⊆ Set.range b → good b → good a
  amalgamate : ∀ a m, ExactTR H L 3 a → Set.range a ⊆ Set.range p →
    good a → P.depth a = some m → AmbientBranching H L c d a a →
    ∃ z, ExactTR H L 3 z ∧ Set.range z ⊆ Set.range p ∧
      SameApprox H L (P.cuts m) p z ∧ AmbientAt H L c a z ⊆ AmbientAt H L c a a

theorem ambient_no_ideal {H K L : Ordered3Graph Nat} {c d : Nat}
    (W : SpectatorCertificate H K c) (hc : 3 ≤ c) (hd : 0 < d)
    {b p : Nat → Nat} (hb : ExactTR K H 3 b) (hp : ExactTR H L 3 p)
    (hbranch : IntrinsicBranching H c d id id) (P : AmbientPrefixDepth H L p c) :
    IsEmpty (AmbientPrefixIdeal H L p c d P) := by
  constructor
  intro I
  obtain ⟨a,ha,hasub,hgood⟩ := I.exists_good
  obtain ⟨g,hg,rfl⟩ := factor_of_range_subset hp ha hasub
  obtain ⟨f,hf,hsub,hno⟩ := spectator_certificate_obstruction W hc (hg.comp hb)
  have hfg : Set.range f ⊆ Set.range g := by
    intro y hy
    obtain ⟨x,hx⟩ := hsub hy
    exact ⟨b x,hx⟩
  have hf' := hp.comp hf
  have hfp : Set.range (p ∘ f) ⊆ Set.range p := by
    rintro y ⟨x,rfl⟩
    exact ⟨f x,rfl⟩
  have hg' := I.downward (p ∘ f) (p ∘ g) hf' ha
    ((range_comp_subset_iff hp.1.injective f g).mpr hfg) hgood
  have hb' := (ambient_branching_iff (by omega : 0 < c) hd hp hf.1).mpr
    (branching_in_self_copy (by omega : 0 < c) hd hf hbranch)
  obtain ⟨m,hm⟩ := P.finite_depth (p ∘ f) hf' hfp
  obtain ⟨z,hz,hzsub,hA,hinc⟩ := I.amalgamate (p ∘ f) m hf' hfp hg' hm hb'
  obtain ⟨j,hj,rfl⟩ := (factor_same_approx hp hz (P.cuts m) (P.cuts_ge_three m) hzsub).mp hA
  have hcut := contained_prefix_cut hp.1.injective c (P.cuts m) (by omega)
    (P.contains_prefix (p ∘ f) m hf' hfp hm)
  exact hno j (hj.weaken hcut)
    ((ambientAt_subset_iff (by omega : 0 < c) hp hf.1).mp hinc)

end ThreeUniformDiaries.DenseMatrix.Appendix
