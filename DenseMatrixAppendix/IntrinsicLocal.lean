import DenseMatrixAppendix.IntrinsicFrontier

/-! Finite frontier witnesses, local closedness, and the intrinsic
local Ramsey consequence of the anchored diary theorem. No assumption
of depth-preserving amalgamation is used. -/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority RamseySpace

namespace Frontier

theorem exactTR_of_prefix_realizable {H K : Ordered3Graph Nat}
    (n : Nat) (f : Nat → Nat)
    (h : ∀ N, ∃ g : Nat → Nat, ExactTR H K n g ∧ ∀ i < N, f i = g i) :
    ExactTR H K n f := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j hij
    obtain ⟨g,hg,he⟩ := h (j+1)
    rw [he i (by omega),he j (by omega)]
    exact hg.1 hij
  · intro i hi
    obtain ⟨g,hg,he⟩ := h (i+1)
    rw [he i (by omega)]
    exact hg.2.1 i hi
  · intro i x y hix hxy
    obtain ⟨g,hg,he⟩ := h (y+1)
    rw [he i (by omega),he x (by omega),he y (by omega)]
    exact hg.2.2.1 i x y hix hxy
  · intro x y
    obtain ⟨g,hg,he⟩ := h (max x y + 1)
    have hm := H.oneMeetLevel_le_min x y
    rw [he x (by omega),he y (by omega),he (H.oneMeetLevel x y) (by omega)]
    exact hg.2.2.2.1 x y
  · intro x y z w hxy hzw
    obtain ⟨g,hg,he⟩ := h (max y w + 1)
    have hm := H.twoMeetLevel_le_min x y z w
    rw [he x (by omega),he y (by omega),he z (by omega),he w (by omega),
      he (H.twoMeetLevel x y z w) (by omega)]
    exact hg.2.2.2.2 x y z w hxy hzw

/-- Pick one source witness for each realized future 1-type. -/
theorem finite_one_witnesses (H : Ordered3Graph Nat) (c : Nat) :
    ∃ N, ∀ x, c ≤ x → IsLeaf H x →
      ∃ y < N, c ≤ y ∧ IsLeaf H y ∧ H.SameOneTypeBelow c x y := by
  classical
  let I := {p : OneHistory c // ∃ x, c ≤ x ∧ IsLeaf H x ∧ oneHistory H c x = p}
  letI : Fintype I := Fintype.ofFinite I
  let pick : I → Nat := fun p => Classical.choose p.property
  let N := (Finset.univ : Finset I).sup pick + 1
  refine ⟨N,?_⟩
  intro x hx hl
  let p : I := ⟨oneHistory H c x,⟨x,hx,hl,rfl⟩⟩
  have hp := Classical.choose_spec p.property
  refine ⟨pick p,?_,hp.1,hp.2.1,?_⟩
  · have hle : pick p ≤ (Finset.univ : Finset I).sup pick :=
      Finset.le_sup (f := pick) (Finset.mem_univ p)
    exact Nat.lt_succ_of_le hle
  · exact (oneHistory_eq_iff H c x (pick p)).mp hp.2.2.symm

/-- Pick one source witness pair for each realized future 2-type. -/
theorem finite_two_witnesses (H : Ordered3Graph Nat) (c : Nat) :
    ∃ N, ∀ x y, c ≤ x → x < y → IsLeaf H x → IsLeaf H y →
      ∃ z w, z < N ∧ w < N ∧ c ≤ z ∧ z < w ∧ IsLeaf H z ∧ IsLeaf H w ∧
        H.SameTwoTypeBelow c x y z w := by
  classical
  let I := {p : PairHistory c // ∃ z w, c ≤ z ∧ z < w ∧ IsLeaf H z ∧ IsLeaf H w ∧
    pairHistory H c z w = p}
  letI : Fintype I := Fintype.ofFinite I
  let left : I → Nat := fun p => Classical.choose p.property
  let right : I → Nat := fun p => Classical.choose (Classical.choose_spec p.property)
  let N := (Finset.univ : Finset I).sup right + 1
  refine ⟨N,?_⟩
  intro x y hx hxy hl hl'
  let p : I := ⟨pairHistory H c x y,⟨x,y,hx,hxy,hl,hl',rfl⟩⟩
  have hp := Classical.choose_spec (Classical.choose_spec p.property)
  have hw : right p < N :=
    Nat.lt_succ_of_le (Finset.le_sup (f := right) (Finset.mem_univ p))
  refine ⟨left p,right p,hp.2.1.trans hw,hw,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,?_⟩
  exact (pairHistory_eq_iff H c x y (left p) (right p)).mp hp.2.2.2.2.symm

/-- A single finite source prefix determines the physical ambient
frontier of any actual embedding. The bound depends only on H,c,
not on the target map. -/
theorem finite_frontier_dependence (H K : Ordered3Graph Nat) (c : Nat)
    (hc : 0 < c) :
    ∃ N, c ≤ N ∧ ∀ f g : Nat → Nat, ExactTR H K 3 f → ExactTR H K 3 g →
      (∀ i < N, f i = g i) →
      cut f c = cut g c ∧
      oneFrontier H K f c (cut f c) = oneFrontier H K g c (cut f c) ∧
      twoFrontier H K f c (cut f c) = twoFrontier H K g c (cut f c) := by
  obtain ⟨N1,h1⟩ := finite_one_witnesses H c
  obtain ⟨N2,h2⟩ := finite_two_witnesses H c
  let N := max c (max N1 N2)
  refine ⟨N,le_max_left _ _,?_⟩
  intro f g hf hg he
  have hcN : c-1 < N := (show c-1 < c by omega).trans_le (le_max_left _ _)
  have hcut : cut f c = cut g c := by simp [cut,he _ hcN]
  have hN1 : N1 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN2 : N2 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have hone (x : Nat) (hx : c ≤ x) (hl : IsLeaf H x) :
      oneHistory K (cut f c) (f x) = oneHistory K (cut f c) (g x) := by
    obtain ⟨y,hy,hyc,_,ht⟩ := h1 x hx hl
    have hf' := (oneHistory_eq_iff K _ _ _).mpr ((sameOne_at_cut hf c x y hc hx hyc).mp ht)
    have hg' := (oneHistory_eq_iff K _ _ _).mpr ((sameOne_at_cut hg c x y hc hx hyc).mp ht)
    rw [← hcut] at hg'
    rw [hf',hg',he y (hy.trans_le hN1)]
  have htwo (x y : Nat) (hx : c ≤ x) (hxy : x < y) (hl : IsLeaf H x) (hl' : IsLeaf H y) :
      pairHistory K (cut f c) (f x) (f y) = pairHistory K (cut f c) (g x) (g y) := by
    obtain ⟨z,w,hz,hw,hzc,hzw,_,_,ht⟩ := h2 x y hx hxy hl hl'
    have hf' := (pairHistory_eq_iff K _ _ _ _ _).mpr ((sameTwo_at_cut hf c x y z w hc hx hzc hxy hzw).mp ht)
    have hg' := (pairHistory_eq_iff K _ _ _ _ _).mpr ((sameTwo_at_cut hg c x y z w hc hx hzc hxy hzw).mp ht)
    rw [← hcut] at hg'
    rw [hf',hg',he z (hz.trans_le hN2),he w (hw.trans_le hN2)]
  refine ⟨hcut,?_,?_⟩
  · ext p
    constructor
    · rintro ⟨x,hx,hl,hp⟩
      exact ⟨x,hx,hl,(hone x hx hl).symm.trans hp⟩
    · rintro ⟨x,hx,hl,hp⟩
      exact ⟨x,hx,hl,(hone x hx hl).trans hp⟩
  · ext p
    constructor
    · rintro ⟨x,y,hx,hxy,hl,hl',hp⟩
      exact ⟨x,y,hx,hxy,hl,hl',(htwo x y hx hxy hl hl').symm.trans hp⟩
    · rintro ⟨x,y,hx,hxy,hl,hl',hp⟩
      exact ⟨x,y,hx,hxy,hl,hl',(htwo x y hx hxy hl hl').trans hp⟩

/-- Equal finite prefixes force the factor to fix that prefix. -/
theorem factor_fixes_prefix {H K : Ordered3Graph Nat} {f g : Nat → Nat}
    (hf : ExactTR H K 3 f) (hg : ExactTR H K 3 g)
    (c : Nat) (h : Set.range g ⊆ Set.range f) (he : ∀ i < c, g i = f i) :
    ∃ e : Nat → Nat, ExactTR H H c e ∧ g = f ∘ e := by
  obtain ⟨e,he',hcomp⟩ := factor_of_range_subset hf hg h
  refine ⟨e,⟨he'.1,?_,he'.2.2⟩,hcomp⟩
  intro i hi
  apply hf.1.injective
  have hh := congrFun hcomp i
  exact hh.symm.trans (he i hi)

end Frontier

/-- Pullback along fixed-prefix composition is continuous in the
relative pointwise topology, also for arbitrary Souslin schemes. -/
theorem comp_preimage_open {X Y : Set (Nat → Nat)} (f : Nat → Nat)
    (h : ∀ e ∈ X, f ∘ e ∈ Y) (A : Set Y) (hA : FunctionOpenOn Y A) :
    FunctionOpenOn X ((fun e : X => (⟨f ∘ e.val,h e.val e.property⟩ : Y)) ⁻¹' A) := by
  intro e he
  let t : Y := ⟨f ∘ e.val,h e.val e.property⟩
  obtain ⟨N,hN⟩ := hA t he
  refine ⟨N,?_⟩
  intro g hg
  exact hN ⟨f ∘ g.val,h g.val g.property⟩ (fun i hi => congrArg f (hg i hi))

def IntrinsicNeighborhood (H K : Ordered3Graph Nat) (c : Nat) (f : Nat → Nat) :
    Set (Nat → Nat) :=
  {g | ExactTR H K 3 g ∧ Set.range g ⊆ Set.range f ∧ ∀ i < c, g i = f i}

def RelativeSelfRamsey (H : Ordered3Graph Nat) (c : Nat) : Prop :=
  ∀ colors : Nat, 0 < colors →
    ∀ χ : TRDomain H H c → Fin colors,
      (∀ k, FunctionSouslinOn (TRDomain H H c) {e | χ e = k}) →
      ∃ h : Nat → Nat, ∃ hh : ExactTR H H c h, ∃ k : Fin colors,
        ∀ e : TRDomain H H c, χ ⟨h ∘ e.val,hh.comp e.property⟩ = k

/-- The intrinsic local theorem is a purely relative consequence
of the anchored self theorem. Its full proof uses no A.3(2) for
the intrinsic space. Once the anchored block theorem is proved,
this yields thm:app-local on actual diary copies. -/
theorem intrinsic_local_of_relative {H K : Ordered3Graph Nat}
    (c : Nat) (hc : 3 ≤ c) (hR : RelativeSelfRamsey H c)
    (f : Nat → Nat) (hf : ExactTR H K 3 f)
    (colors : Nat) (hcolors : 0 < colors)
    (χ : IntrinsicNeighborhood H K c f → Fin colors)
    (hχ : ∀ k, FunctionSouslinOn (IntrinsicNeighborhood H K c f) {g | χ g = k}) :
    ∃ g : Nat → Nat, ∃ hg : g ∈ IntrinsicNeighborhood H K c f,
      ∃ k : Fin colors, ∀ t : IntrinsicNeighborhood H K c f,
        Set.range t.val ⊆ Set.range g → χ t = k := by
  let X := TRDomain H H c
  let Y := IntrinsicNeighborhood H K c f
  have hmap (e : Nat → Nat) (he : e ∈ X) : f ∘ e ∈ Y := by
    refine ⟨hf.comp (he.weaken hc),?_,?_⟩
    · rintro y ⟨x,rfl⟩
      exact ⟨e x,rfl⟩
    · intro i hi
      change f (e i) = f i
      rw [he.2.1 i hi]
  let p : X → Y := fun e => ⟨f ∘ e.val,hmap e.val e.property⟩
  let χ' := χ ∘ p
  have hs (k : Fin colors) : FunctionSouslinOn X {e | χ' e = k} :=
    (hχ k).preimage p (fun A hA => .generator (comp_preimage_open f hmap A hA))
  obtain ⟨h,hh,k,hmono⟩ := hR colors hcolors χ' hs
  let g := f ∘ h
  have hg := hmap h hh
  refine ⟨g,hg,k,?_⟩
  intro t ht
  have hfix (i : Nat) (hi : i < c) : t.val i = g i :=
    (t.property.2.2 i hi).trans (hg.2.2 i hi).symm
  obtain ⟨e,he,heq⟩ := Frontier.factor_fixes_prefix hg.1 t.property.1 c ht hfix
  have hcolor := hmono ⟨e,he⟩
  change χ (p ⟨h ∘ e,hh.comp he⟩) = k at hcolor
  have hident : p ⟨h ∘ e,hh.comp he⟩ = t := by
    apply Subtype.ext
    exact heq.symm
  rwa [hident] at hcolor

end ThreeUniformDiaries.DenseMatrix.Appendix
