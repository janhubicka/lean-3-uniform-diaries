import DenseMatrixAppendix.SpectatorObstruction

/-!
# Transfer the spectator certificate through arbitrary exact diary maps

The cross-edge obstruction uses corresponding actual types over the
physical image cut. Transport these pointwise agreements, not only
the equality of sets of realized types. This isolates the remaining
padded-copy existence step of the negative appendix theorem.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority Frontier

namespace Frontier

theorem cut_comp (p f : Nat → Nat) (c : Nat) :
    cut (p ∘ f) c = cut p (cut f c) := by
  simp [cut,Function.comp_def]

theorem sameApprox_precompose_fixed {H K : Ordered3Graph Nat}
    (D : RoleDiary H) (E : RoleDiary K) {f e : Nat → Nat}
    (hf : ExactTR H K 3 f) (c : Nat) (hc : 3 ≤ c)
    (he : ExactTR H H c e) : SameApprox H K c f (f ∘ e) := by
  obtain ⟨_,h1,h2⟩ := fixed_frontiers D E hf c hc he
  exact ⟨fun i hi => (congrArg f (he.2.1 i hi)).symm,h1.symm,h2.symm⟩

end Frontier

/-- Source-facing data of the padded-copy obstruction. In addition
to two genuine diary maps, retain the pointwise matching of future
types which is stronger than equality of the two frontier sets. -/
structure SpectatorCertificate (H K : Ordered3Graph Nat) (c : Nat) where
  f0 : Nat → Nat
  f1 : Nat → Nat
  exact0 : ExactTR H K 3 f0
  exact1 : ExactTR H K 3 f1
  prefix_agreement : ∀ i < c, f0 i = f1 i
  one_agreement : ∀ x, c ≤ x → IsLeaf H x →
    K.SameOneTypeBelow (cut f0 c) (f0 x) (f1 x)
  two_agreement : ∀ x y, c ≤ x → x < y → IsLeaf H x → IsLeaf H y →
    K.SameTwoTypeBelow (cut f0 c) (f0 x) (f0 y) (f1 x) (f1 y)
  v : Nat
  p : Nat
  q : Nat
  spectator_before : v < cut f0 c
  v_lt_p : v < p
  p_lt_q : p < q
  p_leaf : IsLeaf K p
  q_leaf : IsLeaf K q
  p_range : p ∈ Set.range f0
  q_range : q ∈ Set.range f1
  cross_edge : K.edge v p q
  no_edge : ∀ x y, v < x → x < y → x ∈ Set.range f0 → y ∈ Set.range f0 →
    IsLeaf K x → IsLeaf K y → ¬ K.edge v x y

namespace SpectatorCertificate
variable {H K L : Ordered3Graph Nat} {c : Nat}
variable (W : SpectatorCertificate H K c)

theorem same_approx : SameApprox H K c W.f0 W.f1 :=
  sameApprox_of_corresponding_types c W.f0 W.f1 W.prefix_agreement
    W.one_agreement W.two_agreement

/-- Transfer the entire certificate along any exact map, including
maps whose image is an arbitrarily chosen proper subcopy. -/
def transport (hc : 0 < c) {g : Nat → Nat} (hg : ExactTR K L 3 g) :
    SpectatorCertificate H L c := by
  have hc1 : cut W.f0 c = cut W.f1 c := sameApprox_cut hc W.same_approx
  have h0 (x : Nat) (hx : c ≤ x) : cut W.f0 c ≤ W.f0 x :=
    (cut_le W.exact0.1 c hc).trans (W.exact0.1.monotone hx)
  have h1 (x : Nat) (hx : c ≤ x) : cut W.f0 c ≤ W.f1 x :=
    hc1 ▸ ((cut_le W.exact1.1 c hc).trans (W.exact1.1.monotone hx))
  have hc0 : 0 < cut W.f0 c := by unfold cut; omega
  refine {
    f0 := g ∘ W.f0
    f1 := g ∘ W.f1
    exact0 := hg.comp W.exact0
    exact1 := hg.comp W.exact1
    prefix_agreement := fun i hi => congrArg g (W.prefix_agreement i hi)
    one_agreement := ?_
    two_agreement := ?_
    v := g W.v
    p := g W.p
    q := g W.q
    spectator_before := ?_
    v_lt_p := hg.1 W.v_lt_p
    p_lt_q := hg.1 W.p_lt_q
    p_leaf := (leaf_role_iff hg.embedding hg.2.1 W.p_leaf.1).mp W.p_leaf
    q_leaf := (leaf_role_iff hg.embedding hg.2.1 W.q_leaf.1).mp W.q_leaf
    p_range := ?_
    q_range := ?_
    cross_edge := (hg.2.2.1 W.v W.p W.q W.v_lt_p W.p_lt_q).mp W.cross_edge
    no_edge := ?_ }
  · intro x hx hl
    rw [cut_comp]
    exact (sameOne_at_cut hg (cut W.f0 c) (W.f0 x) (W.f1 x) hc0
      (h0 x hx) (h1 x hx)).mp (W.one_agreement x hx hl)
  · intro x y hx hxy hl hl'
    rw [cut_comp]
    exact (sameTwo_at_cut hg (cut W.f0 c) (W.f0 x) (W.f0 y) (W.f1 x) (W.f1 y)
      hc0 (h0 x hx) (h1 x hx) (W.exact0.1 hxy) (W.exact1.1 hxy)).mp
      (W.two_agreement x y hx hxy hl hl')
  · rw [cut_comp]
    exact before_cut hg.1 (cut W.f0 c) W.v W.spectator_before
  · obtain ⟨x,hx⟩ := W.p_range
    exact ⟨x,congrArg g hx⟩
  · obtain ⟨x,hx⟩ := W.q_range
    exact ⟨x,congrArg g hx⟩
  · rintro x y hvx hxy ⟨a,rfl⟩ ⟨b,rfl⟩ hx hy he
    have h1 : W.v < W.f0 a := hg.1.lt_iff_lt.mp hvx
    have h2 : W.f0 a < W.f0 b := hg.1.lt_iff_lt.mp hxy
    have ha : IsLeaf K (W.f0 a) := by
      have hge : 3 ≤ W.f0 a := by
        by_contra hn
        have hfix := hg.2.1 (W.f0 a) (by omega)
        have hh := hx.1
        change 3 ≤ g (W.f0 a) at hh
        omega
      exact (leaf_role_iff hg.embedding hg.2.1 hge).mpr hx
    have hb : IsLeaf K (W.f0 b) := by
      have hge : 3 ≤ W.f0 b := ha.1.trans h2.le
      exact (leaf_role_iff hg.embedding hg.2.1 hge).mpr hy
    exact W.no_edge _ _ h1 h2 ⟨a,rfl⟩ ⟨b,rfl⟩ ha hb
      ((hg.2.2.1 _ _ _ h1 h2).mpr he)

theorem transport_range0 {g : Nat → Nat} (hc : 0 < c) (hg : ExactTR K L 3 g) :
    Set.range (W.transport hc hg).f0 ⊆ Set.range g := by
  rintro y ⟨x,rfl⟩
  exact ⟨W.f0 x,rfl⟩

theorem transport_range1 {g : Nat → Nat} (hc : 0 < c) (hg : ExactTR K L 3 g) :
    Set.range (W.transport hc hg).f1 ⊆ Set.range g := by
  rintro y ⟨x,rfl⟩
  exact ⟨W.f1 x,rfl⟩

end SpectatorCertificate

/-- Once padded copies exist in an arbitrary intermediate diary,
every embedded copy of that diary carries a depth obstruction. The
remaining existence theorem is explicitly not assumed here. -/
theorem spectator_certificate_obstruction {H K : Ordered3Graph Nat} {c : Nat}
    (W : SpectatorCertificate H K c) (hc : 3 ≤ c)
    {g : Nat → Nat} (hg : ExactTR K H 3 g) :
    ∃ f : Nat → Nat, ExactTR H H 3 f ∧ Set.range f ⊆ Set.range g ∧
      ∀ j, ExactTR H H (cut f c) j →
        ¬ IntrinsicAt H c f j ⊆ IntrinsicAt H c f f := by
  let V := W.transport (by omega) hg
  refine ⟨V.f0,V.exact0,W.transport_range0 (by omega) hg,?_⟩
  intro j hj
  exact spectator_no_amalgamation hc V.exact0 V.exact1 V.same_approx
    V.spectator_before V.v_lt_p V.p_lt_q V.p_leaf V.q_leaf V.p_range V.q_range
    V.cross_edge V.no_edge hj

end ThreeUniformDiaries.DenseMatrix.Appendix
