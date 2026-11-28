import DenseMatrixAppendix.RelativeTR
import DenseMatrix.DiaryEmbedding
import DenseMatrix.FiniteTailAvoidance

/-!
# Intrinsic physical-cut frontier

This part of the appendix does not require the new anchored block
maps. An actual exact TR map reflects and preserves the types at the
physical cut immediately after its finite image prefix. Fixing that
prefix in the source therefore preserves every realized frontier type.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority

namespace Frontier

def cut (f : Nat → Nat) (c : Nat) : Nat := f (c-1)+1

theorem cut_le {f : Nat → Nat} (hf : StrictMono f) (c : Nat) (hc : 0 < c) :
    cut f c ≤ f c := by
  have h := hf (show c-1 < c by omega)
  unfold cut
  omega

theorem before_cut {f : Nat → Nat} (hf : StrictMono f) (c i : Nat) (hi : i < c) :
    f i < cut f c := by
  have h := hf.monotone (show i ≤ c-1 by omega)
  unfold cut
  omega

theorem sameOne_at_cut {H K : Ordered3Graph Nat} {f : Nat → Nat}
    {n : Nat} (hf : ExactTR H K n f) (c x y : Nat)
    (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    H.SameOneTypeBelow c x y ↔ K.SameOneTypeBelow (cut f c) (f x) (f y) := by
  constructor
  · intro h a b hab hb
    have h' := (hf.typeRespecting.1 c x y hx hy).mp h
    exact h' hab (hb.trans_le (cut_le hf.1 c hc))
  · intro h a b hab hb
    have h' := h (hf.1 hab) (before_cut hf.1 c b hb)
    exact (hf.2.2.1 a b x hab (hb.trans_le hx)).trans
      (h'.trans (hf.2.2.1 a b y hab (hb.trans_le hy)).symm)

theorem sameTwo_at_cut {H K : Ordered3Graph Nat} {f : Nat → Nat}
    {n : Nat} (hf : ExactTR H K n f) (c x y z w : Nat)
    (hc : 0 < c) (hx : c ≤ x) (hz : c ≤ z) (hxy : x < y) (hzw : z < w) :
    H.SameTwoTypeBelow c x y z w ↔
      K.SameTwoTypeBelow (cut f c) (f x) (f y) (f z) (f w) := by
  constructor
  · intro h
    have h' := (hf.typeRespecting.2 c x y z w hx hxy hz hzw).mp h
    refine ⟨(sameOne_at_cut hf c x z hc hx hz).mp h.1,
      (sameOne_at_cut hf c y w hc (hx.trans hxy.le) (hz.trans hzw.le)).mp h.2.1,?_⟩
    intro a ha
    exact h'.2.2 (ha.trans_le (cut_le hf.1 c hc))
  · intro h
    refine ⟨(sameOne_at_cut hf c x z hc hx hz).mpr h.1,
      (sameOne_at_cut hf c y w hc (hx.trans hxy.le) (hz.trans hzw.le)).mpr h.2.1,?_⟩
    intro a ha
    exact (hf.2.2.1 a x y (ha.trans_le hx) hxy).trans
      ((h.2.2 (before_cut hf.1 c a ha)).trans
        (hf.2.2.1 a z w (ha.trans_le hz) hzw).symm)

/-- A prefix-fixing embedding does not change the source
singleton type of a future vertex. -/
theorem one_fixed {H : Ordered3Graph Nat} {e : Nat → Nat}
    (c : Nat) (he : ExactTR H H c e) (x : Nat) (hx : c ≤ x) :
    H.SameOneTypeBelow c x (e x) := by
  intro a b hab hb
  have h := he.2.2.1 a b x hab (hb.trans_le hx)
  rwa [he.2.1 a (hab.trans hb),he.2.1 b hb] at h

theorem two_fixed {H : Ordered3Graph Nat} {e : Nat → Nat}
    (c : Nat) (he : ExactTR H H c e) (x y : Nat) (hx : c ≤ x) (hxy : x < y) :
    H.SameTwoTypeBelow c x y (e x) (e y) := by
  refine ⟨one_fixed c he x hx,one_fixed c he y (hx.trans hxy.le),?_⟩
  intro a ha
  have h := he.2.2.1 a x y (ha.trans_le hx) hxy
  rwa [he.2.1 a ha] at h

def oneFrontier (H K : Ordered3Graph Nat) (f : Nat → Nat) (c C : Nat) :
    Set (OneHistory C) :=
  {p | ∃ x, c ≤ x ∧ IsLeaf H x ∧ oneHistory K C (f x) = p}

def twoFrontier (H K : Ordered3Graph Nat) (f : Nat → Nat) (c C : Nat) :
    Set (PairHistory C) :=
  {p | ∃ x y, c ≤ x ∧ x < y ∧ IsLeaf H x ∧ IsLeaf H y ∧
    pairHistory K C (f x) (f y) = p}

/-- Equality of the complete realized singleton and pair
frontiers, on the literal ambient cut, not just their cardinalities. -/
theorem fixed_frontiers {H K : Ordered3Graph Nat} {f e : Nat → Nat}
    (D : RoleDiary H) (E : RoleDiary K) (hf : ExactTR H K 3 f)
    (c : Nat) (hc : 3 ≤ c) (he : ExactTR H H c e) :
    cut (f ∘ e) c = cut f c ∧
    oneFrontier H K (f ∘ e) c (cut f c) = oneFrontier H K f c (cut f c) ∧
    twoFrontier H K (f ∘ e) c (cut f c) = twoFrontier H K f c (cut f c) := by
  have hfix : e (c-1) = c-1 := he.2.1 _ (by omega)
  have h1 (x : Nat) (hx : c ≤ x) :
      oneHistory K (cut f c) (f x) = oneHistory K (cut f c) (f (e x)) := by
    apply (oneHistory_eq_iff K _ _ _).mpr
    exact (sameOne_at_cut hf c x (e x) (by omega) hx
      (hx.trans (strictMono_nat_ge e he.1 x))).mp (one_fixed c he x hx)
  have h2 (x y : Nat) (hx : c ≤ x) (hxy : x < y) :
      pairHistory K (cut f c) (f x) (f y) =
        pairHistory K (cut f c) (f (e x)) (f (e y)) := by
    apply (pairHistory_eq_iff K _ _ _ _ _).mpr
    exact (sameTwo_at_cut hf c x y (e x) (e y) (by omega) hx
      (hx.trans (strictMono_nat_ge e he.1 x)) hxy (he.1 hxy)).mp (two_fixed c he x y hx hxy)
  refine ⟨by simp [cut,Function.comp_def,hfix],?_,?_⟩
  · ext p
    constructor
    · rintro ⟨x,hx,hl,heq⟩
      exact ⟨x,hx,hl,(h1 x hx).trans heq⟩
    · rintro ⟨x,hx,hl,heq⟩
      exact ⟨x,hx,hl,(h1 x hx).symm.trans heq⟩
  · ext p
    constructor
    · rintro ⟨x,y,hx,hxy,hl,hl',heq⟩
      exact ⟨x,y,hx,hxy,hl,hl',(h2 x y hx hxy).trans heq⟩
    · rintro ⟨x,y,hx,hxy,hl,hl',heq⟩
      exact ⟨x,y,hx,hxy,hl,hl',(h2 x y hx hxy).symm.trans heq⟩

/-- Factor a contained exact-TR copy through the enumeration of
the larger one. This is the purely algebraic local theorem step. -/
theorem factor_of_range_subset {H K L : Ordered3Graph Nat} {f g : Nat → Nat}
    {n : Nat} (hf : ExactTR K L n f) (hg : ExactTR H L n g)
    (h : Set.range g ⊆ Set.range f) :
    ∃ e : Nat → Nat, ExactTR H K n e ∧ g = f ∘ e := by
  classical
  have hex (x : Nat) : ∃ y, f y = g x := h ⟨x,rfl⟩
  let e := fun x => Classical.choose (hex x)
  have he (x : Nat) : f (e x) = g x := Classical.choose_spec (hex x)
  have hs : StrictMono e := by
    intro x y hxy
    apply hf.1.lt_iff_lt.mp
    rw [he,he]
    exact hg.1 hxy
  refine ⟨e,⟨hs,?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    apply hf.1.injective
    rw [he,hf.2.1 i hi,hg.2.1 i hi]
  · intro a b c hab hbc
    have hh := hf.2.2.1 (e a) (e b) (e c) (hs hab) (hs hbc)
    rw [he,he,he] at hh
    exact (hg.2.2.1 a b c hab hbc).trans hh.symm
  · intro x y
    apply hf.1.injective
    rw [← hf.2.2.2.1,he,he,he]
    exact hg.2.2.2.1 x y
  · intro x y z w hxy hzw
    apply hf.1.injective
    rw [← hf.2.2.2.2 _ _ _ _ (hs hxy) (hs hzw),he,he,he,he,he]
    exact hg.2.2.2.2 x y z w hxy hzw
  · funext x
    exact (he x).symm

end Frontier
end ThreeUniformDiaries.DenseMatrix.Appendix
