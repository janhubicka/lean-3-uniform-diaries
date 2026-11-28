import DenseMatrix.PictureCompletion

/-!
# Geometry of genuine strong subtrees

A refinement with the same initial level indices necessarily
has the same initial carriers. In particular the converse does
not have to add every fixed initial node to its prescribed picture.
We also prove ambient meet closure of actual strong carriers.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Milliken Milliken.GeneralTree

namespace StrongGeometry
variable {U : AmbientTree}

theorem root_eq_of_refines_of_level_eq (V B : StrongSubtree U)
    (hVB : V.Refines B) (h : V.levels 0 = B.levels 0) :
    V.root = B.root := by
  have he : U.level B.root = U.level V.root := by rw [B.root_level,V.root_level,h]
  exact (U.eq_of_le_of_level_eq (B.root_below V.root (hVB V.root_mem)) he).symm

theorem sourceLevel_eq_of_refines_of_prefix (V B : StrongSubtree U)
    (hVB : V.Refines B) (k : Nat)
    (h : ∀ i ≤ k, V.levels i = B.levels i) :
    V.sourceLevel k = B.sourceLevel k := by
  induction k with
  | zero =>
    rw [V.sourceLevel_zero_eq_singleton,B.sourceLevel_zero_eq_singleton,
      root_eq_of_refines_of_level_eq V B hVB (h 0 (le_refl 0))]
  | succ k ih =>
    have hprev : V.sourceLevel k = B.sourceLevel k :=
      ih (fun i hi => h i (hi.trans (Nat.le_succ k)))
    have hlevel : V.levels (k+1) = B.levels (k+1) := h (k+1) (le_refl _)
    ext x
    constructor
    · intro hx
      exact ⟨hVB hx.1,hx.2.trans hlevel⟩
    · intro hx
      obtain ⟨p,hp,hpl,hpx⟩ := B.predecessor_exists k x hx.1 hx.2
      have hpV : p ∈ V.sourceLevel k := by
        rw [hprev]
        exact ⟨hp,hpl⟩
      have hlt : p < x := by
        refine lt_of_le_of_ne hpx ?_
        intro he
        have hh := congrArg U.level he
        have hs : B.levels k < B.levels (k+1) :=
          B.levels_strictMono (Nat.lt_succ_self k)
        exact (ne_of_lt hs) (hpl.symm.trans (hh.trans hx.2))
      obtain ⟨c,hc,hcx⟩ := U.exists_child_le_of_lt hlt
      obtain ⟨z,hz,_⟩ := V.successor_unique k p hpV.1 hpV.2 c hc
      obtain ⟨w,hw,hu⟩ := B.successor_unique k p hp hpl c hc
      have hzx : z = x :=
        (hu z ⟨hVB hz.1,hz.2.1.trans hlevel,hz.2.2⟩).trans
          (hu x ⟨hx.1,hx.2,hcx⟩).symm
      rw [← hzx]
      exact ⟨hz.1,hz.2.1⟩

theorem stem_eq_of_refines_of_levels (V B : StrongSubtree U)
    (hVB : V.Refines B) (n : Nat)
    (h : ∀ i < n, V.levels i = B.levels i) :
    r n V = r n B := by
  apply FiniteApprox.ext_carrier
  change V.initialPart n = B.initialPart n
  ext x
  constructor
  · rintro ⟨hx,k,hk,hxlev⟩
    exact ⟨hVB hx,k,hk,hxlev.trans (h k hk)⟩
  · rintro ⟨hx,k,hk,hxlev⟩
    have he := sourceLevel_eq_of_refines_of_prefix V B hVB k
      (fun i hi => h i (hi.trans_lt hk))
    have hmem : x ∈ V.sourceLevel k := by
      rw [he]
      exact ⟨hx,hxlev⟩
    exact ⟨hmem.1,k,hk,hmem.2⟩

/-- Every strong carrier is meet closed in the original ambient,
not just in the compressed source order. -/
theorem inf_mem (B : StrongSubtree U) {x y : U}
    (hx : x ∈ B.carrier) (hy : y ∈ B.carrier) : x ⊓ y ∈ B.carrier := by
  classical
  obtain ⟨i,hxi⟩ := B.carrier_levels x hx
  obtain ⟨j,hyj⟩ := B.carrier_levels y hy
  let P : Nat → Prop := fun k => ∃ z ∈ B.sourceLevel k, z ≤ x ∧ z ≤ y
  let k := Nat.findGreatest P (min i j)
  have hk : k ≤ min i j := Nat.findGreatest_le (P := P) _
  have hP0 : P 0 := ⟨B.root,⟨B.root_mem,B.root_level⟩,
    B.root_below x hx,B.root_below y hy⟩
  have hPk : P k := Nat.findGreatest_spec (P := P) (m := 0) (Nat.zero_le _) hP0
  obtain ⟨z,hz,hzx,hzy⟩ := hPk
  have hzm : z ≤ x ⊓ y := le_inf hzx hzy
  by_cases he : z = x ⊓ y
  · rw [← he]
    exact hz.1
  have hlt : z < x ⊓ y := lt_of_le_of_ne hzm he
  have hzi : z < x := lt_of_lt_of_le hlt inf_le_left
  have hzj : z < y := lt_of_lt_of_le hlt inf_le_right
  have hki : k < i := by
    apply B.levels_strictMono.lt_iff_lt.mp
    have hl := U.level_lt hzi
    exact hz.2.symm.trans_lt (hl.trans_eq hxi)
  have hkj : k < j := by
    apply B.levels_strictMono.lt_iff_lt.mp
    have hl := U.level_lt hzj
    exact hz.2.symm.trans_lt (hl.trans_eq hyj)
  obtain ⟨c,hzc,hcm⟩ := U.exists_child_le_of_lt hlt
  obtain ⟨p,hp,hpx⟩ := B.exists_sourceLevel_ancestor
    (show k+1 ≤ i from Nat.succ_le_of_lt hki) (show x ∈ B.sourceLevel i from ⟨hx,hxi⟩)
  obtain ⟨q,hq,hqy⟩ := B.exists_sourceLevel_ancestor
    (show k+1 ≤ j from Nat.succ_le_of_lt hkj) (show y ∈ B.sourceLevel j from ⟨hy,hyj⟩)
  have hcl : U.level c ≤ B.levels (k+1) := by
    have hh := U.level_covBy hzc
    have hs : B.levels k < B.levels (k+1) :=
      B.levels_strictMono (Nat.lt_succ_self k)
    have hzlev : U.level z = B.levels k := hz.2
    omega
  have hcp : c ≤ p := PictureCompletion.ancestor_le_of_level
    (hcm.trans inf_le_left) hpx (hcl.trans_eq hp.2.symm)
  have hcq : c ≤ q := PictureCompletion.ancestor_le_of_level
    (hcm.trans inf_le_right) hqy (hcl.trans_eq hq.2.symm)
  obtain ⟨w,hw,hu⟩ := B.successor_unique k z hz.1 hz.2 c hzc
  have hpq : p = q := (hu p ⟨hp.1,hp.2,hcp⟩).trans (hu q ⟨hq.1,hq.2,hcq⟩).symm
  have hnew : P (k+1) := ⟨p,hp,hpx,by rw [hpq]; exact hqy⟩
  have hbad : k+1 ≤ k := Nat.le_findGreatest (P := P)
    (le_min (Nat.succ_le_of_lt hki) (Nat.succ_le_of_lt hkj)) hnew
  omega

end StrongGeometry
end ThreeUniformDiaries.DenseMatrix
