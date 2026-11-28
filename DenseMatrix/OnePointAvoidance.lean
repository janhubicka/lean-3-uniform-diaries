import DenseMatrix.UniformTRRamsey
import DenseMatrix.FiniteTailAvoidance

/-!
# Avoid a finite target region using the full TR theorem

One-point extensions of a fixed initial segment are automatically
TR. Their finite shapes are realized arbitrarily far out by
genericity. A homogeneous threshold colouring therefore cannot
take the bounded value. This avoids a second, bounded-start
generic recursion.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph

def oneTailMap (n x i : Nat) : Nat :=
  if i < n then i else x+(i-n)

theorem oneTailMap_mono (n x : Nat) (hx : n ≤ x) :
    StrictMono (oneTailMap n x) := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold oneTailMap
  split_ifs <;> omega

theorem oneTailMap_fix (n x i : Nat) (hi : i < n) :
    oneTailMap n x i = i := by simp [oneTailMap,hi]

@[simp] theorem oneTailMap_last (n x : Nat) : oneTailMap n x n = x := by
  simp [oneTailMap]

private theorem map_min_nat (a : Nat → Nat) (ha : Monotone a) (i j : Nat) :
    min (a i) (a j) = a (min i j) := by
  rcases le_total i j with h | h
  · simp [min_eq_left h,min_eq_left (ha h)]
  · simp [min_eq_right h,min_eq_right (ha h)]

theorem oneMeet_self (H : Ordered3Graph Nat) (x : Nat) :
    H.oneMeetLevel x x = x := by
  apply le_antisymm
  · simpa using H.oneMeetLevel_le_min x x
  · apply (oneAgreement_iff_le_meet H x x x (by simp)).mp
    intro a b hab hb
    rfl

section FixedCaps
variable (H K : Ordered3Graph Nat) (n : Nat) (a : Nat → Nat)
variable (hf : ∀ i < n, a i = i)
variable (he : ∀ i x y, i < x → x < y → y < n+1 →
  (H.edge i x y ↔ K.edge (a i) (a x) (a y)))

include hf he in
theorem one_fixed_cut (i x y : Nat) (hin : i ≤ n) (hix : i ≤ x) (hiy : i ≤ y)
    (hx : x < n+1) (hy : y < n+1) :
    H.SameOneTypeBelow i x y ↔ K.SameOneTypeBelow i (a x) (a y) := by
  constructor
  · intro h p q hpq hqi
    have h1 := he p q x hpq (hqi.trans_le hix) hx
    have h2 := he p q y hpq (hqi.trans_le hiy) hy
    rw [hf p (hpq.trans (hqi.trans_le hin)),hf q (hqi.trans_le hin)] at h1 h2
    exact h1.symm.trans ((h hpq hqi).trans h2)
  · intro h p q hpq hqi
    have h1 := he p q x hpq (hqi.trans_le hix) hx
    have h2 := he p q y hpq (hqi.trans_le hiy) hy
    rw [hf p (hpq.trans (hqi.trans_le hin)),hf q (hqi.trans_le hin)] at h1 h2
    exact h1.trans ((h hpq hqi).trans h2.symm)

include hf he in
theorem two_fixed_cut (i x y z w : Nat) (hin : i ≤ n)
    (hix : i ≤ x) (hiz : i ≤ z) (hxy : x < y) (hzw : z < w)
    (hx : x < n+1) (hy : y < n+1) (hz : z < n+1) (hw : w < n+1) :
    H.SameTwoTypeBelow i x y z w ↔ K.SameTwoTypeBelow i (a x) (a y) (a z) (a w) := by
  have h1 := one_fixed_cut H K n a hf he i x z hin hix hiz hx hz
  have h2 := one_fixed_cut H K n a hf he i y w hin (hix.trans hxy.le) (hiz.trans hzw.le) hy hw
  constructor
  · intro h
    refine ⟨h1.mp h.1,h2.mp h.2.1,?_⟩
    intro p hp
    have ha := he p x y (hp.trans_le hix) hxy hy
    have hb := he p z w (hp.trans_le hiz) hzw hw
    rw [hf p (hp.trans_le hin)] at ha hb
    exact ha.symm.trans ((h.2.2 hp).trans hb)
  · intro h
    refine ⟨h1.mpr h.1,h2.mpr h.2.1,?_⟩
    intro p hp
    have ha := he p x y (hp.trans_le hix) hxy hy
    have hb := he p z w (hp.trans_le hiz) hzw hw
    rw [hf p (hp.trans_le hin)] at ha hb
    exact ha.trans ((h.2.2 hp).trans hb.symm)

include hf he in
theorem finiteTR_of_oneTail (ha : StrictMono a) :
    FiniteTR H K (n+1) n a := by
  refine ⟨ha,hf,he,?_,?_⟩
  · intro x hx y hy
    by_cases hxy : x = y
    · subst y
      rw [oneMeet_self,oneMeet_self]
    · have hc : min x y < n := by omega
      have hcap : min (a x) (a y) = min x y :=
        (map_min_nat a ha.monotone x y).trans (hf _ hc)
      have hs := H.oneMeetLevel_le_min x y
      have ht := K.oneMeetLevel_le_min (a x) (a y)
      rw [hcap] at ht
      rw [hf _ (hs.trans_lt hc)]
      apply le_antisymm
      · apply (oneAgreement_iff_le_meet H _ x y ht).mp
        exact (one_fixed_cut H K n a hf he _ x y (ht.trans hc.le)
          (ht.trans (min_le_left _ _)) (ht.trans (min_le_right _ _)) hx hy).mpr
          (K.oneMeetLevel_agree (a x) (a y))
      · apply (oneAgreement_iff_le_meet K _ (a x) (a y) (by rw [hcap]; exact hs)).mp
        exact (one_fixed_cut H K n a hf he _ x y (hs.trans hc.le)
          (hs.trans (min_le_left _ _)) (hs.trans (min_le_right _ _)) hx hy).mp
          (H.oneMeetLevel_agree x y)
  · intro x hx y hy z hz w hw hxy hzw
    have hc : min x z < n := by omega
    have hcap : min (a x) (a z) = min x z :=
      (map_min_nat a ha.monotone x z).trans (hf _ hc)
    have hs := H.twoMeetLevel_le_min x y z w
    have ht := K.twoMeetLevel_le_min (a x) (a y) (a z) (a w)
    rw [hcap] at ht
    rw [hf _ (hs.trans_lt hc)]
    apply le_antisymm
    · apply (twoAgreement_iff_le_meet H _ x y z w ht).mp
      exact (two_fixed_cut H K n a hf he _ x y z w (ht.trans hc.le)
        (ht.trans (min_le_left _ _)) (ht.trans (min_le_right _ _)) hxy hzw hx hy hz hw).mpr
        (K.twoMeetLevel_agree (a x) (a y) (a z) (a w))
    · apply (twoAgreement_iff_le_meet K _ (a x) (a y) (a z) (a w)
        (by rw [hcap]; exact hs)).mp
      exact (two_fixed_cut H K n a hf he _ x y z w (hs.trans hc.le)
        (hs.trans (min_le_left _ _)) (hs.trans (min_le_right _ _)) hxy hzw hx hy hz hw).mp
        (H.twoMeetLevel_agree x y z w)

end FixedCaps

def oneTailSource (H : Ordered3Graph Nat) (n x : Nat) : Ordered3Graph Nat :=
  ⟨fun i j k => H.edge (oneTailMap n x i) (oneTailMap n x j) (oneTailMap n x k)⟩

theorem oneTailSource_TR (H : Ordered3Graph Nat) (n x : Nat) (hx : n ≤ x) :
    FiniteTR (oneTailSource H n x) H (n+1) n (oneTailMap n x) :=
  finiteTR_of_oneTail _ _ n _ (oneTailMap_fix n x)
    (fun _ _ _ _ _ _ => Iff.rfl) (oneTailMap_mono n x hx)

theorem oneTail_unbounded (G : GenericEnumerated3Graph) (n x B : Nat) (hx : n ≤ x) :
    ∃ y, n ≤ y ∧ B < y ∧
      FiniteTR (oneTailSource G.graph n x) G.graph (n+1) n (oneTailMap n y) := by
  let m := max n (B+1)
  have hnm : n ≤ m := le_max_left _ _
  obtain ⟨y,hym,hy⟩ := G.extension m
    (fun i j => edgeBit G.graph i.val j.val x)
  have hyn := hnm.trans hym
  refine ⟨y,hyn,(Nat.lt_succ_self B).trans_le ((le_max_right _ _).trans hym),?_⟩
  apply finiteTR_of_oneTail _ _ n _ (oneTailMap_fix n y) _ (oneTailMap_mono n y hyn)
  intro i j k hij hjk hk
  change G.graph.edge (oneTailMap n x i) (oneTailMap n x j) (oneTailMap n x k) ↔
    G.graph.edge (oneTailMap n y i) (oneTailMap n y j) (oneTailMap n y k)
  have hi : i < n := by omega
  have hj : j < n := by omega
  rw [oneTailMap_fix n x i hi,oneTailMap_fix n x j hj,
    oneTailMap_fix n y i hi,oneTailMap_fix n y j hj]
  by_cases hkn : k < n
  · rw [oneTailMap_fix n x k hkn,oneTailMap_fix n y k hkn]
  · have hke : k = n := by omega
    subst k
    rw [oneTailMap_last,oneTailMap_last]
    have ht := hy ⟨i,hi.trans_le hnm⟩ ⟨j,hj.trans_le hnm⟩
      (show (⟨i,hi.trans_le hnm⟩ : Fin m) < ⟨j,hj.trans_le hnm⟩ from hij)
    classical
    exact (by simpa [edgeBit] using ht.symm : G.graph.edge i j x ↔ G.graph.edge i j y)

theorem fullTR_tail_avoids (G : GenericEnumerated3Graph) (n B : Nat) :
    ∃ f : Nat → Nat, ExactTR G.graph G.graph n f ∧
      ∀ x, n ≤ x → B < f x := by
  classical
  let colour : ∀ h, (Fin h → Nat) → Fin 2 := fun h v =>
    if hh : n < h then
      if v ⟨n,hh⟩ ≤ B then 0 else 1
    else 0
  obtain ⟨f,hf,hm⟩ := bounded_tail_fullTR G n 1 2 colour
  refine ⟨f,hf,?_⟩
  intro x hx
  obtain ⟨y,hyn,hyB,hy⟩ := oneTail_unbounded G n x B hx
  have hxTR := oneTailSource_TR G.graph n x hx
  have hh := hm 1 (le_refl 1) (oneTailSource G.graph n x)
    (oneTailMap n x) (oneTailMap n y) hxTR hy
  have hfy : B < f y := hyB.trans_le (strictMono_nat_ge f hf.1 y)
  by_contra hn
  have hfx : f x ≤ B := by omega
  simp [colour,hfx,show ¬ f y ≤ B by omega] at hh

/-- An arbitrary injective outer map has only finitely many
preimages of the bounded target region. -/
theorem injective_bounded_preimages (F : Nat → Nat) (hF : Function.Injective F) (B : Nat) :
    ∃ M, ∀ x, M < x → B < F x := by
  classical
  let M := (Finset.univ : Finset (Fin (B+1))).sup (fun y => Function.invFun F y.val)
  refine ⟨M,?_⟩
  intro x hx
  by_contra hn
  have he : F x < B+1 := by omega
  have hle : Function.invFun F (F x) ≤ M :=
    Finset.le_sup (f := fun y : Fin (B+1) => Function.invFun F y.val)
      (Finset.mem_univ (⟨F x,he⟩ : Fin (B+1)))
  rw [Function.leftInverse_invFun hF x] at hle
  omega

theorem fullTR_outer_avoids (G : GenericEnumerated3Graph)
    (F : Nat → Nat) (hF : Function.Injective F) (n B : Nat) :
    ∃ f : Nat → Nat, ExactTR G.graph G.graph n f ∧
      ∀ x, n ≤ x → B < F (f x) := by
  obtain ⟨M,hM⟩ := injective_bounded_preimages F hF B
  obtain ⟨f,hf,ha⟩ := fullTR_tail_avoids G n M
  exact ⟨f,hf,fun x hx => hM (f x) (ha x hx)⟩

end ThreeUniformDiaries.DenseMatrix
