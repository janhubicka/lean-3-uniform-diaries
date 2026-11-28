import DenseMatrix.TRAlgebra
import ThreeUniformDiaries.DiaryFinitePointedEnvelope
import ThreeUniformDiaries.DiaryFiniteSingletonEnvelope

/-!
# Finite diary envelopes in the new full-TR interface

The old local envelope lemmas already establish exact singleton
and auxiliary pair meets of their actual finite carriers, not a
Ramsey assertion. Combine those two numerical identities using
twoMeetLevel_eq_min. Then identical induced finite shapes are
represented by genuine full-TR maps with the same source.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

private theorem mono_min (a : Nat → Nat) (ha : Monotone a) (x y : Nat) :
    a (min x y) = min (a x) (a y) := by
  rcases le_total x y with h | h
  · simp [min_eq_left h,min_eq_left (ha h)]
  · simp [min_eq_right h,min_eq_right (ha h)]

theorem finiteTR_of_aux_meets (K : Ordered3Graph Nat) (h n : Nat)
    (a : Nat → Nat) (ha : StrictMono a)
    (hfix : ∀ i < n, a i = i)
    (hone : ∀ x y, x < h → y < h →
      K.oneMeetLevel (a x) (a y) = a ((K.pullback a).oneMeetLevel x y))
    (haux : ∀ x y z w, x < y → z < w → y < h → w < h →
      K.auxMeetLevel (a x) (a y) (a z) (a w) =
        a ((K.pullback a).auxMeetLevel x y z w)) :
    FiniteTR (K.pullback a) K h n a := by
  refine ⟨ha,hfix,fun _ _ _ _ _ _ => Iff.rfl,?_,?_⟩
  · intro x hx y hy
    exact hone x y hx hy
  · intro x hx y hy z hz w hw hxy hzw
    rw [K.twoMeetLevel_eq_min _ _ _ _ (ha hxy) (ha hzw),
      (K.pullback a).twoMeetLevel_eq_min _ _ _ _ hxy hzw,
      haux x y z w hxy hzw hy hw,hone x z hx hz,hone y w hy hw]
    rw [mono_min a ha.monotone,mono_min a ha.monotone]

theorem singletonEnvelope_finiteTR {K : Ordered3Graph Nat} {n x : Nat}
    (E : K.FiniteSingletonEnvelope n x) :
    FiniteTR E.induced K (n+1) n E.enumerate :=
  finiteTR_of_aux_meets K (n+1) n E.enumerate E.strictMono E.protected_prefix
    E.singleton_meets E.auxiliary_meets

theorem pointedEnvelope_finiteTR {K : Ordered3Graph Nat} {n x y : Nat}
    (E : K.FinitePointedEnvelope n x y) :
    FiniteTR E.induced K E.size n E.enumerate :=
  finiteTR_of_aux_meets K E.size n E.enumerate E.strictMono E.protected_prefix
    E.singleton_meets E.auxiliary_meets

/-- A common finite source, with just one exterior vertex. -/
structure CommonOneEnvelope (K : Ordered3Graph Nat) (n x y : Nat) where
  source : Ordered3Graph Nat
  first : Nat → Nat
  second : Nat → Nat
  firstTR : FiniteTR source K (n+1) n first
  secondTR : FiniteTR source K (n+1) n second
  firstLast : first n = x
  secondLast : second n = y

/-- A common finite source, with two marked terminal vertices,
and possibly their one-split immediately before them. -/
structure CommonPairEnvelope (K : Ordered3Graph Nat) (n a b c d : Nat) where
  tail : Nat
  tail_lower : 2 ≤ tail
  tail_upper : tail ≤ 3
  source : Ordered3Graph Nat
  first : Nat → Nat
  second : Nat → Nat
  firstTR : FiniteTR source K (n+tail) n first
  secondTR : FiniteTR source K (n+tail) n second
  firstLeft : first (n+tail-2) = a
  firstRight : first (n+tail-1) = b
  secondLeft : second (n+tail-2) = c
  secondRight : second (n+tail-1) = d

theorem common_one_envelope {H K : Ordered3Graph Nat}
    (ψ : H.Embedding K) (hψ : ψ.TypeRespecting)
    (i x y : Nat) (hix : i ≤ x) (hiy : i ≤ y)
    (hsame : H.SameOneTypeBelow i x y) :
    Nonempty (CommonOneEnvelope K (ψ i) (ψ x) (ψ y)) := by
  let n := ψ i
  let E := FiniteSingletonEnvelope.ofVertex K n (ψ x) (ψ.strictMono.monotone hix)
  let F := FiniteSingletonEnvelope.ofVertex K n (ψ y) (ψ.strictMono.monotone hiy)
  have him := (hψ.one i x y hix hiy).mp hsame
  have hshape : SamePrefix E.induced F.induced (n+1) := by
    intro a b c hab hbc hc
    change K.edge (E.enumerate a) (E.enumerate b) (E.enumerate c) ↔
      K.edge (F.enumerate a) (F.enumerate b) (F.enumerate c)
    have ha : a < n := by omega
    have hb : b < n := by omega
    rw [E.protected_prefix a ha,E.protected_prefix b hb,
      F.protected_prefix a ha,F.protected_prefix b hb]
    by_cases hcn : c < n
    · rw [E.protected_prefix c hcn,F.protected_prefix c hcn]
    · have he : c = n := by omega
      subst c
      rw [E.endpoint,F.endpoint]
      exact him hab hb
  exact ⟨⟨E.induced,E.enumerate,F.enumerate,singletonEnvelope_finiteTR E,
    FiniteTR.change_source (fun a b c hab hbc hc => (hshape a b c hab hbc hc).symm)
      (singletonEnvelope_finiteTR F),E.endpoint,F.endpoint⟩⟩

theorem common_pair_envelope {H K : Ordered3Graph Nat}
    (D : RoleDiary H) (ψ : H.Embedding K) (hψ : ψ.TypeRespecting)
    (i a b c d : Nat) (hi : 3 ≤ i)
    (hia : i ≤ a) (hic : i ≤ c) (hab : a < b) (hcd : c < d)
    (ha : IsLeaf H a) (hb : IsLeaf H b) (hc : IsLeaf H c) (hd : IsLeaf H d)
    (hsame : H.SameTwoTypeBelow i a b c d) :
    Nonempty (CommonPairEnvelope K (ψ i) (ψ a) (ψ b) (ψ c) (ψ d)) := by
  let n := ψ i
  have hcases := H.sameTwoTypeBelow_same_envelope_case i a b c d
    hia (hia.trans hab.le) hic (hic.trans hcd.le) hsame
  by_cases he : H.oneMeetLevel a b < i
  · let E := FinitePointedEnvelope.ofTwoTail ψ hψ i a b he hia hab
    let F := FinitePointedEnvelope.ofTwoTail ψ hψ i c d (hcases.mp he) hic hcd
    have hE : E.size = n+2 := rfl
    have hF : F.size = n+2 := rfl
    have hs : SamePrefix F.induced E.induced (n+2) := by
      intro x y z hxy hyz hz
      have h := (hψ.two i a b c d hia hab hic hcd).mp hsame
      have hfirst : E.enumerate n = ψ a := twoTailInsertion_first _ _ _
      have hsecond : E.enumerate (n+1) = ψ b := twoTailInsertion_second _ _ _
      have hthird : F.enumerate n = ψ c := twoTailInsertion_first _ _ _
      have hfourth : F.enumerate (n+1) = ψ d := twoTailInsertion_second _ _ _
      have hpair : K.SameTwoTypeBelow n (E.enumerate n) (E.enumerate (n+1))
          (F.enumerate n) (F.enumerate (n+1)) := by
        rw [hfirst,hsecond,hthird,hfourth]
        exact h
      exact (K.pointed_two_tail_edge_agreement_of_pair_type E.enumerate F.enumerate n
        E.protected_prefix F.protected_prefix hpair x y z hxy hyz hz).symm
    refine ⟨⟨2,by omega,by omega,E.induced,E.enumerate,F.enumerate,?_,?_,?_,?_,?_,?_⟩⟩
    · simpa only [hE] using pointedEnvelope_finiteTR E
    · apply FiniteTR.change_source hs
      simpa only [hF] using pointedEnvelope_finiteTR F
    · simpa only [hE] using E.first_endpoint
    · simpa only [hE] using E.second_endpoint
    · simpa only [hF] using F.first_endpoint
    · simpa only [hF] using F.second_endpoint
  · have he' : i ≤ H.oneMeetLevel a b := Nat.le_of_not_gt he
    have hf' : i ≤ H.oneMeetLevel c d := Nat.le_of_not_gt (fun hh => he (hcases.mpr hh))
    let E := FinitePointedEnvelope.ofRoleThreeTail D ψ hψ i a b hi hia hab ha hb he'
    let F := FinitePointedEnvelope.ofRoleThreeTail D ψ hψ i c d hi hic hcd hc hd hf'
    have hE : E.size = n+3 := rfl
    have hF : F.size = n+3 := rfl
    have hs : SamePrefix F.induced E.induced (n+3) := by
      intro x y z hxy hyz hz
      exact (D.pointed_three_tail_shapes_of_same_leaf_two_type ψ hψ
        i a b c d hi hia hic hab hcd ha hb hc hd hsame he'
        x y z hxy hyz hz).symm
    refine ⟨⟨3,by omega,by omega,E.induced,E.enumerate,F.enumerate,?_,?_,?_,?_,?_,?_⟩⟩
    · simpa only [hE] using pointedEnvelope_finiteTR E
    · apply FiniteTR.change_source hs
      simpa only [hF] using pointedEnvelope_finiteTR F
    · simpa only [hE] using E.first_endpoint
    · simpa only [hE] using E.second_endpoint
    · simpa only [hF] using F.first_endpoint
    · simpa only [hF] using F.second_endpoint

end ThreeUniformDiaries.DenseMatrix
