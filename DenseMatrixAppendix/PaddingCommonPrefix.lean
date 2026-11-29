import DenseMatrixAppendix.PaddingHistories
import DenseMatrixAppendix.SpectatorIdeal

/-!
# Locality of the padded history selections

Agreement through the selected level before a cut does not
require agreement of the next selected levels. The intervening
immediate child is the last common raw level, and the extensions
beyond that child are irrelevant to its restriction.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority BlockLabels Projection
namespace Padding

theorem extendHistory_congr {F : Nat → Type}
    (s t : ∀ n, F n → F (n+1)) {i j : Nat} (hij : i ≤ j)
    (x : F i) (h : ∀ n, i ≤ n → n < j → ∀ y, s n y = t n y) :
    extendHistory s i x j hij = extendHistory t i x j hij := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    rfl
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      rw [extend_self,extend_self]
    · have hij' : i ≤ j := by omega
      rw [extend_step s hij',extend_step t hij']
      rw [ih hij' (fun n hn hn' y => h n hn (by omega) y)]
      exact h j hij' (Nat.lt_succ_self j) _

theorem extendHistory_heq {F : Nat → Type}
    (s t : ∀ n, F n → F (n+1))
    {i i' j j' : Nat} (hij : i ≤ j) (hij' : i' ≤ j')
    {x : F i} {y : F i'} (hi : i = i') (hj : j = j') (hxy : HEq x y)
    (h : ∀ n, i ≤ n → n < j → ∀ z, s n z = t n z) :
    HEq (extendHistory s i x j hij) (extendHistory t i' y j' hij') := by
  subst i'
  subst j'
  have he : x = y := eq_of_heq hxy
  subst y
  exact heq_of_eq (extendHistory_congr s t hij x h)

theorem pairChild_heq {i j : Nat} (h : i = j)
    {p u v : PairHistory i} {p' u' v' : PairHistory j} (b : Bool)
    (hp : HEq p p') (hu : HEq u u') (hv : HEq v v') :
    HEq (pairChild i p u v b) (pairChild j p' u' v' b) := by
  subst j
  have hp' := eq_of_heq hp
  have hu' := eq_of_heq hu
  have hv' := eq_of_heq hv
  subst p'; subst u'; subst v'
  rfl

theorem oneChild_heq {i j : Nat} (h : i = j)
    {p : OneHistory i} {p' : OneHistory j} {q : PairHistory i} {q' : PairHistory j}
    (hp : HEq p p') (hq : HEq q q') :
    HEq (oneChild i p q) (oneChild j p' q') := by
  subst j
  have hp' := eq_of_heq hp
  have hq' := eq_of_heq hq
  subst p'; subst q'
  rfl

theorem restrictHistory_heq {F : Nat → Type} (parent : ∀ n, F (n+1) → F n)
    {i j k : Nat} (hij : i ≤ j) (hik : i ≤ k) {x : F j} {y : F k}
    (hjk : j = k) (he : HEq x y) :
    restrictHistory parent i j hij x = restrictHistory parent i k hik y := by
  subst k
  have h := eq_of_heq he
  subst y
  rfl

theorem restrictHistory_cut_heq {F : Nat → Type} (parent : ∀ n, F (n+1) → F n)
    {i j k : Nat} (h : i = j) (hi : i ≤ k) (hj : j ≤ k) (x : F k) :
    HEq (restrictHistory parent i k hi x) (restrictHistory parent j k hj x) := by
  subst j
  rfl

theorem root_heq {F : Nat → Type} {i : Nat} (h : i = 0) (x : F 0) :
    HEq (h.symm ▸ x : F i) x := by
  subst i
  rfl

section Comparison

variable (l0 l1 : Nat → Nat) (hm0 : StrictMono l0) (hm1 : StrictMono l1)
variable (hz0 : l0 0 = 0) (hz1 : l1 0 = 0)
variable (b0 b1 : Nat → Bool) (q0 q1 : Nat → Nat → Bool)
local notation "S" => selection l0 hm0 hz0 b0 q0
local notation "T" => selection l1 hm1 hz1 b1 q1

/-- Equality at a selected source level requires agreement only
through that level, never at the next level. -/
theorem mapPair_common (k : Nat) (hlevel : ∀ i ≤ k, l0 i = l1 i)
    (hbit : ∀ r < l0 k, b0 r = b1 r) (p : PairHistory k) :
    HEq ((S).mapPair k p) ((T).mapPair k p) := by
  induction k with
  | zero =>
    exact (root_heq (F := PairHistory) hz0 ()).trans (root_heq (F := PairHistory) hz1 ()).symm
  | succ k ih =>
    have hlev := hlevel k (Nat.le_succ k)
    have ih' (u : PairHistory k) :
        HEq ((S).mapPair k u) ((T).mapPair k u) :=
      ih (fun i hi => hlevel i (hi.trans (Nat.le_succ k)))
        (fun r hr => hbit r (hr.trans (hm0 (Nat.lt_succ_self k)))) u
    simp only [HistorySelection.mapPair]
    change HEq (extendHistory (pairStep b0) _ _ _ _) (extendHistory (pairStep b1) _ _ _ _)
    apply extendHistory_heq
    · exact congrArg (fun r : Nat => r+1) hlev
    · exact hlevel _ le_rfl
    · exact pairChild_heq hlev _ (ih' p.1) (ih' p.2.1) (ih' p.2.2.1)
    · intro n hn hn' x
      unfold pairStep
      rw [hbit n hn']

theorem mapOne_common (k : Nat) (hlevel : ∀ i ≤ k, l0 i = l1 i)
    (hbit : ∀ r < l0 k, b0 r = b1 r)
    (hcol : ∀ r < l0 k, q0 r = q1 r) (p : OneHistory k) :
    HEq ((S).mapOne k p) ((T).mapOne k p) := by
  induction k with
  | zero =>
    exact (root_heq (F := OneHistory) hz0 ()).trans (root_heq (F := OneHistory) hz1 ()).symm
  | succ k ih =>
    have hlev := hlevel k (Nat.le_succ k)
    have hlev' : ∀ i ≤ k, l0 i = l1 i :=
      fun i hi => hlevel i (hi.trans (Nat.le_succ k))
    have hbit' : ∀ r < l0 k, b0 r = b1 r :=
      fun r hr => hbit r (hr.trans (hm0 (Nat.lt_succ_self k)))
    have hcol' : ∀ r < l0 k, q0 r = q1 r :=
      fun r hr => hcol r (hr.trans (hm0 (Nat.lt_succ_self k)))
    simp only [HistorySelection.mapOne]
    change HEq (extendHistory (oneStep q0) _ _ _ _) (extendHistory (oneStep q1) _ _ _ _)
    apply extendHistory_heq
    · exact congrArg (fun r : Nat => r+1) hlev
    · exact hlevel _ le_rfl
    · exact oneChild_heq hlev (ih hlev' hbit' hcol' p.1)
        (mapPair_common l0 l1 hm0 hm1 hz0 hz1 b0 b1 q0 q1 k hlev' hbit' p.2)
    · intro n hn hn' x
      unfold oneStep
      rw [hcol n hn']

/-- Restricting a future mapped pair to the immediate child of
source level k is independent of how far the next selected level
was skipped. -/
theorem pair_child_readout (R : HistorySelection) (hR : R.Extends)
    {k i : Nat} (hi : k+1 ≤ i) (p : PairHistory i) :
    restrictPair (R.level k+1) (R.level i)
      ((Nat.succ_le_of_lt (R.increasing (Nat.lt_succ_self k))).trans (R.increasing.monotone hi))
      (R.mapPair i p) =
    let u := restrictPair (k+1) i hi p
    pairChild (R.level k) (R.mapPair k u.1) (R.mapPair k u.2.1)
      (R.mapPair k u.2.2.1) u.2.2.2 := by
  rw [← restrictPair_trans (Nat.succ_le_of_lt (R.increasing (Nat.lt_succ_self k)))
    (R.increasing.monotone hi)]
  rw [R.mapPair_restrict hR hi]
  exact hR.pair k _

theorem one_child_readout (R : HistorySelection) (hR : R.Extends)
    {k i : Nat} (hi : k+1 ≤ i) (p : OneHistory i) :
    restrictOne (R.level k+1) (R.level i)
      ((Nat.succ_le_of_lt (R.increasing (Nat.lt_succ_self k))).trans (R.increasing.monotone hi))
      (R.mapOne i p) =
    let u := restrictOne (k+1) i hi p
    oneChild (R.level k) (R.mapOne k u.1) (R.mapPair k u.2) := by
  rw [← restrictOne_trans (Nat.succ_le_of_lt (R.increasing (Nat.lt_succ_self k)))
    (R.increasing.monotone hi)]
  rw [R.mapOne_restrict hR hi]
  exact hR.one k _

/-- Common raw prefix at the end of the block of source k, even
when the two next selected levels differ. -/
theorem pair_child_common {k i : Nat} (hi : k+1 ≤ i)
    (hlevel : ∀ j ≤ k, l0 j = l1 j)
    (hbit : ∀ r < l0 k, b0 r = b1 r)
    (p : PairHistory i)
    (h0 : l0 k+1 ≤ l0 i) (h1 : l0 k+1 ≤ l1 i) :
    restrictPair (l0 k+1) (l0 i) h0 ((S).mapPair i p) =
      restrictPair (l0 k+1) (l1 i) h1 ((T).mapPair i p) := by
  have hlev := hlevel k le_rfl
  have hS := pair_child_readout S (selection_extends l0 hm0 hz0 b0 q0) hi p
  have hT := pair_child_readout T (selection_extends l1 hm1 hz1 b1 q1) hi p
  let u := restrictPair (k+1) i hi p
  have he := pairChild_heq hlev u.2.2.2
    (mapPair_common l0 l1 hm0 hm1 hz0 hz1 b0 b1 q0 q1 k hlevel hbit u.1)
    (mapPair_common l0 l1 hm0 hm1 hz0 hz1 b0 b1 q0 q1 k hlevel hbit u.2.1)
    (mapPair_common l0 l1 hm0 hm1 hz0 hz1 b0 b1 q0 q1 k hlevel hbit u.2.2.1)
  have ht : HEq (restrictPair (l0 k+1) (l1 i) h1 ((T).mapPair i p))
      (restrictPair (l1 k+1) (l1 i) (by omega) ((T).mapPair i p)) := by
    exact restrictHistory_cut_heq pairParent (congrArg (fun r : Nat => r+1) hlev) _ _ _
  exact eq_of_heq ((heq_of_eq hS).trans (he.trans ((heq_of_eq hT.symm).trans ht.symm)))

theorem one_child_common {k i : Nat} (hi : k+1 ≤ i)
    (hlevel : ∀ j ≤ k, l0 j = l1 j)
    (hbit : ∀ r < l0 k, b0 r = b1 r)
    (hcol : ∀ r < l0 k, q0 r = q1 r)
    (p : OneHistory i)
    (h0 : l0 k+1 ≤ l0 i) (h1 : l0 k+1 ≤ l1 i) :
    restrictOne (l0 k+1) (l0 i) h0 ((S).mapOne i p) =
      restrictOne (l0 k+1) (l1 i) h1 ((T).mapOne i p) := by
  have hlev := hlevel k le_rfl
  have hS := one_child_readout S (selection_extends l0 hm0 hz0 b0 q0) hi p
  have hT := one_child_readout T (selection_extends l1 hm1 hz1 b1 q1) hi p
  let u := restrictOne (k+1) i hi p
  have he := oneChild_heq hlev
    (mapOne_common l0 l1 hm0 hm1 hz0 hz1 b0 b1 q0 q1 k hlevel hbit hcol u.1)
    (mapPair_common l0 l1 hm0 hm1 hz0 hz1 b0 b1 q0 q1 k hlevel hbit u.2)
  have ht : HEq (restrictOne (l0 k+1) (l1 i) h1 ((T).mapOne i p))
      (restrictOne (l1 k+1) (l1 i) (by omega) ((T).mapOne i p)) := by
    exact restrictHistory_cut_heq oneParent (congrArg (fun r : Nat => r+1) hlev) _ _ _
  exact eq_of_heq ((heq_of_eq hS).trans (he.trans ((heq_of_eq hT.symm).trans ht.symm)))

end Comparison
end Padding
end ThreeUniformDiaries.DenseMatrix.Appendix
