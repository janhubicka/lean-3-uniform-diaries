import ThreeUniformDiaries.TwoTypeMeetLevel

/-!
# Exact numerical meets from forward agreement and inducedness

Agreement at selected cuts alone does not record where a proper
disagreement first occurs inside a skipped interval. This bridge uses
the induced edge at the first differing source cut to locate it.
-/

namespace ThreeUniformDiaries.DenseMatrix

open Ordered3Graph

theorem exact_capped_meet (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q]
    (f : Nat → Nat) (hf : StrictMono f) (m : Nat)
    (hbase : P 0)
    (hdown : ∀ a b : Nat, a ≤ b → Q b → Q a)
    (hkeep : ∀ k : Nat, k ≤ m → P k → Q (f k))
    (hfirst : ∀ k : Nat, k < m → P k → ¬ P (k + 1) → ¬ Q (f k + 1)) :
    Nat.findGreatest Q (f m) = f (Nat.findGreatest P m) := by
  let p := Nat.findGreatest P m
  have hp : p ≤ m := Nat.findGreatest_le m
  have hP : P p := Nat.findGreatest_spec (m := 0) (by omega) hbase
  have hQp : Q (f p) := hkeep p hp hP
  have hlow : f p ≤ Nat.findGreatest Q (f m) :=
    Nat.le_findGreatest (hf.monotone hp) hQp
  have hupper : Nat.findGreatest Q (f m) ≤ f m := Nat.findGreatest_le (f m)
  change Nat.findGreatest Q (f m) = f p
  apply Nat.le_antisymm _ hlow
  by_cases hc : p = m
  · simpa [hc] using hupper
  · have hp' : p < m := by omega
    have hfail : ¬ P (p + 1) := by
      intro hn
      have hh : p + 1 ≤ p := Nat.le_findGreatest (by omega : p + 1 ≤ m) hn
      omega
    have hQfail := hfirst p hp' hP hfail
    have hQ : Q (Nat.findGreatest Q (f m)) :=
      Nat.findGreatest_spec (hf.monotone hp) hQp
    by_contra hn
    exact hQfail (hdown _ _ (by omega) hQ)

private theorem map_min (f : Nat → Nat) (hf : StrictMono f) (u v : Nat) :
    f (min u v) = min (f u) (f v) := by
  rcases le_total u v with h | h
  · simp [min_eq_left h, min_eq_left (hf.monotone h)]
  · simp [min_eq_right h, min_eq_right (hf.monotone h)]

/-- The exact 1-meet bridge for induced embeddings. Only forward
preservation of type agreement is required. -/
theorem oneMeet_of_forward (H K : Ordered3Graph Nat) (f : H.Embedding K)
    (hkeep : ∀ i x y : Nat, i ≤ x → i ≤ y → H.SameOneTypeBelow i x y →
      K.SameOneTypeBelow (f i) (f x) (f y))
    (x y : Nat) : K.oneMeetLevel (f x) (f y) = f (H.oneMeetLevel x y) := by
  classical
  unfold Ordered3Graph.oneMeetLevel
  rw [← map_min f f.strictMono x y]
  apply exact_capped_meet _ _ f f.strictMono (min x y)
  · intro a b hab hb
    omega
  · intro i j hij h a b hab hb
    exact h hab (lt_of_lt_of_le hb hij)
  · intro i hi h
    exact hkeep i x y (by omega) (by omega) h
  · intro i hi h hfail
    exact oneType_failure_at_image_cut H K f f.strictMono
      (fun _ _ _ hab hbc => f.edge_iff hab hbc) i x y
      (by omega) (by omega) h hfail

/-- The exact full 2-meet bridge. The first disagreement is either
in one singleton coordinate or in the ternary pair incidence. -/
theorem twoMeet_of_forward (H K : Ordered3Graph Nat) (f : H.Embedding K)
    (hkeep : ∀ i x y z w : Nat, i ≤ x → x < y → i ≤ z → z < w →
      H.SameTwoTypeBelow i x y z w →
      K.SameTwoTypeBelow (f i) (f x) (f y) (f z) (f w))
    (x y z w : Nat) (hxy : x < y) (hzw : z < w) :
    K.twoMeetLevel (f x) (f y) (f z) (f w) = f (H.twoMeetLevel x y z w) := by
  classical
  unfold Ordered3Graph.twoMeetLevel
  rw [← map_min f f.strictMono x z]
  apply exact_capped_meet _ _ f f.strictMono (min x z)
  · refine ⟨?_, ?_, ?_⟩
    · intro a b hab hb
      omega
    · intro a b hab hb
      omega
    · intro a ha
      omega
  · intro i j hij h
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab hb
      exact h.1 hab (lt_of_lt_of_le hb hij)
    · intro a b hab hb
      exact h.2.1 hab (lt_of_lt_of_le hb hij)
    · intro a ha
      exact h.2.2 (lt_of_lt_of_le ha hij)
  · intro i hi h
    exact hkeep i x y z w (by omega) hxy (by omega) hzw h
  · intro i hi h hfail ht
    have hedge : ∀ a b c : Nat, a < b → b < c →
        (H.edge a b c ↔ K.edge (f a) (f b) (f c)) :=
      fun _ _ _ hab hbc => f.edge_iff hab hbc
    apply hfail
    refine ⟨?_, ?_, ?_⟩
    · by_contra hn
      exact oneType_failure_at_image_cut H K f f.strictMono hedge i x z
        (by omega) (by omega) h.1 hn ht.1
    · by_contra hn
      exact oneType_failure_at_image_cut H K f f.strictMono hedge i y w
        (by omega) (by omega) h.2.1 hn ht.2.1
    · by_contra hn
      exact auxType_failure_at_image_cut H K f f.strictMono hedge i x y z w
        (by omega) hxy (by omega) hzw hn h.2.2 ht.2.2

theorem relationTypeRespecting_exactOneMeet (H K : Ordered3Graph Nat)
    (f : H.Embedding K) (hf : f.TypeRespecting) (x y : Nat) :
    K.oneMeetLevel (f x) (f y) = f (H.oneMeetLevel x y) :=
  oneMeet_of_forward H K f (fun i a b ha hb h => (hf.one i a b ha hb).mp h) x y

theorem relationTypeRespecting_exactTwoMeet (H K : Ordered3Graph Nat)
    (f : H.Embedding K) (hf : f.TypeRespecting)
    (x y z w : Nat) (hxy : x < y) (hzw : z < w) :
    K.twoMeetLevel (f x) (f y) (f z) (f w) = f (H.twoMeetLevel x y z w) :=
  twoMeet_of_forward H K f
    (fun i a b c d ha hab hc hcd h => (hf.two i a b c d ha hab hc hcd).mp h)
    x y z w hxy hzw

end ThreeUniformDiaries.DenseMatrix
