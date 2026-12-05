import DenseMatrixAppendix.RootedDiagrams

/-!
# Finite data for arbitrary countable marked TR diagrams

The witnesses include all vertices and pairs, not just diary
leaves. The cut is the first source vertex mapped beyond the
fixed target initial segment. The finite code records its
truncated old images and the types of finitely many future
witnesses. All remaining mixed incidences follow by exact TR.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph Frontier

namespace RootedDiagrams

theorem finite_one_all (H : Ordered3Graph Nat) (k : Nat) :
    ∃ N, ∀ x, k ≤ x → ∃ y < N, k ≤ y ∧ H.SameOneTypeBelow k x y := by
  classical
  let I := {p : OneHistory k // ∃ x, k ≤ x ∧ oneHistory H k x = p}
  letI : Fintype I := Fintype.ofFinite I
  let pick : I → Nat := fun p => Classical.choose p.property
  let N := (Finset.univ : Finset I).sup pick + 1
  refine ⟨N,?_⟩
  intro x hx
  let p : I := ⟨oneHistory H k x,⟨x,hx,rfl⟩⟩
  have hp := Classical.choose_spec p.property
  refine ⟨pick p,?_,hp.1,?_⟩
  · exact Nat.lt_succ_of_le (Finset.le_sup (f := pick) (Finset.mem_univ p))
  · exact (oneHistory_eq_iff H k x (pick p)).mp hp.2.symm

theorem finite_two_all (H : Ordered3Graph Nat) (k : Nat) :
    ∃ N, ∀ x y, k ≤ x → x < y →
      ∃ z w, z < N ∧ w < N ∧ k ≤ z ∧ z < w ∧
        H.SameTwoTypeBelow k x y z w := by
  classical
  let I := {p : PairHistory k // ∃ z w, k ≤ z ∧ z < w ∧
    pairHistory H k z w = p}
  letI : Fintype I := Fintype.ofFinite I
  let left : I → Nat := fun p => Classical.choose p.property
  let right : I → Nat := fun p => Classical.choose (Classical.choose_spec p.property)
  let N := (Finset.univ : Finset I).sup right + 1
  refine ⟨N,?_⟩
  intro x y hx hxy
  let p : I := ⟨pairHistory H k x y,⟨x,y,hx,hxy,rfl⟩⟩
  have hp := Classical.choose_spec (Classical.choose_spec p.property)
  have hw : right p < N :=
    Nat.lt_succ_of_le (Finset.le_sup (f := right) (Finset.mem_univ p))
  refine ⟨left p,right p,hp.2.1.trans hw,hw,hp.1,hp.2.1,?_⟩
  exact (pairHistory_eq_iff H k x y (left p) (right p)).mp hp.2.2.symm

/-- Uniform witnesses for all possible source cuts below c. -/
theorem finite_all_cuts (H : Ordered3Graph Nat) (c : Nat) :
    ∃ N, c ≤ N ∧ ∀ k ≤ c,
      (∀ x, k ≤ x → ∃ y < N, k ≤ y ∧ H.SameOneTypeBelow k x y) ∧
      (∀ x y, k ≤ x → x < y →
        ∃ z w, z < N ∧ w < N ∧ k ≤ z ∧ z < w ∧
          H.SameTwoTypeBelow k x y z w) := by
  classical
  choose N1 h1 using fun k => finite_one_all H k
  choose N2 h2 using fun k => finite_two_all H k
  let N := max c ((Finset.range (c+1)).sup (fun k => max (N1 k) (N2 k)))
  refine ⟨N,le_max_left _ _,?_⟩
  intro k hk
  have hN : max (N1 k) (N2 k) ≤ N :=
    (Finset.le_sup (f := fun k => max (N1 k) (N2 k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)
  have hN1 : N1 k ≤ N := (le_max_left _ _).trans hN
  have hN2 : N2 k ≤ N := (le_max_right _ _).trans hN
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hyk,ht⟩ := h1 k x hx
    exact ⟨y,hy.trans_le hN1,hyk,ht⟩
  · intro x y hx hxy
    obtain ⟨z,w,hz,hw,hzk,hzw,ht⟩ := h2 k x y hx hxy
    exact ⟨z,w,hz.trans_le hN2,hw.trans_le hN2,hzk,hzw,ht⟩

/-- The full corresponding types, not just the set of realised
types, together with the exact source vertices in the root. -/
structure ProfileEq (K : Ordered3Graph Nat) (c : Nat) (a b : Nat → Nat) : Prop where
  old : ∀ i, min c (a i) = min c (b i)
  one : ∀ x, c ≤ a x → K.SameOneTypeBelow c (a x) (b x)
  two : ∀ x y, c ≤ a x → x < y →
    K.SameTwoTypeBelow c (a x) (a y) (b x) (b y)

theorem old_lt_iff {c x y : Nat} (h : min c x = min c y) :
    x < c ↔ y < c := by omega

theorem old_eq {c x y : Nat} (h : min c x = min c y) (hx : x < c) : x = y := by
  have hy := (old_lt_iff h).mp hx
  simpa [min_eq_right hx.le,min_eq_right hy.le] using h

/-- A finite carrier for the relative type data. The optional
entries avoid using unordered triples at vertices in the root. -/
abbrev ProfileCode (c N : Nat) :=
  (Fin c → Fin (c+1)) ×
  (Fin N → Option (OneHistory c)) ×
  (Fin N → Fin N → Option (PairHistory c))

noncomputable def profileCode (K : Ordered3Graph Nat) (c N : Nat)
    (a : Nat → Nat) : ProfileCode c N :=
  (fun i => ⟨min c (a i.val),Nat.lt_succ_of_le (min_le_left _ _)⟩,
   fun i => if c ≤ a i.val then some (oneHistory K c (a i.val)) else none,
   fun i j => if c ≤ a i.val ∧ i.val < j.val then
      some (pairHistory K c (a i.val) (a j.val)) else none)

theorem profileCode_prefix (K : Ordered3Graph Nat) (c N : Nat) (hc : c ≤ N)
    {a b : Nat → Nat} (h : ∀ i < N, a i = b i) :
    profileCode K c N a = profileCode K c N b := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    apply Fin.ext
    change min c (a i.val) = min c (b i.val)
    rw [h i.val (i.isLt.trans_le hc)]
  · funext i
    change (if c ≤ a i.val then some (oneHistory K c (a i.val)) else none) = _
    simp [profileCode,h i.val i.isLt]
  · funext i j
    change (if c ≤ a i.val ∧ i.val < j.val then
      some (pairHistory K c (a i.val) (a j.val)) else none) = _
    simp [profileCode,h i.val i.isLt,h j.val j.isLt]

/-- Every mixed type of the whole infinite marked diagram is
determined by the finite code. -/
theorem profileCode_complete {H K : Ordered3Graph Nat} (c : Nat) :
    ∃ N, c ≤ N ∧ ∀ {a b : Nat → Nat} {n : Nat},
      ExactTR H K n a → ExactTR H K n b →
      profileCode K c N a = profileCode K c N b → ProfileEq K c a b := by
  obtain ⟨N,hc,hW⟩ := finite_all_cuts H c
  refine ⟨N,hc,?_⟩
  intro a b n ha hb he
  have hold (i : Nat) : min c (a i) = min c (b i) := by
    by_cases hi : i < c
    · have h := congrArg (fun p : ProfileCode c N => (p.1 ⟨i,hi⟩).val) he
      exact h
    · have hai := (Nat.le_of_not_gt hi).trans (strictMono_nat_ge a ha.1 i)
      have hbi := (Nat.le_of_not_gt hi).trans (strictMono_nat_ge b hb.1 i)
      rw [min_eq_left hai,min_eq_left hbi]
  have hcross (i : Nat) : c ≤ a i ↔ c ≤ b i := by
    have h := hold i
    omega
  obtain ⟨k,hkc,hk⟩ := exists_cut a ha.1 c
  have hkb (i : Nat) : i < k ↔ b i < c :=
    (hk i).trans (old_lt_iff (hold i))
  have hone (x y : Nat) (hx : c ≤ a x) (hy : y < N)
      (ht : H.SameOneTypeBelow k x y) (hyc : k ≤ y) :
      K.SameOneTypeBelow c (a x) (b x) := by
    have hxk : k ≤ x := Nat.le_of_not_gt (fun h => (not_lt_of_ge hx) ((hk x).mp h))
    have hac : c ≤ a k := Nat.le_of_not_gt (fun h => (Nat.lt_irrefl k) ((hk k).mpr h))
    have hbc : c ≤ b k := Nat.le_of_not_gt (fun h => (Nat.lt_irrefl k) ((hkb k).mpr h))
    have hay : c ≤ a y := hac.trans (ha.1.monotone hyc)
    have hby : c ≤ b y := hbc.trans (hb.1.monotone hyc)
    have h1 := (ha.typeRespecting.1 k x y hxk hyc).mp ht
    have h2 := (hb.typeRespecting.1 k x y hxk hyc).mp ht
    have hc1 := congrArg (fun p : ProfileCode c N => p.2.1 ⟨y,hy⟩) he
    have hh : oneHistory K c (a y) = oneHistory K c (b y) := by
      simpa [profileCode,hay,hby] using hc1
    have hc2 := (oneHistory_eq_iff K c (a y) (b y)).mp hh
    intro i j hij hj
    exact (h1 hij (hj.trans_le hac)).trans
      ((hc2 hij hj).trans (h2 hij (hj.trans_le hbc)).symm)
  refine ⟨hold,?_,?_⟩
  · intro x hx
    have hxk : k ≤ x := Nat.le_of_not_gt (fun h => (not_lt_of_ge hx) ((hk x).mp h))
    obtain ⟨y,hy,hyc,ht⟩ := (hW k hkc).1 x hxk
    exact hone x y hx hy ht hyc
  · intro x y hx hxy
    have hxk : k ≤ x := Nat.le_of_not_gt (fun h => (not_lt_of_ge hx) ((hk x).mp h))
    obtain ⟨z,w,hz,hw,hzc,hzw,ht⟩ := (hW k hkc).2 x y hxk hxy
    have hac : c ≤ a k := Nat.le_of_not_gt (fun h => (Nat.lt_irrefl k) ((hk k).mpr h))
    have hbc : c ≤ b k := Nat.le_of_not_gt (fun h => (Nat.lt_irrefl k) ((hkb k).mpr h))
    have haz : c ≤ a z := hac.trans (ha.1.monotone hzc)
    have hbz : c ≤ b z := hbc.trans (hb.1.monotone hzc)
    have hc1 := congrArg (fun p : ProfileCode c N => p.2.2 ⟨z,hz⟩ ⟨w,hw⟩) he
    have hh : pairHistory K c (a z) (a w) = pairHistory K c (b z) (b w) := by
      simpa [profileCode,haz,hbz,hzw] using hc1
    have hc2 := (pairHistory_eq_iff K c (a z) (a w) (b z) (b w)).mp hh
    have h1 := (ha.typeRespecting.2 k x y z w hxk hxy hzc hzw).mp ht
    have h2 := (hb.typeRespecting.2 k x y z w hxk hxy hzc hzw).mp ht
    refine ⟨?_,?_,?_⟩
    · intro i j hij hj
      exact (h1.1 hij (hj.trans_le hac)).trans
        ((hc2.1 hij hj).trans (h2.1 hij (hj.trans_le hbc)).symm)
    · intro i j hij hj
      exact (h1.2.1 hij (hj.trans_le hac)).trans
        ((hc2.2.1 hij hj).trans (h2.2.1 hij (hj.trans_le hbc)).symm)
    · intro i hi
      exact (h1.2.2 (hi.trans_le hac)).trans
        ((hc2.2.2 hi).trans (h2.2.2 (hi.trans_le hbc)).symm)

/-- Equal full rooted profiles have identical markings and
identical normalized union graphs. -/
theorem profile_diagram_eq {H K : Ordered3Graph Nat} {a b : Nat → Nat}
    {n c k : Nat} (ha : ExactTR H K n a) (hb : ExactTR H K n b)
    (hk : ∀ i, i < k ↔ a i < c) (h : ProfileEq K c a b) :
    marking c k a = marking c k b ∧
    diagram K (unionMap c k a) = diagram K (unionMap c k b) := by
  have hkb (i : Nat) : i < k ↔ b i < c := (hk i).trans (old_lt_iff (h.old i))
  have hac (i : Nat) (hi : c ≤ i) : c ≤ a (k+(i-c)) :=
    Nat.le_of_not_gt (fun hh => (by omega : ¬ k+(i-c) < k) ((hk _).mpr hh))
  refine ⟨?_,?_⟩
  · funext i
    by_cases hi : i < k
    · rw [marking_fixed c k a hi,marking_fixed c k b hi]
      exact old_eq (h.old i) ((hk i).mp hi)
    · rw [marking_tail c k a (Nat.le_of_not_gt hi),marking_tail c k b (Nat.le_of_not_gt hi)]
  · unfold diagram
    congr 1
    funext i j l
    apply propext
    by_cases hij : i < j
    · by_cases hjl : j < l
      · simp only [hij,hjl,true_and]
        by_cases hl : l < c
        · rw [unionMap_fixed c k a (hij.trans (hjl.trans hl)),
            unionMap_fixed c k a (hjl.trans hl),unionMap_fixed c k a hl,
            unionMap_fixed c k b (hij.trans (hjl.trans hl)),
            unionMap_fixed c k b (hjl.trans hl),unionMap_fixed c k b hl]
        · have hl' := Nat.le_of_not_gt hl
          rw [unionMap_tail c k a hl',unionMap_tail c k b hl']
          by_cases hj : j < c
          · rw [unionMap_fixed c k a (hij.trans hj),unionMap_fixed c k a hj,
              unionMap_fixed c k b (hij.trans hj),unionMap_fixed c k b hj]
            exact h.one _ (hac l hl') hij hj
          · have hj' := Nat.le_of_not_gt hj
            rw [unionMap_tail c k a hj',unionMap_tail c k b hj']
            by_cases hi : i < c
            · rw [unionMap_fixed c k a hi,unionMap_fixed c k b hi]
              exact (h.two _ _ (hac j hj') (by omega)).2.2 hi
            · have hi' := Nat.le_of_not_gt hi
              rw [unionMap_tail c k a hi',unionMap_tail c k b hi']
              exact (ha.2.2.1 _ _ _ (by omega) (by omega)).symm.trans
                (hb.2.2.1 _ _ _ (by omega) (by omega))
      · simp [hjl]
    · simp [hij]

end RootedDiagrams
end ThreeUniformDiaries.DenseMatrix.Appendix
