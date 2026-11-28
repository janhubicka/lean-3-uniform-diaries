import DenseMatrix.AbsorptionLabels

/-!
# The full-state induction in the flip-absorption proof

Equal table labels are exactly equal source singleton types.
Equal *triples* (two table labels and the pair word) are exactly
equal full source pair types. This is proved inductively from
the actual V/E/S diary axioms, uniformly for arbitrary flip
functions. Words alone are deliberately not treated as codes of
full pair types. All hypotheses concern the actual source diary.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority BlockLabels

namespace AbsorptionLabels

def OneCorrect (H : Ordered3Graph Nat) (n : Nat) (S : State n) : Prop :=
  ∀ x y, n ≤ x → n ≤ y → IsLeaf H x → IsLeaf H y →
    (S.tableAt x = S.tableAt y ↔ H.SameOneTypeBelow n x y)

def PairCorrect (H : Ordered3Graph Nat) (n : Nat) (S : State n) : Prop :=
  ∀ x y z w, n ≤ x → n ≤ z → x < y → z < w →
    IsLeaf H x → IsLeaf H y → IsLeaf H z → IsLeaf H w →
    (S.pairState x y = S.pairState z w ↔ H.SameTwoTypeBelow n x y z w)

theorem initial_one_correct {H : Ordered3Graph Nat} (D : RoleDiary H) (epsilon : Bool) :
    OneCorrect H 3 (initial H epsilon) := by
  intro x y _ _ hx hy
  exact iff_of_true rfl (MarkerOrientation.leaf_sameOneTypeBelow_three D x y hx hy)

theorem initial_word_eq_iff (H : Ordered3Graph Nat) (epsilon : Bool) (x y z w : Nat) :
    initialWord H epsilon x y = initialWord H epsilon z w ↔
      (H.edge 1 x y ↔ H.edge 1 z w) := by
  constructor
  · intro h
    have he := congrFun h (⟨1,by decide⟩ : Fin 3)
    have hb : orient epsilon (edgeBit H 1 x y) = orient epsilon (edgeBit H 1 z w) := by
      simpa [initialWord] using he
    exact (edgeBit_eq_iff H 1 x y 1 z w).mp (orient_injective epsilon hb)
  · intro h
    have hb := (edgeBit_eq_iff H 1 x y 1 z w).mpr h
    funext j
    simp [initialWord,hb]

theorem initial_pair_correct {H : Ordered3Graph Nat} (D : RoleDiary H) (epsilon : Bool) :
    PairCorrect H 3 (initial H epsilon) := by
  intro x y z w _ _ hxy hzw hx hy hz hw
  have hlex := MarkerOrientation.leaf_sameTwoTypeBelow_three_iff_lex D x y z w
    hxy hzw hx hy hz hw
  have h1 := D.leaf_marker_one x y hxy hx hy
  have h2 := D.leaf_marker_one z w hzw hz hw
  constructor
  · intro h
    have hw' : initialWord H epsilon x y = initialWord H epsilon z w :=
      congrArg (fun p => p.2.2) h
    have he := (initial_word_eq_iff H epsilon x y z w).mp hw'
    exact hlex.mpr (h1.symm.trans (he.trans h2))
  · intro h
    have he := h1.trans ((hlex.mp h).trans h2.symm)
    exact Prod.ext rfl (Prod.ext rfl ((initial_word_eq_iff H epsilon x y z w).mpr he))

theorem one_down {H : Ordered3Graph Nat} {n x y : Nat}
    (h : H.SameOneTypeBelow (n+1) x y) : H.SameOneTypeBelow n x y :=
  fun _ _ hab hb => h hab (hb.trans (Nat.lt_succ_self n))

theorem two_down {H : Ordered3Graph Nat} {n x y z w : Nat}
    (h : H.SameTwoTypeBelow (n+1) x y z w) : H.SameTwoTypeBelow n x y z w :=
  ⟨one_down h.1,one_down h.2.1,fun _ ha => h.2.2 (ha.trans (Nat.lt_succ_self n))⟩

/-- The word of an incident pair is constant on the surviving
singleton class at a leaf deletion. This is exactly the source
transition needed when appending a column to a table. -/
theorem leaf_column_constant {H : Ordered3Graph Nat} (D : RoleDiary H)
    (n : Nat) (S : State n) (hp : PairCorrect H n S)
    (x y : Nat) (hn : IsLeaf H n) (hx : IsLeaf H x) (hy : IsLeaf H y)
    (hnx : n < x) (hny : n < y) (he : H.SameOneTypeBelow n x y) :
    S.wordAt n x = S.wordAt n y := by
  have hnot : ¬ IsOneSplit H n := fun h => hn.2.1 h.2.1
  have hnext := singleton_stable_at_nonsplit D hx hy (le_min hnx.le hny.le) hnot he
  have hp' : H.SameTwoTypeBelow n n x n y :=
    ⟨fun _ _ _ _ => Iff.rfl,he,fun _ ha => hnext ha (Nat.lt_succ_self n)⟩
  have h := (hp n x n y (le_refl _) (le_refl _) hnx hny hn hx hn hy).mpr hp'
  exact congrArg (fun p => p.2.2) h

theorem next_one_correct {H : Ordered3Graph Nat} (D : RoleDiary H)
    (epsilon : Bool) (delta : ∀ n, PairState n → Bool) (n : Nat) (S : State n)
    (hn : 3 ≤ n) (ho : OneCorrect H n S) (hp : PairCorrect H n S) :
    OneCorrect H (n+1) (next H epsilon delta n S) := by
  classical
  intro x y hnx hny hx hy
  have prev := ho x y (Nat.le_of_succ_le hnx) (Nat.le_of_succ_le hny) hx hy
  have heq := next_one_eq_iff H epsilon delta n S x y
  constructor
  · intro h
    obtain ⟨h0,hc⟩ := heq.mp h
    have hold := prev.mp h0
    by_cases hm : IsOneSplit H n
    · exact (D.sameOneTypeBelow_succ_iff_of_oneSplit n x y hm hx hy).mpr
        ⟨hold,(column_split_eq_iff H epsilon n S x y hm hx hy hold).mp hc⟩
    · exact singleton_stable_at_nonsplit D hx hy
        (le_min (Nat.le_of_succ_le hnx) (Nat.le_of_succ_le hny)) hm hold
  · intro h
    have hold := one_down h
    refine heq.mpr ⟨prev.mpr hold,?_⟩
    by_cases hm : IsOneSplit H n
    · exact (column_split_eq_iff H epsilon n S x y hm hx hy hold).mpr
        ((D.sameOneTypeBelow_succ_iff_of_oneSplit n x y hm hx hy).mp h).2
    · by_cases hl : IsLeaf H n
      · simpa [column,hm,hl] using leaf_column_constant D n S hp x y hl hx hy hnx hny hold
      · simp [column,hm,hl]

theorem next_pair_correct {H : Ordered3Graph Nat} (D : RoleDiary H)
    (epsilon : Bool) (delta : ∀ n, PairState n → Bool) (n : Nat) (S : State n)
    (hn : 3 ≤ n) (ho : OneCorrect H n S) (hp : PairCorrect H n S) :
    PairCorrect H (n+1) (next H epsilon delta n S) := by
  classical
  intro x y z w hnx hnz hxy hzw hx hy hz hw
  have prev := hp x y z w (Nat.le_of_succ_le hnx) (Nat.le_of_succ_le hnz) hxy hzw hx hy hz hw
  have heq := next_pair_eq_iff H epsilon delta n S x y z w
  have hone := next_one_correct D epsilon delta n S hn ho hp
  constructor
  · intro h
    obtain ⟨h0,h1,h2,hbit⟩ := heq.mp h
    have hold := prev.mp h0
    by_cases hm : IsTwoSplit H n
    · exact (D.sameTwoTypeBelow_succ_iff_of_twoSplit n x y z w hm).mpr
        ⟨hold,(nextBit_split_eq_iff H delta n S x y z w hm hxy hzw hx hy hz hw hold h0).mp hbit⟩
    · exact pair_stable_at_nonsplit D hxy hzw hx hy hz hw
        (lt_min hnx hnz) (by omega) hm hold
  · intro h
    have hold := two_down h
    have h0 := prev.mpr hold
    have h1 := (hone x z hnx hnz hx hz).mpr h.1
    have h2 := (hone y w (hnx.trans hxy.le) (hnz.trans hzw.le) hy hw).mpr h.2.1
    refine heq.mpr ⟨h0,((next_one_eq_iff H epsilon delta n S x z).mp h1).2,
      ((next_one_eq_iff H epsilon delta n S y w).mp h2).2,?_⟩
    have haux : H.SameAuxTypeBelow (n+1) x y z w := h.2.2
    have hbit : H.edge n x y ↔ H.edge n z w := haux (a := n) (Nat.lt_succ_self n)
    by_cases hm : IsTwoSplit H n
    · exact (nextBit_split_eq_iff H delta n S x y z w hm hxy hzw hx hy hz hw hold h0).mpr hbit
    · by_cases hl : IsLeaf H n
      · simpa [nextBit,hm,hl] using (edgeBit_eq_iff H n x y n z w).mpr hbit
      · simp [nextBit,hm,hl]

/-- Both exact partition invariants hold simultaneously at every
block for every prescribed orientation function. -/
theorem stages_correct {H : Ordered3Graph Nat} (D : RoleDiary H)
    (epsilon : Bool) (delta : ∀ n, PairState n → Bool) (k : Nat) :
    OneCorrect H (k+3) (stages H epsilon delta k) ∧
      PairCorrect H (k+3) (stages H epsilon delta k) := by
  induction k with
  | zero =>
    exact ⟨initial_one_correct D epsilon,initial_pair_correct D epsilon⟩
  | succ k ih =>
    exact ⟨next_one_correct D epsilon delta (k+3) _ (by omega) ih.1 ih.2,
      next_pair_correct D epsilon delta (k+3) _ (by omega) ih.1 ih.2⟩

theorem stages_permitted (H : Ordered3Graph Nat) (epsilon : Bool)
    (delta : ∀ n, PairState n → Bool) (k x : Nat) :
    Permitted (k+3) ((stages H epsilon delta k).tableAt x) := by
  induction k with
  | zero => exact zero_permitted 3
  | succ k ih => exact permitted_append (k+3) (by omega) _ ih _

theorem stages_table_step (H : Ordered3Graph Nat) (epsilon : Bool)
    (delta : ∀ n, PairState n → Bool) (k x : Nat) :
    restrictTable (k+3) (k+1+3) (by omega) ((stages H epsilon delta (k+1)).tableAt x) =
      (stages H epsilon delta k).tableAt x :=
  prefix_append (k+3) _ _

theorem stages_word_step (H : Ordered3Graph Nat) (epsilon : Bool)
    (delta : ∀ n, PairState n → Bool) (k x y : Nat) (j : Fin (k+3)) :
    (stages H epsilon delta (k+1)).wordAt x y ⟨j.val,by have h := j.isLt; omega⟩ =
      (stages H epsilon delta k).wordAt x y j :=
  wordAppend_old (k+3) _ _ j

theorem stages_word_markers (H : Ordered3Graph Nat) (epsilon : Bool)
    (delta : ∀ n, PairState n → Bool) (k x y : Nat) (j : Fin 3) :
    (stages H epsilon delta k).wordAt x y ⟨j.val,by have h := j.isLt; omega⟩ =
      initialWord H epsilon x y j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (stages_word_step H epsilon delta k x y ⟨j.val,by have h := j.isLt; omega⟩).trans ih

/-- Completed source labels. Source leaf x is coded in block x.
The later verification will identify its actual image pair word
and its designated split incidences. -/
noncomputable def completedLabel (H : Ordered3Graph Nat) (epsilon : Bool)
    (delta : ∀ n, PairState n → Bool) (x : Nat) : Label :=
  ⟨x-3+3,(stages H epsilon delta (x-3)).tableAt x,by omega,
    stages_permitted H epsilon delta (x-3) x⟩

theorem completedLabel_length (H : Ordered3Graph Nat) (epsilon : Bool)
    (delta : ∀ n, PairState n → Bool) (x : Nat) (hx : IsLeaf H x) :
    (completedLabel H epsilon delta x).length = x := by
  change x-3+3 = x
  have h := hx.1
  omega

end AbsorptionLabels
end ThreeUniformDiaries.DenseMatrix
