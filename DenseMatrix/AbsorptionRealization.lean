import DenseMatrix.AbsorptionInvariant

/-!
# Realization by completed labels

The tables and words previously assigned at an active cut are
literally the prefixes of the completed labels. The sign at a
pair is determined by its first singleton split, and the pair
word is the column appended at its first coding vertex. This
checks the main compatibility of the recursion independently
of the indexing of the target block graph.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority BlockLabels

namespace AbsorptionLabels

variable (H : Ordered3Graph Nat) (epsilon : Bool)
variable (delta : ∀ n, PairState n → Bool)

theorem stages_table_restrict (k l x : Nat) (h : k ≤ l) :
    restrictTable (k+3) (l+3) (by omega) ((stages H epsilon delta l).tableAt x) =
      (stages H epsilon delta k).tableAt x := by
  induction l,h using Nat.le_induction with
  | base => exact prefix_self _ _
  | succ l hl ih =>
    have hkl : k+3 ≤ l+3 := by omega
    have hls : l+3 ≤ l+1+3 := by omega
    rw [← prefix_trans hkl hls,stages_table_step H epsilon delta l x]
    exact ih

theorem stages_word_restrict (k l x y : Nat) (h : k ≤ l) (j : Fin (k+3)) :
    (stages H epsilon delta l).wordAt x y ⟨j.val,by have hj := j.isLt; omega⟩ =
      (stages H epsilon delta k).wordAt x y j := by
  induction l,h using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    have hj : j.val < l+3 := by have hj := j.isLt; omega
    exact (stages_word_step H epsilon delta l x y ⟨j.val,hj⟩).trans ih

theorem completed_truncate (k x : Nat) (hx : k+3 ≤ x) :
    (completedLabel H epsilon delta x).truncate (k+3)
      (by change k+3 ≤ x-3+3; omega) =
      (stages H epsilon delta k).tableAt x := by
  change restrictTable (k+3) (x-3+3) (by omega)
    ((stages H epsilon delta (x-3)).tableAt x) = _
  exact stages_table_restrict H epsilon delta k (x-3) x (by omega)

theorem completed_column (k x : Nat) (hx : k+3 < x) (j : Fin (k+3)) :
    columnBit (completedLabel H epsilon delta x).length
      (completedLabel H epsilon delta x).data (k+3) j.val =
      column H epsilon (k+3) (stages H epsilon delta k) x j := by
  let a := completedLabel H epsilon delta x
  have ha : k+1+3 ≤ a.length := by change k+1+3 ≤ x-3+3; omega
  have hh := columnBit_prefix ha a.data (k+3) j.val (by omega)
  change columnBit (k+1+3) (a.truncate (k+1+3) ha) (k+3) j.val = _ at hh
  rw [completed_truncate H epsilon delta (k+1) x (by omega)] at hh
  change columnBit (k+3+1)
    (append (k+3) ((stages H epsilon delta k).tableAt x)
      (column H epsilon (k+3) (stages H epsilon delta k) x)) (k+3) j.val = _ at hh
  exact hh.symm.trans (columnBit_append_new _ _ _ _ j.isLt)

/-- When the first bits differ, their comparison completely
determines the lexicographic comparison of the columns. -/
theorem columnLex_first {n : Nat} (hn : 0 < n) (c d : Fin n → Bool)
    (he : c ⟨0,hn⟩ ≠ d ⟨0,hn⟩) :
    ColumnLex c d ↔ d ⟨0,hn⟩ = true := by
  constructor
  · rintro ⟨j,hc,hd,hp⟩
    have hj : j.val = 0 := by
      by_contra hn'
      exact he (hp ⟨0,hn⟩ (show 0 < j.val from Nat.pos_of_ne_zero hn'))
    have h : j = ⟨0,hn⟩ := Fin.ext hj
    exact (congrArg d h).symm.trans hd
  · intro hd
    have hc : c ⟨0,hn⟩ = false := by
      cases h : c ⟨0,hn⟩
      · rfl
      · exact (he (h.trans hd.symm)).elim
    refine ⟨⟨0,hn⟩,hc,hd,?_⟩
    intro i hi
    have hh : i.val < 0 := hi
    omega

theorem bit_iff_of_edge_iff (a b c x y z : Nat)
    (he : H.edge a b c ↔ H.edge x y z) :
    edgeBit H a b c = edgeBit H x y z :=
  (edgeBit_eq_iff H a b c x y z).mpr he

theorem one_column_first (n : Nat) (S : State n) (x : Nat)
    (hm : IsOneSplit H n) (hx : inOneClass H n x) :
    column H epsilon n S x ⟨0,by have hh := hm.1; omega⟩ =
      orient epsilon (edgeBit H 0 n x) := by
  classical
  simp [column,hm,hx]

/-- The completed pair sign is the original marker sign, with
the common orientation change applied exactly once. -/
theorem completed_sign (D : RoleDiary H) (x y : Nat)
    (hxy : x < y) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    (completedLabel H epsilon delta x).sign (completedLabel H epsilon delta y) =
      orient epsilon (edgeBit H 1 x y) := by
  classical
  let m := H.oneMeetLevel x y
  have hm : IsOneSplit H m := D.singleton_meets x y hx hy (ne_of_lt hxy)
  have hb := SplitImages.one_split_before hm hx hy (show H.oneMeetLevel x y = m from rfl)
  have hsame : H.SameOneTypeBelow m x y := H.oneMeetLevel_agree x y
  have hdiff := D.oneSplit_witness_opposite_marker m x y hm hx hy hb.1 hb.2 rfl
  have hmem : inOneClass H m x ∧ inOneClass H m y := by
    by_cases he : H.edge 0 m x
    · have hx' := positive_one_member hx he
      exact ⟨hx',(one_member_congr hsame).mp hx'⟩
    · have he' : H.edge 0 m y := by
        by_contra hn
        exact hdiff (iff_of_false he hn)
      have hy' := positive_one_member hy he'
      exact ⟨(one_member_congr hsame).mpr hy',hy'⟩
  have hbits : edgeBit H 0 m x ≠ edgeBit H 0 m y :=
    fun h => hdiff ((edgeBit_eq_iff H 0 m x 0 m y).mp h)
  have hmarker : edgeBit H 1 x y = edgeBit H 0 m y := by
    apply (edgeBit_eq_iff H 1 x y 0 m y).mpr
    exact (D.leaf_marker_one x y hxy hx hy).trans
      (D.lexEarlier_iff_right_split_marker m x y hm hx hy hxy hb.1 rfl)
  let k := m-3
  have hkm : k+3 = m := by have hh := hm.1; omega
  have hkx : k+3 < x := hkm.trans_lt hb.1
  have hky : k+3 < y := hkm.trans_lt hb.2
  have hm' : IsOneSplit H (k+3) := by rw [hkm]; exact hm
  have hsame' : H.SameOneTypeBelow (k+3) x y := by rw [hkm]; exact hsame
  have hmemx : inOneClass H (k+3) x := by rw [hkm]; exact hmem.1
  have hmemy : inOneClass H (k+3) y := by rw [hkm]; exact hmem.2
  let S := stages H epsilon delta k
  have he : S.tableAt x = S.tableAt y :=
    ((stages_correct D epsilon delta k).1 x y hkx.le hky.le hx hy).mpr hsame'
  let c := column H epsilon (k+3) S x
  let d := column H epsilon (k+3) S y
  let j : Fin (k+3) := ⟨0,by omega⟩
  have hc : c j = orient epsilon (edgeBit H 0 m x) := by
    change column H epsilon (k+3) S x j = _
    rw [one_column_first H epsilon (k+3) S x hm' hmemx,hkm]
  have hd : d j = orient epsilon (edgeBit H 0 m y) := by
    change column H epsilon (k+3) S y j = _
    rw [one_column_first H epsilon (k+3) S y hm' hmemy,hkm]
  have hcd : c j ≠ d j := fun h => hbits (orient_injective epsilon (hc.symm.trans (h.trans hd)))
  have hcolumns : c ≠ d := fun h => hcd (congrFun h j)
  let a := completedLabel H epsilon delta x
  let b := completedLabel H epsilon delta y
  have ha : k+1+3 ≤ a.length := by change k+1+3 ≤ x-3+3; omega
  have hbb : k+1+3 ≤ b.length := by change k+1+3 ≤ y-3+3; omega
  have hap : a.truncate (k+1+3) ha = append (k+3) (S.tableAt x) c :=
    completed_truncate H epsilon delta (k+1) x (by omega)
  have hbp : b.truncate (k+1+3) hbb = append (k+3) (S.tableAt y) d :=
    completed_truncate H epsilon delta (k+1) y (by omega)
  have hne : a.truncate (k+1+3) ha ≠ b.truncate (k+1+3) hbb := by
    rw [hap,hbp]
    exact fun h => hcolumns ((append_eq_iff _ _ _ _ _).mp h).2
  have hlex : a.lex b ↔ orient epsilon (edgeBit H 1 x y) = true := by
    have hh := labelLex_of_distinct_cut a b (k+1+3) ha hbb hne
    rw [hap,hbp,tableLex_append,he] at hh
    have hir := tableLex_irrefl (k+3) (S.tableAt y)
    have hcol := columnLex_first (show 0 < k+3 by omega) c d hcd
    rw [hd,← hmarker] at hcol
    exact hh.trans (by simpa [hir] using hcol)
  change a.sign b = _
  unfold Label.sign
  by_cases hh : a.lex b
  · rw [if_pos hh]
    exact (hlex.mp hh).symm
  · rw [if_neg hh]
    cases he' : orient epsilon (edgeBit H 1 x y)
    · rfl
    · exact (hh (hlex.mpr he')).elim

/-- At the coding block of the first endpoint the raw pair
word is exactly the accumulated source word. The later
endpoint's column was appended at this very coding step. -/
theorem completed_word_at_code (D : RoleDiary H) (k y : Nat)
    (hxy : k+3 < y) (hx : IsLeaf H (k+3)) (hy : IsLeaf H y) :
    pairWord (k+3) (completedLabel H epsilon delta (k+3))
        (completedLabel H epsilon delta y) =
      (stages H epsilon delta k).wordAt (k+3) y := by
  classical
  let a := completedLabel H epsilon delta (k+3)
  let b := completedLabel H epsilon delta y
  have hla : a.length = k+3 := completedLabel_length H epsilon delta _ hx
  have hlb : b.length = y := completedLabel_length H epsilon delta _ hy
  have hlt : a.length < b.length := by rw [hla,hlb]; exact hxy
  have hsig := completed_sign H epsilon delta D (k+3) y hxy hx hy
  have hn : ¬ IsOneSplit H (k+3) := fun h => hx.2.1 h.2.1
  funext j
  have hj := j.isLt
  by_cases hsmall : j.val < 3
  · let i : Fin 3 := ⟨j.val,hsmall⟩
    have hword := stages_word_markers H epsilon delta k (k+3) y i
    change (stages H epsilon delta k).wordAt (k+3) y j =
      initialWord H epsilon (k+3) y i at hword
    rw [hword]
    change pairWordBit a b j.val = initialWord H epsilon (k+3) y i
    have hs : a.sign b = orient epsilon (edgeBit H 1 (k+3) y) := hsig
    have he : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases he with he | he | he <;> simp [pairWordBit,initialWord,i,he,hs]
  · change pairWordBit a b j.val = _
    have h0 : j.val ≠ 0 := by omega
    have h1 : j.val ≠ 1 := by omega
    have h2 : j.val ≠ 2 := by omega
    simp only [pairWordBit,h0,h1,h2,if_false,if_pos hlt,hla]
    have hc := completed_column H epsilon delta k y hxy j
    change columnBit b.length b.data (k+3) j.val = _ at hc
    rw [hc]
    have hh : k+3 < b.length := by rw [hlb]; exact hxy
    simp [column,hn,hx,hh]

/-- All earlier active pair words are the corresponding
restrictions of the actual completed pair word. -/
theorem completed_word_at_cut (D : RoleDiary H) (k l y : Nat)
    (hkl : k ≤ l) (hxy : l+3 < y) (hx : IsLeaf H (l+3)) (hy : IsLeaf H y) :
    pairWord (k+3) (completedLabel H epsilon delta (l+3))
        (completedLabel H epsilon delta y) =
      (stages H epsilon delta k).wordAt (l+3) y := by
  have he := completed_word_at_code H epsilon delta D l y hxy hx hy
  funext j
  have hj : j.val < l+3 := by have h := j.isLt; omega
  have hh := congrFun he (⟨j.val,hj⟩ : Fin (l+3))
  change pairWordBit (completedLabel H epsilon delta (l+3)) (completedLabel H epsilon delta y) j.val = _ at hh
  exact hh.trans (stages_word_restrict H epsilon delta k l (l+3) y hkl j)

/-- The bit appended at a coding leaf is subsequently read
as the ordinary leaf edge of the completed labels. -/
theorem completed_normalEdge (D : RoleDiary H) (k l z : Nat)
    (hkl : k < l) (hlz : l+3 < z)
    (hx : IsLeaf H (k+3)) (hy : IsLeaf H (l+3)) (hz : IsLeaf H z) :
    normalEdge (completedLabel H epsilon delta (k+3))
        (completedLabel H epsilon delta (l+3)) (completedLabel H epsilon delta z) =
      edgeBit H (k+3) (l+3) z := by
  classical
  let a := completedLabel H epsilon delta (k+3)
  let b := completedLabel H epsilon delta (l+3)
  let c := completedLabel H epsilon delta z
  have ha : a.length = k+3 := completedLabel_length H epsilon delta _ hx
  have hb : b.length = l+3 := completedLabel_length H epsilon delta _ hy
  have hc : c.length = z := completedLabel_length H epsilon delta _ hz
  have hab : a.length < b.length := by rw [ha,hb]; omega
  have hbc : b.length < c.length := by rw [hb,hc]; omega
  let j : Fin (l+3) := ⟨k+3,by omega⟩
  change normalEdge a b c = _
  unfold normalEdge
  rw [if_pos (And.intro hab hbc),ha,hb]
  have hcol := completed_column H epsilon delta l z hlz j
  change columnBit c.length c.data (l+3) (k+3) = _ at hcol
  rw [hcol]
  have hn : ¬ IsOneSplit H (l+3) := fun h => hy.2.1 h.2.1
  simp only [column,if_neg hn,if_pos hy]
  have hstep := stages_word_restrict H epsilon delta (k+1) l (l+3) z
    (by omega) ⟨k+3,by omega⟩
  change (stages H epsilon delta l).wordAt (l+3) z j =
    (stages H epsilon delta (k+1)).wordAt (l+3) z ⟨k+3,by omega⟩ at hstep
  rw [hstep]
  change wordAppend (k+3) ((stages H epsilon delta k).wordAt (l+3) z)
    (nextBit H delta (k+3) (stages H epsilon delta k) (l+3) z) ⟨k+3,by omega⟩ = _
  rw [wordAppend_new]
  have hnt : ¬ IsTwoSplit H (k+3) := fun h => hx.2.2 h.2.2
  simp [nextBit,hnt,hx]

end AbsorptionLabels
end ThreeUniformDiaries.DenseMatrix
