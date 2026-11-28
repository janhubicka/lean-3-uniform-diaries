import DenseMatrixAppendix.ProjectedLeafAction
import DenseMatrix.HistoryRestriction

/-!
# Readout of selected projected histories

Keep arithmetic on the physical cut and the block length in this
module. The geometry of the actual block events only uses the
following prefix, column and bit equations. In particular, retaining
the levels strictly below c also retains the raw history of length c,
even when the next selected level is much larger than c.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph BlockLabels

namespace Projection

variable {c n : Nat} (B : Base c n)

theorem translate_mono : Monotone (translate (c := c) (n := n)) := by
  intro i j h
  unfold translate
  omega

theorem wordAt_zero (i : Nat) (hi : c ≤ i) (p : PairHistory i) :
    wordAt B i hi p ⟨0,by have h := B.n_ge; unfold translate; omega⟩ =
      pairBit i p 0 := by
  obtain ⟨k,rfl⟩ : ∃ k, i = c+k := ⟨i-c,by omega⟩
  have aux (l : Nat) (e : c+k = c+l) (h : 0 < n+l) :
      word B l (e ▸ p) ⟨0,h⟩ = pairBit (c+k) p 0 := by
    have he : l = k := by omega
    subst l
    exact word_zero B k p
  exact aux _ _ _

theorem wordAt_new {i j : Nat} (hj : c ≤ j) (hji : j < i) (p : PairHistory i) :
    wordAt B i (hj.trans hji.le) p
      ⟨translate (c := c) (n := n) j,translate_strict hj hji⟩ = pairBit i p j := by
  obtain ⟨k,rfl⟩ : ∃ k, i = c+k := ⟨i-c,by omega⟩
  obtain ⟨l,rfl⟩ : ∃ l, j = c+l := ⟨j-c,by omega⟩
  have aux (K L : Nat) (e : c+k = c+K) (el : c+l = c+L)
      (h : n+L < n+K) :
      word B K (e ▸ p) ⟨n+L,h⟩ = pairBit (c+k) p (c+l) := by
    have hK : K = k := by omega
    have hL : L = l := by omega
    subst K
    subst L
    exact word_new B k l (by omega) p
  exact aux (c+k-c) (c+l-c) (by omega) (by omega) (by omega)

theorem wordAt_prefix {i j : Nat} (hi : c ≤ i) (hij : i ≤ j)
    (p : PairHistory j) (a : Nat) (ha : a < translate (c := c) (n := n) i) :
    wordAt B i hi (restrictPair i j hij p) ⟨a,ha⟩ =
      wordAt B j (hi.trans hij) p ⟨a,ha.trans_le (translate_mono hij)⟩ := by
  obtain ⟨k,rfl⟩ : ∃ k, i = c+k := ⟨i-c,by omega⟩
  obtain ⟨l,rfl⟩ : ∃ l, j = c+l := ⟨j-c,by omega⟩
  have aux (K L : Nat) (ek : c+k = c+K) (el : c+l = c+L)
      (hK : a < n+K) (hL : a < n+L) :
      word B K (ek ▸ restrictPair (c+k) (c+l) hij p) ⟨a,hK⟩ =
        word B L (el ▸ p) ⟨a,hL⟩ := by
    have eK : K = k := by omega
    have eL : L = l := by omega
    subst K
    subst L
    exact word_prefix B (show k ≤ l by omega) p ⟨a,hK⟩
  exact aux _ _ _ _ _ _

theorem tableAt_prefix {i j : Nat} (hi : c ≤ i) (hij : i ≤ j)
    (p : OneHistory j) :
    restrictTable (translate (c := c) (n := n) i) (translate (c := c) (n := n) j)
      (translate_mono hij) (tableAt B j (hi.trans hij) p) =
        tableAt B i hi (restrictOne i j hij p) := by
  obtain ⟨k,rfl⟩ : ∃ k, i = c+k := ⟨i-c,by omega⟩
  obtain ⟨l,rfl⟩ : ∃ l, j = c+l := ⟨j-c,by omega⟩
  have aux (K L : Nat) (ek : c+k = c+K) (el : c+l = c+L)
      (h : n+K ≤ n+L) :
      restrictTable (n+K) (n+L) h (table B L (el ▸ p)) =
        table B K (ek ▸ restrictOne (c+k) (c+l) hij p) := by
    have eK : K = k := by omega
    have eL : L = l := by omega
    subst K
    subst L
    exact table_prefix B (show k ≤ l by omega) p
  exact aux _ _ _ _ _

theorem tableAt_column {i j : Nat} (hj : c ≤ j) (hji : j < i)
    (p : OneHistory i) (a : Nat) (ha : a < translate (c := c) (n := n) j) :
    columnBit (translate (c := c) (n := n) i)
      (tableAt B i (hj.trans hji.le) p) (translate (c := c) (n := n) j) a =
        wordAt B j hj (oneEntry i p j hji) ⟨a,ha⟩ := by
  obtain ⟨k,rfl⟩ : ∃ k, i = c+k := ⟨i-c,by omega⟩
  obtain ⟨l,rfl⟩ : ∃ l, j = c+l := ⟨j-c,by omega⟩
  have aux (K L : Nat) (ek : c+k = c+K) (el : c+l = c+L)
      (h : a < n+L) :
      columnBit (n+K) (table B K (ek ▸ p)) (n+L) a =
        word B L (el ▸ oneEntry (c+k) p (c+l) hji) ⟨a,h⟩ := by
    have eK : K = k := by omega
    have eL : L = l := by omega
    subst K
    subst L
    exact table_new_column B k l (by omega) p ⟨a,h⟩
  exact aux _ _ _ _ _

theorem tableAt_initial {i : Nat} (hi : c ≤ i) (p : OneHistory i) :
    restrictTable n (translate (c := c) (n := n) i) (by unfold translate; omega)
      (tableAt B i hi p) = B.table (restrictOne c i hi p) := by
  obtain ⟨k,rfl⟩ : ∃ k, i = c+k := ⟨i-c,by omega⟩
  have aux (K : Nat) (ek : c+k = c+K) (h : n ≤ n+K) :
      restrictTable n (n+K) h (table B K (ek ▸ p)) =
        B.table (restrictOne c (c+k) hi p) := by
    have eK : K = k := by omega
    subst K
    exact table_prefix B (i := 0) (j := k) (Nat.zero_le k) p
  exact aux _ _ _

theorem wordAt_initial {i : Nat} (hi : c ≤ i) (p : PairHistory i)
    (a : Nat) (ha : a < n) :
    wordAt B i hi p ⟨a,by unfold translate; omega⟩ =
      B.word (restrictPair c i hi p) ⟨a,ha⟩ := by
  obtain ⟨k,rfl⟩ : ∃ k, i = c+k := ⟨i-c,by omega⟩
  have aux (K : Nat) (ek : c+k = c+K) (h : a < n+K) :
      word B K (ek ▸ p) ⟨a,h⟩ =
        B.word (restrictPair c (c+k) hi p) ⟨a,ha⟩ := by
    have eK : K = k := by omega
    subst K
    exact (word_prefix B (i := 0) (j := k) (Nat.zero_le k) p
      (⟨a,ha⟩ : Fin (n+0))).symm
  exact aux _ _ _

section FixedCut

variable (S : HistorySelection) (hs : S.Extends)
include hs

theorem pair_initial_node (c : Nat) (hc : 0 < c) (hf : ∀ i < c, S.level i = i)
    (p : PairHistory c) :
    restrictPair c (S.level c) (S.level_ge_index c) (S.mapPair c p) = p := by
  obtain ⟨k,rfl⟩ : ∃ k, c = k+1 := ⟨c-1,by omega⟩
  have hp : S.pairCone k p = pairTower.nodeAt (k+1) p :=
    pairChild_node_congr (S.fixed_pair hs (k+1) hf k p.1 (by omega))
      (S.fixed_pair hs (k+1) hf k p.2.1 (by omega))
      (S.fixed_pair hs (k+1) hf k p.2.2.1 (by omega)) rfl
  have h := S.pairCone_le hs k p
  rw [hp] at h
  obtain ⟨_,hh⟩ := (pairTower.nodeAt_le_iff _ _).mp h
  exact hh

theorem one_initial_node (c : Nat) (hc : 0 < c) (hf : ∀ i < c, S.level i = i)
    (p : OneHistory c) :
    restrictOne c (S.level c) (S.level_ge_index c) (S.mapOne c p) = p := by
  obtain ⟨k,rfl⟩ : ∃ k, c = k+1 := ⟨c-1,by omega⟩
  have hp : S.oneCone k p = oneTower.nodeAt (k+1) p :=
    oneChild_node_congr (S.fixed_one hs (k+1) hf k p.1 (by omega))
      (S.fixed_pair hs (k+1) hf k p.2 (by omega))
  have h := S.oneCone_le hs k p
  rw [hp] at h
  obtain ⟨_,hh⟩ := (oneTower.nodeAt_le_iff _ _).mp h
  exact hh

theorem pair_initial_restrict (c i : Nat) (hc : 0 < c) (hi : c ≤ i)
    (hf : ∀ j < c, S.level j = j) (p : PairHistory i) :
    restrictPair c (S.level i) (hi.trans (S.level_ge_index i)) (S.mapPair i p) =
      restrictPair c i hi p := by
  rw [← restrictPair_trans (S.level_ge_index c) (S.increasing.monotone hi),
    S.mapPair_restrict hs hi,pair_initial_node S hs c hc hf]

theorem one_initial_restrict (c i : Nat) (hc : 0 < c) (hi : c ≤ i)
    (hf : ∀ j < c, S.level j = j) (p : OneHistory i) :
    restrictOne c (S.level i) (hi.trans (S.level_ge_index i)) (S.mapOne i p) =
      restrictOne c i hi p := by
  rw [← restrictOne_trans (S.level_ge_index c) (S.increasing.monotone hi),
    S.mapOne_restrict hs hi,one_initial_node S hs c hc hf]

end FixedCut

variable (S : HistorySelection) (H : Ordered3Graph Nat)

abbrev mu (i : Nat) : Nat := translate (c := c) (n := n) (S.level i)

theorem mu_mono : Monotone (mu (c := c) (n := n) S) :=
  translate_mono.comp S.increasing.monotone

theorem mu_strict {i j : Nat} (hi : c ≤ i) (hij : i < j) :
    mu (c := c) (n := n) S i < mu (c := c) (n := n) S j :=
  translate_strict (hi.trans (S.level_ge_index i)) (S.increasing hij)

noncomputable def selectedTable (i x : Nat) (hi : c ≤ i) : Table (mu (c := c) (n := n) S i) :=
  tableAt B (S.level i) (hi.trans (S.level_ge_index i)) (S.mapOne i (oneHistory H i x))

noncomputable def selectedWord (i x y : Nat) (hi : c ≤ i) : Fin (mu (c := c) (n := n) S i) → Bool :=
  wordAt B (S.level i) (hi.trans (S.level_ge_index i)) (S.mapPair i (pairHistory H i x y))

theorem selectedTable_restrict (hs : S.Extends) (i j x : Nat) (hi : c ≤ i) (hij : i ≤ j) :
    restrictTable (mu (c := c) (n := n) S i) (mu (c := c) (n := n) S j)
      (mu_mono S hij) (selectedTable B S H j x (hi.trans hij)) =
        selectedTable B S H i x hi := by
  unfold selectedTable mu
  rw [tableAt_prefix B (hi.trans (S.level_ge_index i)) (S.increasing.monotone hij),
    S.mapOne_restrict hs hij,restrict_oneHistory H hij]

theorem selectedWord_restrict (hs : S.Extends) (i j x y : Nat) (hi : c ≤ i) (hij : i ≤ j)
    (a : Nat) (ha : a < mu (c := c) (n := n) S i) :
    selectedWord B S H i x y hi ⟨a,ha⟩ =
      selectedWord B S H j x y (hi.trans hij) ⟨a,ha.trans_le (mu_mono S hij)⟩ := by
  unfold selectedWord
  have h := wordAt_prefix B (hi.trans (S.level_ge_index i)) (S.increasing.monotone hij)
    (S.mapPair j (pairHistory H j x y)) a ha
  rwa [S.mapPair_restrict hs hij,restrict_pairHistory H hij] at h

theorem selectedTable_initial (hs : S.Extends) (hf : ∀ i < c, S.level i = i)
    (i x : Nat) (hi : c ≤ i) :
    restrictTable n (mu (c := c) (n := n) S i) (by unfold mu translate; omega)
      (selectedTable B S H i x hi) = B.table (oneHistory H c x) := by
  unfold selectedTable mu
  rw [tableAt_initial B,one_initial_restrict S hs c i (by have h := B.c_ge; omega) hi hf,
    restrict_oneHistory H hi]

theorem selectedWord_initial (hs : S.Extends) (hf : ∀ i < c, S.level i = i)
    (i x y : Nat) (hi : c ≤ i) (a : Nat) (ha : a < n) :
    selectedWord B S H i x y hi ⟨a,by unfold mu translate; omega⟩ =
      B.word (pairHistory H c x y) ⟨a,ha⟩ := by
  unfold selectedWord mu
  rw [wordAt_initial B _ _ a ha,
    pair_initial_restrict S hs c i (by have h := B.c_ge; omega) hi hf,
    restrict_pairHistory H hi]

theorem selectedColumn (hs : S.Extends) (i j x : Nat) (hj : c ≤ j) (hji : j < i)
    (a : Nat) (ha : a < mu (c := c) (n := n) S j) :
    columnBit (mu (c := c) (n := n) S i) (selectedTable B S H i x (hj.trans hji.le))
      (mu (c := c) (n := n) S j) a = selectedWord B S H j j x hj ⟨a,ha⟩ := by
  unfold selectedTable selectedWord mu
  rw [tableAt_column B (hj.trans (S.level_ge_index j)) (S.increasing hji) _ a ha,
    S.mapOne_selectedEntry hs hji,oneEntry_history]

theorem selectedWord_zero (hs : S.Extends) (hf : S.level 0 = 0)
    (i x y : Nat) (hi : c ≤ i) :
    selectedWord B S H i x y hi ⟨0,by have h := B.n_ge; unfold mu translate; omega⟩ =
      edgeBit H 0 x y := by
  have h0 : 0 < i := by have h := B.c_ge; omega
  unfold selectedWord mu
  rw [wordAt_zero B]
  calc
    pairBit (S.level i) (S.mapPair i (pairHistory H i x y)) 0 =
        pairBit (S.level i) (S.mapPair i (pairHistory H i x y)) (S.level 0) := by rw [hf]
    _ = pairBit i (pairHistory H i x y) 0 := S.mapPair_selectedBit hs h0 _
    _ = edgeBit H 0 x y := pairBit_pairHistory H i 0 x y h0

theorem selectedWord_bit (hs : S.Extends) (i j x y : Nat) (hj : c ≤ j) (hji : j < i) :
    selectedWord B S H i x y (hj.trans hji.le)
      ⟨mu (c := c) (n := n) S j,mu_strict S hj hji⟩ = edgeBit H j x y := by
  unfold selectedWord mu
  rw [wordAt_new B (hj.trans (S.level_ge_index j)) (S.increasing hji),
    S.mapPair_selectedBit hs hji,pairBit_pairHistory H i j x y hji]

theorem selectedTable_same (i x y : Nat) (hi : c ≤ i)
    (h : H.SameOneTypeBelow i x y) :
    selectedTable B S H i x hi = selectedTable B S H i y hi := by
  unfold selectedTable
  rw [(oneHistory_eq_iff H _ _ _).mpr h]

theorem selectedWord_same (i x y z w : Nat) (hi : c ≤ i)
    (h : H.SameTwoTypeBelow i x y z w) :
    selectedWord B S H i x y hi = selectedWord B S H i z w hi := by
  unfold selectedWord
  rw [(pairHistory_eq_iff H _ _ _ _ _).mpr h]

end Projection
end ThreeUniformDiaries.DenseMatrix.Appendix
