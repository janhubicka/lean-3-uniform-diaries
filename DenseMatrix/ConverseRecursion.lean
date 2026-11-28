import DenseMatrix.HistoryRealization

/-!
# Reproduce the prescribed histories by the canonical recursion

This proves the induction in tr:converse after completing the
picture.  All membership premises refer to the actual selected
coordinate trees.  A finite source only requires hypotheses for
indices in its initial segment.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Milliken Milliken.GeneralTree Ordered3Graph

namespace HistoryRealization

variable (R : HistoryRealization)
variable (H K : Ordered3Graph Nat) (a : Nat → Nat) (I : Set Nat)

def Prescribed : Prop :=
  (∀ i x y : Nat, i ∈ I → x ∈ I → y ∈ I → i ≤ x → x < y →
    pairTower.nodeAt (a i) (pairHistory K (a i) (a x) (a y)) ∈ R.P.sourceLevel i) ∧
  (∀ i x : Nat, i ∈ I → x ∈ I → i ≤ x →
    oneTower.nodeAt (a i) (oneHistory K (a i) (a x)) ∈ R.Q.sourceLevel i) ∧
  (∀ i : Nat, i ∈ I →
    enumTower.nodeAt (a i) (enumHistory K (a i)) ∈ R.B.sourceLevel i)

theorem pairRecursion (hd : ConversePicture.Downward I)
    (ha : StrictMono a)
    (hedge : ∀ i x y, i ∈ I → x ∈ I → y ∈ I → i < x → x < y →
      (H.edge i x y ↔ K.edge (a i) (a x) (a y)))
    (hp : Prescribed R K a I) (i x y : Nat)
    (hi : i ∈ I) (hx : x ∈ I) (hy : y ∈ I) (hix : i ≤ x) (hxy : x < y) :
    R.S.pairNode i (pairHistory H i x y) =
      pairTower.nodeAt (a i) (pairHistory K (a i) (a x) (a y)) := by
  induction i generalizing x y with
  | zero =>
    exact pairTower.source_zero_unique R.P (R.pair_mem 0 _)
      (hp.1 0 x y hi hx hy hix hxy)
  | succ i ih =>
    have hi' : i ∈ I := hd (i+1) hi i (Nat.le_succ i)
    have hlt : i < x := by omega
    have hly : i < y := hlt.trans hxy
    have hparent := ih x y hi' hx hy hlt.le hxy
    have hleft := ih i x hi' hi' hx (le_refl i) hlt
    have hright := ih i y hi' hi' hy (le_refl i) hly
    have hbit : edgeBit H i x y = edgeBit K (a i) (a x) (a y) := by
      classical
      simp [edgeBit,hedge i x y hi' hx hy hlt hxy]
    have hc : R.S.pairCone i (pairHistory H (i+1) x y) =
        pairTower.nodeAt (a i+1) (pairHistory K (a i+1) (a x) (a y)) := by
      exact pairChild_node_congr hparent hleft hright hbit
    have hcut : a i+1 ≤ a (i+1) := ha (Nat.lt_succ_self i)
    have hle : R.S.pairCone i (pairHistory H (i+1) x y) ≤
        pairTower.nodeAt (a (i+1)) (pairHistory K (a (i+1)) (a x) (a y)) := by
      rw [hc]
      exact (pairTower.nodeAt_le_iff _ _).mpr
        ⟨hcut,restrict_pairHistory K hcut (a x) (a y)⟩
    exact pairTower.source_child_unique R.P i
      (R.pair_mem i (pairHistory H i x y))
      (R.S.pairCone_child i (pairHistory H (i+1) x y))
      (R.pair_mem (i+1) _) (hp.1 (i+1) x y hi hx hy hix hxy)
      (R.S.pairCone_le R.extension i _) hle

theorem oneRecursion (hd : ConversePicture.Downward I)
    (ha : StrictMono a)
    (hedge : ∀ i x y, i ∈ I → x ∈ I → y ∈ I → i < x → x < y →
      (H.edge i x y ↔ K.edge (a i) (a x) (a y)))
    (hp : Prescribed R K a I) (i x : Nat)
    (hi : i ∈ I) (hx : x ∈ I) (hix : i ≤ x) :
    R.S.oneNode i (oneHistory H i x) =
      oneTower.nodeAt (a i) (oneHistory K (a i) (a x)) := by
  induction i with
  | zero => exact oneTower.source_zero_unique R.Q (R.one_mem 0 _)
      (hp.2.1 0 x hi hx hix)
  | succ i ih =>
    have hi' : i ∈ I := hd (i+1) hi i (Nat.le_succ i)
    have hlt : i < x := by omega
    have hparent := ih hi' hlt.le
    have hparam := R.pairRecursion H K a I hd ha hedge hp i i x hi' hi' hx (le_refl i) hlt
    have hc : R.S.oneCone i (oneHistory H (i+1) x) =
        oneTower.nodeAt (a i+1) (oneHistory K (a i+1) (a x)) :=
      oneChild_node_congr hparent hparam
    have hcut : a i+1 ≤ a (i+1) := ha (Nat.lt_succ_self i)
    have hle : R.S.oneCone i (oneHistory H (i+1) x) ≤
        oneTower.nodeAt (a (i+1)) (oneHistory K (a (i+1)) (a x)) := by
      rw [hc]
      exact (oneTower.nodeAt_le_iff _ _).mpr
        ⟨hcut,restrict_oneHistory K hcut (a x)⟩
    exact oneTower.source_child_unique R.Q i
      (R.one_mem i (oneHistory H i x)) (R.S.oneCone_child i (oneHistory H (i+1) x))
      (R.one_mem (i+1) _) (hp.2.1 (i+1) x hi hx hix)
      (R.S.oneCone_le R.extension i _) hle

theorem enumRecursion (hd : ConversePicture.Downward I)
    (ha : StrictMono a)
    (hedge : ∀ i x y, i ∈ I → x ∈ I → y ∈ I → i < x → x < y →
      (H.edge i x y ↔ K.edge (a i) (a x) (a y)))
    (hp : Prescribed R K a I) (i : Nat) (hi : i ∈ I) :
    R.S.enumNode i (enumHistory H i) =
      enumTower.nodeAt (a i) (enumHistory K (a i)) := by
  induction i with
  | zero => exact enumTower.source_zero_unique R.B (R.enum_mem 0 _) (hp.2.2 0 hi)
  | succ i ih =>
    have hi' : i ∈ I := hd (i+1) hi i (Nat.le_succ i)
    have hparent := ih hi'
    have hparam := R.oneRecursion H K a I hd ha hedge hp i i hi' hi' (le_refl i)
    have hc : R.S.hatNode i (enumHistory H (i+1)) =
        enumTower.nodeAt (a i+1) (enumHistory K (a i+1)) :=
      enumChild_node_congr hparent hparam
    have hcut : a i+1 ≤ a (i+1) := ha (Nat.lt_succ_self i)
    have hle : R.S.hatNode i (enumHistory H (i+1)) ≤
        enumTower.nodeAt (a (i+1)) (enumHistory K (a (i+1))) := by
      rw [hc]
      exact (enumTower.nodeAt_le_iff _ _).mpr ⟨hcut,restrict_enumHistory K hcut⟩
    exact enumTower.source_child_unique R.B i
      (R.enum_mem i (enumHistory H i)) (R.S.hatNode_child i (enumHistory H (i+1)))
      (R.enum_mem (i+1) _) (hp.2.2 (i+1) hi)
      (R.S.hatNode_le R.extension i _) hle

/-- The vertex factorization is at the immediate child, including
the last vertex of a finite picture: it needs no prescribed
history at the next selected level. -/
theorem converse_hat (hd : ConversePicture.Downward I)
    (ha : StrictMono a)
    (hedge : ∀ i x y, i ∈ I → x ∈ I → y ∈ I → i < x → x < y →
      (H.edge i x y ↔ K.edge (a i) (a x) (a y)))
    (hp : Prescribed R K a I) (i : Nat) (hi : i ∈ I) :
    R.S.hatNode i (enumHistory H (i+1)) =
      enumTower.nodeAt (a i+1) (enumHistory K (a i+1)) :=
  enumChild_node_congr (R.enumRecursion H K a I hd ha hedge hp i hi)
    (R.oneRecursion H K a I hd ha hedge hp i i hi hi (le_refl i))

end HistoryRealization
end ThreeUniformDiaries.DenseMatrix
