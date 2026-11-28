import DenseMatrix.AbsorptionRealization
import DenseMatrix.DesignatedSplits

/-! At every cut the completed source labels are actual active
labels in the corresponding target block. Their full state is
the recursively assigned state, and their next column/word bit
is the recursively assigned next column/bit. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority BlockLabels BinaryRefinement

namespace AbsorptionLabels

variable (H : Ordered3Graph Nat) (epsilon : Bool)
variable (delta : ∀ n, PairState n → Bool)

noncomputable def activeLabel (k x : Nat) (hx : k+3 ≤ x) : Active (k+3) :=
  ⟨completedLabel H epsilon delta x,by change k+3 ≤ x-3+3; omega⟩

theorem active_oldClass (k x : Nat) (hx : k+3 ≤ x) :
    oldClass (k+3) (activeLabel H epsilon delta k x hx) =
      (stages H epsilon delta k).tableAt x :=
  completed_truncate H epsilon delta k x hx

theorem active_endBit (k x : Nat) (hx : k+3 < x) (hl : IsLeaf H x) (j : Fin (k+3)) :
    endBits (k+3) (activeLabel H epsilon delta k x hx.le).val ⟨j.val,by omega⟩ =
      column H epsilon (k+3) (stages H epsilon delta k) x j := by
  have he : k+3 < (completedLabel H epsilon delta x).length := by
    rw [completedLabel_length H epsilon delta x hl]
    exact hx
  exact (endBits_column _ _ he j).trans (completed_column H epsilon delta k x hx j)

noncomputable def activePair (k x y : Nat) (hx : k+3 ≤ x) (hxy : x < y)
    (hlx : IsLeaf H x) (hly : IsLeaf H y) : ActivePair (k+3) :=
  ⟨activeLabel H epsilon delta k x hx,
   activeLabel H epsilon delta k y (hx.trans hxy.le),Or.inl (by
     change (completedLabel H epsilon delta x).length < (completedLabel H epsilon delta y).length
     rw [completedLabel_length H epsilon delta x hlx,completedLabel_length H epsilon delta y hly]
     exact hxy)⟩

theorem active_word (D : RoleDiary H) (k x y : Nat) (hx : k+3 ≤ x)
    (hxy : x < y) (hlx : IsLeaf H x) (hly : IsLeaf H y) :
    pairWord (k+3) (completedLabel H epsilon delta x) (completedLabel H epsilon delta y) =
      (stages H epsilon delta k).wordAt x y := by
  have hex : ∃ l : Nat, x = l+3 := ⟨x-3,by omega⟩
  obtain ⟨l,rfl⟩ := hex
  exact completed_word_at_cut H epsilon delta D k l y (by omega) hxy hlx hly

theorem active_oldPair (D : RoleDiary H) (k x y : Nat) (hx : k+3 ≤ x)
    (hxy : x < y) (hlx : IsLeaf H x) (hly : IsLeaf H y) :
    oldPair (k+3) (activePair H epsilon delta k x y hx hxy hlx hly) =
      (stages H epsilon delta k).pairState x y := by
  exact Prod.ext (active_oldClass H epsilon delta k x hx) (Prod.ext
    (active_oldClass H epsilon delta k y (hx.trans hxy.le))
    (active_word H epsilon delta D k x y hx hxy hlx hly))

theorem active_nextBit (D : RoleDiary H) (k x y : Nat) (hx : k+3 < x)
    (hxy : x < y) (hlx : IsLeaf H x) (hly : IsLeaf H y) :
    continuationBit (k+3) (completedLabel H epsilon delta x) (completedLabel H epsilon delta y) =
      nextBit H delta (k+3) (stages H epsilon delta k) x y := by
  let a := completedLabel H epsilon delta x
  let b := completedLabel H epsilon delta y
  have hla : a.length = x := completedLabel_length H epsilon delta x hlx
  have hneq : a.length ≠ k+3 := by omega
  have he := active_word H epsilon delta D (k+1) x y (by omega) hxy hlx hly
  have hh := congrFun he (⟨k+3,by omega⟩ : Fin (k+1+3))
  change pairWordBit a b (k+3) =
    wordAppend (k+3) ((stages H epsilon delta k).wordAt x y)
      (nextBit H delta (k+3) (stages H epsilon delta k) x y) ⟨k+3,by omega⟩ at hh
  rw [wordAppend_new] at hh
  change continuationBit (k+3) a b = _
  unfold continuationBit
  rw [if_neg hneq]
  exact hh

end AbsorptionLabels
end ThreeUniformDiaries.DenseMatrix
