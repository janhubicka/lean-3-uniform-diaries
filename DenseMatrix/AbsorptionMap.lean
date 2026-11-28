import DenseMatrix.AbsorptionSelectedSplits
import DenseMatrix.BlockScheduleOrientation

/-! The increasing map selected by the absorption recursion.
The image of the source vertex k+3 is an actual event in block
k+3. The source leaf images are literally their completed
labels, so the previously proved realization lemmas apply. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority BlockLabels BinaryRefinement

namespace AbsorptionLabels

variable {H : Ordered3Graph Nat} (D : RoleDiary H)
variable (epsilon : Bool) (delta : ∀ n, PairState n → Bool)

structure Selected (k : Nat) where
  event : Event (k+3)
  leaf : IsLeaf H (k+3) → ∃ t : Terminal (k+3), event = .leaf t ∧
    terminalAsLabel ⟨k,t⟩ = completedLabel H epsilon delta (k+3)
  one : IsOneSplit H (k+3) → ∃ e : OneEvent (k+3), event = .one e ∧
    e.val.atBit.val = 0 ∧
    (∀ x (hx : k+3 < x), IsLeaf H x →
      (oldClass (k+3) (activeLabel H epsilon delta k x hx.le) = e.val.cls ↔
        inOneClass H (k+3) x)) ∧
    (∀ x (hx : k+3 < x) (hl : IsLeaf H x),
      Positive (oldClass (k+3)) (k+4) (oneFeature (k+3)) e.val
        (activeLabel H epsilon delta k x hx.le) ↔
        inOneClass H (k+3) x ∧ orient epsilon (edgeBit H 0 (k+3) x) = true)
  two : IsTwoSplit H (k+3) → ∃ e : PairEvent (k+3), event = .pair e ∧
    e.val = designatedKey (k+3) e.val.cls ∧
    (∀ x y (hx : k+3 < x) (hxy : x < y) (hlx : IsLeaf H x) (hly : IsLeaf H y),
      (oldPair (k+3) (activePair H epsilon delta k x y hx.le hxy hlx hly) = e.val.cls ↔
        inPairClass H (k+3) x y)) ∧
    (∀ x y (hx : k+3 < x) (hxy : x < y) (hlx : IsLeaf H x) (hly : IsLeaf H y),
      Positive (oldPair (k+3)) (pairWidth (k+3)) (pairFeature (k+3)) e.val
        (activePair H epsilon delta k x y hx.le hxy hlx hly) ↔
        inPairClass H (k+3) x y ∧ orient (delta (k+3) e.val.cls) (edgeBit H (k+3) x y) = true)

include D in
theorem exists_selected (k : Nat) : Nonempty (Selected (H := H) epsilon delta k) := by
  rcases D.role_valid (k+3) (by omega) with hl | ho | ht
  · let t : Terminal (k+3) := ⟨(stages H epsilon delta k).tableAt (k+3),
      stages_permitted H epsilon delta k (k+3)⟩
    have he : terminalAsLabel ⟨k,t⟩ = completedLabel H epsilon delta (k+3) := by
      unfold completedLabel
      have hsub : k+3-3 = k := by omega
      simp only [hsub]
      rfl
    exact ⟨⟨.leaf t,fun _ => ⟨t,rfl,he⟩,
      fun h => (hl.2.1 h.2.1).elim,fun h => (hl.2.2 h.2.2).elim⟩⟩
  · obtain ⟨e,hzero,hclass,hbit⟩ := select_one D epsilon delta k ho
    exact ⟨⟨.one e,fun h => (h.2.1 ho.2.1).elim,
      fun _ => ⟨e,rfl,hzero,hclass,hbit⟩,fun h => (h.2.1 ho.2.1).elim⟩⟩
  · obtain ⟨e,hkey,hclass,hbit⟩ := select_pair D epsilon delta k ht
    exact ⟨⟨.pair e,fun h => (h.2.2 ht.2.2).elim,
      fun h => (h.2.2 ht.2.2).elim,fun _ => ⟨e,rfl,hkey,hclass,hbit⟩⟩⟩

noncomputable def selected (k : Nat) : Selected (H := H) epsilon delta k :=
  Classical.choice (exists_selected D epsilon delta k)

noncomputable def image (i : Nat) : Nat :=
  if i < 3 then i else vertex ⟨i-3,(selected D epsilon delta (i-3)).event⟩

theorem image_marker (i : Nat) (hi : i < 3) : image D epsilon delta i = i := by
  simp [image,hi]

theorem image_event (k : Nat) :
    image D epsilon delta (k+3) = vertex ⟨k,(selected D epsilon delta k).event⟩ := by
  unfold image
  rw [if_neg (by omega : ¬ k+3 < 3)]
  have h : k+3-3 = k := by omega
  simp only [h]

theorem image_mono : StrictMono (image D epsilon delta) := by
  intro i j hij
  by_cases hj : j < 3
  · rw [image_marker D epsilon delta i (hij.trans hj),image_marker D epsilon delta j hj]
    exact hij
  · have hj3 : 3 ≤ j := Nat.le_of_not_gt hj
    have hex : ∃ k, j = k+3 := ⟨j-3,by omega⟩
    obtain ⟨k,rfl⟩ := hex
    rw [image_event]
    by_cases hi : i < 3
    · rw [image_marker D epsilon delta i hi]
      exact hi.trans_le (vertex_ge_three _)
    · have hex : ∃ l, i = l+3 := ⟨i-3,by omega⟩
      obtain ⟨l,rfl⟩ := hex
      rw [image_event]
      exact vertex_grade_lt (show l < k by omega)

theorem image_leaf (x : Nat) (hx : IsLeaf H x) :
    image D epsilon delta x = leafVertex (completedLabel H epsilon delta x) := by
  have hex : ∃ k, x = k+3 := ⟨x-3,by have h := hx.1; omega⟩
  obtain ⟨k,rfl⟩ := hex
  obtain ⟨t,ht,he⟩ := (selected D epsilon delta k).leaf hx
  rw [image_event,ht,← he]
  exact (congrArg vertex (leafEvent_eq ⟨k,t⟩)).symm

theorem image_one (k : Nat) (hm : IsOneSplit H (k+3)) :
    ∃ e : OneEvent (k+3), image D epsilon delta (k+3) = vertex ⟨k,.one e⟩ ∧
      e.val.atBit.val = 0 ∧
      (∀ x (hx : k+3 < x), IsLeaf H x →
        (oldClass (k+3) (activeLabel H epsilon delta k x hx.le) = e.val.cls ↔
          inOneClass H (k+3) x)) ∧
      (∀ x (hx : k+3 < x) (hl : IsLeaf H x),
        Positive (oldClass (k+3)) (k+4) (oneFeature (k+3)) e.val
          (activeLabel H epsilon delta k x hx.le) ↔
          inOneClass H (k+3) x ∧ orient epsilon (edgeBit H 0 (k+3) x) = true) := by
  obtain ⟨e,he,hzero,hclass,hbit⟩ := (selected D epsilon delta k).one hm
  exact ⟨e,by rw [image_event,he],hzero,hclass,hbit⟩

theorem image_two (k : Nat) (hm : IsTwoSplit H (k+3)) :
    ∃ e : PairEvent (k+3), image D epsilon delta (k+3) = vertex ⟨k,.pair e⟩ ∧
      e.val = designatedKey (k+3) e.val.cls ∧
      (∀ x y (hx : k+3 < x) (hxy : x < y) (hlx : IsLeaf H x) (hly : IsLeaf H y),
        (oldPair (k+3) (activePair H epsilon delta k x y hx.le hxy hlx hly) = e.val.cls ↔
          inPairClass H (k+3) x y)) ∧
      (∀ x y (hx : k+3 < x) (hxy : x < y) (hlx : IsLeaf H x) (hly : IsLeaf H y),
        Positive (oldPair (k+3)) (pairWidth (k+3)) (pairFeature (k+3)) e.val
          (activePair H epsilon delta k x y hx.le hxy hlx hly) ↔
          inPairClass H (k+3) x y ∧ orient (delta (k+3) e.val.cls) (edgeBit H (k+3) x y) = true) := by
  obtain ⟨e,he,hkey,hclass,hbit⟩ := (selected D epsilon delta k).two hm
  exact ⟨e,by rw [image_event,he],hkey,hclass,hbit⟩

theorem image_leaf_role (x : Nat) (hx : IsLeaf H x) :
    IsLeaf blockGraph (image D epsilon delta x) := by
  rw [image_leaf D epsilon delta x hx]
  exact leaf_role _

theorem image_one_role (x : Nat) (hx : IsOneSplit H x) :
    IsOneSplit blockGraph (image D epsilon delta x) := by
  have hex : ∃ k, x = k+3 := ⟨x-3,by have h := hx.1; omega⟩
  obtain ⟨k,rfl⟩ := hex
  obtain ⟨e,he,_⟩ := image_one D epsilon delta k hx
  rw [he]
  exact one_role k e

theorem image_two_role (x : Nat) (hx : IsTwoSplit H x) :
    IsTwoSplit blockGraph (image D epsilon delta x) := by
  have hex : ∃ k, x = k+3 := ⟨x-3,by have h := hx.1; omega⟩
  obtain ⟨k,rfl⟩ := hex
  obtain ⟨e,he,_⟩ := image_two D epsilon delta k hx
  rw [he]
  exact pair_role k e

theorem image_leaf_edges (x y z : Nat) (hxy : x < y) (hyz : y < z)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) :
    H.edge x y z ↔ blockGraph.edge (image D epsilon delta x) (image D epsilon delta y)
      (image D epsilon delta z) := by
  have hex : ∃ k, x = k+3 := ⟨x-3,by have h := hx.1; omega⟩
  obtain ⟨k,rfl⟩ := hex
  have hey : ∃ l, y = l+3 := ⟨y-3,by have h := hy.1; omega⟩
  obtain ⟨l,rfl⟩ := hey
  rw [image_leaf D epsilon delta _ hx,image_leaf D epsilon delta _ hy,
    image_leaf D epsilon delta _ hz]
  have h1 : Earlier (completedLabel H epsilon delta (k+3))
      (completedLabel H epsilon delta (l+3)) := Or.inl (by
        rw [completedLabel_length H epsilon delta _ hx,completedLabel_length H epsilon delta _ hy]
        exact hxy)
  have h2 : Earlier (completedLabel H epsilon delta (l+3))
      (completedLabel H epsilon delta z) := Or.inl (by
        rw [completedLabel_length H epsilon delta _ hy,completedLabel_length H epsilon delta _ hz]
        exact hyz)
  rw [leaf_edge_iff _ _ _ h1 h2,completed_normalEdge H epsilon delta D k l z (by omega) hyz hx hy hz]
  classical
  simp [edgeBit]

/-- The pair marker is precisely the common oriented source bit. -/
theorem image_sign (x y : Nat) (hxy : x < y) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    blockGraph.edge 1 (image D epsilon delta x) (image D epsilon delta y) ↔
      orient epsilon (edgeBit H 1 x y) = true := by
  rw [image_leaf D epsilon delta x hx,image_leaf D epsilon delta y hy]
  have hab : Earlier (completedLabel H epsilon delta x) (completedLabel H epsilon delta y) :=
    Or.inl (by rw [completedLabel_length H epsilon delta x hx,completedLabel_length H epsilon delta y hy]; exact hxy)
  exact (marker_edge_iff _ _ hab).trans ((label_sign_true_iff _ _).symm.trans
    (by rw [completed_sign H epsilon delta D x y hxy hx hy]))

end AbsorptionLabels
end ThreeUniformDiaries.DenseMatrix
