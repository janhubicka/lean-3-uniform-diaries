import DenseMatrix.AbsorptionMeets
import DenseMatrix.FlipOrientations
import DenseMatrix.BlockSplitClasses
import DenseMatrix.DiaryIncidenceEmbedding
import DenseMatrix.TRAlgebra

/-!
# The countable flip absorption theorem

Use the orientation of the actual designated pair event as the
recursive state orientation. The label recursion is already
defined for arbitrary such functions, so there is no circular
choice of a completed embedding. Membership in the target split
class is proved by the actual prefix-key classification.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority BlockLabels BinaryRefinement FlipPartitions

namespace AbsorptionLabels

variable {K : Ordered3Graph Nat} (O : Orientations blockGraph K)

noncomputable def stateOrientation : ∀ n, PairState n → Bool
  | 0,_ => false
  | 1,_ => false
  | 2,_ => false
  | k+3,R => by
    classical
    exact if he : Present (oldPair (k+3)) (pairWidth (k+3)) (pairFeature (k+3))
        (designatedKey (k+3) R) then
      O.delta (vertex ⟨k,.pair ⟨designatedKey (k+3) R,he⟩⟩)
    else false

theorem stateOrientation_eq (k : Nat) (e : PairEvent (k+3))
    (he : e.val = designatedKey (k+3) e.val.cls) :
    stateOrientation O (k+3) e.val.cls = O.delta (vertex ⟨k,.pair e⟩) := by
  classical
  have hp : Present (oldPair (k+3)) (pairWidth (k+3)) (pairFeature (k+3))
      (designatedKey (k+3) e.val.cls) := by rw [← he]; exact e.property
  have hsub : (⟨designatedKey (k+3) e.val.cls,hp⟩ : PairEvent (k+3)) = e :=
    Subtype.ext he.symm
  simp only [stateOrientation,dif_pos hp,hsub]

theorem undo_incidence (b e : Bool) (h : Prop) (hp : b = true → h)
    (c : Bool) (hc : c = true ↔ h ∧ orient e b = true) :
    (h ∧ orient e c = true) ↔ b = true := by
  classical
  by_cases hh : h
  · have he : c = orient e b := (bool_eq_iff _ _).mpr (by simpa [hh] using hc)
    rw [he,orient_twice]
    simp [hh]
  · have hb : b ≠ true := fun he => hh (hp he)
    simp [hh,hb]

variable {H : Ordered3Graph Nat} (D : RoleDiary H)
variable (E : RoleDiary K) (P : MarkerOrientation.Preembedding blockGraph K id)

noncomputable def flipImage : Nat → Nat :=
  image D O.epsilon (stateOrientation O)

theorem flipImage_one (i x : Nat) (hix : i < x) (hi : IsOneSplit H i) (hx : IsLeaf H x) :
    H.edge 0 i x ↔ K.edge 0 (flipImage O D i) (flipImage O D x) := by
  have hex : ∃ k, i = k+3 := ⟨i-3,by have h := hi.1; omega⟩
  obtain ⟨k,rfl⟩ := hex
  let delta := stateOrientation O
  let a := activeLabel H O.epsilon delta k x hix.le
  obtain ⟨e,he,hzero,hclass,hbit⟩ := image_one D O.epsilon delta k hi
  have hleaf := image_leaf D O.epsilon delta x hx
  have hc : inOneClass blockGraph (vertex ⟨k,.one e⟩) (leafVertex a.val) ↔
      inOneClass H (k+3) x :=
    (oneClass_at_designated k e a hzero).trans (hclass x hix hx)
  have hb := (one_edge_iff k e a).trans (hbit x hix hx)
  have ho := O.one _ _ (one_role k e) (leaf_role a.val) (split_one_before_active k e a)
  have hraw : edgeBit blockGraph 0 (vertex ⟨k,.one e⟩) (leafVertex a.val) = true ↔
      inOneClass H (k+3) x ∧ orient O.epsilon (edgeBit H 0 (k+3) x) = true :=
    (edgeBit_true _ _ _ _).trans hb
  change H.edge 0 (k+3) x ↔ K.edge 0 (image D O.epsilon delta (k+3))
    (image D O.epsilon delta x)
  rw [he,hleaf]
  change H.edge 0 (k+3) x ↔ K.edge 0 (vertex ⟨k,.one e⟩) (leafVertex a.val)
  rw [ho]
  change H.edge 0 (k+3) x ↔ inOneClass blockGraph (vertex ⟨k,.one e⟩) (leafVertex a.val) ∧ _
  rw [hc]
  exact (edgeBit_true H 0 (k+3) x).symm.trans
    (undo_incidence (edgeBit H 0 (k+3) x) O.epsilon (inOneClass H (k+3) x)
      (fun hb => positive_one_member hx ((edgeBit_true H 0 (k+3) x).mp hb)) _ hraw).symm

theorem flipImage_two (i x y : Nat) (hix : i < x) (hxy : x < y)
    (hi : IsTwoSplit H i) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    H.edge i x y ↔ K.edge (flipImage O D i) (flipImage O D x) (flipImage O D y) := by
  have hex : ∃ k, i = k+3 := ⟨i-3,by have h := hi.1; omega⟩
  obtain ⟨k,rfl⟩ := hex
  let delta := stateOrientation O
  let p := activePair H O.epsilon delta k x y hix.le hxy hx hy
  obtain ⟨e,he,hkey,hclass,hbit⟩ := image_two D O.epsilon delta k hi
  have hx' := image_leaf D O.epsilon delta x hx
  have hy' := image_leaf D O.epsilon delta y hy
  have hc : inPairClass blockGraph (vertex ⟨k,.pair e⟩)
      (leafVertex p.left.val) (leafVertex p.right.val) ↔ inPairClass H (k+3) x y :=
    (pairClass_at_designated k e p hkey).trans (hclass x y hix hxy hx hy)
  have hdelta : delta (k+3) e.val.cls = O.delta (vertex ⟨k,.pair e⟩) :=
    stateOrientation_eq O k e hkey
  have hb := (pair_edge_iff k e p).trans (hbit x y hix hxy hx hy)
  rw [hdelta] at hb
  have hraw : edgeBit blockGraph (vertex ⟨k,.pair e⟩)
      (leafVertex p.left.val) (leafVertex p.right.val) = true ↔
      inPairClass H (k+3) x y ∧
      orient (O.delta (vertex ⟨k,.pair e⟩)) (edgeBit H (k+3) x y) = true :=
    (edgeBit_true _ _ _ _).trans hb
  have ho := O.two _ _ _ (pair_role k e) (split_pair_before_active k e p.left)
    ((leafVertex_lt_iff _ _).mpr p.ordered) (leaf_role _) (leaf_role _)
  change H.edge (k+3) x y ↔ K.edge (image D O.epsilon delta (k+3))
    (image D O.epsilon delta x) (image D O.epsilon delta y)
  rw [he,hx',hy']
  change H.edge (k+3) x y ↔ K.edge (vertex ⟨k,.pair e⟩) (leafVertex p.left.val) (leafVertex p.right.val)
  rw [ho]
  change H.edge (k+3) x y ↔ inPairClass blockGraph (vertex ⟨k,.pair e⟩)
    (leafVertex p.left.val) (leafVertex p.right.val) ∧ _
  rw [hc]
  exact (edgeBit_true H (k+3) x y).symm.trans
    (undo_incidence (edgeBit H (k+3) x y) (O.delta (vertex ⟨k,.pair e⟩))
      (inPairClass H (k+3) x y)
      (fun hb => positive_pair_member hxy hx hy ((edgeBit_true H (k+3) x y).mp hb)) _ hraw).symm

theorem flipImage_sign (x y : Nat) (hxy : x < y) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    H.edge 1 x y ↔ K.edge 1 (flipImage O D x) (flipImage O D y) := by
  let f := flipImage O D
  have hm := image_mono D O.epsilon (stateOrientation O)
  have h1 := image_sign D O.epsilon (stateOrientation O) x y hxy hx hy
  have h2 := O.sign (f x) (f y) (hm hxy)
    (image_leaf_role D O.epsilon (stateOrientation O) x hx)
    (image_leaf_role D O.epsilon (stateOrientation O) y hy)
  have hb : edgeBit blockGraph 1 (f x) (f y) = orient O.epsilon (edgeBit H 1 x y) :=
    (bool_eq_iff _ _).mpr ((edgeBit_true _ _ _ _).trans h1)
  rw [hb,orient_twice] at h2
  exact (edgeBit_true H 1 x y).symm.trans
    ((Iff.of_eq (congrArg (fun b : Bool => b = true) h2.symm)).trans (edgeBit_true K 1 (f x) (f y)))

include P in
theorem flipImage_data : DiaryIncidenceEmbedding.Data H K (flipImage O D) := by
  let f := flipImage O D
  have hmono : StrictMono f := image_mono D O.epsilon (stateOrientation O)
  have hfix : ∀ i < 3, f i = i := image_marker D O.epsilon (stateOrientation O)
  have hl : ∀ i, IsLeaf H i → IsLeaf K (f i) := fun i hi =>
    P.leaf_role _ (image_leaf_role D O.epsilon (stateOrientation O) i hi)
  have ho : ∀ i, IsOneSplit H i → IsOneSplit K (f i) := fun i hi =>
    P.one_role _ (image_one_role D O.epsilon (stateOrientation O) i hi)
  have ht : ∀ i, IsTwoSplit H i → IsTwoSplit K (f i) := fun i hi =>
    P.two_role _ (image_two_role D O.epsilon (stateOrientation O) i hi)
  obtain ⟨hl',ho',ht'⟩ := DiaryIncidenceEmbedding.role_iff_of_forward D f hmono hfix hl ho ht
  refine ⟨hmono,hfix,hl',ho',ht',flipImage_one O D,flipImage_two O D,flipImage_sign O D,?_⟩
  intro x y z hxy hyz hx hy hz
  exact (image_leaf_edges D O.epsilon (stateOrientation O) x y z hxy hyz hx hy hz).trans
    (P.leaf_edge _ _ _ (hmono hxy) (hmono hyz)
      (image_leaf_role D O.epsilon (stateOrientation O) x hx)
      (image_leaf_role D O.epsilon (stateOrientation O) y hy)
      (image_leaf_role D O.epsilon (stateOrientation O) z hz))

include E P in
theorem flipImage_exactTR : ExactTR H K 3 (flipImage O D) := by
  let f := flipImage O D
  have C := flipImage_data O D P
  let emb : H.Embedding K :=
    ⟨f,C.strictMono,by intro x y z hxy hyz; exact DiaryIncidenceEmbedding.induced D E f C x y z hxy hyz⟩
  have hone (x y : Nat) (hx : IsLeaf H x) (hy : IsLeaf H y) :
      K.oneMeetLevel (f x) (f y) = f (H.oneMeetLevel x y) :=
    (P.one_meet _ _ (image_leaf_role D O.epsilon (stateOrientation O) x hx)
      (image_leaf_role D O.epsilon (stateOrientation O) y hy)).trans
        (image_one_meets D O.epsilon (stateOrientation O) x y hx hy)
  have htwo (x y z w : Nat) (hxy : x < y) (hzw : z < w)
      (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) (hw : IsLeaf H w) :
      K.twoMeetLevel (f x) (f y) (f z) (f w) = f (H.twoMeetLevel x y z w) :=
    (P.two_meet _ _ _ _ (C.strictMono hxy) (C.strictMono hzw)
      (image_leaf_role D O.epsilon (stateOrientation O) x hx)
      (image_leaf_role D O.epsilon (stateOrientation O) y hy)
      (image_leaf_role D O.epsilon (stateOrientation O) z hz)
      (image_leaf_role D O.epsilon (stateOrientation O) w hw)).trans
        (image_pair_meets D O.epsilon (stateOrientation O) x y z w hxy hzw hx hy hz hw)
  obtain ⟨h1,h2⟩ := diary_embedding_of_leaf_meets D E emb C.markers hone htwo
  exact ⟨C.strictMono,C.markers,fun x y z hxy hyz => emb.edge_iff hxy hyz,h1,h2⟩

end AbsorptionLabels

/-- Every countably enumerated diary embeds into every literal
flip of the single concrete universal block diary. -/
theorem countable_flip_absorption {H K : Ordered3Graph Nat} (D : RoleDiary H)
    (F : Flip blockGraph K) : ∃ f : Nat → Nat, ExactTR H K 3 f := by
  obtain ⟨O⟩ := exists_orientations blockDiary F.1 F.2
  exact ⟨AbsorptionLabels.flipImage O D,AbsorptionLabels.flipImage_exactTR O D F.1 F.2⟩

end ThreeUniformDiaries.DenseMatrix
