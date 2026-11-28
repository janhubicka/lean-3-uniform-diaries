import DenseMatrix.BlockUniversality
import DenseMatrix.PreembeddingPullback
import DenseMatrix.AbsorptionIntoFlip
import DenseMatrix.StabilizedDiaryCuts
import DenseMatrix.CanonicalPrefix
import DenseMatrix.UnorderedCore

/-! The manuscript's countable unavoidability theorem, with
the prescribed leaf range containing an unordered copy of the
actual generic hypergraph. No old ATR or abstract absorption
assumption is used. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

def UniversalRange (K : Ordered3Graph Nat) (R : Set Nat) : Prop :=
  ∃ F : UnorderedMap markerGeneric.graph K, ∀ i, F i ∈ R

theorem preembedding_in_universal_range {K : Ordered3Graph Nat} (E : RoleDiary K)
    (R : Set Nat) (hR : ∀ x ∈ R, IsLeaf K x) (hu : UniversalRange K R) :
    ∃ f : Nat → Nat, MarkerOrientation.Preembedding BlockLabels.blockGraph K f ∧
      ∀ i, IsLeaf BlockLabels.blockGraph i → f i ∈ R := by
  obtain ⟨F,hF⟩ := hu
  obtain ⟨p,hp⟩ := generic_exactTR markerGeneric BlockLabels.blockGraph 3
    (diary_same_marker_prefix BlockLabels.blockDiary)
  let ψ := hp.embedding
  have hψ : ψ.TypeRespecting := hp.typeRespecting
  obtain ⟨g,hg,hm,hs⟩ := TypeStabilization.exists_stabilised markerGeneric K F.toFun 3 F.inj
  let a := unordered_composite_ordered F hg.embedding ψ hm
  have hLeaf (i : Nat) : IsLeaf K (a i) := hR _ (hF (g (ψ i)))
  have hcut := diaryCutData_of_profiles BlockLabels.blockDiary markerGeneric F.toFun g ψ hψ
    a (fun _ => rfl) hm hLeaf hs
  obtain ⟨f,hf,hfa⟩ := MarkerOrientation.preembedding_of_cuts_and_zigzag
    BlockLabels.blockDiary E a _ hcut hLeaf BlockLabels.zigzag
  refine ⟨f,hf,?_⟩
  intro i hi
  rw [hfa i hi]
  exact hF (g (ψ i))

theorem countable_unavoidability {H K : Ordered3Graph Nat}
    (D : RoleDiary H) (E : RoleDiary K) (R : Set Nat)
    (hR : ∀ x ∈ R, IsLeaf K x) (hu : UniversalRange K R) :
    ∃ f : Nat → Nat, ExactTR H K 3 f ∧ ∀ x, IsLeaf H x → f x ∈ R := by
  obtain ⟨p,hp,hpr⟩ := preembedding_in_universal_range E R hR hu
  have hflip := PreembeddingPullback.is_flip BlockLabels.blockDiary E p hp
  have hpb := PreembeddingPullback.exactTR BlockLabels.blockDiary E p hp
  obtain ⟨g,hg⟩ := countable_flip_absorption D hflip
  refine ⟨p ∘ g,hpb.comp hg,?_⟩
  intro x hx
  have hg' : IsLeaf (K.pullback p) (g x) :=
    (leaf_role_iff hg.embedding hg.2.1 hx.1).mp hx
  have hleaf : IsLeaf BlockLabels.blockGraph (g x) :=
    (FlipPartitions.leaf_iff BlockLabels.blockDiary hflip.2 (g x)).mpr hg'
  exact hpr (g x) hleaf

/-- The universal block diary has a universal leaf reduct,
not merely an assumed one. -/
theorem block_universal_range :
    UniversalRange BlockLabels.blockGraph {i | IsLeaf BlockLabels.blockGraph i} := by
  obtain ⟨f,hf⟩ := BlockLabels.universalLeaf_embedding markerGeneric.graph
  exact ⟨ordered_unordered f,hf⟩

end ThreeUniformDiaries.DenseMatrix
