import DenseMatrix.FiniteDiaryRamsey
import DenseMatrix.CanonicalPrefix
import DenseMatrix.OnePointAvoidance
import DenseMatrix.AbsorptionIntoFlip

/-! The finite-source formulation of the leaf-meet embedding lemma.
A finite leaf-meet embedding has exactly the support of its selected
leaves as image. That support already has a checked full-TR increasing
enumeration, so all mixed singleton/pair meets are preserved as well.
This uses the genuine finite domain and no assumption about a total
continuation beyond the source frame. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

theorem finiteMeet_fullTR {H K : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n) (E : RoleDiary K)
    {f : Nat → Nat} (F : FiniteMeetEmbedding H K n f) :
    FiniteTR H K n 3 f := by
  classical
  let L := (frameLeaves H n).image f
  let S := finiteLeafMeetSupport K L
  have hL (x : Nat) (hx : x ∈ L) : IsLeaf K x := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    have hh := (mem_frameLeaves H n u).mp hu
    exact (F.leaf_iff u hh.1 hh.2.1).mpr hh.2.2
  have hr : (Finset.range n).image f = S :=
    F.range_eq_image_leafMeetSupport D hn (frameLeaves H n) (mem_frameLeaves H n)
  obtain ⟨hc,he⟩ := support_enum_of_range S n f F.strictMono hr
  have hgraph := (finite_support_recovers_source D hn F).2
  change finiteSupportGraph K S = H at hgraph
  have hTR := (finite_support_fullTR E L hL).2
  change FiniteTR (finiteSupportGraph K S) K S.card 3 (finiteSupportIndexTotal S) at hTR
  rw [hc,hgraph] at hTR
  have hind (i : Nat) (hi : i < n) : finiteSupportIndexTotal S i = f i := by
    rw [finiteSupportIndexTotal_inside S i (by omega),he i hi]
  refine ⟨F.strictMono,?_,fun a b c hab hbc hc => (F.edge_iff a b c hab hbc hc).symm,?_,?_⟩
  · intro i hi
    rw [← hind i (hi.trans_le hn)]
    exact hTR.2.1 i hi
  · intro a ha b hb
    have hm : H.oneMeetLevel a b < n :=
      (H.oneMeetLevel_le_min a b).trans_lt ((min_le_left _ _).trans_lt ha)
    have h := hTR.2.2.2.1 a ha b hb
    rw [hind a ha,hind b hb,hind _ hm] at h
    exact h
  · intro a ha b hb c hc d hd hab hcd
    have hm : H.twoMeetLevel a b c d < n :=
      (H.twoMeetLevel_le_min a b c d).trans_lt ((min_le_left _ _).trans_lt ha)
    have h := hTR.2.2.2.2 a ha b hb c hc d hd hab hcd
    rw [hind a ha,hind b hb,hind c hc,hind d hd,hind _ hm] at h
    exact h

theorem fullTR_finiteMeet {H K : Ordered3Graph Nat} {n : Nat}
    {f : Nat → Nat} (F : FiniteTR H K n 3 f) : FiniteMeetEmbedding H K n f := by
  have hmarker (x : Nat) (hx : 3 ≤ x) (hx' : x < n) :
      (K.edge 0 1 (f x) ↔ H.edge 0 1 x) ∧
      (K.edge 0 2 (f x) ↔ H.edge 0 2 x) ∧ 3 ≤ f x := by
    have h1 := F.2.2.1 0 1 x (by decide) (by omega) hx'
    have h2 := F.2.2.1 0 2 x (by decide) (by omega) hx'
    rw [F.2.1 0 (by decide),F.2.1 1 (by decide)] at h1
    rw [F.2.1 0 (by decide),F.2.1 2 (by decide)] at h2
    have h := F.1 (show 2 < x by omega)
    rw [F.2.1 2 (by decide)] at h
    exact ⟨h1.symm,h2.symm,by omega⟩
  refine ⟨F.1,F.2.1 0 (by decide),F.2.1 1 (by decide),F.2.1 2 (by decide),
    fun a b c hab hbc hc => (F.2.2.1 a b c hab hbc hc).symm,?_,?_,?_,?_,?_⟩
  · intro x hx hx'
    obtain ⟨h1,h2,h3⟩ := hmarker x hx hx'
    simp only [IsLeaf,hx,h3,h1,h2,true_and]
  · intro x hx hx'
    obtain ⟨h1,h2,h3⟩ := hmarker x hx hx'
    simp only [IsOneSplit,hx,h3,h1,h2,true_and]
  · intro x hx hx'
    obtain ⟨h1,h2,h3⟩ := hmarker x hx hx'
    simp only [IsTwoSplit,hx,h3,h1,h2,true_and]
  · intro x y hx hx' hy hy'
    exact F.2.2.2.1 x hx' y hy'
  · intro a b c d hab hcd ha ha' hb hb' hc hc' hd hd'
    exact F.2.2.2.2 a ha' b hb' c hc' d hd' hab hcd

theorem finite_embedding_iff_fullTR {H K : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n) (E : RoleDiary K)
    (f : Nat → Nat) :
    FiniteMeetEmbedding H K n f ↔ FiniteTR H K n 3 f :=
  ⟨finiteMeet_fullTR D hn E,fullTR_finiteMeet⟩

theorem finite_unavoidability_fullTR {H K : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n) (E : RoleDiary K)
    (R : Set Nat) (hR : ∀ x ∈ R, IsLeaf K x) (hu : UniversalRange K R) :
    ∃ f : Nat → Nat, FiniteTR H K n 3 f ∧
      ∀ x, x < n → IsLeaf H x → f x ∈ R := by
  obtain ⟨f,hf,hr⟩ := finite_unavoidability D E R hR hu
  exact ⟨f,finiteMeet_fullTR D hn E hf,hr⟩

/-- The finite maps coloured in diaries_ramsey are precisely the
restrictions of bounded full type-respecting embeddings. -/
theorem finite_diary_maps_iff_fullTR {H K : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n) (E : RoleDiary K)
    (v : Fin n → Nat) :
    (∃ f : Nat → Nat, FiniteMeetEmbedding H K n f ∧ ∀ i : Fin n, v i = f i.val) ↔
    (∃ f : Nat → Nat, FiniteTR H K n 3 f ∧ ∀ i : Fin n, v i = f i.val) := by
  constructor
  · rintro ⟨f,hf,hv⟩
    exact ⟨f,finiteMeet_fullTR D hn E hf,hv⟩
  · rintro ⟨f,hf,hv⟩
    exact ⟨f,fullTR_finiteMeet hf,hv⟩


/-- The relative universality corollary, with literal avoidance of
every bounded target vertex after the fixed prefix. -/
theorem relative_TR_universality_avoiding (G : GenericEnumerated3Graph)
    (H : Ordered3Graph Nat) (n B : Nat) (he : SamePrefix H G.graph n) :
    ∃ f : Nat → Nat, ExactTR H G.graph n f ∧
      ∀ i, n ≤ i → B < f i := by
  obtain ⟨f,hf⟩ := generic_exactTR G H n he
  obtain ⟨g,hg,ha⟩ := fullTR_tail_avoids G n B
  refine ⟨g ∘ f,hg.comp hf,?_⟩
  intro i hi
  exact ha (f i) (hi.trans (hf.1.id_le i))

/-- Finite-source version of the every-flip absorption proposition.
Use the checked local finite completion, then countable absorption,
then the equivalence of bounded leaf-meet maps and full TR maps. -/
theorem finite_flip_absorption {H K : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n)
    (F : FlipPartitions.Flip BlockLabels.blockGraph K) :
    ∃ f : Nat → Nat, FiniteTR H K n 3 f := by
  obtain ⟨C,hC,p,hp⟩ := finite_countable_completion D
  obtain ⟨q,hq⟩ := countable_flip_absorption hC F
  exact ⟨q ∘ p,finiteMeet_fullTR D hn F.1 (finiteMeet_postcomp hp hq)⟩

end ThreeUniformDiaries.DenseMatrix
