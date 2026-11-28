import DenseMatrix.FiniteSupportShapes
import DenseMatrix.CanonicalTypeTransfer

/-! Actual finite leaf subsets, their finite support shape
and the refined colouring. The domain consists of ALL
m-element leaf sets, so the canonicalization can later be
restricted to any prescribed unordered hypergraph type. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

abbrev LeafSets (H : Ordered3Graph Nat) (m : Nat) :=
  {L : Finset Nat // L.card = m ∧ ∀ x ∈ L, IsLeaf H x}

noncomputable def leafShape (H : Ordered3Graph Nat) (m : Nat) (L : LeafSets H m) :
    BoundedShape (supportBound m) :=
  supportShape H L.val (supportBound m) (by
    exact (support_size_bound H L.val).trans (congrArg supportBound L.property.1).le)

noncomputable def LeafSets.map {H K : Ordered3Graph Nat} {m : Nat} (f : Nat → Nat)
    (hf : Function.Injective f) (hl : ∀ x, IsLeaf H x → IsLeaf K (f x))
    (L : LeafSets H m) : LeafSets K m := by
  classical
  refine ⟨L.val.image f,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hf]
    exact L.property.1
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact hl y (L.property.2 y hy)

theorem leafShape_eq_of_support {H K : Ordered3Graph Nat} {m : Nat}
    (L : LeafSets H m) (M : LeafSets K m)
    (hc : (finiteLeafMeetSupport H L.val).card = (finiteLeafMeetSupport K M.val).card)
    (he : finiteSupportGraph H (finiteLeafMeetSupport H L.val) =
      finiteSupportGraph K (finiteLeafMeetSupport K M.val)) :
    leafShape H m L = leafShape K m M := by
  unfold leafShape supportShape
  exact Prod.ext (Fin.ext hc) (congrArg (fun G => shapeCode G (supportBound m)) he)

theorem leafShape_invariant {H K : Ordered3Graph Nat} {m : Nat} {f : Nat → Nat}
    (hf : ExactTR H K 3 f) (L : LeafSets H m)
    (hl : ∀ x, IsLeaf H x → IsLeaf K (f x)) :
    leafShape H m L = leafShape K m (LeafSets.map f hf.1.injective hl L) := by
  obtain ⟨hc,he⟩ := supportShape_image hf L.val
  exact leafShape_eq_of_support L _ hc he

/-- Pull back a finite subset of a leaf range. This avoids
choosing or assuming any global inverse on the ambient graph. -/
theorem finite_preimage_in_leaves (H : Ordered3Graph Nat) (f : Nat → Nat)
    (L : Finset Nat) (hL : ∀ x ∈ L, ∃ y, IsLeaf H y ∧ f y = x) :
    ∃ M : Finset Nat, M.image f = L ∧ ∀ y ∈ M, IsLeaf H y := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert x L hx ih =>
    obtain ⟨y,hy,hfy⟩ := hL x (Finset.mem_insert_self _ _)
    obtain ⟨M,hM,hML⟩ := ih (fun z hz => hL z (Finset.mem_insert_of_mem hz))
    refine ⟨insert y M,?_,?_⟩
    · rw [Finset.image_insert,hfy,hM]
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hy
      · exact hML z hz

theorem leafSet_preimage {H K : Ordered3Graph Nat} {m : Nat} (f : Nat → Nat)
    (hf : Function.Injective f) (hl : ∀ x, IsLeaf H x → IsLeaf K (f x))
    (L : LeafSets K m) (hL : ∀ x ∈ L.val, ∃ y, IsLeaf H y ∧ f y = x) :
    ∃ M : LeafSets H m, LeafSets.map f hf hl M = L := by
  obtain ⟨M,hM,hML⟩ := finite_preimage_in_leaves H f L.val hL
  have hc : M.card = m := by
    rw [← Finset.card_image_of_injective M hf,hM]
    exact L.property.1
  exact ⟨⟨M,hc,hML⟩,Subtype.ext hM⟩

/-- Each realized support type occurs in every universal leaf
range, by the new finite unavoidability theorem. -/
theorem leafShape_unavoidable {H : Ordered3Graph Nat} (D : RoleDiary H)
    (m : Nat) (L : LeafSets H m) (R : Set Nat)
    (hR : ∀ x ∈ R, IsLeaf H x) (hu : UniversalRange H R) :
    ∃ M : LeafSets H m, (∀ x ∈ M.val, x ∈ R) ∧
      leafShape H m M = leafShape H m L := by
  classical
  let S := finiteLeafMeetSupport H L.val
  let G := finiteSupportGraph H S
  let A := frameLeaves G S.card
  have hA : A.image (finiteSupportIndexTotal S) = L.val :=
    frameLeaves_image_support D L.val L.property.2
  have hcard : A.card = m := by
    rw [← Finset.card_image_of_injective A (finiteSupportIndexTotal_strictMono S).injective,hA]
    exact L.property.1
  have hS : 3 ≤ S.card := (finiteLeafMeetSupport_reindex_markers H L.val).1
  have hD : FiniteRoleDiaryBlock G S.card :=
    finiteLeafMeetSupport_is_finiteDiary D L.property.2
  obtain ⟨f,hf,hfr⟩ := finite_unavoidability hD D R hR hu
  have hM (x : Nat) (hx : x ∈ A.image f) : x ∈ R := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have hy' := (mem_frameLeaves G S.card y).mp hy
    exact hfr y hy'.2.1 hy'.2.2
  let M : LeafSets H m := ⟨A.image f,by rw [Finset.card_image_of_injective _ hf.strictMono.injective,hcard],
    fun x hx => hR x (hM x hx)⟩
  obtain ⟨hc,he⟩ := finite_support_recovers_source hD hS hf
  exact ⟨M,hM,leafShape_eq_of_support M L hc he⟩

/-- The target universal leaf range contains an increasing
ordinary copy of the generic graph. This uses only the
ordering part of the already proved stabilization. -/
theorem ordered_generic_leaf_range {K : Ordered3Graph Nat}
    (R : Set Nat) (hR : ∀ x ∈ R, IsLeaf K x) (hu : UniversalRange K R) :
    ∃ F : markerGeneric.graph.Embedding K, ∀ i, F i ∈ R := by
  obtain ⟨F,hF⟩ := hu
  obtain ⟨g,hg,hm,_⟩ := TypeStabilization.exists_stabilised markerGeneric K F.toFun 0 F.inj
  let p := unordered_composite_ordered F hg.embedding
    (ExactTR.identity markerGeneric.graph 0).embedding hm
  exact ⟨p,fun i => hF (g i)⟩

/-- Lift any increasing leaf-valued graph map to its
corresponding universal leaf range. -/
theorem ordered_image_universal {K : Ordered3Graph Nat} (f : K.Embedding K)
    (hl : ∀ x, IsLeaf K x → IsLeaf K (f x))
    (hu : UniversalRange K {x | IsLeaf K x}) :
    UniversalRange K (f.toFun '' {x | IsLeaf K x}) := by
  obtain ⟨F,hF⟩ := ordered_generic_leaf_range {x | IsLeaf K x}
    (fun _ h => h) hu
  let g : markerGeneric.graph.Embedding K :=
    ⟨fun x => f (F x),f.strictMono.comp F.strictMono,by
      intro a b c hab hbc
      exact (F.edge_iff hab hbc).trans (f.edge_iff (F.strictMono hab) (F.strictMono hbc))⟩
  exact ⟨ordered_unordered g,fun i => ⟨F i,hF i,rfl⟩⟩

end ThreeUniformDiaries.DenseMatrix
