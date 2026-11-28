import DenseMatrix.MarkedAtomicClassification

/-!
# The finite relational big Ramsey structure

The expansion pulled back to Fin m is its atomic Boolean table.
The table includes every repeated-position substitution and all
nullary symbols. Its finite set of coordinates follows from the
arity-eight language. Equality of tables is equality of marked
diary codes, so the exact canonical and unavoidable type
partitions transfer to the ordinary labelled copies.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority SupportLanguage FiniteAtomicTypes FiniteMarkingTorsor

namespace BigRamseyStructure

abbrev AtomicIndex (m : Nat) := Σ n : Fin 9, Rel n.val × (Fin n.val → Fin m)
abbrev Diagram (m : Nat) := AtomicIndex m → Bool

noncomputable instance atomicIndexFintype (m : Nat) : Fintype (AtomicIndex m) := by
  classical
  change Fintype (Σ n : Fin 9, Rel n.val × (Fin n.val → Fin m))
  letI : ∀ n : Fin 9, Fintype (Rel n.val × (Fin n.val → Fin m)) := fun n => by infer_instance
  infer_instance

noncomputable instance diagramFintype (m : Nat) : Fintype (Diagram m) := by
  classical
  change Fintype (AtomicIndex m → Bool)
  infer_instance

noncomputable def diagram {m : Nat} (H : Ordered3Graph Nat) (a : Fin m → Nat) :
    Diagram m := by
  classical
  exact fun i => decide (relation H i.2.1 (a ∘ i.2.2))

theorem diagram_eq_iff {m : Nat} (H K : Ordered3Graph Nat) (a b : Fin m → Nat) :
    diagram H a = diagram K b ↔ SameType H K a b := by
  classical
  constructor
  · intro he n r v
    have hn := relation_arity n r
    let i : AtomicIndex m := ⟨⟨n,by omega⟩,(r,v)⟩
    have h := congrFun he i
    change decide (relation H r (a ∘ v)) = decide (relation K r (b ∘ v)) at h
    exact (by
      have hh := (FlipPartitions.bool_eq_iff _ _).mp h
      simpa only [decide_eq_true_eq] using hh)
  · intro he
    funext i
    have h := he i.1.val i.2.1 i.2.2
    exact (FlipPartitions.bool_eq_iff _ _).mpr (by simpa only [diagram,decide_eq_true_eq] using h)

noncomputable def typeOf {K : Ordered3Graph Nat} {m : Nat} {A : Presentation m}
    (v : LabelledCopies K m A) : Diagram m := diagram K v.val

theorem marked_fibres {K : Ordered3Graph Nat} (D : RoleDiary K) (m : Nat) (A : Presentation m)
    (p q : MarkedCopies K m A) :
    MarkedAtomicClassification.markedCode m A p = MarkedAtomicClassification.markedCode m A q ↔
      typeOf (actualMarkedEquiv D m A p) = typeOf (actualMarkedEquiv D m A q) :=
  (MarkedAtomicClassification.sameType_iff_code D m A p q).symm.trans
    (diagram_eq_iff K K (decodeMarking D m A p).val (decodeMarking D m A q).val).symm

theorem image_preimage_equiv {X Y : Type*} (e : X ≃ Y) (Z : Set Y) :
    e '' (e ⁻¹' Z) = Z := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hy
    exact ⟨e.symm y,by simpa using hy,e.apply_symm_apply y⟩

theorem transfer_canonical {X Y I J : Type*}
    (e : X ≃ Y) (τ : X → I) (σ : Y → J)
    (G : Set X → Prop) (H : Set Y → Prop)
    (hg : ∀ Z, G Z ↔ H (e '' Z))
    (hf : ∀ x y, τ x = τ y ↔ σ (e x) = σ (e y))
    (hc : ExactTypeDegrees.Canonical τ G) :
    ExactTypeDegrees.Canonical σ H := by
  intro colors hcolors χ
  obtain ⟨Z,hZ,hh⟩ := hc colors hcolors (χ ∘ e)
  refine ⟨e '' Z,(hg Z).mp hZ,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  exact hh x hx y hy ((hf x y).mpr he)

theorem transfer_unavoidable {X Y I J : Type*}
    (e : X ≃ Y) (τ : X → I) (σ : Y → J)
    (G : Set X → Prop) (H : Set Y → Prop)
    (hg : ∀ Z, G Z ↔ H (e '' Z))
    (hf : ∀ x y, τ x = τ y ↔ σ (e x) = σ (e y))
    (hu : ExactTypeDegrees.Unavoidable τ G) :
    ExactTypeDegrees.Unavoidable σ H := by
  intro Z hZ y
  let W := e ⁻¹' Z
  have hW : G W := (hg W).mpr (by rw [image_preimage_equiv]; exact hZ)
  obtain ⟨x,hx,he⟩ := hu W hW (e.symm y)
  exact ⟨e x,hx,by simpa only [Equiv.apply_symm_apply] using (hf x (e.symm y)).mp he⟩

theorem atomic_canonical {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (A : Presentation m) (hu : UniversalRange K {x | IsLeaf K x}) :
    ExactTypeDegrees.Canonical (typeOf (K := K) (m := m) (A := A))
      (universalGood (K := K) (labelledVertices (K := K) (m := m) (A := A))) := by
  let τ := UnmarkedDegrees.typeOf (K := K) m (copyPredicate m A)
  let P := markingPredicate m A
  let G := UnmarkedDegrees.good (K := K) m (copyPredicate m A)
  have hc := MarkedTypeTransfer.canonical τ P G
    (UnmarkedDegrees.canonical m (copyPredicate m A) D hu)
  exact transfer_canonical (actualMarkedEquiv D m A) (MarkedTypeTransfer.typeOf τ P) typeOf
    (MarkedTypeTransfer.liftGood τ P G) (universalGood (K := K) labelledVertices)
    (marked_good_equiv D m A) (marked_fibres D m A) hc

theorem atomic_unavoidable {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (A : Presentation m) :
    ExactTypeDegrees.Unavoidable (typeOf (K := K) (m := m) (A := A))
      (universalGood (K := K) (labelledVertices (K := K) (m := m) (A := A))) := by
  let τ := UnmarkedDegrees.typeOf (K := K) m (copyPredicate m A)
  let P := markingPredicate m A
  let G := UnmarkedDegrees.good (K := K) m (copyPredicate m A)
  have hu := MarkedTypeTransfer.unavoidable τ P G
    (UnmarkedDegrees.unavoidable m (copyPredicate m A) D)
  exact transfer_unavoidable (actualMarkedEquiv D m A) (MarkedTypeTransfer.typeOf τ P) typeOf
    (MarkedTypeTransfer.liftGood τ P G) (universalGood (K := K) labelledVertices)
    (marked_good_equiv D m A) (marked_fibres D m A) hu

theorem atomic_self_unavoidable {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (A : Presentation m) (hu : UniversalRange K {x | IsLeaf K x}) :
    ExactTypeDegrees.Unavoidable (typeOf (K := K) (m := m) (A := A))
      (selfGood (K := K) (labelledVertices (K := K) (m := m) (A := A))) := by
  intro Z hZ x
  obtain ⟨f,rfl⟩ := hZ
  exact atomic_unavoidable D m A _ ⟨f.range,leaf_self_range_leaves f,
    leaf_self_range_universal f hu,rfl⟩ x

/-- There are exactly as many realized atomic expansions as
the actual labelled big Ramsey degree, and each is unavoidable
under an arbitrary unordered self-embedding of the reduct. -/
theorem bigRamsey {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (A : Presentation m) (hu : UniversalRange K {x | IsLeaf K x}) :
    (ExactTypeDegrees.realized (typeOf (K := K) (m := m) (A := A))).card =
      (genuineDiaryTypes m A).card * Fintype.card (Aut A) ∧
    ExactTypeDegrees.Unavoidable (typeOf (K := K) (m := m) (A := A))
      (selfGood (K := K) (labelledVertices (K := K) (m := m) (A := A))) := by
  let τ := typeOf (K := K) (m := m) (A := A)
  let V := labelledVertices (K := K) (m := m) (A := A)
  let G := universalGood (K := K) V
  let H := selfGood (K := K) V
  let d := (ExactTypeDegrees.realized τ).card
  let t := (genuineDiaryTypes m A).card * Fintype.card (Aut A)
  have h1 (n : Nat) : ExactTypeDegrees.IsBound G n ↔ d ≤ n :=
    ExactTypeDegrees.exact_degree_iff τ G (atomic_canonical D m A hu) (atomic_unavoidable D m A) n
  have h2 (n : Nat) : ExactTypeDegrees.IsBound G n ↔ t ≤ n :=
    (universal_self_bound_iff D hu V n).trans (actual_labelled_degree D m A hu n)
  have hd : d ≤ t := (h1 t).mp ((h2 t).mpr (le_refl _))
  have ht : t ≤ d := (h2 d).mp ((h1 d).mpr (le_refl _))
  exact ⟨le_antisymm hd ht,atomic_self_unavoidable D m A hu⟩

/-- The actual expansion type count is the least palette bound
in the usual definition of the labelled big Ramsey degree. -/
theorem expansion_count_exact {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (A : Presentation m) (hu : UniversalRange K {x | IsLeaf K x}) (d : Nat) :
    ExactTypeDegrees.IsBound (selfGood (K := K)
      (labelledVertices (K := K) (m := m) (A := A))) d ↔
      (ExactTypeDegrees.realized (typeOf (K := K) (m := m) (A := A))).card ≤ d := by
  rw [(bigRamsey D m A hu).1]
  exact actual_labelled_degree D m A hu d

noncomputable def postcompose {K : Ordered3Graph Nat}
    {m : Nat} {A : Presentation m} (g : Nat → Nat) (hg : ExactTR K K 3 g)
    (v : LabelledCopies K m A) : LabelledCopies K m A := by
  classical
  refine ⟨g ∘ v.val,hg.1.injective.comp v.property.1,?_,?_⟩
  · intro i
    exact (leaf_role_iff hg.embedding hg.2.1 (v.property.2.1 i).1).mp (v.property.2.1 i)
  · intro i j k
    have he := SupportLanguage.exactTR_symmetric hg (v.val i) (v.val j) (v.val k)
    exact (v.property.2.2 i j k).trans ((FlipPartitions.bool_eq_iff _ _).mpr
      (by simpa only [decide_eq_true_eq,Function.comp_apply] using he))

theorem postcompose_type {K : Ordered3Graph Nat} (D : RoleDiary K)
    {m : Nat} {A : Presentation m} (g : Nat → Nat) (hg : ExactTR K K 3 g)
    (v : LabelledCopies K m A) :
    typeOf (postcompose g hg v) = typeOf v := by
  apply (diagram_eq_iff K K _ _).mpr
  intro n r u
  let a : Fin n → SupportLanguage.Leaf K := fun i => ⟨v.val (u i),v.property.2.1 (u i)⟩
  exact (SupportLanguage.preserves_of_exactTR D D hg n r a).symm

theorem postcompose_in_range {K : Ordered3Graph Nat}
    {m : Nat} {A : Presentation m} (g : Nat → Nat) (hg : ExactTR K K 3 g)
    (R : Set Nat) (hr : ∀ x, IsLeaf K x → g x ∈ R) (v : LabelledCopies K m A) :
    ∀ x ∈ labelledVertices (postcompose g hg v), x ∈ R := by
  classical
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact hr (v.val i) (v.property.2.1 i)

/-- Every fixed realized finite atomic expansion is Ramsey.
The witness is a full diary self-embedding, hence an embedding
of the actual finite relational language by toModelEmbedding. -/
theorem expanded_ramsey {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (A : Presentation m) (hu : UniversalRange K {x | IsLeaf K x})
    (t : Diagram m) (colors : Nat) (hc : 0 < colors)
    (χ : {v : LabelledCopies K m A // typeOf v = t} → Fin colors) :
    ∃ g : Nat → Nat, ∃ hg : ExactTR K K 3 g,
      ∀ v w : {v : LabelledCopies K m A // typeOf v = t},
        χ ⟨postcompose g hg v.val,(postcompose_type D g hg v.val).trans v.property⟩ =
        χ ⟨postcompose g hg w.val,(postcompose_type D g hg w.val).trans w.property⟩ := by
  classical
  let c : LabelledCopies K m A → Fin colors :=
    fun v => if h : typeOf v = t then χ ⟨v,h⟩ else ⟨0,hc⟩
  obtain ⟨Y,hY,hmono⟩ := atomic_canonical D m A hu colors hc c
  obtain ⟨R,hR,huR,rfl⟩ := hY
  obtain ⟨g,hg,hr⟩ := countable_unavoidability D D R hR huR
  refine ⟨g,hg,?_⟩
  intro v w
  have hv := (postcompose_type D g hg v.val).trans v.property
  have hw := (postcompose_type D g hg w.val).trans w.property
  have h := hmono _ (postcompose_in_range g hg R hr v.val)
    _ (postcompose_in_range g hg R hr w.val) (hv.trans hw.symm)
  unfold c at h
  rw [dif_pos hv,dif_pos hw] at h
  exact h

end BigRamseyStructure
end ThreeUniformDiaries.DenseMatrix
