import DenseMatrix.ActualLabelledCopies

/-! The universal-range formulation is equivalent to the usual
definition with self-embeddings of the unordered leaf reduct.
Every self-embedding range is universal; every universal leaf
range contains a self-embedding range by countable unavoidability.
This does not require the ambient leaf reduct to be homogeneous.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority FiniteMarkingTorsor

abbrev Leaves (K : Ordered3Graph Nat) := {x : Nat // IsLeaf K x}

structure LeafSelfEmbedding (K : Ordered3Graph Nat) where
  toFun : Leaves K → Leaves K
  injective : Function.Injective toFun
  edge_iff : ∀ a b c : Leaves K,
    symmetricEdge K a.val b.val c.val ↔
      symmetricEdge K (toFun a).val (toFun b).val (toFun c).val

def LeafSelfEmbedding.range {K : Ordered3Graph Nat} (f : LeafSelfEmbedding K) : Set Nat :=
  Set.range (fun x => (f.toFun x).val)

theorem leaf_self_range_leaves {K : Ordered3Graph Nat} (f : LeafSelfEmbedding K) :
    ∀ x ∈ f.range, IsLeaf K x := by
  rintro x ⟨a,rfl⟩
  exact (f.toFun a).property

theorem leaf_self_range_universal {K : Ordered3Graph Nat} (f : LeafSelfEmbedding K)
    (hu : UniversalRange K {x | IsLeaf K x}) :
    UniversalRange K f.range := by
  obtain ⟨p,hp⟩ := hu
  let u : Nat → Leaves K := fun i => ⟨p i,hp i⟩
  refine ⟨⟨fun i => (f.toFun (u i)).val,?_,?_⟩,?_⟩
  · intro i j h
    exact p.inj (congrArg Subtype.val (f.injective (Subtype.ext h)))
  · intro x y z hxy hyz
    exact (p.edge_iff x y z hxy hyz).trans (f.edge_iff (u x) (u y) (u z))
  · intro i
    exact ⟨u i,rfl⟩

theorem universal_range_contains_self {K : Ordered3Graph Nat} (D : RoleDiary K)
    (R : Set Nat) (hR : ∀ x ∈ R, IsLeaf K x) (hu : UniversalRange K R) :
    ∃ f : LeafSelfEmbedding K, f.range ⊆ R := by
  obtain ⟨g,hg,hr⟩ := countable_unavoidability D D R hR hu
  let f : LeafSelfEmbedding K :=
    ⟨fun x => ⟨g x.val,hR _ (hr x.val x.property)⟩,
      fun x y h => Subtype.ext (hg.1.injective (congrArg Subtype.val h)),by
        intro a b c
        exact symmetricEdge_of_ordered_tests g a.val b.val c.val
          (fun _ _ _ _ => hg.1.lt_iff_lt)
          (fun x y z _ _ _ hxy hyz => hg.2.2.1 x y z hxy hyz)⟩
  exact ⟨f,by rintro x ⟨a,rfl⟩; exact hr a.val a.property⟩

/-- A generic cofinality lemma for the palette bound. -/
theorem bound_cofinal {X : Type*} {G H : Set X → Prop} {d : Nat}
    (h : ∀ Y : Set X, G Y → ∃ Z : Set X, H Z ∧ Z ⊆ Y)
    (hb : ExactTypeDegrees.IsBound G d) : ExactTypeDegrees.IsBound H d := by
  intro colors hc χ
  obtain ⟨Y,hY,C,hC,hχ⟩ := hb colors hc χ
  obtain ⟨Z,hZ,hZY⟩ := h Y hY
  exact ⟨Z,hZ,C,hC,fun x hx => hχ x (hZY hx)⟩

def universalGood {K : Ordered3Graph Nat} {X : Type*}
    (vertices : X → Finset Nat) (Y : Set X) : Prop :=
  ∃ R : Set Nat, (∀ x ∈ R, IsLeaf K x) ∧ UniversalRange K R ∧
    Y = {x | ∀ v ∈ vertices x, v ∈ R}

def selfGood {K : Ordered3Graph Nat} {X : Type*}
    (vertices : X → Finset Nat) (Y : Set X) : Prop :=
  ∃ f : LeafSelfEmbedding K, Y = {x | ∀ v ∈ vertices x, v ∈ f.range}

theorem universal_self_bound_iff {K : Ordered3Graph Nat} {X : Type*}
    (D : RoleDiary K) (hu : UniversalRange K {x | IsLeaf K x})
    (vertices : X → Finset Nat) (d : Nat) :
    ExactTypeDegrees.IsBound (universalGood (K := K) vertices) d ↔
      ExactTypeDegrees.IsBound (selfGood (K := K) vertices) d := by
  constructor
  · apply bound_cofinal
    intro Y hY
    obtain ⟨R,hR,huR,rfl⟩ := hY
    obtain ⟨f,hf⟩ := universal_range_contains_self D R hR huR
    exact ⟨{x | ∀ v ∈ vertices x, v ∈ f.range},⟨f,rfl⟩,fun x hx v hv => hf (hx v hv)⟩
  · apply bound_cofinal
    intro Y hY
    obtain ⟨f,rfl⟩ := hY
    exact ⟨_,⟨f.range,leaf_self_range_leaves f,leaf_self_range_universal f hu,rfl⟩,
      Set.Subset.rfl⟩

/-- Equivalences of actual copy domains transport palette bounds. -/
theorem bound_equiv {X Y : Type*} (e : X ≃ Y)
    (G : Set X → Prop) (H : Set Y → Prop)
    (h : ∀ Z, G Z ↔ H (e '' Z)) (d : Nat) :
    ExactTypeDegrees.IsBound G d ↔ ExactTypeDegrees.IsBound H d := by
  constructor
  · intro hb colors hc χ
    obtain ⟨Z,hZ,C,hC,hχ⟩ := hb colors hc (χ ∘ e)
    refine ⟨e '' Z,(h Z).mp hZ,C,hC,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hχ x hx
  · intro hb colors hc χ
    obtain ⟨Z,hZ,C,hC,hχ⟩ := hb colors hc (χ ∘ e.symm)
    let W := e ⁻¹' Z
    have he : e '' W = Z := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact hx
      · intro hy
        exact ⟨e.symm y,by simpa [W] using hy,e.apply_symm_apply y⟩
    refine ⟨W,(h W).mpr (by rw [he]; exact hZ),C,hC,?_⟩
    intro x hx
    have ht := hχ (e x) hx
    simpa [Function.comp_def] using ht

noncomputable def labelledVertices {K : Ordered3Graph Nat} {m : Nat} {A : Presentation m}
    (v : LabelledCopies K m A) : Finset Nat :=
  Finset.univ.image v.val

theorem marked_good_equiv {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (A : Presentation m) (Z : Set (MarkedCopies K m A)) :
    MarkedTypeTransfer.liftGood
      (UnmarkedDegrees.typeOf (K := K) m (copyPredicate m A))
      (markingPredicate m A) (UnmarkedDegrees.good (K := K) m (copyPredicate m A)) Z ↔
      universalGood (K := K) labelledVertices (actualMarkedEquiv D m A '' Z) := by
  classical
  let e := actualMarkedEquiv D m A
  have he (p : MarkedCopies K m A) :
      labelledVertices (e p) = p.val.1.val.val := decodeMarking_range D m A p
  constructor
  · rintro ⟨W,⟨R,hR,hu,rfl⟩,rfl⟩
    refine ⟨R,hR,hu,?_⟩
    ext v
    constructor
    · rintro ⟨p,hp,rfl⟩
      intro x hx
      rw [he p] at hx
      exact hp x hx
    · intro hv
      let p := e.symm v
      have hp : e p = v := e.apply_symm_apply v
      refine ⟨p,?_,hp⟩
      intro x hx
      apply hv
      rw [← hp,he]
      exact hx
  · rintro ⟨R,hR,hu,hZ⟩
    refine ⟨{L | ∀ x ∈ L.val.val, x ∈ R},⟨R,hR,hu,rfl⟩,?_⟩
    ext p
    constructor
    · intro hp x hx
      have hv : e p ∈ e '' Z := ⟨p,hp,rfl⟩
      rw [hZ] at hv
      exact hv x (by rw [he]; exact hx)
    · intro hp
      have hv : e p ∈ e '' Z := by
        rw [hZ]
        intro x hx
        rw [he] at hx
        exact hp x hx
      obtain ⟨q,hq,heq⟩ := hv
      exact (e.injective heq) ▸ hq

/-- The conventional labelled degree, on the actual induced
finite embeddings, in the unordered leaf reduct. -/
theorem actual_labelled_degree {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (A : Presentation m) (hu : UniversalRange K {x | IsLeaf K x}) (d : Nat) :
    ExactTypeDegrees.IsBound (selfGood (K := K) (labelledVertices (K := K) (m := m) (A := A))) d ↔
      (genuineDiaryTypes m A).card * Fintype.card (Aut A) ≤ d := by
  rw [← universal_self_bound_iff D hu (labelledVertices (K := K) (m := m) (A := A)) d]
  rw [← bound_equiv (actualMarkedEquiv D m A) _ _ (marked_good_equiv D m A) d]
  exact marked_diary_degree D m A hu d

/-- Unlabelled copies are the actual finite leaf sets satisfying
the isomorphism predicate, by actual_copyPredicate. -/
theorem actual_unlabelled_degree {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (A : Presentation m) (hu : UniversalRange K {x | IsLeaf K x}) (d : Nat) :
    ExactTypeDegrees.IsBound (selfGood (K := K)
      (fun L : UnmarkedDegrees.Copies (K := K) m (copyPredicate m A) => L.val.val)) d ↔
      (genuineDiaryTypes m A).card ≤ d := by
  rw [← universal_self_bound_iff D hu
    (fun L : UnmarkedDegrees.Copies (K := K) m (copyPredicate m A) => L.val.val) d]
  exact unmarked_diary_degree D m A hu d

end ThreeUniformDiaries.DenseMatrix
