import DenseMatrix.OptimalArityRealization
import DenseMatrix.OptimalArityPalette

/-! Simultaneous canonisation and the final arity obstruction.
The candidate expansion can have infinitely many relation symbols:
only its realized types on each finite edgeless structure must be finite. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority FiniteMarkingTorsor BigRamseyStructure
namespace OptimalArity

noncomputable def exactLeafSelf {K : Ordered3Graph Nat} {g : Nat → Nat}
    (hg : ExactTR K K 3 g) : LeafSelfEmbedding K :=
  ⟨fun x => ⟨g x.val,((exactTR_roles hg x.val x.property.1).1).mp x.property⟩,
    fun x y h => Subtype.ext (hg.1.injective (congrArg Subtype.val h)),
    fun a b c => SupportLanguage.exactTR_symmetric hg a.val b.val c.val⟩

theorem postcompose_range_eq {K : Ordered3Graph Nat} {g : Nat → Nat}
    (hg : ExactTR K K 3 g) (m : Nat) :
    Set.range (postcompose (A := emptyPresentation m) g hg) =
      {a | ∀ x ∈ labelledVertices a, x ∈ (exactLeafSelf hg).range} := by
  classical
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    exact postcompose_in_range g hg (exactLeafSelf hg).range
      (fun x hx => ⟨(⟨x,hx⟩ : Leaves K),rfl⟩) b
  · intro ha
    have hex (i : Fin m) : ∃ x : Leaves K, g x.val = a.val i :=
      ha (a.val i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    let pre : Fin m → Leaves K := fun i => Classical.choose (hex i)
    let v : Fin m → Nat := fun i => (pre i).val
    have hv (i : Fin m) : g (v i) = a.val i := Classical.choose_spec (hex i)
    have hi : Function.Injective v := by
      intro i j h
      apply a.property.1
      rw [← hv i,← hv j,h]
    have hl (i : Fin m) : IsLeaf K (v i) := (pre i).property
    have hed (i j k : Fin m) :
        emptyPresentation m i j k = @decide (symmetricEdge K (v i) (v j) (v k)) (Classical.propDecidable _) := by
      have he := SupportLanguage.exactTR_symmetric hg (v i) (v j) (v k)
      rw [hv i,hv j,hv k] at he
      have h := a.property.2.2 i j k
      have hn : ¬ symmetricEdge K (a.val i) (a.val j) (a.val k) := by
        intro hp
        simp [emptyPresentation,hp] at h
      have hvn : ¬ symmetricEdge K (v i) (v j) (v k) := fun hp => hn (he.mp hp)
      simp [emptyPresentation,hvn]
    let b : EmptyCopies K m := ⟨v,hi,hl,hed⟩
    exact ⟨b,Subtype.ext (funext hv)⟩

theorem canonical_step {K : Ordered3Graph Nat} (D : RoleDiary K)
    (hu : UniversalRange K {x | IsLeaf K x}) (m : Nat)
    {C : Type*} [Fintype C] (σ : EmptyCopies K m → C)
    (g : Nat → Nat) (hg : ExactTR K K 3 g) :
    ∃ h : Nat → Nat, ∃ hh : ExactTR K K 3 h,
      ∀ a b : EmptyCopies K m, typeOf a = typeOf b →
        σ (postcompose g hg (postcompose h hh a)) =
          σ (postcompose g hg (postcompose h hh b)) := by
  classical
  let enc : C → Fin (Fintype.card C+1) := fun x =>
    ⟨(Fintype.equivFin C x).val,by have h := (Fintype.equivFin C x).isLt; omega⟩
  have henc : Function.Injective enc := by
    intro x y he
    apply (Fintype.equivFin C).injective
    exact Fin.ext (congrArg (fun z : Fin (Fintype.card C+1) => z.val) he)
  let χ : EmptyCopies K m → Fin (Fintype.card C+1) :=
    fun a => enc (σ (postcompose g hg a))
  obtain ⟨Y,hY,hmono⟩ := atomic_canonical D m (emptyPresentation m) hu _ (by omega) χ
  obtain ⟨R,hR,huR,rfl⟩ := hY
  obtain ⟨h,hh,hr⟩ := countable_unavoidability D D R hR huR
  refine ⟨h,hh,?_⟩
  intro a b he
  apply henc
  exact hmono (postcompose h hh a) (postcompose_in_range h hh R hr a)
    (postcompose h hh b) (postcompose_in_range h hh R hr b)
    ((postcompose_type D h hh a).trans (he.trans (postcompose_type D h hh b).symm))

theorem simultaneous_canonical {K : Ordered3Graph Nat} (D : RoleDiary K)
    (hu : UniversalRange K {x | IsLeaf K x})
    (C : Nat → Type*) [∀ m, Fintype (C m)]
    (σ : ∀ m, EmptyCopies K m → C m) (N : Nat) :
    ∃ g : Nat → Nat, ∃ hg : ExactTR K K 3 g,
      ∀ m < N, ∀ a b : EmptyCopies K m, typeOf a = typeOf b →
        σ m (postcompose g hg a) = σ m (postcompose g hg b) := by
  induction N with
  | zero =>
    refine ⟨id,ExactTR.identity K 3,?_⟩
    intro m hm
    omega
  | succ N ih =>
    obtain ⟨g,hg,hprev⟩ := ih
    obtain ⟨h,hh,hnew⟩ := canonical_step D hu N (σ N) g hg
    refine ⟨g ∘ h,hg.comp hh,?_⟩
    intro m hm a b he
    by_cases hlt : m < N
    · have he' := (postcompose_type D h hh a).trans (he.trans (postcompose_type D h hh b).symm)
      exact hprev m hlt (postcompose h hh a) (postcompose h hh b) he'
    · have heq : m = N := by omega
      subst m
      exact hnew a b he

/-- Abstract candidate expansion types with relational locality cannot
have the sharp unavoidable palette on all finite independent sets.
The statement concerns genuine copy domains and exact diary maps. -/
theorem no_local_sharp_palette {K : Ordered3Graph Nat} (D : RoleDiary K)
    (hu : UniversalRange K {x | IsLeaf K x})
    (C : Nat → Type*) [∀ m, Fintype (C m)]
    (σ : ∀ m, EmptyCopies K m → C m)
    (hcard : ∀ m, (ExactTypeDegrees.realized
      (typeOf (K := K) (A := emptyPresentation m))).card =
        (ExactTypeDegrees.realized (σ m)).card)
    (hunav : ∀ m, ExactTypeDegrees.Unavoidable (σ m)
      (selfGood (K := K) (labelledVertices (A := emptyPresentation m))))
    (hlocal : ∀ a b : EmptyCopies K 8,
      (∀ n ≤ 7, ∀ u : Fin n → Fin 8, ∀ hi : Function.Injective u,
        σ n (restrict a u hi) = σ n (restrict b u hi)) → σ 8 a = σ 8 b) :
    False := by
  classical
  obtain ⟨g,hg,hcanon⟩ := simultaneous_canonical D hu C σ 9
  let Y (m : Nat) : Set (EmptyCopies K m) := Set.range (postcompose g hg)
  let e := exactLeafSelf hg
  have hY (m : Nat) : Y m = {a | ∀ x ∈ labelledVertices a, x ∈ e.range} :=
    postcompose_range_eq hg m
  have hgood (m : Nat) : selfGood (K := K)
      (labelledVertices (A := emptyPresentation m)) (Y m) := ⟨e,hY m⟩
  have hc (m : Nat) (hm : m < 9) :
      ∀ a ∈ Y m, ∀ b ∈ Y m, typeOf a = typeOf b → σ m a = σ m b := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ he
    exact hcanon m hm a b ((postcompose_type D g hg a).symm.trans
      (he.trans (postcompose_type D g hg b)))
  obtain ⟨a,b,ha,hb,hne,hproper⟩ :=
    actual_witness_pair D e.range (leaf_self_range_leaves e) (leaf_self_range_universal e hu)
  have haY : a ∈ Y 8 := by rw [hY]; exact ha
  have hbY : b ∈ Y 8 := by rw [hY]; exact hb
  have hsame : σ 8 a = σ 8 b := by
    apply hlocal a b
    intro n hn u hi
    have hin (z : EmptyCopies K 8) (hz : ∀ x ∈ labelledVertices z, x ∈ e.range) :
        restrict z u hi ∈ Y n := by
      rw [hY]
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact hz (z.val (u i)) (Finset.mem_image.mpr ⟨u i,Finset.mem_univ _,rfl⟩)
    exact hc n (by omega) _ (hin a ha) _ (hin b hb) (hproper n hn u hi)
  exact canonical_locality_obstruction
    (typeOf (K := K) (A := emptyPresentation 8)) (σ 8) (Y 8)
    (atomic_self_unavoidable D 8 (emptyPresentation 8) hu _ (hgood 8))
    (hunav 8 _ (hgood 8)) (hc 8 (by decide)) (hcard 8) a b haY hbY hne hsame

end OptimalArity
end ThreeUniformDiaries.DenseMatrix
