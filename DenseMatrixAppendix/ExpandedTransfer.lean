import DenseMatrixAppendix.RelativeTR
import DenseMatrix.CountableSupportClosure
import DenseMatrix.SupportLanguage

/-!
# Countable induced expanded leaf structures

Use the actual finite support-test language. An embedding of an
induced leaf set X is a function X → Leaf K preserving and reflecting
every relation, not a total Nat function with irrelevant nonleaf
values. All colorings are on this literal domain. The already checked
countable-support and unique-lift results supply the correspondence.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority SupportLanguage
namespace ExpandedTransfer

def Domain (K : Ordered3Graph Nat) (X : Set Nat) : Set (X → Leaf K) :=
  {a | Function.Injective a ∧
    ∀ n (r : Rel n) (v : Fin n → X),
      relation K r (fun i => (v i).val) ↔ relation K r (fun i => (a (v i)).val)}

abbrev Emb (K : Ordered3Graph Nat) (X : Set Nat) := ↥(Domain K X)

/-- Pointwise product topology on actual leaf maps: finitely many
specified domain coordinates suffice. -/
def LeafOpen {K : Ordered3Graph Nat} {X : Set Nat} (A : Set (Emb K X)) : Prop :=
  ∀ a ∈ A, ∃ F : Finset X, ∀ b : Emb K X,
    (∀ x ∈ F, a.val x = b.val x) → b ∈ A

abbrev LeafSouslin {K : Ordered3Graph Nat} {X : Set Nat} (A : Set (Emb K X)) : Prop :=
  SouslinGenerated LeafOpen A

/-- Enumeration of the support restricts to a bijection onto the
original induced leaf set. -/
noncomputable def supportEquiv {K : Ordered3Graph Nat} {X : Set Nat} {f : Nat → Nat}
    (hf : StrictMono f) (hs : Set.range f = leafSupport K X)
    (hl : ∀ i, IsLeaf (K.pullback f) i ↔ f i ∈ X) :
    Leaf (K.pullback f) ≃ X := by
  refine Equiv.ofBijective (fun a : Leaf (K.pullback f) =>
    (⟨f a.val,(hl a.val).mp a.property⟩ : X)) ⟨?_,?_⟩
  · intro a b he
    exact Subtype.ext (hf.injective (congrArg Subtype.val he))
  · intro x
    have hm := CountableSupport.leaf_mem K X x.val x.property
    rw [← hs] at hm
    obtain ⟨i,hi⟩ := hm
    have hiL : IsLeaf (K.pullback f) i :=
      (hl i).mpr (by rw [hi]; exact x.property)
    exact ⟨⟨i,hiL⟩,Subtype.ext hi⟩

theorem supportEquiv_relation {K : Ordered3Graph Nat} {X : Set Nat} {f : Nat → Nat}
    (D : RoleDiary (K.pullback f)) (E : RoleDiary K)
    (hf : ExactTR (K.pullback f) K 3 f) (hs : Set.range f = leafSupport K X)
    (hl : ∀ i, IsLeaf (K.pullback f) i ↔ f i ∈ X)
    (n : Nat) (r : Rel n) (v : Fin n → Leaf (K.pullback f)) :
    relation (K.pullback f) r (fun i => (v i).val) ↔
      relation K r (fun i => (supportEquiv hf.1 hs hl (v i)).val) :=
  preserves_of_exactTR D E hf n r v

section Transfer
variable {H K : Ordered3Graph Nat} {X : Set Nat}
variable (D : RoleDiary H) (E : RoleDiary K)
variable (e : Leaf H ≃ X)
variable (he : ∀ n (r : Rel n) (v : Fin n → Leaf H),
  relation H r (fun i => (v i).val) ↔ relation K r (fun i => (e (v i)).val))

/-- Restrict an exact diary map to its leaves, reindexed by the
original domain X. -/
def restrict (a : TRDomain H K 3) : Emb K X := by
  let g : X → Leaf K := fun x => ⟨a.val (e.symm x).val,
    (leaf_role_iff a.property.embedding a.property.2.1 (e.symm x).property.1).mp
      (e.symm x).property⟩
  refine ⟨g,?_,?_⟩
  · intro x y h
    apply e.symm.injective
    apply Subtype.ext
    exact a.property.1.injective (congrArg Subtype.val h)
  · intro n r v
    let w : Fin n → Leaf H := fun i => e.symm (v i)
    have hr := he n r w
    have hv : (fun i => (e (w i)).val) = fun i => (v i).val := by
      funext i
      exact congrArg Subtype.val (e.apply_symm_apply (v i))
    rw [hv] at hr
    exact hr.symm.trans (preserves_of_exactTR D E a.property n r w)

/-- The converse is genuinely onto: use the existing exact support
lift, with an arbitrary total extension on nonleaf vertices. -/
theorem restrict_surjective : Function.Surjective (restrict D E e he) := by
  classical
  intro a
  let F : Nat → Nat := fun i =>
    if hi : IsLeaf H i then (a.val (e ⟨i,hi⟩)).val else 0
  have hval (v : Leaf H) : F v.val = (a.val (e v)).val := by
    exact dif_pos v.property
  have hF (i : Nat) (hi : IsLeaf H i) : IsLeaf K (F i) := by
    rw [hval ⟨i,hi⟩]
    exact (a.val (e ⟨i,hi⟩)).property
  have hp : Preserves F hF := by
    intro n r v
    exact (he n r v).trans (by
      simpa only [hval] using a.property.2 n r (fun i => e (v i)))
  obtain ⟨g,hg,_⟩ := preserves_lift D E F hF hp
  refine ⟨⟨g,hg.1⟩,?_⟩
  apply Subtype.ext
  funext x
  apply Subtype.ext
  change g (e.symm x).val = (a.val x).val
  rw [hg.2 _ (e.symm x).property,hval,e.apply_symm_apply]

/-- Pull back every relative pointwise-open set by the restriction
map. The finitely many leaf coordinates have a common finite bound
in the source diary enumeration. -/
theorem restrict_preimage_open (A : Set (Emb K X)) (hA : LeafOpen A) :
    FunctionOpenOn (TRDomain H K 3) ((restrict D E e he) ⁻¹' A) := by
  classical
  intro a ha
  obtain ⟨F,hF⟩ := hA (restrict D E e he a) ha
  let m := F.sup (fun x => (e.symm x).val)
  refine ⟨m+1,?_⟩
  intro b hb
  apply hF
  intro x hx
  apply Subtype.ext
  exact hb _ (Nat.lt_succ_of_le (Finset.le_sup (f := fun x => (e.symm x).val) hx))

theorem restrict_preimage_souslin (A : Set (Emb K X)) (hA : LeafSouslin A) :
    FunctionSouslinOn (TRDomain H K 3) ((restrict D E e he) ⁻¹' A) :=
  hA.preimage (restrict D E e he)
    (fun U hU => .generator (restrict_preimage_open D E e he U hU))

end Transfer

def postcompose {K : Ordered3Graph Nat} {X : Set Nat}
    (E : RoleDiary K) (g : Nat → Nat) (hg : ExactTR K K 3 g) (a : Emb K X) :
    Emb K X := by
  let f : X → Leaf K := fun x => ⟨g (a.val x).val,
    (leaf_role_iff hg.embedding hg.2.1 (a.val x).property.1).mp (a.val x).property⟩
  refine ⟨f,?_,?_⟩
  · intro x y h
    exact a.property.1 (Subtype.ext (hg.1.injective (congrArg Subtype.val h)))
  · intro n r v
    exact (a.property.2 n r v).trans (preserves_of_exactTR E E hg n r (fun i => a.val (v i)))

theorem restrict_postcompose {H K : Ordered3Graph Nat} {X : Set Nat}
    (D : RoleDiary H) (E : RoleDiary K) (e : Leaf H ≃ X)
    (he : ∀ n (r : Rel n) (v : Fin n → Leaf H),
      relation H r (fun i => (v i).val) ↔ relation K r (fun i => (e (v i)).val))
    (g : Nat → Nat) (hg : ExactTR K K 3 g) (a : TRDomain H K 3) :
    restrict D E e he ⟨g ∘ a.val,hg.comp a.property⟩ =
      postcompose E g hg (restrict D E e he a) := by
  apply Subtype.ext
  funext x
  rfl

/-- The countable expanded-structure theorem reduces to the exact
diary theorem, without any new infinite combinatorial hypothesis.
The hypothesis hR is the diary endpoint, not a restricted theorem
about finitely many leaf maps. -/
theorem expanded_of_diary {H K : Ordered3Graph Nat} {X : Set Nat}
    (D : RoleDiary H) (E : RoleDiary K) (e : Leaf H ≃ X)
    (he : ∀ n (r : Rel n) (v : Fin n → Leaf H),
      relation H r (fun i => (v i).val) ↔ relation K r (fun i => (e (v i)).val))
    (colors : Nat)
    (hR : ∀ χ : TRDomain H K 3 → Fin colors,
      (∀ k, FunctionSouslinOn (TRDomain H K 3) {a | χ a = k}) →
      ∃ g : Nat → Nat, ∃ hg : ExactTR K K 3 g, ∃ k : Fin colors,
        ∀ a : TRDomain H K 3, χ ⟨g ∘ a.val,hg.comp a.property⟩ = k)
    (χ : Emb K X → Fin colors) (hχ : ∀ k, LeafSouslin {a | χ a = k}) :
    ∃ g : Nat → Nat, ∃ hg : ExactTR K K 3 g, ∃ k : Fin colors,
      ∀ a : Emb K X, χ (postcompose E g hg a) = k := by
  let p := restrict D E e he
  let χ' := χ ∘ p
  have hχ' (k : Fin colors) : FunctionSouslinOn (TRDomain H K 3) {a | χ' a = k} :=
    restrict_preimage_souslin D E e he {a | χ a = k} (hχ k)
  obtain ⟨g,hg,k,hm⟩ := hR χ' hχ'
  refine ⟨g,hg,k,?_⟩
  intro a
  obtain ⟨b,rfl⟩ := restrict_surjective D E e he a
  have hh := hm b
  change χ (restrict D E e he ⟨g ∘ b.val,hg.comp b.property⟩) = k at hh
  rwa [restrict_postcompose] at hh

end ExpandedTransfer
end ThreeUniformDiaries.DenseMatrix.Appendix
