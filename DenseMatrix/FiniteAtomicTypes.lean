import DenseMatrix.FiniteLocalSupport
import DenseMatrix.ActualLabelledCopies

/-!
# Atomic types of finite labelled leaf tuples

The predicates quantify over all relation symbols of the finite
language and all tuples of positions, including repetitions.
A same-atomic-type correspondence therefore gives exactly the
restricted tests needed for finite support reconstruction.
The resulting equality is of the entire support graph, and the
increasing leaf enumeration records the identical marking.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority SupportLanguage

namespace FiniteAtomicTypes

def SameType {m : Nat} (H K : Ordered3Graph Nat) (a b : Fin m → Nat) : Prop :=
  ∀ n (r : Rel n) (v : Fin n → Fin m),
    relation H r (a ∘ v) ↔ relation K r (b ∘ v)

def LocalAgreement (H K : Ordered3Graph Nat) (X : Finset Nat) (f : Nat → Nat) : Prop :=
  ∀ n (r : Rel n) (v : Fin n → Nat), (∀ i, v i ∈ X) →
    relation H r v ↔ relation K r (f ∘ v)

theorem local_order {H K : Ordered3Graph Nat} {X : Finset Nat} {f : Nat → Nat}
    (h : LocalAgreement H K X f) (a b : Nat) (ha : a ∈ X) (hb : b ∈ X) :
    a < b ↔ f a < f b := by
  let v : Fin 2 → Nat := fun i => if i.val = 0 then a else b
  have hv : ∀ i, v i ∈ X := by
    intro i
    by_cases hi : i.val = 0 <;> simp [v,hi,ha,hb]
  let p : Pattern 2 := .inr (.inl 0)
  let q : Pattern 2 := .inr (.inl 1)
  have he := h 2 (comparison 2 (by decide) p q) v hv
  change (True ∧ True ∧ a < b) ↔ (True ∧ True ∧ f a < f b) at he
  simpa only [true_and] using he

theorem local_valid {H K : Ordered3Graph Nat} {X : Finset Nat} {f : Nat → Nat}
    (h : LocalAgreement H K X f) (t : SupportTerm) (ht : t.leaves ⊆ X) :
    t.Valid ↔ (t.map f).Valid := by
  cases t with
  | marker i => rfl
  | leaf a => rfl
  | one a b => rfl
  | two a b c d =>
    exact and_congr (local_order h a b (ht (by simp [SupportTerm.leaves])) (ht (by simp [SupportTerm.leaves])))
      (local_order h c d (ht (by simp [SupportTerm.leaves])) (ht (by simp [SupportTerm.leaves])))

theorem local_tests {H K : Ordered3Graph Nat} {X Y : Finset Nat} {f : Nat → Nat}
    (h : LocalAgreement H K X f) (hinto : ∀ x ∈ X, f x ∈ Y)
    (honto : ∀ y ∈ Y, ∃ x ∈ X, f x = y) :
    FiniteLocalSupport.Tests H K X Y f := by
  classical
  refine ⟨honto,hinto,fun x hx y hy => local_order h x y hx hy,?_,?_⟩
  · intro s t hs ht
    let S := s.leaves ∪ t.leaves
    have hS : S ⊆ X := Finset.union_subset hs.2 ht.2
    let v : Fin S.card → Nat := fun i => finiteSupportIndex S i.val
    have hv : ∀ i, v i ∈ X := fun i => hS (finiteSupportIndex_mem S i.val i.isLt)
    have hcov (x : Nat) (hx : x ∈ S) : ∃ i : Fin S.card, v i = x := by
      obtain ⟨i,hi,he⟩ := finiteSupportIndex_surjective_on S x hx
      exact ⟨⟨i,hi⟩,he⟩
    obtain ⟨p,hp⟩ := exists_pattern v s (fun x hx => hcov x (Finset.mem_union_left _ hx))
    obtain ⟨q,hq⟩ := exists_pattern v t (fun x hx => hcov x (Finset.mem_union_right _ hx))
    have hp' := realize_map v f p
    have hq' := realize_map v f q
    rw [hp] at hp'
    rw [hq] at hq'
    have he := h S.card (comparison S.card (SupportTerm.comparison_support_card s t) p q) v hv
    change ((realize v p).Valid ∧ (realize v q).Valid ∧
      (realize v p).eval H < (realize v q).eval H) ↔
      ((realize (f ∘ v) p).Valid ∧ (realize (f ∘ v) q).Valid ∧
      (realize (f ∘ v) p).eval K < (realize (f ∘ v) q).eval K) at he
    rw [hp,hq,hp',hq'] at he
    simpa only [hs.1,ht.1,(local_valid h s hs.2).mp hs.1,
      (local_valid h t ht.2).mp ht.1,true_and] using he
  · intro s t u hs ht hu hb
    let S := (s.leaves ∪ t.leaves) ∪ u.leaves
    have hS : S ⊆ X := Finset.union_subset (Finset.union_subset hs.2 ht.2) hu.2
    let v : Fin S.card → Nat := fun i => finiteSupportIndex S i.val
    have hv : ∀ i, v i ∈ X := fun i => hS (finiteSupportIndex_mem S i.val i.isLt)
    have hcov (x : Nat) (hx : x ∈ S) : ∃ i : Fin S.card, v i = x := by
      obtain ⟨i,hi,he⟩ := finiteSupportIndex_surjective_on S x hx
      exact ⟨⟨i,hi⟩,he⟩
    obtain ⟨p,hp⟩ := exists_pattern v s
      (fun x hx => hcov x (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
    obtain ⟨q,hq⟩ := exists_pattern v t
      (fun x hx => hcov x (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    obtain ⟨r,hr⟩ := exists_pattern v u (fun x hx => hcov x (Finset.mem_union_right _ hx))
    have hp' := realize_map v f p
    have hq' := realize_map v f q
    have hr' := realize_map v f r
    rw [hp] at hp'
    rw [hq] at hq'
    rw [hr] at hr'
    have he := h S.card (incidence S.card hb p q r) v hv
    change ((realize v p).Valid ∧ (realize v q).Valid ∧ (realize v r).Valid ∧
      H.edge ((realize v p).eval H) ((realize v q).eval H) ((realize v r).eval H)) ↔
      ((realize (f ∘ v) p).Valid ∧ (realize (f ∘ v) q).Valid ∧ (realize (f ∘ v) r).Valid ∧
      K.edge ((realize (f ∘ v) p).eval K) ((realize (f ∘ v) q).eval K) ((realize (f ∘ v) r).eval K)) at he
    rw [hp,hq,hr,hp',hq',hr'] at he
    simpa only [hs.1,ht.1,hu.1,(local_valid h s hs.2).mp hs.1,
      (local_valid h t ht.2).mp ht.1,(local_valid h u hu.2).mp hu.1,true_and] using he

noncomputable def tupleMap {m : Nat} (a b : Fin m → Nat) (x : Nat) : Nat := by
  classical
  exact if h : ∃ i, a i = x then b (Classical.choose h) else 0

theorem tupleMap_apply {m : Nat} (a b : Fin m → Nat) (ha : Function.Injective a) (i : Fin m) :
    tupleMap a b (a i) = b i := by
  classical
  have h : ∃ j, a j = a i := ⟨i,rfl⟩
  unfold tupleMap
  rw [dif_pos h]
  exact congrArg b (ha (Classical.choose_spec h))

theorem sameType_local {m : Nat} {H K : Ordered3Graph Nat} {a b : Fin m → Nat}
    (ha : Function.Injective a) (h : SameType H K a b) :
    LocalAgreement H K (Finset.univ.image a) (tupleMap a b) := by
  classical
  intro n r v hv
  have hex (i : Fin n) : ∃ j, a j = v i := by
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp (hv i)
    exact ⟨j,he⟩
  let p : Fin n → Fin m := fun i => Classical.choose (hex i)
  have hp : a ∘ p = v := funext (fun i => Classical.choose_spec (hex i))
  have hq : tupleMap a b ∘ v = b ∘ p := by
    rw [← hp]
    funext i
    exact tupleMap_apply a b ha (p i)
  have he := h n r p
  rw [hp,← hq] at he
  exact he

/-- Atomic equality of labelled tuples determines their whole
unmarked diary support. The actual correspondence on leaves is
order preserving as well, so the marking is recovered. -/
theorem sameType_support {m : Nat} {H K : Ordered3Graph Nat}
    (D : RoleDiary H) (E : RoleDiary K) (a b : Fin m → Nat)
    (ha : Function.Injective a) (hla : ∀ i, IsLeaf H (a i))
    (hlb : ∀ i, IsLeaf K (b i)) (h : SameType H K a b) :
    let X := Finset.univ.image a
    let Y := Finset.univ.image b
    (finiteLeafMeetSupport H X).card = (finiteLeafMeetSupport K Y).card ∧
      finiteSupportGraph H (finiteLeafMeetSupport H X) =
        finiteSupportGraph K (finiteLeafMeetSupport K Y) := by
  classical
  let X := Finset.univ.image a
  let Y := Finset.univ.image b
  let f := tupleMap a b
  have hlocal : LocalAgreement H K X f := sameType_local ha h
  have hinto : ∀ x ∈ X, f x ∈ Y := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(tupleMap_apply a b ha i).symm⟩
  have honto : ∀ y ∈ Y, ∃ x ∈ X, f x = y := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨a i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,tupleMap_apply a b ha i⟩
  have C := local_tests hlocal hinto honto
  exact FiniteLocalSupport.support_graph_eq C D E
    (by intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact hla i)
    (by intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact hlb i)

/-- Equality of atomic types also reflects the original order
on every pair of labelled positions. -/
theorem sameType_order {m : Nat} {H K : Ordered3Graph Nat} {a b : Fin m → Nat}
    (ha : Function.Injective a) (h : SameType H K a b) (i j : Fin m) :
    a i < a j ↔ b i < b j := by
  have hl := sameType_local ha h
  have he := local_order hl (a i) (a j)
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  rw [tupleMap_apply a b ha i,tupleMap_apply a b ha j] at he
  exact he

end FiniteAtomicTypes
end ThreeUniformDiaries.DenseMatrix
