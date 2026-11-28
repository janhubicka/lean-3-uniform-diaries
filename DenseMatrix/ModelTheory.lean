import ThreeUniformDiaries.AuxTypes
import Mathlib.ModelTheory.Basic

/-!
# First-order relational interface

Ordered3Graph stores only increasing ternary tests. Interpret the order
symbol and an increasing ternary relation in a function-free language.
This is for standard induced embeddings, finite substructures and the
eventual marked-diary expansion, not for complete first-order types.
-/

namespace ThreeUniformDiaries.DenseMatrix

inductive OrderedRel : Nat → Type
  | lt : OrderedRel 2
  | edge : OrderedRel 3

def orderedLanguage : FirstOrder.Language where
  Functions := fun _ => Empty
  Relations := OrderedRel

def orderedModel {α : Type*} [LinearOrder α] (H : Ordered3Graph α) :
    orderedLanguage.Structure α where
  funMap := fun {_} r _ => Empty.elim r
  RelMap := fun {_} r =>
    match r with
    | .lt => fun x => x 0 < x 1
    | .edge => fun x => x 0 < x 1 ∧ x 1 < x 2 ∧ H.edge (x 0) (x 1) (x 2)

/-- An old ordered induced embedding is a Mathlib first-order
embedding in the relational language. The order guards ensure that
arbitrary non-increasing triples in the old predicate are irrelevant. -/
def toModelEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    {H : Ordered3Graph α} {K : Ordered3Graph β} (f : H.Embedding K) :
    @FirstOrder.Language.Embedding orderedLanguage α β (orderedModel H) (orderedModel K) := by
  letI : orderedLanguage.Structure α := orderedModel H
  letI : orderedLanguage.Structure β := orderedModel K
  refine {
    toFun := f.toFun
    inj' := f.strictMono.injective
    map_fun' := ?_
    map_rel' := ?_ }
  · intro n r
    exact Empty.elim r
  · intro n r x
    cases r with
    | lt =>
      change f (x 0) < f (x 1) ↔ x 0 < x 1
      exact f.strictMono.lt_iff_lt
    | edge =>
      change (f (x 0) < f (x 1) ∧ f (x 1) < f (x 2) ∧
        K.edge (f (x 0)) (f (x 1)) (f (x 2))) ↔
        (x 0 < x 1 ∧ x 1 < x 2 ∧ H.edge (x 0) (x 1) (x 2))
      constructor
      · rintro ⟨ha, hb, he⟩
        have ha' : x 0 < x 1 := f.strictMono.lt_iff_lt.mp ha
        have hb' : x 1 < x 2 := f.strictMono.lt_iff_lt.mp hb
        exact ⟨ha', hb', (f.edge_iff ha' hb').mpr he⟩
      · rintro ⟨ha, hb, he⟩
        exact ⟨f.strictMono ha, f.strictMono hb, (f.edge_iff ha hb).mp he⟩

end ThreeUniformDiaries.DenseMatrix
