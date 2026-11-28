import DenseMatrix.ExactTypeDegrees

/-! The cardinality part of the optimal-arity argument.
A canonical partition with unavoidable types and the same number
of realized colours as types is a bijection on its realized
fibres. No finiteness of the copy domain is needed. -/
namespace ThreeUniformDiaries.DenseMatrix
namespace OptimalArity

theorem equal_card_canonical_fibres {X I J : Type*} [Fintype I] [Fintype J]
    (τ : X → I) (σ : X → J) (Y : Set X)
    (ht : ∀ x : X, ∃ y ∈ Y, τ y = τ x)
    (hs : ∀ x : X, ∃ y ∈ Y, σ y = σ x)
    (hc : ∀ x ∈ Y, ∀ y ∈ Y, τ x = τ y → σ x = σ y)
    (hn : (ExactTypeDegrees.realized τ).card = (ExactTypeDegrees.realized σ).card) :
    ∀ x ∈ Y, ∀ y ∈ Y, σ x = σ y → τ x = τ y := by
  classical
  let T := ↥(ExactTypeDegrees.realized τ)
  let S := ↥(ExactTypeDegrees.realized σ)
  let t : X → T := fun x => ⟨τ x,(ExactTypeDegrees.mem_realized τ _).mpr ⟨x,rfl⟩⟩
  let s : X → S := fun x => ⟨σ x,(ExactTypeDegrees.mem_realized σ _).mpr ⟨x,rfl⟩⟩
  have hrepr (u : T) : ∃ x ∈ Y, t x = u := by
    obtain ⟨v,hv⟩ := (ExactTypeDegrees.mem_realized τ u.val).mp u.property
    obtain ⟨x,hx,he⟩ := ht v
    exact ⟨x,hx,Subtype.ext (he.trans hv)⟩
  let repr : T → X := fun u => Classical.choose (hrepr u)
  have hr (u : T) : repr u ∈ Y ∧ t (repr u) = u := Classical.choose_spec (hrepr u)
  let f : T → S := fun u => s (repr u)
  have hf (x : X) (hx : x ∈ Y) : f (t x) = s x := by
    apply Subtype.ext
    exact hc _ (hr (t x)).1 _ hx (congrArg Subtype.val (hr (t x)).2)
  have hsurj : Function.Surjective f := by
    intro v
    obtain ⟨x,hx⟩ := (ExactTypeDegrees.mem_realized σ v.val).mp v.property
    obtain ⟨y,hy,he⟩ := hs x
    exact ⟨t y,(hf y hy).trans (Subtype.ext (he.trans hx))⟩
  have hcard : Fintype.card T = Fintype.card S := by
    simpa only [T,S,Fintype.card_coe] using hn
  let e : T ≃ S := Fintype.equivOfCardEq hcard
  have hinj : Function.Injective (e.symm ∘ f) :=
    Finite.injective_iff_surjective.mpr (e.symm.surjective.comp hsurj)
  intro x hx y hy he
  have he' : f (t x) = f (t y) := (hf x hx).trans ((Subtype.ext he).trans (hf y hy).symm)
  exact congrArg Subtype.val (hinj (congrArg e.symm he'))

/-- A reusable obstruction from a common canonical range.
If both colourings have the sharp unavoidable number of fibres,
equality of all smaller restriction types forces equality of
the whole type whenever the candidate colour is relationally local.
A pair of different full types with the same proper types then
contradicts the candidate expansion. This lemma is independent of
the actual finite-diary realization and simultaneous stabilization. -/
theorem canonical_locality_obstruction {X I J : Type*} [Fintype I] [Fintype J]
    (τ : X → I) (σ : X → J) (Y : Set X)
    (ht : ∀ x : X, ∃ y ∈ Y, τ y = τ x)
    (hs : ∀ x : X, ∃ y ∈ Y, σ y = σ x)
    (hc : ∀ x ∈ Y, ∀ y ∈ Y, τ x = τ y → σ x = σ y)
    (hn : (ExactTypeDegrees.realized τ).card = (ExactTypeDegrees.realized σ).card)
    (a b : X) (ha : a ∈ Y) (hb : b ∈ Y)
    (hne : τ a ≠ τ b) (he : σ a = σ b) : False :=
  hne (equal_card_canonical_fibres τ σ Y ht hs hc hn a ha b hb he)

end OptimalArity
end ThreeUniformDiaries.DenseMatrix
