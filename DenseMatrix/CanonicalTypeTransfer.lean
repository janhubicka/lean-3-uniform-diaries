import Mathlib

/-! The finite permutation step in the canonical partition.
After refining a colour by its type, homogeneity on input
types and unavoidability of output types imply homogeneity
on output types. Only the realized type range is used. -/
namespace ThreeUniformDiaries.DenseMatrix

theorem canonical_of_refined_colour {X I C : Type*} [Finite I]
    (τ : X → I) (χ : X → C) (w : X → X)
    (hc : ∀ x y, τ x = τ y → (χ (w x),τ (w x)) = (χ (w y),τ (w y)))
    (hu : ∀ y, ∃ x, τ (w x) = τ y) :
    ∀ x y, τ (w x) = τ (w y) → χ (w x) = χ (w y) := by
  classical
  let T := Set.range τ
  let t : X → T := fun x => ⟨τ x,⟨x,rfl⟩⟩
  have ht : Function.Surjective t := by
    rintro ⟨i,⟨x,hx⟩⟩
    exact ⟨x,Subtype.ext hx⟩
  let repr : T → X := fun i => Classical.choose (ht i)
  have hr (i : T) : t (repr i) = i := Classical.choose_spec (ht i)
  let u : T → T := fun i => t (w (repr i))
  have hu' (x : X) : u (t x) = t (w x) := by
    apply Subtype.ext
    exact congrArg Prod.snd (hc (repr (t x)) x (congrArg Subtype.val (hr (t x))))
  have hs : Function.Surjective u := by
    intro i
    obtain ⟨x,hx⟩ := hu (repr i)
    refine ⟨t x,?_⟩
    rw [hu']
    exact Subtype.ext (hx.trans (congrArg Subtype.val (hr i)))
  have hi : Function.Injective u := Finite.injective_iff_surjective.mpr hs
  intro x y h
  have hxy : t x = t y := hi ((hu' x).trans ((Subtype.ext h).trans (hu' y).symm))
  exact congrArg Prod.fst (hc x y (congrArg Subtype.val hxy))

end ThreeUniformDiaries.DenseMatrix
