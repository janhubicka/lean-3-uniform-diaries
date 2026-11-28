import Mathlib

/-! The abstract final counting step for a genuine finite
canonical partition. A family of copies may be empty.
The lower-bound colouring uses exactly the realized type
range, not a padded ambient code universe. -/
namespace ThreeUniformDiaries.DenseMatrix

namespace ExactTypeDegrees

variable {X I : Type*} [Fintype I]

noncomputable def realized (τ : X → I) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ∃ x, τ x = i)

theorem mem_realized (τ : X → I) (i : I) :
    i ∈ realized τ ↔ ∃ x, τ x = i := by
  classical
  simp [realized]

def IsBound (good : Set X → Prop) (d : Nat) : Prop :=
  ∀ colors : Nat, 0 < colors → ∀ χ : X → Fin colors,
    ∃ Y : Set X, good Y ∧ ∃ C : Finset (Fin colors),
      C.card ≤ d ∧ ∀ x ∈ Y, χ x ∈ C

def Canonical (τ : X → I) (good : Set X → Prop) : Prop :=
  ∀ colors : Nat, 0 < colors → ∀ χ : X → Fin colors,
    ∃ Y : Set X, good Y ∧
      ∀ x ∈ Y, ∀ y ∈ Y, τ x = τ y → χ x = χ y

def Unavoidable (τ : X → I) (good : Set X → Prop) : Prop :=
  ∀ Y : Set X, good Y → ∀ x : X, ∃ y ∈ Y, τ y = τ x

/-- The upper bound uses only types occurring in the entire
copy domain. Choose a representative in the homogeneous
range whenever there is one. -/
theorem upper (τ : X → I) (good : Set X → Prop)
    (hc : Canonical τ good) (d : Nat) (hd : (realized τ).card ≤ d) :
    IsBound good d := by
  classical
  intro colors hcolors χ
  obtain ⟨Y,hY,hh⟩ := hc colors hcolors χ
  let c : I → Fin colors := fun i =>
    if h : ∃ x ∈ Y, τ x = i then χ (Classical.choose h) else ⟨0,hcolors⟩
  refine ⟨Y,hY,(realized τ).image c,Finset.card_image_le.trans hd,?_⟩
  intro x hx
  have hr : τ x ∈ realized τ := (mem_realized τ _).mpr ⟨x,rfl⟩
  have he : ∃ y ∈ Y, τ y = τ x := ⟨x,hx,rfl⟩
  have hspec := Classical.choose_spec he
  have hcolor : c (τ x) = χ x := by
    unfold c
    rw [dif_pos he]
    exact hh _ hspec.1 x hx hspec.2
  exact Finset.mem_image.mpr ⟨τ x,hr,hcolor⟩

/-- The lower bound colours by the actual finite range of
types. The empty-domain case is included by the initial
cardinality inequality. -/
theorem lower (τ : X → I) (good : Set X → Prop)
    (hu : Unavoidable τ good) (d : Nat) (hd : IsBound good d) :
    (realized τ).card ≤ d := by
  classical
  by_contra hn
  have hp : 0 < (realized τ).card := by omega
  let T := ↥(realized τ)
  let e := Fintype.equivFin T
  have hcard : Fintype.card T = (realized τ).card := by simp [T]
  let χ : X → Fin (Fintype.card T) := fun x =>
    e ⟨τ x,(mem_realized τ _).mpr ⟨x,rfl⟩⟩
  obtain ⟨Y,hY,C,hC,hall⟩ := hd (Fintype.card T) (by omega) χ
  have hc : C = Finset.univ := by
    ext i
    refine ⟨fun _ => Finset.mem_univ _,fun _ => ?_⟩
    let t := e.symm i
    obtain ⟨x,hx⟩ := (mem_realized τ t.val).mp t.property
    obtain ⟨y,hy,he⟩ := hu Y hY x
    have hty : (⟨τ y,(mem_realized τ _).mpr ⟨y,rfl⟩⟩ : T) = t :=
      Subtype.ext (he.trans hx)
    have hχ : χ y = i := by
      change e (⟨τ y,_⟩ : T) = i
      rw [hty,Equiv.apply_symm_apply]
    rw [← hχ]
    exact hall y hy
  rw [hc,Finset.card_univ] at hC
  have hf : Fintype.card (Fin (Fintype.card T)) = Fintype.card T := by simp
  omega

/-- The exact least degree is the number of genuine types. -/
theorem exact_degree_iff (τ : X → I) (good : Set X → Prop)
    (hc : Canonical τ good) (hu : Unavoidable τ good) (d : Nat) :
    IsBound good d ↔ (realized τ).card ≤ d :=
  ⟨lower τ good hu d,upper τ good hc d⟩

end ExactTypeDegrees
end ThreeUniformDiaries.DenseMatrix
