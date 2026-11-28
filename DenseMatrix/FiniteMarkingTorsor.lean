import Mathlib

/-!
# The actual finite marking torsor
A ternary presentation is a relation on the fixed finite
vertex set Fin m. Markings are precisely permutations giving
an isomorphism from A to that presentation. The fibre is
in bijection with the actual automorphisms of A.
-/
namespace ThreeUniformDiaries.DenseMatrix
namespace FiniteMarkingTorsor

abbrev Presentation (m : Nat) := Fin m → Fin m → Fin m → Bool

def IsMarking {m : Nat} (A B : Presentation m) (p : Equiv.Perm (Fin m)) : Prop :=
  ∀ i j k, A i j k = B (p i) (p j) (p k)

abbrev Markings {m : Nat} (A B : Presentation m) :=
  {p : Equiv.Perm (Fin m) // IsMarking A B p}

abbrev Aut {m : Nat} (A : Presentation m) := Markings A A

noncomputable instance {m : Nat} (A B : Presentation m) : Fintype (Markings A B) := by
  classical
  infer_instance

def torsor {m : Nat} (A B : Presentation m) (p : Markings A B) :
    Aut A ≃ Markings A B where
  toFun := fun q => ⟨q.val.trans p.val,fun i j k =>
    (q.property i j k).trans (p.property _ _ _)⟩
  invFun := fun q => ⟨q.val.trans p.val.symm,by
    intro i j k
    have hp := p.property (p.val.symm (q.val i)) (p.val.symm (q.val j)) (p.val.symm (q.val k))
    simp only [Equiv.apply_symm_apply] at hp
    exact (q.property i j k).trans hp.symm⟩
  left_inv := by
    intro q
    apply Subtype.ext
    ext i
    simp
  right_inv := by
    intro q
    apply Subtype.ext
    ext i
    simp

theorem card_markings {m : Nat} (A B : Presentation m) (h : Nonempty (Markings A B)) :
    Fintype.card (Markings A B) = Fintype.card (Aut A) :=
  Fintype.card_congr (torsor A B (Classical.choice h)).symm

/-- A finite enumerated diary has exactly one ordered leaf
presentation. Thus summing over all ordered presentations
does not double-count any diary, including presentations
related by an automorphism of A. -/
theorem presentation_partition {I : Type*} [Fintype I] {m : Nat}
    (presentation : I → Presentation m) (A : Presentation m) :
    ∃ P : Finset (Presentation m), ∃ D : Finset I,
      (∀ B, B ∈ P ↔ Nonempty (Markings A B)) ∧
      (∀ d, d ∈ D ↔ Nonempty (Markings A (presentation d))) ∧
      D.card = ∑ B ∈ P, (D.filter (fun d => presentation d = B)).card := by
  classical
  let P : Finset (Presentation m) := Finset.univ.filter (fun B => Nonempty (Markings A B))
  let D : Finset I := Finset.univ.filter (fun d => Nonempty (Markings A (presentation d)))
  have hp (B : Presentation m) : B ∈ P ↔ Nonempty (Markings A B) := by simp [P]
  have hd (d : I) : d ∈ D ↔ Nonempty (Markings A (presentation d)) := by simp [D]
  refine ⟨P,D,hp,hd,?_⟩
  have hu : ∀ d ∈ D, presentation d ∈ P := fun d h => (hp _).mpr ((hd _).mp h)
  let e : ↥D ≃ (Σ B : ↥P, ↥(D.filter (fun d => presentation d = B.val))) :=
    { toFun := fun d => ⟨⟨presentation d.val,hu d.val d.property⟩,
        ⟨d.val,Finset.mem_filter.mpr ⟨d.property,rfl⟩⟩⟩
      invFun := fun b => ⟨b.2.val,(Finset.mem_filter.mp b.2.property).1⟩
      left_inv := by intro d; rfl
      right_inv := by
        rintro ⟨⟨B,hB⟩,⟨d,hd'⟩⟩
        have h := (Finset.mem_filter.mp hd').2
        subst B
        rfl }
  calc
    D.card = Fintype.card ↥D := by simp
    _ = Fintype.card (Σ B : ↥P, ↥(D.filter (fun d => presentation d = B.val))) :=
      Fintype.card_congr e
    _ = ∑ B : ↥P, (D.filter (fun d => presentation d = B.val)).card := by
      rw [Fintype.card_sigma]
      simp
    _ = ∑ B ∈ P, (D.filter (fun d => presentation d = B)).card := by
      rw [Finset.sum_coe_sort]

end FiniteMarkingTorsor
end ThreeUniformDiaries.DenseMatrix
