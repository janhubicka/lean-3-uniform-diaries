import DenseMatrix.ExactTypeDegrees

/-!
# Marking a finite canonical partition
A marking is a member of a finite fibre over the unmarked type.
Use a vector of colours (with a default for invalid markings)
to transfer canonicality. Unavoidability holds for every
marking over each realized type, without a separate Ramsey proof.
-/
namespace ThreeUniformDiaries.DenseMatrix
namespace MarkedTypeTransfer

variable {X I J : Type*} [Fintype I] [Fintype J]
variable (τ : X → I) (P : I → J → Prop)
noncomputable local instance (i : I) : DecidablePred (P i) := Classical.decPred _

abbrev Marked := {p : X × J // P (τ p.1) p.2}

def typeOf (p : Marked τ P) : I × J := (τ p.val.1,p.val.2)

def liftGood (good : Set X → Prop) (Y : Set (Marked τ P)) : Prop :=
  ∃ Z : Set X, good Z ∧ Y = {p | p.val.1 ∈ Z}

theorem unavoidable (good : Set X → Prop)
    (hu : ExactTypeDegrees.Unavoidable τ good) :
    ExactTypeDegrees.Unavoidable (typeOf τ P) (liftGood τ P good) := by
  intro Y hY p
  obtain ⟨Z,hZ,rfl⟩ := hY
  obtain ⟨x,hx,he⟩ := hu Z hZ p.val.1
  have hp : P (τ x) p.val.2 := by rw [he]; exact p.property
  exact ⟨⟨(x,p.val.2),hp⟩,hx,Prod.ext he rfl⟩

theorem canonical (good : Set X → Prop)
    (hc : ExactTypeDegrees.Canonical τ good) :
    ExactTypeDegrees.Canonical (typeOf τ P) (liftGood τ P good) := by
  classical
  intro colors hcolors χ
  let v : X → J → Fin colors := fun x j =>
    if h : P (τ x) j then χ ⟨(x,j),h⟩ else ⟨0,hcolors⟩
  let C := J → Fin colors
  let e := Fintype.equivFin C
  have hC : 0 < Fintype.card C :=
    Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0,hcolors⟩⟩
  obtain ⟨Z,hZ,hmono⟩ := hc (Fintype.card C) hC (fun x => e (v x))
  refine ⟨{p | p.val.1 ∈ Z},⟨Z,hZ,rfl⟩,?_⟩
  intro p hp q hq he
  have hi : τ p.val.1 = τ q.val.1 := congrArg (fun z : I × J => z.1) he
  have hj : p.val.2 = q.val.2 := congrArg (fun z : I × J => z.2) he
  have h := e.injective (hmono p.val.1 hp q.val.1 hq hi)
  have hp' : P (τ p.val.1) q.val.2 := by rw [← hj]; exact p.property
  have hv' := congrFun h q.val.2
  have he' : (⟨(p.val.1,q.val.2),hp'⟩ : Marked τ P) = p :=
    Subtype.ext (Prod.ext rfl hj.symm)
  simpa [v,hp',q.property,he'] using hv'

theorem realized_iff (i : I) (j : J) :
    (i,j) ∈ ExactTypeDegrees.realized (typeOf τ P) ↔
      i ∈ ExactTypeDegrees.realized τ ∧ P i j := by
  rw [ExactTypeDegrees.mem_realized,ExactTypeDegrees.mem_realized]
  constructor
  · rintro ⟨p,hp⟩
    have hi : τ p.val.1 = i := congrArg Prod.fst hp
    have hj : p.val.2 = j := congrArg Prod.snd hp
    exact ⟨⟨p.val.1,hi⟩,by rw [← hi,← hj]; exact p.property⟩
  · rintro ⟨⟨x,hx⟩,hj⟩
    have hp : P (τ x) j := by rw [hx]; exact hj
    exact ⟨⟨(x,j),hp⟩,Prod.ext hx rfl⟩

noncomputable def realizedEquiv :
    ↥(ExactTypeDegrees.realized (typeOf τ P)) ≃
      (Σ i : ↥(ExactTypeDegrees.realized τ), {j : J // P i.val j}) := by
  classical
  refine {
    toFun := fun p => ⟨⟨p.val.1,((realized_iff τ P _ _).mp p.property).1⟩,
      ⟨p.val.2,((realized_iff τ P _ _).mp p.property).2⟩⟩
    invFun := fun p => ⟨(p.1.val,p.2.val),(realized_iff τ P _ _).mpr ⟨p.1.property,p.2.property⟩⟩
    left_inv := by intro p; cases p; rfl
    right_inv := by rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩; rfl }

theorem card_realized (a : Nat)
    (h : ∀ i ∈ ExactTypeDegrees.realized τ,
      Fintype.card {j : J // P i j} = a) :
    (ExactTypeDegrees.realized (typeOf τ P)).card =
      (ExactTypeDegrees.realized τ).card * a := by
  classical
  let T := ↥(ExactTypeDegrees.realized τ)
  calc
    (ExactTypeDegrees.realized (typeOf τ P)).card =
        Fintype.card ↥(ExactTypeDegrees.realized (typeOf τ P)) := by simp
    _ = Fintype.card (Σ i : T, {j : J // P i.val j}) :=
      Fintype.card_congr (realizedEquiv τ P)
    _ = ∑ i : T, Fintype.card {j : J // P i.val j} := Fintype.card_sigma
    _ = ∑ _ : T, a := by
      apply Finset.sum_congr rfl
      intro i _
      exact h i.val i.property
    _ = (ExactTypeDegrees.realized τ).card * a := by simp [T]

theorem exact_degree (good : Set X → Prop)
    (hc : ExactTypeDegrees.Canonical τ good) (hu : ExactTypeDegrees.Unavoidable τ good)
    (a : Nat) (h : ∀ i ∈ ExactTypeDegrees.realized τ,
      Fintype.card {j : J // P i j} = a) (d : Nat) :
    ExactTypeDegrees.IsBound (liftGood τ P good) d ↔
      (ExactTypeDegrees.realized τ).card * a ≤ d := by
  rw [ExactTypeDegrees.exact_degree_iff (typeOf τ P) (liftGood τ P good)
    (canonical τ P good hc) (unavoidable τ P good hu),card_realized τ P a h]

end MarkedTypeTransfer
end ThreeUniformDiaries.DenseMatrix
