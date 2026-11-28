import DenseMatrix.OptimalArityProperTypes
import DenseMatrix.FiniteTRTests
import DenseMatrix.BigRamseyStructure

/-! Realize both eight-leaf witnesses in any universal leaf range.
Only leaf-generated meet terms are used in the finite transport.
The finite meet embedding need not preserve arbitrary marker pairs. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority SupportLanguage FiniteAtomicTypes FiniteMarkingTorsor
namespace OptimalArity

theorem finiteMeet_term_eval {H K : Ordered3Graph Nat} {h : Nat} {f : Nat → Nat}
    (E : FiniteMeetEmbedding H K h f) (t : SupportTerm) (ht : t.Valid)
    (hb : ∀ x ∈ t.leaves, 3 ≤ x ∧ x < h) :
    f (t.eval H) = (t.map f).eval K := by
  cases t with
  | marker i =>
    have hi := i.isLt
    have he : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    change f i.val = i.val
    rcases he with h | h | h
    · rw [h,E.marker_zero]
    · rw [h,E.marker_one]
    · rw [h,E.marker_two]
  | leaf a => rfl
  | one a b =>
    have ha := hb a (by simp [SupportTerm.leaves])
    have hb' := hb b (by simp [SupportTerm.leaves])
    exact (E.oneMeet a b ha.1 ha.2 hb'.1 hb'.2).symm
  | two a b c d =>
    have ha := hb a (by simp [SupportTerm.leaves])
    have hb' := hb b (by simp [SupportTerm.leaves])
    have hc := hb c (by simp [SupportTerm.leaves])
    have hd := hb d (by simp [SupportTerm.leaves])
    exact (E.twoMeet a b c d ht.1 ht.2 ha.1 ha.2 hb'.1 hb'.2 hc.1 hc.2 hd.1 hd.2).symm

theorem finiteMeet_sameType {H K : Ordered3Graph Nat} {h m : Nat} {f : Nat → Nat}
    (E : FiniteMeetEmbedding H K h f) (hh : 3 ≤ h)
    (ho : ∀ x y z, H.edge x y z → x < y ∧ y < z)
    (hk : ∀ x y z, K.edge x y z → x < y ∧ y < z)
    (a : Fin m → Nat) (ha : ∀ i, 3 ≤ a i ∧ a i < h) :
    SameType H K a (f ∘ a) := by
  intro n r v
  apply FiniteTR.relation_iff_of_terms E.strictMono hh ho hk
    (fun x y z hxy hyz hz => (E.edge_iff x y z hxy hyz hz).symm)
    n r (a ∘ v) (fun i => (ha (v i)).2)
  intro p hp
  apply finiteMeet_term_eval E _ hp
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (realize_leaves (a ∘ v) p hx)
  exact ha (v i)

def emptyPresentation (m : Nat) : Presentation m := fun _ _ _ => false

abbrev EmptyCopies (K : Ordered3Graph Nat) (m : Nat) :=
  LabelledCopies K m (emptyPresentation m)

noncomputable def restrict {K : Ordered3Graph Nat} {n m : Nat}
    (a : EmptyCopies K m) (u : Fin n → Fin m) (hu : Function.Injective u) :
    EmptyCopies K n :=
  ⟨a.val ∘ u,a.property.1.comp hu,fun i => a.property.2.1 (u i),
    fun i j k => a.property.2.2 (u i) (u j) (u k)⟩

def eightLeaves : Fin 8 → Nat := fun i => 37+i.val

theorem eightLeaves_bound (i : Fin 8) : 37 ≤ eightLeaves i ∧ eightLeaves i < 45 := by
  have h := i.isLt
  unfold eightLeaves
  omega

theorem eightLeaves_injective : Function.Injective eightLeaves := by
  intro a b h
  apply Fin.ext
  change 37+a.val = 37+b.val at h
  omega

theorem full_types_distinct :
    ¬ SameType (graph false) (graph true) eightLeaves eightLeaves := by
  intro h
  let p : Pattern 8 := .inr (.inr (.inr (0,1,2,3)))
  let q : Pattern 8 := .inr (.inr (.inr (4,5,6,7)))
  have he := h 8 (comparison 8 (by decide) p q) id
  change ((37 : Nat) < 38 ∧ 39 < 40) ∧
      ((41 : Nat) < 42 ∧ 43 < 44) ∧
      (graph false).twoMeetLevel 37 38 39 40 < (graph false).twoMeetLevel 41 42 43 44 ↔
    ((37 : Nat) < 38 ∧ 39 < 40) ∧
      ((41 : Nat) < 42 ∧ 43 < 44) ∧
      (graph true).twoMeetLevel 37 38 39 40 < (graph true).twoMeetLevel 41 42 43 44 at he
  exact (not_lt_of_ge distinguished_order.2.le) (he.mp ⟨by decide,by decide,distinguished_order.1⟩).2.2

theorem proper_subtuple_types {n : Nat} (hn : n ≤ 7) (u : Fin n → Fin 8) :
    SameType (graph false) (graph true) (eightLeaves ∘ u) (eightLeaves ∘ u) := by
  classical
  let X := Set.range (eightLeaves ∘ u)
  have hX (x : Nat) (hx : x ∈ X) : 37 ≤ x ∧ x < 45 := by
    obtain ⟨i,rfl⟩ := hx
    exact eightLeaves_bound (u i)
  have hmiss : ∃ j : Fin 8, j ∉ Finset.univ.image u := by
    by_contra hh
    push_neg at hh
    have he : Finset.univ.image u = Finset.univ := by
      ext j
      exact iff_of_true (hh j) (Finset.mem_univ j)
    have hc := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := u)
    rw [he,Finset.card_univ,Fintype.card_fin,Finset.card_univ,Fintype.card_fin] at hc
    omega
  obtain ⟨j,hj⟩ := hmiss
  have hproper : ∃ x, 37 ≤ x ∧ x < 45 ∧ x ∉ X := by
    refine ⟨eightLeaves j,(eightLeaves_bound j).1,(eightLeaves_bound j).2,?_⟩
    rintro ⟨i,hi⟩
    exact hj (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eightLeaves_injective hi⟩)
  exact proper_sameType (eightLeaves ∘ u) X (fun i => ⟨i,rfl⟩) hX hproper

theorem witness_embedding_type {K : Ordered3Graph Nat} (D : RoleDiary K)
    (reverse : Bool) {f : Nat → Nat} (E : FiniteMeetEmbedding (graph reverse) K 45 f)
    {n : Nat} (u : Fin n → Fin 8) :
    SameType (graph reverse) K (eightLeaves ∘ u) (f ∘ (eightLeaves ∘ u)) :=
  finiteMeet_sameType E (by decide) (fun a b c e =>
    let h := ordered reverse a b c e
    ⟨h.1,h.2.1⟩) D.edge_ordered _ (fun i =>
    ⟨(by change 3 ≤ eightLeaves (u i); exact (by decide : 3 ≤ 37).trans (eightLeaves_bound (u i)).1),
      (eightLeaves_bound (u i)).2⟩)

noncomputable def witnessCopy {K : Ordered3Graph Nat} (D : RoleDiary K)
    (reverse : Bool) {f : Nat → Nat} (E : FiniteMeetEmbedding (graph reverse) K 45 f) :
    EmptyCopies K 8 := by
  classical
  refine ⟨f ∘ eightLeaves,E.strictMono.injective.comp eightLeaves_injective,?_,?_⟩
  · intro i
    have h := eightLeaves_bound i
    exact (E.leaf_iff (eightLeaves i) (by omega) h.2).mpr ((leaf_role reverse _).mpr h.1)
  · intro i j k
    let u : Fin 3 → Fin 8 := ![i,j,k]
    have he := witness_embedding_type D reverse E u 3 baseRel id
    change symmetricEdge (graph reverse) (eightLeaves i) (eightLeaves j) (eightLeaves k) ↔
      symmetricEdge K (f (eightLeaves i)) (f (eightLeaves j)) (f (eightLeaves k)) at he
    have hn := no_symmetric_leaf_edge reverse _ _ _ (eightLeaves_bound i).1
      (eightLeaves_bound j).1 (eightLeaves_bound k).1
    have hn' : ¬ symmetricEdge K (f (eightLeaves i)) (f (eightLeaves j)) (f (eightLeaves k)) :=
      fun h => hn (he.mpr h)
    simp [emptyPresentation,Function.comp_apply,hn']

/-- Both distinct marked eight-leaf types occur in every universal
range, and their corresponding proper labelled subtuples have the
same full atomic support type. This is the geometric obstruction. -/
theorem actual_witness_pair {K : Ordered3Graph Nat} (D : RoleDiary K)
    (R : Set Nat) (hR : ∀ x ∈ R, IsLeaf K x) (hu : UniversalRange K R) :
    ∃ a b : EmptyCopies K 8,
      (∀ x ∈ labelledVertices a, x ∈ R) ∧
      (∀ x ∈ labelledVertices b, x ∈ R) ∧
      BigRamseyStructure.typeOf a ≠ BigRamseyStructure.typeOf b ∧
      ∀ n ≤ 7, ∀ u : Fin n → Fin 8, ∀ hi : Function.Injective u,
        BigRamseyStructure.typeOf (restrict a u hi) =
          BigRamseyStructure.typeOf (restrict b u hi) := by
  classical
  obtain ⟨f,hf,hfr⟩ := finite_unavoidability (finite_diary false) D R hR hu
  obtain ⟨g,hg,hgr⟩ := finite_unavoidability (finite_diary true) D R hR hu
  let a := witnessCopy D false hf
  let b := witnessCopy D true hg
  refine ⟨a,b,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hfr (eightLeaves i) (eightLeaves_bound i).2 ((leaf_role false _).mpr (eightLeaves_bound i).1)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hgr (eightLeaves i) (eightLeaves_bound i).2 ((leaf_role true _).mpr (eightLeaves_bound i).1)
  · intro he
    apply full_types_distinct
    have h := (BigRamseyStructure.diagram_eq_iff K K a.val b.val).mp he
    have ha := witness_embedding_type D false hf (id : Fin 8 → Fin 8)
    have hb := witness_embedding_type D true hg (id : Fin 8 → Fin 8)
    intro n r u
    exact (ha n r u).trans ((h n r u).trans (hb n r u).symm)
  · intro n hn u hi
    apply (BigRamseyStructure.diagram_eq_iff K K _ _).mpr
    have ha := witness_embedding_type D false hf u
    have hb := witness_embedding_type D true hg u
    have hp := proper_subtuple_types hn u
    intro k r v
    exact (ha k r v).symm.trans ((hp k r v).trans (hb k r v))

end OptimalArity
end ThreeUniformDiaries.DenseMatrix
