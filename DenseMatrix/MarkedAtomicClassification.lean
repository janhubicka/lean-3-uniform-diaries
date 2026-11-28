import DenseMatrix.FiniteAtomicTypes
import DenseMatrix.FiniteTRTests
import DenseMatrix.ActualDegreeRanges

/-!
# Exact marked atomic types and big Ramsey degrees

The two implications are separated: finite local reconstruction
recovers the complete support and the relative order of the
labelled leaves; the canonical finite support inclusion transports
every atomic relation from the same finite source frame.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority SupportLanguage FiniteAtomicTypes FiniteMarkingTorsor

namespace MarkedAtomicClassification

variable {K : Ordered3Graph Nat} (D : RoleDiary K) (m : Nat) (A : Presentation m)

abbrev MarkedCode (m : Nat) := BoundedShape (supportBound m) × Equiv.Perm (Fin m)

noncomputable def markedCode (p : MarkedCopies K m A) : MarkedCode m :=
  (leafShape K m p.val.1.val,p.val.2)

include D in
theorem decode_apply (p : MarkedCopies K m A) (i : Fin m) :
    (decodeMarking D m A p).val i = leafEnum p.val.1.val (p.val.2 i) := rfl

theorem leafEnum_lt (L : LeafSets K m) (i j : Fin m) :
    leafEnum L i < leafEnum L j ↔ i < j := by
  constructor
  · intro h
    by_contra hn
    rcases lt_or_eq_of_le (le_of_not_gt hn) with h' | h'
    · have he := finiteSupportIndex_strictMono L.val j.val i.val h'
        (by rw [L.property.1]; exact i.isLt)
      exact (not_lt_of_ge he.le) h
    · subst j
      exact (lt_irrefl _ h)
  · intro h
    exact finiteSupportIndex_strictMono L.val i.val j.val h
      (by rw [L.property.1]; exact j.isLt)

theorem marking_eq_of_order (p q : MarkedCopies K m A)
    (h : ∀ i j, (decodeMarking D m A p).val i < (decodeMarking D m A p).val j ↔
      (decodeMarking D m A q).val i < (decodeMarking D m A q).val j) :
    p.val.2 = q.val.2 := by
  let σ := p.val.2
  let τ := q.val.2
  have ho (i j : Fin m) : σ i < σ j ↔ τ i < τ j :=
    (leafEnum_lt m p.val.1.val _ _).symm.trans
      ((h i j).trans (leafEnum_lt m q.val.1.val _ _))
  let e := σ.symm.trans τ
  have hm : StrictMono e := by
    intro i j hij
    apply (ho (σ.symm i) (σ.symm j)).mp
    simpa only [Equiv.apply_symm_apply] using hij
  have hrank (i : Fin m) : (e i).val = i.val := by
    have hmono : ∀ i j : Nat, i < j → j < m →
        (if h : i < m then (e ⟨i,h⟩).val else 0) <
        (if h : j < m then (e ⟨j,h⟩).val else 0) := by
      intro i j hij hj
      rw [dif_pos (hij.trans hj),dif_pos hj]
      exact hm (show (⟨i,hij.trans hj⟩ : Fin m) < ⟨j,hj⟩ from hij)
    let a : Nat → Nat := fun i => if h : i < m then (e ⟨i,h⟩).val else 0
    have ha : (Finset.range m).image a = Finset.range m := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
        have hi' := Finset.mem_range.mp hi
        rw [Finset.mem_range]
        simp only [a,dif_pos hi']
        exact (e ⟨i,hi'⟩).isLt
      · intro hx
        let y : Fin m := ⟨x,Finset.mem_range.mp hx⟩
        let i := e.symm y
        refine Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,?_⟩
        simp only [a,dif_pos i.isLt]
        exact congrArg Fin.val (e.apply_symm_apply y)
    have he := increasing_enum_unique (Finset.range m) m a id hmono
      (fun i j h _ => h) ha (by simp) i.val i.isLt
    simpa only [a,dif_pos i.isLt,id_eq] using he
  have hid : e = Equiv.refl (Fin m) := by
    apply Equiv.ext
    intro i
    exact Fin.ext (hrank i)
  apply Equiv.ext
  intro i
  have he := congrArg (fun p : Equiv.Perm (Fin m) => p (σ i)) hid
  change τ (σ.symm (σ i)) = σ i at he
  simpa only [Equiv.symm_apply_apply] using he.symm

theorem code_of_sameType (p q : MarkedCopies K m A)
    (h : SameType K K (decodeMarking D m A p).val (decodeMarking D m A q).val) :
    markedCode m A p = markedCode m A q := by
  have hp := (decodeMarking D m A p).property
  have hq := (decodeMarking D m A q).property
  have he := sameType_support D D _ _ hp.1 hp.2.1 hq.2.1 h
  change (finiteLeafMeetSupport K (Finset.univ.image (decodeMarking D m A p).val)).card =
      (finiteLeafMeetSupport K (Finset.univ.image (decodeMarking D m A q).val)).card ∧
      finiteSupportGraph K (finiteLeafMeetSupport K (Finset.univ.image (decodeMarking D m A p).val)) =
        finiteSupportGraph K (finiteLeafMeetSupport K (Finset.univ.image (decodeMarking D m A q).val)) at he
  rw [decodeMarking_range D m A p,decodeMarking_range D m A q] at he
  exact Prod.ext (leafShape_eq_of_support p.val.1.val q.val.1.val he.1 he.2)
    (marking_eq_of_order D m A p q (sameType_order hp.1 h))

/-- The finite support's canonical enumeration of its leaves
gives a common tuple for two equal marked codes. -/
theorem sameType_of_code (p q : MarkedCopies K m A)
    (h : markedCode m A p = markedCode m A q) :
    SameType K K (decodeMarking D m A p).val (decodeMarking D m A q).val := by
  classical
  let L := p.val.1.val
  let M := q.val.1.val
  let S := finiteLeafMeetSupport K L.val
  let T := finiteLeafMeetSupport K M.val
  let G := finiteSupportGraph K S
  let J := finiteSupportGraph K T
  have he : leafShape K m L = leafShape K m M :=
    congrArg (fun z : MarkedCode m => z.1) h
  have hσ : p.val.2 = q.val.2 := congrArg (fun z : MarkedCode m => z.2) h
  have hc : S.card = T.card := congrArg (fun z : BoundedShape (supportBound m) => z.1.val) he
  have hG : G = J := (shapeGraph_support K L.val _ _).symm.trans
    ((congrArg boundedShapeGraph he).trans (shapeGraph_support K M.val _ _))
  have hF := (finite_support_fullTR D L.val L.property.2).2
  have hF' : FiniteTR G K S.card 3 (finiteSupportIndexTotal T) := by
    rw [hG,hc]
    exact (finite_support_fullTR D M.val M.property.2).2
  have h3 : 3 ≤ S.card := (finiteLeafMeetSupport_reindex_markers K L.val).1
  have ho (x y z : Nat) (h : G.edge x y z) : x < y ∧ y < z :=
    let e := finiteSupportGraph_edge_ordered K S x y z h
    ⟨e.1,e.2.1⟩
  let v : Fin m → Nat := fun i => finiteSupportIndex (frameLeaves G S.card) (p.val.2 i).val
  have hv (i : Fin m) : v i < S.card := (support_leaf_index D m L (p.val.2 i)).1
  have hvL : (decodeMarking D m A p).val = finiteSupportIndexTotal S ∘ v := by
    funext i
    exact (support_leaf_index D m L (p.val.2 i)).2.symm
  have hvM : (decodeMarking D m A q).val = finiteSupportIndexTotal T ∘ v := by
    funext i
    have hh := (support_leaf_index D m M (q.val.2 i)).2
    change finiteSupportIndexTotal T (finiteSupportIndex (frameLeaves J T.card) (q.val.2 i).val) =
      (decodeMarking D m A q).val i at hh
    rw [← hG,← hc,← hσ] at hh
    exact hh.symm
  intro n r u
  rw [hvL,hvM]
  exact (FiniteTR.relation_iff hF h3 ho D.edge_ordered n r (v ∘ u)
    (fun i => hv (u i))).symm.trans
      (FiniteTR.relation_iff hF' h3 ho D.edge_ordered n r (v ∘ u) (fun i => hv (u i)))

theorem sameType_iff_code (p q : MarkedCopies K m A) :
    SameType K K (decodeMarking D m A p).val (decodeMarking D m A q).val ↔
      markedCode m A p = markedCode m A q :=
  ⟨code_of_sameType D m A p q,sameType_of_code D m A p q⟩

end MarkedAtomicClassification
end ThreeUniformDiaries.DenseMatrix
