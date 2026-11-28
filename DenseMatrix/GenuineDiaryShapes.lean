import DenseMatrix.UnmarkedDegrees
import DenseMatrix.MarkedTypeTransfer
import DenseMatrix.FiniteMarkingTorsor

/-!
# Genuine finite diagrams, without an arbitrary size cutoff

The support bound is enough for every bounded finite diary
having m leaves: the identity finite-meet embedding and the
witness axioms express every vertex as a leaf-support term.
Conversely every genuine finite diagram is realized by the
new finite unavoidability theorem, and exact source recovery
identifies its entire support, including all split vertices.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority FiniteMarkingTorsor

def GenuineShape (m : Nat) (c : BoundedShape (supportBound m)) : Prop :=
  3 ≤ c.1.val ∧ FiniteRoleDiaryBlock (boundedShapeGraph c) c.1.val ∧
    (frameLeaves (boundedShapeGraph c) c.1.val).card = m

theorem shapeCode_shapeGraph (M : Nat) (p : ShapeCode M) :
    shapeCode (shapeGraph M p) M = p := by
  classical
  funext i j k
  have he : (shapeGraph M p).edge i.val j.val k.val ↔ p i j k = true := by
    constructor
    · rintro ⟨hi,hj,hk,h⟩
      exact h
    · intro h
      exact ⟨i.isLt,j.isLt,k.isLt,h⟩
  cases h : p i j k with
  | false =>
    have hn : ¬ (shapeGraph M p).edge i.val j.val k.val := by
      intro hh
      have hp := he.mp hh
      rw [h] at hp
      contradiction
    simp [shapeCode,edgeBit,hn,h]
  | true =>
    have hp := he.mpr h
    simp [shapeCode,edgeBit,hp,h]

theorem shapeCode_bounded (M : Nat) (c : BoundedShape M) :
    shapeCode (boundedShapeGraph c) M = c.2 :=
  shapeCode_shapeGraph M c.2

theorem finite_diary_support_identity {H : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n) :
    finiteLeafMeetSupport H (frameLeaves H n) = Finset.range n := by
  let E : FiniteMeetEmbedding H H n id :=
    ⟨strictMono_id,rfl,rfl,rfl,fun _ _ _ _ _ _ => Iff.rfl,
      fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,
      fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  have h := E.range_eq_image_leafMeetSupport D hn (frameLeaves H n) (mem_frameLeaves H n)
  simpa using h.symm

theorem finite_diary_size_bound {H : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n) :
    n ≤ supportBound (frameLeaves H n).card := by
  have h := support_size_bound H (frameLeaves H n)
  rw [finite_diary_support_identity D hn,Finset.card_range] at h
  exact h

noncomputable def finiteDiaryCode (H : Ordered3Graph Nat) (n m : Nat)
    (h : n ≤ supportBound m) : BoundedShape (supportBound m) :=
  (⟨n,by omega⟩,shapeCode H (supportBound m))

theorem finiteDiaryCode_graph {H : Ordered3Graph Nat} {n m : Nat}
    (D : FiniteRoleDiaryBlock H n) (h : n ≤ supportBound m) :
    boundedShapeGraph (finiteDiaryCode H n m h) = H := by
  classical
  apply finite_graph_eq_of_prefix (n := supportBound m)
  · intro x y z he
    change (∃ hx : x < supportBound m, ∃ hy : y < supportBound m,
      ∃ hz : z < supportBound m,
      shapeCode H (supportBound m) ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ = true) at he
    obtain ⟨hx,hy,hz,he⟩ := he
    have hE : H.edge x y z := by simpa [shapeCode,edgeBit] using he
    have hs := D.prediary.frame.edge_support x y z hE
    exact ⟨hs.1,hs.2.1,hz⟩
  · intro x y z he
    have hs := D.prediary.frame.edge_support x y z he
    exact ⟨hs.1,hs.2.1,hs.2.2.2.trans_le h⟩
  · exact fun x y z hxy hyz hz => (shapeCode_correct H (supportBound m) x y z hxy hyz hz).symm

theorem finiteDiaryCode_genuine {H : Ordered3Graph Nat} {n m : Nat}
    (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n) (hm : (frameLeaves H n).card = m) :
    ∃ c : BoundedShape (supportBound m), GenuineShape m c ∧ c.1.val = n ∧
      boundedShapeGraph c = H := by
  have hb := finite_diary_size_bound D hn
  rw [hm] at hb
  let c := finiteDiaryCode H n m hb
  have hg := finiteDiaryCode_graph D hb
  refine ⟨c,?_,rfl,hg⟩
  unfold GenuineShape
  rw [hg]
  exact ⟨hn,D,hm⟩

theorem leafShape_genuine {K : Ordered3Graph Nat} (D : RoleDiary K)
    (m : Nat) (L : LeafSets K m) : GenuineShape m (leafShape K m L) := by
  classical
  let S := finiteLeafMeetSupport K L.val
  let G := finiteSupportGraph K S
  have hG : boundedShapeGraph (leafShape K m L) = G := shapeGraph_support K L.val _ _
  have hS : 3 ≤ S.card := (finiteLeafMeetSupport_reindex_markers K L.val).1
  have hD : FiniteRoleDiaryBlock G S.card := finiteLeafMeetSupport_is_finiteDiary D L.property.2
  have he := frameLeaves_image_support D L.val L.property.2
  have hm : (frameLeaves G S.card).card = m := by
    rw [← Finset.card_image_of_injective _ (finiteSupportIndexTotal_strictMono S).injective,he]
    exact L.property.1
  unfold GenuineShape
  rw [hG]
  exact ⟨hS,hD,hm⟩

theorem genuineShape_realized {K : Ordered3Graph Nat} (E : RoleDiary K)
    (m : Nat) (c : BoundedShape (supportBound m)) (hc : GenuineShape m c)
    (R : Set Nat) (hR : ∀ x ∈ R, IsLeaf K x) (hu : UniversalRange K R) :
    ∃ L : LeafSets K m, (∀ x ∈ L.val, x ∈ R) ∧ leafShape K m L = c := by
  classical
  let H := boundedShapeGraph c
  let n := c.1.val
  let A := frameLeaves H n
  obtain ⟨f,hf,hr⟩ := finite_unavoidability hc.2.1 E R hR hu
  have hA (x : Nat) (hx : x ∈ A.image f) : x ∈ R := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have hy' := (mem_frameLeaves H n y).mp hy
    exact hr y hy'.2.1 hy'.2.2
  let L : LeafSets K m := ⟨A.image f,by
    rw [Finset.card_image_of_injective _ hf.strictMono.injective]; exact hc.2.2,
    fun x hx => hR x (hA x hx)⟩
  obtain ⟨hcard,hgraph⟩ := finite_support_recovers_source hc.2.1 hc.1 hf
  refine ⟨L,hA,?_⟩
  unfold leafShape supportShape
  apply Prod.ext (Fin.ext hcard)
  exact (congrArg (fun H => shapeCode H (supportBound m)) hgraph).trans (shapeCode_bounded _ c)

/-- The exact type range is the set of all genuine finite
diary diagrams, independently of the chosen universal diary. -/
theorem realized_genuine_iff {K : Ordered3Graph Nat} (E : RoleDiary K)
    (m : Nat) (hu : UniversalRange K {x | IsLeaf K x})
    (c : BoundedShape (supportBound m)) :
    c ∈ ExactTypeDegrees.realized (leafShape K m) ↔ GenuineShape m c := by
  rw [ExactTypeDegrees.mem_realized]
  constructor
  · rintro ⟨L,rfl⟩
    exact leafShape_genuine E m L
  · intro hc
    obtain ⟨L,_,hL⟩ := genuineShape_realized E m c hc {x | IsLeaf K x} (fun _ h => h) hu
    exact ⟨L,hL⟩

/-- The ordered leaf presentation read from the actual finite
diary frame, with no extra order or marking in the type. -/
noncomputable def shapePresentation (m : Nat) (c : BoundedShape (supportBound m)) :
    Presentation m := by
  classical
  let H := boundedShapeGraph c
  let A := frameLeaves H c.1.val
  exact fun i j k => decide (symmetricEdge H (finiteSupportIndex A i.val)
    (finiteSupportIndex A j.val) (finiteSupportIndex A k.val))

def copyPredicate (m : Nat) (A : Presentation m) (c : BoundedShape (supportBound m)) : Prop :=
  Nonempty (Markings A (shapePresentation m c))

noncomputable def genuineDiaryTypes (m : Nat) (A : Presentation m) :
    Finset (BoundedShape (supportBound m)) := by
  classical
  exact Finset.univ.filter (fun c => GenuineShape m c ∧ copyPredicate m A c)

theorem mem_genuineDiaryTypes (m : Nat) (A : Presentation m)
    (c : BoundedShape (supportBound m)) :
    c ∈ genuineDiaryTypes m A ↔ GenuineShape m c ∧ copyPredicate m A c := by
  classical
  simp [genuineDiaryTypes]

theorem realized_copyTypes {K : Ordered3Graph Nat} (E : RoleDiary K)
    (m : Nat) (A : Presentation m) (hu : UniversalRange K {x | IsLeaf K x}) :
    ExactTypeDegrees.realized (UnmarkedDegrees.typeOf (K := K) m (copyPredicate m A)) =
      genuineDiaryTypes m A := by
  classical
  ext c
  rw [ExactTypeDegrees.mem_realized,mem_genuineDiaryTypes]
  constructor
  · rintro ⟨L,hL⟩
    change leafShape K m L.val = c at hL
    rw [← hL]
    exact ⟨leafShape_genuine E m L.val,L.property⟩
  · rintro ⟨hc,hp⟩
    obtain ⟨L,_,he⟩ := genuineShape_realized E m c hc {x | IsLeaf K x} (fun _ h => h) hu
    have hL : copyPredicate m A (leafShape K m L) := he.symm ▸ hp
    exact ⟨⟨L,hL⟩,he⟩

/-- Exact degree of the unmarked genuine diary shape domain. -/
theorem unmarked_diary_degree {K : Ordered3Graph Nat} (E : RoleDiary K)
    (m : Nat) (A : Presentation m) (hu : UniversalRange K {x | IsLeaf K x}) (d : Nat) :
    ExactTypeDegrees.IsBound (UnmarkedDegrees.good (K := K) m (copyPredicate m A)) d ↔
      (genuineDiaryTypes m A).card ≤ d := by
  rw [UnmarkedDegrees.exact_degree m (copyPredicate m A) E hu d,
    realized_copyTypes E m A hu]

def markingPredicate (m : Nat) (A : Presentation m)
    (c : BoundedShape (supportBound m)) (p : Equiv.Perm (Fin m)) : Prop :=
  IsMarking A (shapePresentation m c) p

/-- Exact marked degree of the genuine shape domain, including
the actual automorphism factor (rather than arbitrary labels). -/
theorem marked_diary_degree {K : Ordered3Graph Nat} (E : RoleDiary K)
    (m : Nat) (A : Presentation m) (hu : UniversalRange K {x | IsLeaf K x}) (d : Nat) :
    ExactTypeDegrees.IsBound
      (MarkedTypeTransfer.liftGood
        (UnmarkedDegrees.typeOf (K := K) m (copyPredicate m A))
        (markingPredicate m A) (UnmarkedDegrees.good (K := K) m (copyPredicate m A))) d ↔
      (genuineDiaryTypes m A).card * Fintype.card (Aut A) ≤ d := by
  classical
  let τ := UnmarkedDegrees.typeOf (K := K) m (copyPredicate m A)
  let P := markingPredicate m A
  have hcard (i : BoundedShape (supportBound m)) (hi : i ∈ ExactTypeDegrees.realized τ) :
      Fintype.card {j : Equiv.Perm (Fin m) // P i j} = Fintype.card (Aut A) := by
    obtain ⟨L,hL⟩ := (ExactTypeDegrees.mem_realized τ i).mp hi
    have hp : Nonempty (Markings A (shapePresentation m i)) := by
      change leafShape K m L.val = i at hL
      rw [← hL]
      exact L.property
    exact Fintype.card_congr (torsor A (shapePresentation m i) (Classical.choice hp)).symm
  have he := MarkedTypeTransfer.exact_degree τ P
    (UnmarkedDegrees.good (K := K) m (copyPredicate m A))
    (UnmarkedDegrees.canonical m (copyPredicate m A) E hu)
    (UnmarkedDegrees.unavoidable m (copyPredicate m A) E)
    (Fintype.card (Aut A)) hcard d
  rw [realized_copyTypes E m A hu] at he
  exact he

end ThreeUniformDiaries.DenseMatrix
