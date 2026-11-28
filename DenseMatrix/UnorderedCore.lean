import DenseMatrix.TRAlgebra
import ThreeUniformDiaries.DiaryGenericExistenceByPairCode

/-! Unordered embeddings, independent of the archived ATR
stabilization. The symmetric relation is read from sorted
triples. A generic graph with an empty initial marker triple
is obtained by prescribing no edge before vertex 3. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph

def symmetricEdge (H : Ordered3Graph Nat) (a b c : Nat) : Prop :=
  (a<b ∧ b<c ∧ H.edge a b c) ∨
  (a<c ∧ c<b ∧ H.edge a c b) ∨
  (b<a ∧ a<c ∧ H.edge b a c) ∨
  (b<c ∧ c<a ∧ H.edge b c a) ∨
  (c<a ∧ a<b ∧ H.edge c a b) ∨
  (c<b ∧ b<a ∧ H.edge c b a)

theorem symmetricEdge_ordered (H : Ordered3Graph Nat) (a b c : Nat)
    (hab : a < b) (hbc : b < c) :
    symmetricEdge H a b c ↔ H.edge a b c := by
  have hac := hab.trans hbc
  simp [symmetricEdge,hab,hbc,hac,not_lt_of_ge hab.le,not_lt_of_ge hbc.le,not_lt_of_ge hac.le]

structure UnorderedMap (H K : Ordered3Graph Nat) where
  toFun : Nat → Nat
  inj : Function.Injective toFun
  edge_iff : ∀ x y z, x < y → y < z →
    (H.edge x y z ↔ symmetricEdge K (toFun x) (toFun y) (toFun z))

instance {H K : Ordered3Graph Nat} : CoeFun (UnorderedMap H K) (fun _ => Nat → Nat) :=
  ⟨UnorderedMap.toFun⟩

def ordered_unordered {H K : Ordered3Graph Nat} (f : H.Embedding K) : UnorderedMap H K :=
  ⟨f,f.strictMono.injective,fun x y z hxy hyz =>
    (f.edge_iff hxy hyz).trans ((symmetricEdge_ordered K _ _ _
      (f.strictMono hxy) (f.strictMono hyz)).symm)⟩

def unordered_composite_ordered {H G K : Ordered3Graph Nat} (F : UnorderedMap G K)
    (g : G.Embedding G) (ψ : H.Embedding G) (hm : StrictMono (F.toFun ∘ g.toFun)) :
    H.Embedding K :=
  ⟨fun x => F (g (ψ x)),hm.comp ψ.strictMono,by
    intro x y z hxy hyz
    exact (ψ.edge_iff hxy hyz).trans ((g.edge_iff (ψ.strictMono hxy) (ψ.strictMono hyz)).trans
      ((F.edge_iff _ _ _ (g.strictMono (ψ.strictMono hxy)) (g.strictMono (ψ.strictMono hyz))).trans
        (symmetricEdge_ordered K _ _ _ (hm (ψ.strictMono hxy)) (hm (ψ.strictMono hyz)))))⟩

noncomputable def markerGeneric : GenericEnumerated3Graph where
  graph := ⟨fun x y z => 3 ≤ z ∧ canonicalGenericEnumerated3Graph.graph.edge x y z⟩
  extension := by
    classical
    intro m p
    let N := max m 3
    let q : Fin N → Fin N → Bool := fun i j =>
      if hi : i.val < m then if hj : j.val < m then p ⟨i.val,hi⟩ ⟨j.val,hj⟩ else false else false
    obtain ⟨v,hv,he⟩ := canonicalGenericEnumerated3Graph.extension N q
    refine ⟨v,(le_max_left _ _).trans hv,?_⟩
    intro i j hij
    have hi : i.val < N := i.isLt.trans_le (le_max_left _ _)
    have hj : j.val < N := j.isLt.trans_le (le_max_left _ _)
    have h := he ⟨i.val,hi⟩ ⟨j.val,hj⟩ (show i.val < j.val from hij)
    have h3 : 3 ≤ v := (le_max_right _ _).trans hv
    change (3 ≤ v ∧ canonicalGenericEnumerated3Graph.graph.edge i.val j.val v) ↔ p i j = true
    simpa [h3,q,i.isLt,j.isLt] using h

theorem markerGeneric_empty (x y z : Nat) (hz : z < 3) :
    ¬ markerGeneric.graph.edge x y z := fun h => (not_le_of_gt hz) h.1

theorem diary_same_marker_prefix {H : Ordered3Graph Nat} (D : DiaryLeafPriority.RoleDiary H) :
    SamePrefix H markerGeneric.graph 3 := by
  intro x y z hxy hyz hz
  refine iff_of_false ?_ (markerGeneric_empty x y z hz)
  intro h
  rcases D.permitted_edge x y z h with h | h | h | h | h
  · have hh := h.2.2; omega
  · have hh := h.2.2.1; omega
  · have hh := h.2.2.1; omega
  · have hh := h.2.2.1; omega
  · have hh := h.2.2.1; omega

end ThreeUniformDiaries.DenseMatrix
