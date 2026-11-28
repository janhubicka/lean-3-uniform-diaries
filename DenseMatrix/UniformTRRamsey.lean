import DenseMatrix.FullTRRamsey

/-!
# Simultaneous full TR stabilization for all bounded finite tails

The finite shape universe is a dependent sum of finite Boolean
edge tables. This is the exact finite-family iteration used in
the new stabilization lemma; no old ATR or auxiliary-type
Ramsey statement is imported.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph

theorem finite_family_fullTR {ι : Type*} (G : GenericEnumerated3Graph)
    (n colors : Nat) [NeZero colors] (J : Finset ι)
    (size : ι → Nat) (source : ι → Ordered3Graph Nat)
    (hn : ∀ i ∈ J, n ≤ size i)
    (colour : ∀ i, (Fin (size i) → Nat) → Fin colors) :
    ∃ f : Nat → Nat, ExactTR G.graph G.graph n f ∧
      ∀ i ∈ J, ∀ a b : Nat → Nat,
        FiniteTR (source i) G.graph (size i) n a →
        FiniteTR (source i) G.graph (size i) n b →
        colour i (fun t => f (a t.val)) = colour i (fun t => f (b t.val)) := by
  classical
  have aux : ∀ K : Finset ι, K ⊆ J →
      ∃ f : Nat → Nat, ExactTR G.graph G.graph n f ∧
        ∀ i ∈ K, ∀ a b : Nat → Nat,
          FiniteTR (source i) G.graph (size i) n a →
          FiniteTR (source i) G.graph (size i) n b →
          colour i (fun t => f (a t.val)) = colour i (fun t => f (b t.val)) := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨id,ExactTR.identity G.graph n,?_⟩
      simp
    | @insert i K hi ih =>
      intro hK
      have hiJ := hK (Finset.mem_insert_self i K)
      have hsize := hn i hiJ
      have hsub : K ⊆ J := fun j hj => hK (Finset.mem_insert_of_mem hj)
      obtain ⟨f,hf,hprev⟩ := ih hsub
      by_cases he : SamePrefix (source i) G.graph n
      · obtain ⟨g,hg,k,hmono⟩ := fullTR_Ramsey G (source i) (size i) n colors
          (fun v => colour i (fun t => f (v t))) he
        refine ⟨f ∘ g,hf.comp hg,?_⟩
        intro j hj a b ha hb
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (hmono a ha).trans (hmono b hb).symm
        · exact hprev j hj (g ∘ a) (g ∘ b) (FiniteTR.postcomp hg ha) (FiniteTR.postcomp hg hb)
      · refine ⟨f,hf,?_⟩
        intro j hj a b ha hb
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (he (ha.prefix_agreement hsize)).elim
        · exact hprev j hj a b ha hb
  exact aux J (fun _ h => h)

/-- One map works for every finite graph extending the stem
and every tail size at most d. The code is not a hypothetical
enumeration of realizable types: all Boolean tables are included. -/
theorem bounded_tail_fullTR (G : GenericEnumerated3Graph)
    (n d colors : Nat) [NeZero colors]
    (colour : ∀ h, (Fin h → Nat) → Fin colors) :
    ∃ f : Nat → Nat, ExactTR G.graph G.graph n f ∧
      ∀ k ≤ d, ∀ H : Ordered3Graph Nat, ∀ a b : Nat → Nat,
        FiniteTR H G.graph (n+k) n a → FiniteTR H G.graph (n+k) n b →
        colour (n+k) (fun t => f (a t.val)) =
          colour (n+k) (fun t => f (b t.val)) := by
  classical
  let ι := Σ k : Fin (d+1), ShapeCode (n+k.val)
  let size : ι → Nat := fun i => n+i.1.val
  let source : ι → Ordered3Graph Nat := fun i => shapeGraph (size i) i.2
  obtain ⟨f,hf,hm⟩ := finite_family_fullTR G n colors (Finset.univ : Finset ι)
    size source (fun i _ => Nat.le_add_right n i.1.val) (fun i => colour (size i))
  refine ⟨f,hf,?_⟩
  intro k hk H a b ha hb
  let i : ι := ⟨⟨k,by omega⟩,shapeCode H (n+k)⟩
  have he : SamePrefix H (source i) (n+k) := shapeCode_correct H (n+k)
  exact hm i (Finset.mem_univ _) a b (FiniteTR.change_source he ha) (FiniteTR.change_source he hb)

end ThreeUniformDiaries.DenseMatrix
