import ThreeUniformDiaries.DiaryFiniteInducedMeetsCore
import ThreeUniformDiaries.DiaryFiniteGenericLeafUnavoidability

/-! The old generic leaf-range corollary. The local finite meet
transport has been split into DiaryFiniteInducedMeetsCore so
that the dense-matrix upper bound does not import this proof. -/
namespace ThreeUniformDiaries
namespace DiaryLeafPriority

/-- Stronger finite lower-bound assertion using the manuscript's
actual full diary-embedding notion, not just a leaf preembedding.
The same specified generic image still contains all source leaves. -/
theorem exists_finiteDiary_full_embedding_in_generic_leaf_range
    {A T : Ordered3Graph Nat} {n : Nat}
    (DA : FiniteRoleDiaryBlock A n)
    (G : GenericEnumerated3Graph)
    (F : Ordered3Graph.UnorderedEmbedding G.graph T)
    (hFleaf : ∀ u, IsLeaf T (F u))
    (DT : RoleDiary T) :
    ∃ f : Nat → Nat,
      FiniteMeetEmbedding A T n f ∧
      (∀ u : Nat, 3 ≤ u → u < n → IsLeaf A u →
        ∃ t : Nat, f u = F t) := by
  obtain ⟨m,f,P,hInduced,hLeafRange⟩ :=
    exists_finiteDiary_copy_in_generic_leaf_range
      DA G F hFleaf DT
  exact ⟨f, P.toMeetEmbedding_into_countable DA DT hInduced,
    hLeafRange⟩

end DiaryLeafPriority
end ThreeUniformDiaries
