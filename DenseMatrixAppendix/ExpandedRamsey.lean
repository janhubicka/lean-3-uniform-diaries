import DenseMatrixAppendix.ExpandedTransfer
import DenseMatrixAppendix.AnchoredRamsey

/-! Countable-domain part of the infinite-dimensional big Ramsey
structure corollary in the manuscript. The finite-domain case is
already provided by BigRamseyStructure.expanded_ramsey. -/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority SupportLanguage
namespace ExpandedTransfer

theorem countable_expanded_souslin {K : Ordered3Graph Nat}
    (E : RoleDiary K) (hu : UniversalRange K {x | IsLeaf K x})
    (X : Set Nat) (hX : ∀ x ∈ X, IsLeaf K x) (hinf : X.Infinite)
    (colors : Nat) (χ : Emb K X → Fin colors)
    (hχ : ∀ k, LeafSouslin {a | χ a = k}) :
    ∃ g : Nat → Nat, ∃ hg : ExactTR K K 3 g, ∃ k : Fin colors,
      ∀ a : Emb K X, χ (postcompose E g hg a) = k := by
  obtain ⟨f,D,hf,hs,hl⟩ := CountableSupport.countable_support E X hX hinf
  exact expanded_of_diary D E (supportEquiv hf.1 hs hl)
    (supportEquiv_relation D E hf hs hl) colors
    (fun χ' hχ' => countable_diary_souslin D E hu colors χ' hχ') χ hχ

end ExpandedTransfer
end ThreeUniformDiaries.DenseMatrix.Appendix
