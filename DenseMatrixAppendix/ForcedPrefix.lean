import DenseMatrixAppendix.AmbientObstruction

/-!
# Prefix containment forced by nonempty amalgamation

This is a separate, generic implication. If the tail can be moved
past any prescribed bound while fixing a given cut, A.3(1) at that
cut forces inclusion of the distinguished finite prefix. We do not
presuppose a particular finitisation or A.3(2).
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority Frontier

/-- A source cut admitting arbitrarily large first tail vertices. -/
def TailMovable (H : Ordered3Graph Nat) (m : Nat) : Prop :=
  ∀ B : Nat, ∃ j : Nat → Nat, ExactTR H H m j ∧ B < j m

/-- The literal necessary consequence of A.3(1), at one depth. -/
def NonemptyAtDepth (H K : Ordered3Graph Nat) (p a : Nat → Nat)
    (c m : Nat) : Prop :=
  ∀ z, ExactTR H K 3 z → Set.range z ⊆ Set.range p →
    SameApprox H K m p z → (AmbientAt H K c a z).Nonempty

theorem tail_avoids {H : Ordered3Graph Nat} {m v : Nat}
    (hm : m ≤ v) (h : TailMovable H m) :
    ∃ j : Nat → Nat, ExactTR H H m j ∧ v ∉ Set.range j := by
  obtain ⟨j,hj,hbig⟩ := h v
  refine ⟨j,hj,?_⟩
  rintro ⟨i,hi⟩
  by_cases hlt : i < m
  · have he := hj.2.1 i hlt
    omega
  · have hle := hj.1.monotone (Nat.le_of_not_gt hlt)
    omega

/-- If a compatible approximation has depth m, and A.3(1) holds
at that depth, the entire distinguished prefix is present at m.
The proof applies inside an arbitrary external ambient diary. -/
theorem forced_prefix_of_nonempty {H K : Ordered3Graph Nat}
    {p a : Nat → Nat} (hp : ExactTR H K 3 p) (ha : ExactTR H K 3 a)
    (hsub : Set.range a ⊆ Set.range p) (c m : Nat) (hm : 3 ≤ m)
    (htail : TailMovable H m) (hA3 : NonemptyAtDepth H K p a c m) :
    ∀ i < c, ∃ j < m, a i = p j := by
  obtain ⟨f,hf,rfl⟩ := factor_of_range_subset hp ha hsub
  intro i hi
  by_cases hlt : f i < m
  · exact ⟨f i,hlt,rfl⟩
  · obtain ⟨j,hj,hnot⟩ := tail_avoids (Nat.le_of_not_gt hlt) htail
    have hz := hp.comp (hj.weaken hm)
    have hzsub : Set.range (p ∘ j) ⊆ Set.range p := by
      rintro y ⟨x,rfl⟩
      exact ⟨j x,rfl⟩
    have happrox := (factor_same_approx hp hz m hm hzsub).mpr ⟨j,hj,rfl⟩
    obtain ⟨t,ht⟩ := hA3 (p ∘ j) hz hzsub happrox
    have htmem : (p ∘ f) i ∈ Set.range (p ∘ j) :=
      ht.2.1 ⟨i,(ht.2.2.1 i hi).symm⟩
    obtain ⟨x,hx⟩ := htmem
    exact (hnot ⟨x,hp.1.injective hx⟩).elim

/-- Package the necessary consequences of A.2 and A.3(1) into
the prefix-depth data used by the checked obstruction. -/
def ambientPrefixDepth_of_nonempty {H K : Ordered3Graph Nat}
    {p : Nat → Nat} (hp : ExactTR H K 3 p) (c : Nat)
    (cuts : Nat → Nat) (hcuts : ∀ m, 3 ≤ cuts m)
    (depth : (Nat → Nat) → Option Nat)
    (hfinite : ∀ a, ExactTR H K 3 a → Set.range a ⊆ Set.range p →
      ∃ m, depth a = some m)
    (htail : ∀ m, TailMovable H (cuts m))
    (hA3 : ∀ a m, ExactTR H K 3 a → Set.range a ⊆ Set.range p →
      depth a = some m → NonemptyAtDepth H K p a c (cuts m)) :
    AmbientPrefixDepth H K p c where
  cuts := cuts
  cuts_ge_three := hcuts
  depth := depth
  finite_depth := hfinite
  contains_prefix := fun a m ha hsub hdep =>
    forced_prefix_of_nonempty hp ha hsub c (cuts m) (hcuts m)
      (htail m) (hA3 a m ha hsub hdep)

/-- The conditional external-ambient obstruction requires only
movable tails and the finite-depth and nonempty-amalgamation
consequences, without assuming prefix containment separately. -/
theorem no_amalgamation_of_nonempty {H K L : Ordered3Graph Nat}
    {c : Nat} (W : SpectatorCertificate H K c) (hc : 3 ≤ c)
    {b p : Nat → Nat} (hb : ExactTR K H 3 b) (hp : ExactTR H L 3 p)
    (cuts : Nat → Nat) (hcuts : ∀ m, 3 ≤ cuts m)
    (depth : (Nat → Nat) → Option Nat)
    (hfinite : ∀ a, ExactTR H L 3 a → Set.range a ⊆ Set.range p →
      ∃ m, depth a = some m)
    (htail : ∀ m, TailMovable H (cuts m))
    (hA3 : ∀ a m, ExactTR H L 3 a → Set.range a ⊆ Set.range p →
      depth a = some m → NonemptyAtDepth H L p a c (cuts m)) :
    ∃ a m, ExactTR H L 3 a ∧ Set.range a ⊆ Set.range p ∧ depth a = some m ∧
      ∀ z, ExactTR H L 3 z → Set.range z ⊆ Set.range p →
        SameApprox H L (cuts m) p z →
        ¬ AmbientAt H L c a z ⊆ AmbientAt H L c a a :=
  ambient_no_depth_amalgamation W hc hb hp
    (ambientPrefixDepth_of_nonempty hp c cuts hcuts depth hfinite htail hA3)

end ThreeUniformDiaries.DenseMatrix.Appendix
