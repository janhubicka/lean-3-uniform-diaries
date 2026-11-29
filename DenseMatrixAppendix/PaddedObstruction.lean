import DenseMatrixAppendix.PaddedCopies
import DenseMatrix.CountableUnavoidability

/-!
# Negative appendix conclusions and genuine block branching

The generic certificate and the conditional ideal contradiction are
now connected to the actual interleaved padded copies. A separate
tail-shift construction supplies the branching witness for complete
block cuts, without using any abstract amalgamation axiom.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority BlockLabels Projection Frontier
namespace Padding

theorem universal_future_leaf {H : Ordered3Graph Nat}
    (hu : UniversalRange H {x | IsLeaf H x}) (c : Nat) :
    ∃ x, c ≤ x ∧ IsLeaf H x := by
  obtain ⟨F,hF⟩ := hu
  by_contra hn
  have hsub : Set.range F.toFun ⊆ Set.Iio c := by
    rintro y ⟨i,rfl⟩
    by_contra h
    exact hn ⟨F i,Nat.le_of_not_gt h,hF i⟩
  exact (Set.infinite_range_of_injective F.inj) ((Set.finite_Iio c).subset hsub)

theorem universal_certificate {H : Ordered3Graph Nat} (D : RoleDiary H)
    (hu : UniversalRange H {x | IsLeaf H x}) (c : Nat) (hc : 3 < c) :
    Nonempty (SpectatorCertificate H blockGraph c) := by
  obtain ⟨x,hx,hl⟩ := universal_future_leaf hu c
  exact ⟨padded_certificate H D c hc x hx hl⟩

theorem universal_no_depth_amalgamation {H : Ordered3Graph Nat} (D : RoleDiary H)
    (hu : UniversalRange H {x | IsLeaf H x}) (c : Nat) (hc : 3 < c)
    (P : PrefixDepth H c) :
    ∃ f m, ExactTR H H 3 f ∧ P.depth f = some m ∧
      ∀ j, ExactTR H H (P.cuts m) j →
        ¬ IntrinsicAt H c f j ⊆ IntrinsicAt H c f f := by
  obtain ⟨W⟩ := universal_certificate D hu c hc
  obtain ⟨b,hb,_⟩ := countable_unavoidability blockDiary D _ (fun _ h => h) hu
  exact certificate_no_depth_amalgamation W hc.le hb P

theorem universal_no_ideal {H : Ordered3Graph Nat} (D : RoleDiary H)
    (hu : UniversalRange H {x | IsLeaf H x}) (c d : Nat) (hc : 3 < c)
    (hd : 0 < d) (hbranch : IntrinsicBranching H c d id id)
    (P : PrefixDepth H c) : IsEmpty (PrefixIdeal H c d P) := by
  obtain ⟨W⟩ := universal_certificate D hu c hc
  obtain ⟨b,hb,_⟩ := countable_unavoidability blockDiary D _ (fun _ h => h) hu
  exact certificate_no_ideal W hc.le hd hb hbranch P

def tailLevels (c N i : Nat) : Nat := if i < c then i else i+N

theorem tailLevels_strict (c N : Nat) : StrictMono (tailLevels c N) := by
  intro i j hij
  by_cases hi : i < c <;> by_cases hj : j < c <;>
    simp [tailLevels,hi,hj] <;> omega

theorem tailLevels_fixed (c N i : Nat) (hi : i < c) : tailLevels c N i = i :=
  if_pos hi

/-- The first non-fixed source vertex can be sent above any
given bound at a complete block cut. -/
theorem block_tail_above (k B : Nat) :
    ∃ f : Nat → Nat, ExactTR blockGraph blockGraph (BlockBoundary.start k) f ∧
      B < f (BlockBoundary.start k) := by
  let c := BlockBoundary.start k
  have hc : 3 ≤ c := BlockBoundary.start_ge_three k
  let l := tailLevels c (B+1)
  let hm := tailLevels_strict c (B+1)
  have hz : l 0 = 0 := tailLevels_fixed c (B+1) 0 (by omega)
  let S := selection l hm hz zeroBit zeroColumn
  have hs := selection_extends l hm hz zeroBit zeroColumn
  have hf : ∀ i < c, S.level i = i := tailLevels_fixed c (B+1)
  let A := blockBase k
  let f := fullAction A blockGraph S hs hf blockDiary
    (blockBase_faithful k) (blockBase_markers k)
  have hex : ExactTR blockGraph blockGraph c f :=
    fullAction_exact A blockGraph S hs hf blockDiary
      (blockBase_faithful k) (blockBase_markers k) (block_correctCut k) (block_past k S hs hf)
  refine ⟨f,hex,?_⟩
  let e := chosen A blockGraph S hs hf blockDiary
    (blockBase_faithful k) (blockBase_markers k) c le_rfl
  have he : f c = vertex e.event :=
    fullAction_tail A blockGraph S hs hf blockDiary
      (blockBase_faithful k) (blockBase_markers k) c le_rfl
  have hg := e.grade
  change e.event.1 + 3 = k+3+(l c-c) at hg
  have hl : l c = c+(B+1) := by simp [l,tailLevels]
  have hbound := (strictMono_nat_ge BlockBoundary.start BlockBoundary.start_strictMono e.event.1).trans
    (BlockBoundary.start_le e.event.1 e.event.2)
  omega

theorem block_cut_branching (k d : Nat) (hd : BlockBoundary.start k < d) :
    IntrinsicBranching blockGraph (BlockBoundary.start k) d id id := by
  let c := BlockBoundary.start k
  have hc : 3 ≤ c := BlockBoundary.start_ge_three k
  have hid : ExactTR blockGraph blockGraph 3 id :=
    ⟨strictMono_id,fun _ _ => rfl,fun _ _ _ _ _ => Iff.rfl,
      fun _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨f,hf,hbig⟩ := block_tail_above k c
  have hf3 := hf.weaken hc
  have hA : SameApprox blockGraph blockGraph c id f :=
    sameApprox_precompose_fixed blockDiary blockDiary hid c hc hf
  refine ⟨id,f,intrinsicAt_self hid c,⟨hf3,?_,hA⟩,?_⟩
  · intro y _
    exact ⟨y,rfl⟩
  · intro he
    have h := he.1 c hd
    change c = f c at h
    omega

theorem block_no_ideal (k d : Nat) (hc : 3 < BlockBoundary.start k)
    (hd : BlockBoundary.start k < d)
    (P : PrefixDepth blockGraph (BlockBoundary.start k)) :
    IsEmpty (PrefixIdeal blockGraph (BlockBoundary.start k) d P) :=
  universal_no_ideal blockDiary block_universal_range _ d hc (by omega)
    (block_cut_branching k d hd) P

end Padding
end ThreeUniformDiaries.DenseMatrix.Appendix
