import DenseMatrix.FiniteDiaryCheck
import DenseMatrix.SharpFiniteFrameCounts

/-!
# Compact finite frame codes for the genuine diary count

The principal degree theorem uses padded shape codes with a coarse
support bound. Numerical calculations should not enumerate that enormous
Boolean function space. This adapter proves a bijection with normalized
finite edge tables of a prescribed smaller size bound, once that bound
has been proved for all genuine m-leaf diaries.

No enumeration algorithm or numerical count is assumed here.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority FiniteMarkingTorsor

namespace CompactDiaryCodes
open FiniteDiaryCheck

abbrev Frame (B : Nat) := Σ n : Fin (B+1), Table n.val

def Normalized {n : Nat} (t : Table n) : Prop :=
  ∀ a b c : Fin n, t a b c = bit t a.val b.val c.val

theorem encode_normalized {H : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) : Normalized (encode H n) := by
  classical
  intro a b c
  have hG := decode_encode D
  have h : (graph (encode H n)).edge a.val b.val c.val ↔
      H.edge a.val b.val c.val := by rw [hG]
  apply (FlipPartitions.bool_eq_iff _ _).mpr
  have hE : encode H n a b c = true ↔ H.edge a.val b.val c.val := by
    simp [encode,shapeCode,edgeBit]
  exact hE.trans h.symm

theorem normalized_ext {n : Nat} {s t : Table n}
    (hs : Normalized s) (ht : Normalized t) (he : graph s = graph t) : s = t := by
  funext a b c
  rw [hs a b c,ht a b c]
  apply (FlipPartitions.bool_eq_iff _ _).mpr
  change (graph s).edge a.val b.val c.val ↔ (graph t).edge a.val b.val c.val
  rw [he]

noncomputable def pack {B m : Nat} (hB : B ≤ supportBound m) (c : Frame B) :
    BoundedShape (supportBound m) :=
  finiteDiaryCode (graph c.2) c.1.val m ((Nat.lt_succ_iff.mp c.1.isLt).trans hB)

theorem pack_length {B m : Nat} (hB : B ≤ supportBound m) (c : Frame B) :
    (pack hB c).1.val = c.1.val := rfl

theorem pack_graph {B m : Nat} (hB : B ≤ supportBound m) (c : Frame B)
    (D : FiniteRoleDiaryBlock (graph c.2) c.1.val) :
    boundedShapeGraph (pack hB c) = graph c.2 :=
  finiteDiaryCode_graph D ((Nat.lt_succ_iff.mp c.1.isLt).trans hB)

/-- An actual compact code, with no redundant out-of-frame edge bits. -/
def Good {B m : Nat} (A : Presentation m) (hB : B ≤ supportBound m)
    (c : Frame B) : Prop :=
  Normalized c.2 ∧ Valid c.2 ∧
    (frameLeaves (graph c.2) c.1.val).card = m ∧ copyPredicate m A (pack hB c)

theorem pack_mem {B m : Nat} (A : Presentation m) (hB : B ≤ supportBound m)
    (c : Frame B) (hc : Good A hB c) :
    pack hB c ∈ genuineDiaryTypes m A := by
  have D := valid_to_diary c.2 hc.2.1
  apply (mem_genuineDiaryTypes m A _).mpr
  refine ⟨?_,hc.2.2.2⟩
  unfold GenuineShape
  rw [pack_length,pack_graph hB c D]
  exact ⟨D.prediary.frame.length_ge_three,D,hc.2.2.1⟩

theorem pack_injective {B m : Nat} (A : Presentation m) (hB : B ≤ supportBound m)
    (c d : Frame B) (hc : Good A hB c) (hd : Good A hB d)
    (he : pack hB c = pack hB d) : c = d := by
  have hn : c.1 = d.1 := Fin.ext (congrArg (fun p : BoundedShape (supportBound m) => p.1.val) he)
  have hg : graph c.2 = graph d.2 := by
    rw [← pack_graph hB c (valid_to_diary c.2 hc.2.1),
      ← pack_graph hB d (valid_to_diary d.2 hd.2.1),he]
  cases c with
  | mk n s =>
    cases d with
    | mk k t =>
      change n = k at hn
      subst k
      have hs : Normalized s := hc.1
      have ht : Normalized t := hd.1
      change graph s = graph t at hg
      have hst := normalized_ext hs ht hg
      subst t
      rfl

/-- Every genuine shape below the sharper bound is the packed
normalization of its literal finite diary frame. -/
theorem pack_surjective {B m : Nat} (A : Presentation m) (hB : B ≤ supportBound m)
    (hsmall : ∀ c ∈ genuineDiaryTypes m A, c.1.val ≤ B)
    (c : BoundedShape (supportBound m)) (hc : c ∈ genuineDiaryTypes m A) :
    ∃ d : Frame B, Good A hB d ∧ pack hB d = c := by
  classical
  obtain ⟨hG,hcopy⟩ := (mem_genuineDiaryTypes m A c).mp hc
  let H := boundedShapeGraph c
  let n := c.1.val
  let D : FiniteRoleDiaryBlock H n := hG.2.1
  let d : Frame B := ⟨⟨n,Nat.lt_succ_of_le (hsmall c hc)⟩,encode H n⟩
  have hg : graph d.2 = H := decode_encode D
  have hD : FiniteRoleDiaryBlock (graph d.2) d.1.val := by
    change FiniteRoleDiaryBlock (graph d.2) n
    rw [hg]
    exact D
  have he : pack hB d = c := by
    apply Prod.ext
    · apply Fin.ext
      rfl
    · have hh := pack_graph hB d hD
      rw [hg] at hh
      exact (shapeCode_bounded _ (pack hB d)).symm.trans
        ((congrArg (fun G => shapeCode G (supportBound m)) hh).trans (shapeCode_bounded _ c))
  refine ⟨d,⟨encode_normalized D,diary_to_valid d.2 hD,?_,?_⟩,he⟩
  · change (frameLeaves (graph d.2) n).card = m
    rw [hg]
    exact hG.2.2
  · rw [he]
    exact hcopy

noncomputable def compactEquiv {B m : Nat} (A : Presentation m) (hB : B ≤ supportBound m)
    (hsmall : ∀ c ∈ genuineDiaryTypes m A, c.1.val ≤ B) :
    {c : Frame B // Good A hB c} ≃ ↥(genuineDiaryTypes m A) := by
  classical
  apply Equiv.ofBijective (fun c => ⟨pack hB c.val,pack_mem A hB c.val c.property⟩)
  constructor
  · intro c d h
    exact Subtype.ext (pack_injective A hB c.val d.val c.property d.property
      (congrArg Subtype.val h))
  · intro c
    obtain ⟨d,hd,he⟩ := pack_surjective A hB hsmall c.val c.property
    exact ⟨⟨d,hd⟩,Subtype.ext he⟩

/-- Count a compact code domain rather than the padded graph universe. -/
theorem compact_card {B m : Nat} (A : Presentation m) (hB : B ≤ supportBound m)
    (hsmall : ∀ c ∈ genuineDiaryTypes m A, c.1.val ≤ B) :
    Nat.card {c : Frame B // Good A hB c} = (genuineDiaryTypes m A).card := by
  rw [Nat.card_congr (compactEquiv A hB hsmall),Nat.card_eq_fintype_card]
  simp

/-- Three leaves, two singleton splits and at most two pair splits
give at most ten vertices including the three initial markers. -/
theorem three_leaf_bound (A : Presentation 3) (c : BoundedShape (supportBound 3))
    (hc : c ∈ genuineDiaryTypes 3 A) : c.1.val ≤ 10 := by
  obtain ⟨hG,_⟩ := (mem_genuineDiaryTypes 3 A c).mp hc
  let H := boundedShapeGraph c
  let n := c.1.val
  have D : FiniteRoleDiaryBlock H n := hG.2.1
  have hn : 3 ≤ n := hG.1
  have hm : (frameLeaves H n).card = 3 := hG.2.2
  have he : Finset.range n =
      ((Finset.range 3 ∪ frameLeaves H n) ∪ SharpSplitCounts.frameOneSplits H n) ∪
        SharpSplitCounts.frameTwoSplits H n := by
    ext x
    simp only [Finset.mem_range,Finset.mem_union,mem_frameLeaves,
      SharpSplitCounts.mem_frameOneSplits,SharpSplitCounts.mem_frameTwoSplits]
    constructor
    · intro hx
      by_cases h : x < 3
      · exact Or.inl (Or.inl (Or.inl h))
      · rcases D.prediary.role_valid x (by omega) hx with hL | h1 | h2
        · exact Or.inl (Or.inl (Or.inr ⟨hL.1,hx,hL⟩))
        · exact Or.inl (Or.inr ⟨h1.1,hx,h1⟩)
        · exact Or.inr ⟨h2.1,hx,h2⟩
    · rintro (((h | h) | h) | h)
      · omega
      · exact h.2.1
      · exact h.2.1
      · exact h.2.1
  have h1 := Finset.card_union_le (Finset.range 3) (frameLeaves H n)
  have h2 := Finset.card_union_le (Finset.range 3 ∪ frameLeaves H n)
    (SharpSplitCounts.frameOneSplits H n)
  have h3 := Finset.card_union_le
    ((Finset.range 3 ∪ frameLeaves H n) ∪ SharpSplitCounts.frameOneSplits H n)
    (SharpSplitCounts.frameTwoSplits H n)
  rw [← he,Finset.card_range] at h3
  rw [Finset.card_range] at h1
  have hs := (SharpSplitCounts.finite_sharp_split_counts D hn).1
  have ht := SharpSplitCounts.finite_pair_split_bound_strong D hn
  rw [hm] at hs ht h1
  have hb : (3 : Nat).choose 2 - 1 = 2 := by decide
  rw [hb] at ht
  change n ≤ 10
  omega

theorem three_leaf_compact_card (A : Presentation 3) :
    Nat.card {c : Frame 10 // Good A (by decide : 10 ≤ supportBound 3) c} =
      (genuineDiaryTypes 3 A).card :=
  compact_card A (by decide) (three_leaf_bound A)

end CompactDiaryCodes
end ThreeUniformDiaries.DenseMatrix
