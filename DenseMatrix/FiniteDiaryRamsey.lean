import DenseMatrix.CanonicalPartition
import ThreeUniformDiaries.DiaryFiniteExactImageSupport

/-!
# Finite diaries are Ramsey, from the new canonical partition.

A finite embedding is a function on its genuine finite domain,
not a total continuation to Nat. Its leaf images determine its
entire support and its increasing enumeration. Thus a colouring
of such maps descends to a colouring of the finite leaf sets
having that diary. The exact TR self-map supplied by the new
canonical partition gives the desired monochromatic family.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

namespace FiniteDiaryRamsey

def Maps (H K : Ordered3Graph Nat) (n : Nat) : Type :=
  {v : Fin n → Nat // ∃ f : Nat → Nat, FiniteMeetEmbedding H K n f ∧
    ∀ i : Fin n, v i = f i.val}

variable {H K : Ordered3Graph Nat} {n : Nat}

noncomputable def total (v : Maps H K n) : Nat → Nat :=
  Classical.choose v.property

theorem total_spec (v : Maps H K n) :
    FiniteMeetEmbedding H K n (total v) ∧ ∀ i : Fin n, v.val i = total v i.val :=
  Classical.choose_spec v.property

def postcompose (g : Nat → Nat) (hg : ExactTR K K 3 g) (v : Maps H K n) :
    Maps H K n :=
  ⟨fun i => g (v.val i),⟨g ∘ total v,finiteMeet_postcomp (total_spec v).1 hg,
    fun i => congrArg g ((total_spec v).2 i)⟩⟩

noncomputable def leaves (v : Maps H K n) : LeafSets K (frameLeaves H n).card := by
  classical
  let A := frameLeaves H n
  let f := total v
  have hf := (total_spec v).1
  refine ⟨A.image f,Finset.card_image_of_injective _ hf.strictMono.injective,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  have hh := (mem_frameLeaves H n i).mp hi
  exact (hf.leaf_iff i hh.1 hh.2.1).mpr hh.2.2

/-- The choice of total continuation has no effect on the
leaf set. This proof only compares values on the finite frame. -/
theorem leaves_eq (v : Maps H K n) (f : Nat → Nat)
    (h : ∀ i : Fin n, v.val i = f i.val) :
    (leaves v).val = (frameLeaves H n).image f := by
  classical
  change (frameLeaves H n).image (total v) = _
  apply Finset.image_congr
  intro i hi
  have hlt := ((mem_frameLeaves H n i).mp hi).2.1
  exact ((total_spec v).2 ⟨i,hlt⟩).symm.trans (h ⟨i,hlt⟩)

theorem leaves_injective (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n) :
    Function.Injective (leaves (H := H) (K := K) (n := n)) := by
  intro v w he
  let S := finiteLeafMeetSupport K (leaves v).val
  have hV : (Finset.range n).image (total v) = S :=
    (total_spec v).1.range_eq_image_leafMeetSupport D hn (frameLeaves H n)
      (mem_frameLeaves H n)
  have hW : (Finset.range n).image (total w) = S := by
    have h := (total_spec w).1.range_eq_image_leafMeetSupport D hn (frameLeaves H n)
      (mem_frameLeaves H n)
    change (Finset.range n).image (total w) = finiteLeafMeetSupport K (leaves w).val at h
    rw [← he] at h
    exact h
  have hEq := increasing_enum_unique S n (total v) (total w)
    (fun i j hij _ => (total_spec v).1.strictMono hij)
    (fun i j hij _ => (total_spec w).1.strictMono hij) hV hW
  apply Subtype.ext
  funext i
  exact ((total_spec v).2 i).trans ((hEq i.val i.isLt).trans ((total_spec w).2 i).symm)

theorem same_diary_shape (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n)
    (v w : Maps H K n) :
    leafShape K (frameLeaves H n).card (leaves v) =
      leafShape K (frameLeaves H n).card (leaves w) := by
  obtain ⟨hv,hv'⟩ := finite_support_recovers_source D hn (total_spec v).1
  obtain ⟨hw,hw'⟩ := finite_support_recovers_source D hn (total_spec w).1
  exact leafShape_eq_of_support (leaves v) (leaves w) (hv.trans hw.symm) (hv'.trans hw'.symm)

theorem leaves_postcompose (g : Nat → Nat) (hg : ExactTR K K 3 g)
    (hl : ∀ x, IsLeaf K x → IsLeaf K (g x)) (v : Maps H K n) :
    leaves (postcompose g hg v) = LeafSets.map g hg.1.injective hl (leaves v) := by
  classical
  apply Subtype.ext
  have he := leaves_eq (postcompose g hg v) (g ∘ total v)
    (fun i => congrArg g ((total_spec v).2 i))
  change (leaves (postcompose g hg v)).val = ((frameLeaves H n).image (total v)).image g
  rw [he,Finset.image_image]

theorem diaries_ramsey (D : FiniteRoleDiaryBlock H n) (hn : 3 ≤ n)
    (E : RoleDiary K) (hu : UniversalRange K {x | IsLeaf K x})
    (colors : Nat) [NeZero colors] (χ : Maps H K n → Fin colors) :
    ∃ g : Nat → Nat, ∃ hg : ExactTR K K 3 g,
      ∀ v w : Maps H K n, χ (postcompose g hg v) = χ (postcompose g hg w) := by
  classical
  let m := (frameLeaves H n).card
  let colour : LeafSets K m → Fin colors := fun L =>
    if h : ∃ v : Maps H K n, leaves v = L then χ (Classical.choose h)
    else ⟨0,Nat.pos_of_ne_zero (NeZero.ne colors)⟩
  have he (v : Maps H K n) : colour (leaves v) = χ v := by
    have h : ∃ w : Maps H K n, leaves w = leaves v := ⟨v,rfl⟩
    unfold colour
    rw [dif_pos h]
    exact congrArg χ (leaves_injective D hn (Classical.choose_spec h))
  obtain ⟨g,hg,hl,hχ⟩ := CanonicalPartition.canonical E m colors colour hu
  refine ⟨g,hg,?_⟩
  intro v w
  have hs := same_diary_shape D hn (postcompose g hg v) (postcompose g hg w)
  rw [leaves_postcompose g hg hl v,leaves_postcompose g hg hl w] at hs
  have h := hχ (leaves v) (leaves w) hs
  rw [← leaves_postcompose g hg hl v,← leaves_postcompose g hg hl w,he,he] at h
  exact h

end FiniteDiaryRamsey
end ThreeUniformDiaries.DenseMatrix
