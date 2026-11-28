import DenseMatrix.FiniteStemMaps
import DenseMatrix.MappedBranch
import DenseMatrix.UniversalPrefix

/-!
# Raw vertex action and finite prefix compatibility

The actual mapped enumeration branch is the union of its
compatible mapped histories. Its nonempty prefix at a selected
vertex is precisely the immediate-child hat map. All compatible
raw vertices share ONE universal map to the generic hypergraph.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph

theorem enumEntry_ext {n : Nat} {p q : EnumHistory n}
    (h : ∀ i (hi : i < n), enumEntry n p i hi = enumEntry n q i hi) : p = q := by
  induction n with
  | zero =>
    change Unit at p q
    cases p
    cases q
    rfl
  | succ n ih =>
    change EnumHistory n × OneHistory n at p q
    apply Prod.ext
    · apply ih
      intro i hi
      have hh := h i (hi.trans (Nat.lt_succ_self n))
      simpa [enumEntry,show i ≠ n by omega] using hh
    · have hh := h n (Nat.lt_succ_self n)
      simpa [enumEntry] using hh

theorem enumEntry_branchPrefix (b : (k : Nat) → OneHistory k)
    (n i : Nat) (hi : i < n) : enumEntry n (branchPrefix b n) i hi = b i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i = n
    · subst i
      simp [enumEntry,branchPrefix,enumChild]
    · have hlt : i < n := by omega
      simpa [enumEntry,branchPrefix,enumChild,he] using ih hlt

namespace RawBranchNode

def asHistoryNode (p : RawBranchNode) : enumTower.Node :=
  enumTower.nodeAt (p.last+1) p.history

theorem asHistoryNode_injective : Function.Injective asHistoryNode := by
  intro p q h
  rcases p with ⟨i,s⟩
  rcases q with ⟨j,t⟩
  have hh : i+1 = j+1 := congrArg HistoryTower.Node.rank h
  have he : i = j := by omega
  subst j
  have hst : s = t := enumTower.nodeAt_injective _ h
  cases hst
  rfl

end RawBranchNode

namespace HistorySelection

def hatRaw (S : HistorySelection) (p : RawBranchNode) : RawBranchNode :=
  ⟨S.level p.last,S.mapVertex p.last p.history⟩

theorem hatRaw_node (S : HistorySelection) (i : Nat) (p : EnumHistory (i+1)) :
    (S.hatRaw ⟨i,p⟩).asHistoryNode = S.hatNode i p := rfl

theorem mappedBranch_prefix (S : HistorySelection) (hs : S.Extends)
    (H : Ordered3Graph Nat) {j n : Nat} (hj : j ≤ S.level n) :
    branchPrefix (S.mappedBranch H) j =
      restrictEnum j (S.level n) hj (S.mapEnum n (enumHistory H n)) := by
  apply enumEntry_ext
  intro k hk
  calc
    enumEntry j (branchPrefix (S.mappedBranch H) j) k hk = S.mappedBranch H k :=
      enumEntry_branchPrefix _ j k hk
    _ = enumEntry (S.level n) (S.mapEnum n (enumHistory H n)) k (hk.trans_le hj) :=
      S.mappedBranch_read hs H k n (hk.trans_le hj)
    _ = enumEntry j (restrictEnum j (S.level n) hj (S.mapEnum n (enumHistory H n))) k hk :=
      (enumEntry_restrict hj hk _).symm

theorem mappedBranch_hat (S : HistorySelection) (hs : S.Extends)
    (H : Ordered3Graph Nat) (i : Nat) :
    rawBranchNode (S.mappedBranch H) (S.level i) =
      S.hatRaw (rawBranchNode (fun k => oneHistory H k k) i) := by
  apply RawBranchNode.asHistoryNode_injective
  -- The following is an equality of dependent histories at the same rank.
  change enumTower.nodeAt (S.level i+1) (branchPrefix (S.mappedBranch H) (S.level i+1)) =
    enumTower.nodeAt (S.level i+1) (S.mapVertex i (branchPrefix (fun k => oneHistory H k k) (i+1)))
  apply congrArg (enumTower.nodeAt (S.level i+1))
  have hh : S.level i+1 ≤ S.level (i+1) := S.increasing (Nat.lt_succ_self i)
  calc
    branchPrefix (S.mappedBranch H) (S.level i+1) =
        restrictEnum (S.level i+1) (S.level (i+1)) hh
          (S.mapEnum (i+1) (enumHistory H (i+1))) :=
      S.mappedBranch_prefix hs H hh
    _ = S.mapVertex i (enumHistory H (i+1)) := hs.enum i _
    _ = S.mapVertex i (branchPrefix (fun k => oneHistory H k k) (i+1)) :=
      congrArg (S.mapVertex i) (branchPrefix_canonical H (i+1)).symm

theorem mappedBranch_fixed_prefix (S : HistorySelection) (hs : S.Extends)
    (H : Ordered3Graph Nat) (n : Nat) (hfix : ∀ i < n, S.level i = i) :
    branchPrefix (S.mappedBranch H) n = enumHistory H n := by
  cases n with
  | zero => rfl
  | succ n =>
    have hh := S.mappedBranch_hat hs H n
    have hnode := congrArg RawBranchNode.asHistoryNode hh
    change enumTower.nodeAt (S.level n+1) (branchPrefix (S.mappedBranch H) (S.level n+1)) =
      S.hatNode n (branchPrefix (fun k => oneHistory H k k) (n+1)) at hnode
    rw [branchPrefix_canonical] at hnode
    have hhat := S.fixed_hat hs (n+1) hfix n (enumHistory H (n+1)) (by omega)
    have he : S.level n = n := hfix n (by omega)
    have hfinal := hnode.trans hhat
    -- Generalize the selected cut before eliminating the equality.
    exact enumTower.nodeAt_injective (n+1) (by simpa only [he] using hfinal)

end HistorySelection

/-- Equality of the canonical initial history of two graphs follows
from equality of increasing triples on the prescribed prefix. -/
theorem pairHistory_prefix_agree (H K : Ordered3Graph Nat) (n : Nat)
    (he : ∀ i x y, i < x → x < y → y < n → (H.edge i x y ↔ K.edge i x y))
    (i x y : Nat) (hi : i ≤ x) (hxy : x < y) (hy : y < n) :
    pairHistory H i x y = pairHistory K i x y := by
  induction i generalizing x y with
  | zero => rfl
  | succ i ih =>
    have hix : i < x := by omega
    have hiy : i < y := hix.trans hxy
    have hb : edgeBit H i x y = edgeBit K i x y := by
      classical
      simp [edgeBit,he i x y hix hxy hy]
    change (pairHistory H i x y,pairHistory H i i x,pairHistory H i i y,edgeBit H i x y) =
      (pairHistory K i x y,pairHistory K i i x,pairHistory K i i y,edgeBit K i x y)
    rw [ih x y hix.le hxy hy,ih i x (le_refl _) hix (hxy.trans hy),
      ih i y (le_refl _) hiy hy,hb]

theorem oneHistory_prefix_agree (H K : Ordered3Graph Nat) (n : Nat)
    (he : ∀ i x y, i < x → x < y → y < n → (H.edge i x y ↔ K.edge i x y))
    (i x : Nat) (hi : i ≤ x) (hx : x < n) :
    oneHistory H i x = oneHistory K i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hix : i < x := by omega
    change (oneHistory H i x,pairHistory H i i x) =
      (oneHistory K i x,pairHistory K i i x)
    rw [ih hix.le,pairHistory_prefix_agree H K n he i i x (le_refl _) hix hx]

theorem enumHistory_prefix_agree (H K : Ordered3Graph Nat) (n : Nat)
    (he : ∀ i x y, i < x → x < y → y < n → (H.edge i x y ↔ K.edge i x y)) :
    enumHistory H n = enumHistory K n := by
  have h : ∀ i ≤ n, enumHistory H i = enumHistory K i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      change (enumHistory H i,oneHistory H i i) = (enumHistory K i,oneHistory K i i)
      rw [ih (by omega),oneHistory_prefix_agree H K n he i i (le_refl _) (by omega)]
  exact h n (le_refl _)

namespace RawPrefixCone

/-- Totalize the common universal node map outside its actual
domain. The arbitrary value is never used on compatible branches. -/
noncomputable def rawValue (G : GenericEnumerated3Graph) (n : Nat)
    (hn : 0 < n) (p : RawBranchNode) : Nat := by
  classical
  exact if h : p.Compatible (genericBase G) n then
    universalMap G n hn ((enumeration (genericBase G) n).symm ⟨p,h⟩)
  else 0

theorem rawValue_branch (G : GenericEnumerated3Graph) (n : Nat) (hn : 0 < n)
    (b : (k : Nat) → OneHistory k)
    (hb : branchPrefix b n = branchPrefix (genericBase G) n) (i : Nat) :
    rawValue G n hn (rawBranchNode b i) = universalBranch G n hn b hb i := by
  classical
  unfold rawValue
  rw [dif_pos (RawBranchNode.compatible_branch (genericBase G) b n hb i)]
  rfl

end RawPrefixCone

end ThreeUniformDiaries.DenseMatrix
