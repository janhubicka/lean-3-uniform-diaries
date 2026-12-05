import DenseMatrix.CountableSupportClosure
import DenseMatrixAppendix.BlockBoundary
import DenseMatrixAppendix.AmbientObstruction

/-!
# A diary with trivial first-leaf stabiliser

Choose one leaf of each even block 2i+6. A private odd column
2i+3 separates the i-th leaf from all later leaves, before the
preceding leaf is coded. The even columns still realise an arbitrary
enumerated 3-graph. Pass to the leaf support using the audited
countable support construction.

This module addresses the structural core of the new counterexample.
It does not yet formalise the arbitrary two-colouring of the discrete
Ellentuck space or the final Borel partition-regularity corollary.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph DiaryLeafPriority BlockLabels Frontier

namespace DiscreteDiary

def leafLength (i : Nat) : Nat := 2*i+3+3

def separatingColumn (i : Nat) : Nat := 2*i+3

noncomputable def bits (H : Ordered3Graph Nat) (x j a : Nat) : Bool :=
  if a = 0 then decide (j = separatingColumn x)
  else if 6 ≤ a ∧ 6 ≤ j ∧ a % 2 = 0 ∧ j % 2 = 0 then
    edgeBit H ((a-6)/2) ((j-6)/2) x
  else false

def tableFrom (b : Nat → Nat → Bool) : (n : Nat) → Table (n+3)
  | 0 => zeroTable 3
  | n+1 => append (n+3) (tableFrom b n) (fun a => b (n+3) a.val)

theorem tableFrom_permitted (b : Nat → Nat → Bool) (n : Nat) :
    Permitted (n+3) (tableFrom b n) := by
  induction n with
  | zero => exact zero_permitted 3
  | succ n ih => exact permitted_append (n+3) (by omega) _ ih _

theorem tableFrom_read (b : Nat → Nat → Bool) (n j a : Nat)
    (hj : 3 ≤ j) (hjn : j < n+3) (ha : a < j) :
    columnBit (n+3) (tableFrom b n) j a = b j a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : j = n+3
    · subst j
      change columnBit (n+3+1) (append (n+3) (tableFrom b n)
        (fun t => b (n+3) t.val)) (n+3) a = _
      rw [columnBit_append_new _ _ _ _ ha]
    · have hlt : j < n+3 := by omega
      change columnBit (n+3+1) (append (n+3) (tableFrom b n)
        (fun t => b (n+3) t.val)) j a = _
      rw [columnBit_append_old _ _ _ _ _ hlt]
      exact ih hlt

noncomputable def earlyLabel (H : Ordered3Graph Nat) (x : Nat) : Label :=
  ⟨leafLength x,tableFrom (bits H x) (2*x+3),
    by unfold leafLength; omega,tableFrom_permitted (bits H x) _⟩

theorem earlyLabel_read (H : Ordered3Graph Nat) (x j a : Nat)
    (hj : 3 ≤ j) (hjn : j < leafLength x) (ha : a < j) :
    columnBit (earlyLabel H x).length (earlyLabel H x).data j a = bits H x j a :=
  tableFrom_read (bits H x) (2*x+3) j a hj hjn ha

theorem bits_at_sep (H : Ordered3Graph Nat) (i x : Nat) :
    bits H x (separatingColumn i) 0 = decide (i = x) := by
  have he : separatingColumn i = separatingColumn x ↔ i = x := by
    unfold separatingColumn
    omega
  simp [bits,he]

theorem bits_at_leaf (H : Ordered3Graph Nat) (i j x : Nat) :
    bits H x (leafLength j) (leafLength i) = edgeBit H i j x := by
  have ha : 6 ≤ leafLength i := by unfold leafLength; omega
  have hb : 6 ≤ leafLength j := by unfold leafLength; omega
  have hia : leafLength i % 2 = 0 := by unfold leafLength; omega
  have hjb : leafLength j % 2 = 0 := by unfold leafLength; omega
  have hi : (leafLength i-6)/2 = i := by unfold leafLength; omega
  have hj : (leafLength j-6)/2 = j := by unfold leafLength; omega
  simp [bits,show leafLength i ≠ 0 by omega,ha,hb,hia,hjb,hi,hj]

noncomputable def earlyLeaf (H : Ordered3Graph Nat) (i : Nat) : Nat :=
  leafVertex (earlyLabel H i)

theorem earlyLeaf_mono (H : Ordered3Graph Nat) : StrictMono (earlyLeaf H) := by
  intro i j hij
  apply (leafVertex_lt_iff _ _).mpr
  exact Or.inl (show leafLength i < leafLength j by unfold leafLength; omega)

theorem earlyLeaf_role (H : Ordered3Graph Nat) (i : Nat) :
    IsLeaf blockGraph (earlyLeaf H i) := leaf_role _

theorem earlyLeaf_edges (H : Ordered3Graph Nat) (i j k : Nat) (hij : i < j)
    (hjk : j < k) : H.edge i j k ↔
      blockGraph.edge (earlyLeaf H i) (earlyLeaf H j) (earlyLeaf H k) := by
  have h1 : (earlyLabel H i).length < (earlyLabel H j).length := by
    change leafLength i < leafLength j
    unfold leafLength
    omega
  have h2 : (earlyLabel H j).length < (earlyLabel H k).length := by
    change leafLength j < leafLength k
    unfold leafLength
    omega
  change H.edge i j k ↔ blockGraph.edge (leafVertex (earlyLabel H i))
    (leafVertex (earlyLabel H j)) (leafVertex (earlyLabel H k))
  rw [leaf_edge_iff _ _ _ (Or.inl h1) (Or.inl h2)]
  have he : normalEdge (earlyLabel H i) (earlyLabel H j) (earlyLabel H k) =
      edgeBit H i j k := by
    unfold normalEdge
    rw [if_pos ⟨h1,h2⟩]
    change columnBit (earlyLabel H k).length (earlyLabel H k).data
      (leafLength j) (leafLength i) = _
    rw [earlyLabel_read H k (leafLength j) (leafLength i)
      (by unfold leafLength; omega) h2 h1,bits_at_leaf]
  rw [he]
  classical
  simp [edgeBit]

theorem earlyLeaf_embedding (H : Ordered3Graph Nat) :
    ∃ e : H.Embedding blockGraph, e.toFun = earlyLeaf H :=
  ⟨⟨earlyLeaf H,earlyLeaf_mono H,fun i j k hij hjk =>
    earlyLeaf_edges H i j k hij hjk⟩,rfl⟩

/-- The private column is already visible at the beginning of
the block of the preceding leaf. -/
theorem earlyLeaf_meet (H : Ordered3Graph Nat) (i j : Nat) (hi : 0 < i)
    (hij : i < j) :
    blockGraph.oneMeetLevel (earlyLeaf H i) (earlyLeaf H j) < earlyLeaf H (i-1) := by
  let n := 2*i+1
  let a : Active (n+3) := ⟨earlyLabel H i,by
    change n+3 ≤ leafLength i
    unfold n leafLength
    omega⟩
  let b : Active (n+3) := ⟨earlyLabel H j,by
    change n+3 ≤ leafLength j
    unfold n leafLength
    omega⟩
  have hsep : separatingColumn i < n+3 := by
    unfold separatingColumn n
    omega
  have hread (x : Nat) (hx : i ≤ x) :
      columnBit (earlyLabel H x).length (earlyLabel H x).data
        (separatingColumn i) 0 = decide (i = x) := by
    rw [earlyLabel_read H x _ _
      (by unfold separatingColumn; omega)
      (by unfold leafLength separatingColumn; omega)
      (by unfold separatingColumn; omega),bits_at_sep]
  have hne : ¬ blockGraph.SameOneTypeBelow (BlockBoundary.start n)
      (earlyLeaf H i) (earlyLeaf H j) := by
    intro ht
    have hc : oldClass (n+3) a = oldClass (n+3) b :=
      (BlockBoundary.one_types n a b).mp ht
    have hbit := congrArg (fun t : Table (n+3) =>
      columnBit (n+3) t (separatingColumn i) 0) hc
    change columnBit (n+3) (restrictTable (n+3) a.val.length a.property a.val.data)
      (separatingColumn i) 0 =
      columnBit (n+3) (restrictTable (n+3) b.val.length b.property b.val.data)
      (separatingColumn i) 0 at hbit
    rw [columnBit_prefix a.property a.val.data _ _ hsep,
      columnBit_prefix b.property b.val.data _ _ hsep] at hbit
    change columnBit (earlyLabel H i).length (earlyLabel H i).data (separatingColumn i) 0 =
      columnBit (earlyLabel H j).length (earlyLabel H j).data (separatingColumn i) 0 at hbit
    rw [hread i le_rfl,hread j hij.le] at hbit
    simpa [ne_of_lt hij] using hbit
  have ha : BlockBoundary.start n ≤ earlyLeaf H i :=
    (BlockBoundary.active_iff n a.val).mpr a.property
  have hb : BlockBoundary.start n ≤ earlyLeaf H j :=
    (BlockBoundary.active_iff n b.val).mpr b.property
  have hm : blockGraph.oneMeetLevel (earlyLeaf H i) (earlyLeaf H j) <
      BlockBoundary.start n := by
    apply Nat.lt_of_not_ge
    intro h
    exact hne ((oneAgreement_iff_le_meet blockGraph _ _ _ (le_min ha hb)).mpr h)
  have hc : BlockBoundary.start n ≤ earlyLeaf H (i-1) := by
    apply (BlockBoundary.active_iff n (earlyLabel H (i-1))).mpr
    change n+3 ≤ leafLength (i-1)
    unfold n leafLength
    omega
  exact hm.trans_le hc

/-- Exact support extraction of the special leaf set. -/
theorem exists_early_meet_diary (H : Ordered3Graph Nat) :
    ∃ K : Ordered3Graph Nat, RoleDiary K ∧ ∃ a : H.Embedding K,
      (∀ i, IsLeaf K (a i)) ∧ (∀ v, IsLeaf K v → ∃ i, a i = v) ∧
      (∀ i j, 0 < i → i < j → K.oneMeetLevel (a i) (a j) < a (i-1)) := by
  classical
  obtain ⟨e,he⟩ := earlyLeaf_embedding H
  let X : Set Nat := Set.range e.toFun
  have hX : ∀ x ∈ X, IsLeaf blockGraph x := by
    rintro _ ⟨i,rfl⟩
    change IsLeaf blockGraph (e.toFun i)
    rw [he]
    exact earlyLeaf_role H i
  have hinf : X.Infinite := Set.infinite_range_of_injective e.strictMono.injective
  obtain ⟨f,D,hf,hr,hl⟩ := CountableSupport.countable_support blockDiary X hX hinf
  have hex (i : Nat) : ∃ j, f j = e i := by
    have hm := CountableSupport.leaf_mem blockGraph X (e i) ⟨i,rfl⟩
    rw [← hr] at hm
    exact hm
  let a : Nat → Nat := fun i => Classical.choose (hex i)
  have ha (i : Nat) : f (a i) = e i := Classical.choose_spec (hex i)
  have ham : StrictMono a := by
    intro i j hij
    apply hf.1.lt_iff_lt.mp
    rw [ha,ha]
    exact e.strictMono hij
  let A : H.Embedding (blockGraph.pullback f) :=
    ⟨a,ham,by
      intro i j k hij hjk
      change H.edge i j k ↔ blockGraph.edge (f (a i)) (f (a j)) (f (a k))
      rw [ha,ha,ha]
      exact e.edge_iff hij hjk⟩
  refine ⟨_,D,A,?_,?_,?_⟩
  · intro i
    apply (hl (a i)).mpr
    rw [ha]
    exact ⟨i,rfl⟩
  · intro v hv
    obtain ⟨i,hi⟩ := (hl v).mp hv
    exact ⟨i,hf.1.injective ((ha i).trans hi)⟩
  · intro i j hi hij
    change (blockGraph.pullback f).oneMeetLevel (a i) (a j) < a (i-1)
    apply hf.1.lt_iff_lt.mp
    rw [← hf.2.2.2.1,ha,ha,ha]
    change blockGraph.oneMeetLevel (e.toFun i) (e.toFun j) < e.toFun (i-1)
    rw [he]
    exact earlyLeaf_meet H i j hi hij

theorem fixed_below {f : Nat → Nat} (hf : StrictMono f) (c : Nat)
    (hc : f c = c) : ∀ i ≤ c, f i = i := by
  induction c with
  | zero =>
    intro i hi
    have he : i = 0 := by omega
    subst i
    exact hc
  | succ c ih =>
    intro i hi
    by_cases he : i = c+1
    · simpa only [he] using hc
    · have hlt := hf (Nat.lt_succ_self c)
      change f c < f (c+1) at hlt
      change f (c+1) = c+1 at hc
      have hge := strictMono_nat_ge f hf c
      have hfix : f c = c := by omega
      exact ih hfix i (by omega)

/-- No diary axiom beyond the leaf predicate and exact TR is
needed for the induction once the early-meet property holds. -/
theorem first_leaf_stabiliser {K : Ordered3Graph Nat} (e : Nat → Nat)
    (hem : StrictMono e) (hLeaf : ∀ i, IsLeaf K (e i))
    (hsurj : ∀ v, IsLeaf K v → ∃ i, e i = v)
    (hearly : ∀ i j, 0 < i → i < j → K.oneMeetLevel (e i) (e j) < e (i-1))
    {f : Nat → Nat} (hf : ExactTR K K 3 f) (h0 : f (e 0) = e 0) :
    f = id := by
  have hall (i : Nat) : f (e i) = e i := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      have hl := (leaf_role_iff hf.embedding hf.2.1 (hLeaf (i+1)).1).mp
        (hLeaf (i+1))
      obtain ⟨j,hj⟩ := hsurj _ hl
      change e j = f (e (i+1)) at hj
      have hge := strictMono_nat_ge f hf.1 (e (i+1))
      have hge' : i+1 ≤ j := by
        apply hem.le_iff_le.mp
        rw [hj]
        exact hge
      have heq : i+1 = j := by
        by_contra hn
        have hlt : i+1 < j := by omega
        have hf' : ExactTR K K (e i) f :=
          ⟨hf.1,fun v hv => fixed_below hf.1 (e i) ih v hv.le,hf.2.2⟩
        have ht := one_fixed (e i) hf' (e (i+1)) (hem (Nat.lt_succ_self i)).le
        rw [← hj] at ht
        have hm := (oneAgreement_iff_le_meet K _ _ _
          (le_min (hem (Nat.lt_succ_self i)).le
            (hem.monotone (by omega : i ≤ j)))).mp ht
        have hbad := hearly (i+1) j (by omega) hlt
        have hbad' : K.oneMeetLevel (e (i+1)) (e j) < e i := by
          simpa using hbad
        exact (not_lt_of_ge (show e i ≤ K.oneMeetLevel (e (i+1)) (e j) from hm)) hbad'
      rw [← heq] at hj
      exact hj.symm
  funext v
  exact fixed_below hf.1 (e v) (hall v) v (strictMono_nat_ge e hem v)

/-- Exact ordered leaf-reduct existence with a trivial first-leaf
stabiliser. This is the structural conclusion in the new paper. -/
theorem exists_isolated_diary (H : Ordered3Graph Nat) :
    ∃ K : Ordered3Graph Nat, RoleDiary K ∧ ∃ a : H.Embedding K,
      (∀ i, IsLeaf K (a i)) ∧ (∀ v, IsLeaf K v → ∃ i, a i = v) ∧
      (∀ f, ExactTR K K 3 f → f (a 0) = a 0 → f = id) := by
  obtain ⟨K,D,a,hl,hs,hm⟩ := exists_early_meet_diary H
  exact ⟨K,D,a,hl,hs,fun _ hf h0 =>
    first_leaf_stabiliser a.toFun a.strictMono hl hs hm hf h0⟩

/-- The actual neighbourhood at each copy is a singleton, once
the recorded source prefix contains the first leaf. -/
theorem singleton_neighborhood {K : Ordered3Graph Nat} {v c : Nat}
    (hc : 3 ≤ c) (hvc : v < c)
    (hisol : ∀ f, ExactTR K K 3 f → f v = v → f = id)
    {p : Nat → Nat} (hp : ExactTR K K 3 p) :
    IntrinsicAt K c p p = {p} := by
  ext z
  constructor
  · intro hz
    obtain ⟨e,he,heq⟩ := factor_fixes_prefix hp hz.1 c hz.2.1
      (fun i hi => (hz.2.2.1 i hi).symm)
    have h := hisol e (he.weaken hc) (he.2.1 v hvc)
    rw [h] at heq
    change z = p
    simpa using heq
  · intro hz
    have he : z = p := hz
    subst z
    exact intrinsicAt_self hp c

end DiscreteDiary
end ThreeUniformDiaries.DenseMatrix.Appendix
