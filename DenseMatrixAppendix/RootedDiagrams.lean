import DenseMatrixAppendix.IntrinsicLocal

/-!
# Adjoining a fixed initial segment to an exact TR image

This construction is independent of RoleDiary. In particular the
enlarged hypergraph need not be a diary. Normalize its edge relation
on non-increasing triples: this gives literal graph equality from
the finite rooted type data in the next module.
-/
namespace ThreeUniformDiaries.DenseMatrix.Appendix
open Ordered3Graph Frontier

namespace RootedDiagrams

/-- A monotone map crosses a fixed finite cut exactly once. -/
theorem exists_cut (a : Nat → Nat) (ha : StrictMono a) (c : Nat) :
    ∃ k, k ≤ c ∧ ∀ i, i < k ↔ a i < c := by
  let h : ∃ i, c ≤ a i := ⟨c,strictMono_nat_ge a ha c⟩
  refine ⟨Nat.find h,Nat.find_min' h (strictMono_nat_ge a ha c),?_⟩
  intro i
  constructor
  · intro hi
    exact Nat.lt_of_not_ge (Nat.find_min h hi)
  · intro hi
    by_contra hn
    exact (not_lt_of_ge ((Nat.find_spec h).trans
      (ha.monotone (Nat.le_of_not_gt hn)))) hi

/-- Increasing enumeration of the union of the initial segment c
and the image of a. Here k is the source cut determined by c. -/
def unionMap (c k : Nat) (a : Nat → Nat) (i : Nat) : Nat :=
  if i < c then i else a (k+(i-c))

/-- The marking identifies the embedded source inside that union. -/
def marking (c k : Nat) (a : Nat → Nat) (i : Nat) : Nat :=
  if i < k then a i else c+(i-k)

theorem unionMap_fixed (c k : Nat) (a : Nat → Nat) {i : Nat} (hi : i < c) :
    unionMap c k a i = i := if_pos hi

theorem unionMap_tail (c k : Nat) (a : Nat → Nat) {i : Nat} (hi : c ≤ i) :
    unionMap c k a i = a (k+(i-c)) := if_neg (not_lt_of_ge hi)

theorem marking_fixed (c k : Nat) (a : Nat → Nat) {i : Nat} (hi : i < k) :
    marking c k a i = a i := if_pos hi

theorem marking_tail (c k : Nat) (a : Nat → Nat) {i : Nat} (hi : k ≤ i) :
    marking c k a i = c+(i-k) := if_neg (not_lt_of_ge hi)

theorem unionMap_mono {a : Nat → Nat} (ha : StrictMono a) {c k : Nat}
    (hk : ∀ i, i < k ↔ a i < c) : StrictMono (unionMap c k a) := by
  intro i j hij
  by_cases hj : j < c
  · rw [unionMap_fixed c k a (hij.trans hj),unionMap_fixed c k a hj]
    exact hij
  · have hj' := Nat.le_of_not_gt hj
    rw [unionMap_tail c k a hj']
    by_cases hi : i < c
    · rw [unionMap_fixed c k a hi]
      have h := Nat.le_of_not_gt (fun h => (by omega : ¬ k+(j-c) < k)
        ((hk _).mpr h))
      exact hi.trans_le h
    · have hi' := Nat.le_of_not_gt hi
      rw [unionMap_tail c k a hi']
      exact ha (by omega)

theorem marking_mono {a : Nat → Nat} (ha : StrictMono a) {c k : Nat}
    (hk : ∀ i, i < k ↔ a i < c) : StrictMono (marking c k a) := by
  intro i j hij
  by_cases hj : j < k
  · rw [marking_fixed c k a (hij.trans hj),marking_fixed c k a hj]
    exact ha hij
  · rw [marking_tail c k a (Nat.le_of_not_gt hj)]
    by_cases hi : i < k
    · rw [marking_fixed c k a hi]
      exact ((hk i).mp hi).trans_le (by omega)
    · rw [marking_tail c k a (Nat.le_of_not_gt hi)]
      omega

theorem union_marking (c k : Nat) (a : Nat → Nat)
    (hk : ∀ i, i < k ↔ a i < c) (i : Nat) :
    unionMap c k a (marking c k a i) = a i := by
  by_cases hi : i < k
  · rw [marking_fixed c k a hi,unionMap_fixed c k a ((hk i).mp hi)]
  · have hi' := Nat.le_of_not_gt hi
    rw [marking_tail c k a hi',unionMap_tail c k a (by omega)]
    congr 1
    omega

theorem marking_surj_tail (c k : Nat) (a : Nat → Nat) (i : Nat)
    (hi : c ≤ i) : ∃ j, marking c k a j = i := by
  refine ⟨k+(i-c),?_⟩
  rw [marking_tail c k a (by omega)]
  omega

/-- Reflection of full types under an induced increasing map,
without any type-respecting hypothesis on that map. -/
theorem reflect_one {H L : Ordered3Graph Nat} (t : H.Embedding L)
    {i x y : Nat} (hx : i ≤ x) (hy : i ≤ y)
    (h : L.SameOneTypeBelow (t i) (t x) (t y)) :
    H.SameOneTypeBelow i x y := by
  intro a b hab hb
  exact (t.edge_iff hab (hb.trans_le hx)).trans
    ((h (t.strictMono hab) (t.strictMono hb)).trans
      (t.edge_iff hab (hb.trans_le hy)).symm)

theorem reflect_two {H L : Ordered3Graph Nat} (t : H.Embedding L)
    {i x y z w : Nat} (hx : i ≤ x) (hz : i ≤ z)
    (hxy : x < y) (hzw : z < w)
    (h : L.SameTwoTypeBelow (t i) (t x) (t y) (t z) (t w)) :
    H.SameTwoTypeBelow i x y z w := by
  refine ⟨reflect_one t hx hz h.1,
    reflect_one t (hx.trans hxy.le) (hz.trans hzw.le) h.2.1,?_⟩
  intro a ha
  exact (t.edge_iff (ha.trans_le hx) hxy).trans
    ((h.2.2 (t.strictMono ha)).trans
      (t.edge_iff (ha.trans_le hz) hzw).symm)

/-- Abstract prefix-union lemma. The factor t covers every vertex
of L beyond c; u fixes c; and their composite is exact TR.
Consequently u is exact TR. No completeness or split witnesses
for L are needed. -/
theorem prefix_union_exact {H L K : Ordered3Graph Nat}
    (u : L.Embedding K) (t : H.Embedding L) (c n : Nat)
    (hf : ExactTR H K n (u.toFun ∘ t.toFun))
    (hfix : ∀ i < c, u i = i)
    (htail : ∀ i, c ≤ i → ∃ j, t j = i) :
    ExactTR L K c u.toFun := by
  have hone (i x y : Nat) (hx : i ≤ x) (hy : i ≤ y)
      (h : L.SameOneTypeBelow i x y) :
      K.SameOneTypeBelow (u i) (u x) (u y) := by
    by_cases hi : i < c
    · rw [hfix i hi]
      intro a b hab hb
      have ha := hfix a (hab.trans (hb.trans hi))
      have hb' := hfix b (hb.trans hi)
      have he := (u.edge_iff hab (hb.trans_le hx)).symm.trans
        ((h hab hb).trans (u.edge_iff hab (hb.trans_le hy)))
      rwa [ha,hb'] at he
    · have hi' := Nat.le_of_not_gt hi
      obtain ⟨j,hj⟩ := htail i hi'
      obtain ⟨x',he⟩ := htail x (hi'.trans hx)
      obtain ⟨y',he'⟩ := htail y (hi'.trans hy)
      rw [← hj,← he,← he'] at h ⊢
      have hjx : j ≤ x' := t.strictMono.le_iff_le.mp
        (by rwa [hj,he])
      have hjy : j ≤ y' := t.strictMono.le_iff_le.mp
        (by rwa [hj,he'])
      exact (hf.typeRespecting.1 j x' y' hjx hjy).mp
        (reflect_one t hjx hjy h)
  have htwo (i x y z w : Nat) (hx : i ≤ x) (hxy : x < y)
      (hz : i ≤ z) (hzw : z < w)
      (h : L.SameTwoTypeBelow i x y z w) :
      K.SameTwoTypeBelow (u i) (u x) (u y) (u z) (u w) := by
    by_cases hi : i < c
    · refine ⟨hone i x z hx hz h.1,
        hone i y w (hx.trans hxy.le) (hz.trans hzw.le) h.2.1,?_⟩
      rw [hfix i hi]
      intro a ha
      have he := (u.edge_iff (ha.trans_le hx) hxy).symm.trans
        ((h.2.2 ha).trans (u.edge_iff (ha.trans_le hz) hzw))
      rwa [hfix a (ha.trans hi)] at he
    · have hi' := Nat.le_of_not_gt hi
      obtain ⟨j,hj⟩ := htail i hi'
      obtain ⟨x',he⟩ := htail x (hi'.trans hx)
      obtain ⟨y',he'⟩ := htail y (hi'.trans (hx.trans hxy.le))
      obtain ⟨z',hg⟩ := htail z (hi'.trans hz)
      obtain ⟨w',hg'⟩ := htail w (hi'.trans (hz.trans hzw.le))
      rw [← hj,← he,← he',← hg,← hg'] at h ⊢
      have hjx : j ≤ x' := t.strictMono.le_iff_le.mp (by rwa [hj,he])
      have hjz : j ≤ z' := t.strictMono.le_iff_le.mp (by rwa [hj,hg])
      have hxy' : x' < y' := t.strictMono.lt_iff_lt.mp (by rwa [he,he'])
      have hzw' : z' < w' := t.strictMono.lt_iff_lt.mp (by rwa [hg,hg'])
      exact (hf.typeRespecting.2 j x' y' z' w' hjx hxy' hjz hzw').mp
        (reflect_two t hjx hjz hxy' hzw' h)
  refine ⟨u.strictMono,hfix,fun _ _ _ hab hbc => u.edge_iff hab hbc,?_,?_⟩
  · exact oneMeet_of_forward L K u hone
  · exact twoMeet_of_forward L K u htwo

/-- Normalize to increasing triples, so equal diagrams can later
be identified by literal equality of structures. -/
def diagram (K : Ordered3Graph Nat) (u : Nat → Nat) : Ordered3Graph Nat :=
  ⟨fun i j k => i < j ∧ j < k ∧ K.edge (u i) (u j) (u k)⟩

def unionEmb (K : Ordered3Graph Nat) (u : Nat → Nat) (hu : StrictMono u) :
    (diagram K u).Embedding K :=
  ⟨u,hu,fun hab hbc => ⟨fun h => h.2.2,fun h => ⟨hab,hbc,h⟩⟩⟩

def markEmb {H K : Ordered3Graph Nat} {a : Nat → Nat} {n c k : Nat}
    (ha : ExactTR H K n a) (hk : ∀ i, i < k ↔ a i < c) :
    H.Embedding (diagram K (unionMap c k a)) :=
  ⟨marking c k a,marking_mono ha.1 hk,by
    intro i j l hij hjl
    change H.edge i j l ↔
      marking c k a i < marking c k a j ∧
      marking c k a j < marking c k a l ∧
      K.edge (unionMap c k a (marking c k a i))
        (unionMap c k a (marking c k a j))
        (unionMap c k a (marking c k a l))
    rw [union_marking c k a hk,union_marking c k a hk,union_marking c k a hk]
    exact (ha.2.2.1 i j l hij hjl).trans
      ⟨fun h => ⟨marking_mono ha.1 hk hij,marking_mono ha.1 hk hjl,h⟩,
        fun h => h.2.2⟩⟩

/-- The actual increasing enumeration of the marked union is
exact TR, with precisely the given fixed ambient initial segment. -/
theorem union_exact {H K : Ordered3Graph Nat} {a : Nat → Nat}
    {n c k : Nat} (ha : ExactTR H K n a) (hk : ∀ i, i < k ↔ a i < c) :
    ExactTR (diagram K (unionMap c k a)) K c (unionMap c k a) := by
  let u := unionEmb K (unionMap c k a) (unionMap_mono ha.1 hk)
  let t := markEmb ha hk
  have he : u.toFun ∘ t.toFun = a := by
    funext i
    exact union_marking c k a hk i
  exact prefix_union_exact u t c n (he.symm ▸ ha)
    (fun i hi => unionMap_fixed c k a hi)
    (fun i hi => marking_surj_tail c k a i hi)

/-- The marked source also has its actual full meets, by cancellation
of exact embeddings. -/
theorem marking_exact {H K : Ordered3Graph Nat} {a : Nat → Nat}
    {n c k : Nat} (ha : ExactTR H K n a) (hk : ∀ i, i < k ↔ a i < c) :
    ExactTR H (diagram K (unionMap c k a)) 0 (marking c k a) := by
  have hu := union_exact ha hk
  have hsub : Set.range a ⊆ Set.range (unionMap c k a) := by
    rintro y ⟨i,rfl⟩
    exact ⟨marking c k a i,union_marking c k a hk i⟩
  obtain ⟨t,ht,he⟩ := factor_of_range_subset
    (hu.weaken (Nat.zero_le c)) (ha.weaken (Nat.zero_le n)) hsub
  have ht' : t = marking c k a := by
    funext i
    apply hu.1.injective
    have hh := congrFun he i
    exact hh.symm.trans (union_marking c k a hk i).symm
  rwa [ht'] at ht

end RootedDiagrams
end ThreeUniformDiaries.DenseMatrix.Appendix
