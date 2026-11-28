import DenseMatrix.DiarySupportTransport
import DenseMatrix.DiaryIncidenceEmbedding
import DenseMatrix.TRAlgebra

/-!
# Lift from bounded-arity comparisons and edge tests

The tests are on literal support terms, not on abstract expansion
types. Every comparison uses at most eight leaves. Every possible
edge of a diary uses at most one split and two leaves, so its test
uses at most six leaves. The order on terms makes the lift well
defined, while the marker tests reflect the roles; all permitted
edge shapes then give inducedness in both directions.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

namespace SupportTestLift

def OnLeaves (H : Ordered3Graph Nat) (t : SupportTerm) : Prop :=
  t.Valid ∧ ∀ a ∈ t.leaves, IsLeaf H a

theorem marker_on (H : Ordered3Graph Nat) (i : Fin 3) :
    OnLeaves H (.marker i) := by
  simp [OnLeaves,SupportTerm.Valid,SupportTerm.leaves]

theorem leaf_on {H : Ordered3Graph Nat} (x : Nat) (hx : IsLeaf H x) :
    OnLeaves H (.leaf x) := by
  simp [OnLeaves,SupportTerm.Valid,SupportTerm.leaves,hx]

theorem one_on {H : Ordered3Graph Nat} (x y : Nat) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    OnLeaves H (.one x y) := by
  refine ⟨trivial,?_⟩
  intro a ha
  simp [SupportTerm.leaves] at ha
  rcases ha with rfl | rfl <;> assumption

theorem two_on {H : Ordered3Graph Nat} (x y z w : Nat) (hxy : x < y) (hzw : z < w)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) (hw : IsLeaf H w) :
    OnLeaves H (.two x y z w) := by
  refine ⟨⟨hxy,hzw⟩,?_⟩
  intro a ha
  simp [SupportTerm.leaves] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> assumption

structure Tests (H K : Ordered3Graph Nat) (f : Nat → Nat) : Prop where
  leaf : ∀ x, IsLeaf H x → IsLeaf K (f x)
  compare : ∀ s t : SupportTerm, OnLeaves H s → OnLeaves H t →
    (s.leaves ∪ t.leaves).card ≤ 8 →
      (s.eval H < t.eval H ↔ (s.map f).eval K < (t.map f).eval K)
  edge : ∀ s t u : SupportTerm, OnLeaves H s → OnLeaves H t → OnLeaves H u →
    ((s.leaves ∪ t.leaves) ∪ u.leaves).card ≤ 6 →
      (H.edge (s.eval H) (t.eval H) (u.eval H) ↔
        K.edge ((s.map f).eval K) ((t.map f).eval K) ((u.map f).eval K))

variable {H K : Ordered3Graph Nat} (D : RoleDiary H) (f : Nat → Nat)

noncomputable def representative (v : Nat) : SupportTerm :=
  Classical.choose (show ∃ t : SupportTerm, t.Valid ∧
    (∀ a ∈ t.leaves, IsLeaf H a) ∧ t.eval H = v from whole_diary_support D v)

theorem representative_spec (v : Nat) :
    OnLeaves H (representative D v) ∧ (representative D v).eval H = v := by
  have h := Classical.choose_spec (show ∃ t : SupportTerm, t.Valid ∧
    (∀ a ∈ t.leaves, IsLeaf H a) ∧ t.eval H = v from whole_diary_support D v)
  exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩

noncomputable def lift (v : Nat) : Nat := ((representative D v).map f).eval K

variable (C : Tests H K f)
include C

theorem lift_eval (t : SupportTerm) (ht : OnLeaves H t) :
    lift (K := K) D f (t.eval H) = (t.map f).eval K := by
  let s := representative D (t.eval H)
  have hs := representative_spec D (t.eval H)
  have h1 := C.compare s t hs.1 ht (SupportTerm.comparison_support_card s t)
  have h2 := C.compare t s ht hs.1 (SupportTerm.comparison_support_card t s)
  have he : s.eval H = t.eval H := hs.2
  have hn1 : ¬ (s.map f).eval K < (t.map f).eval K := by
    intro h
    have h' := h1.mpr h
    omega
  have hn2 : ¬ (t.map f).eval K < (s.map f).eval K := by
    intro h
    have h' := h2.mpr h
    omega
  change (s.map f).eval K = (t.map f).eval K
  omega

theorem lift_mono : StrictMono (lift (K := K) D f) := by
  intro x y hxy
  let s := representative D x
  let t := representative D y
  have hs := representative_spec D x
  have ht := representative_spec D y
  have h := C.compare s t hs.1 ht.1 (SupportTerm.comparison_support_card s t)
  have he : s.eval H < t.eval H := by
    change (representative D x).eval H < (representative D y).eval H
    rw [hs.2,ht.2]
    exact hxy
  exact h.mp he

theorem lift_marker (i : Nat) (hi : i < 3) :
    lift (K := K) D f i = i :=
  lift_eval D f C (.marker ⟨i,hi⟩) (marker_on H ⟨i,hi⟩)

theorem lift_leaf (x : Nat) (hx : IsLeaf H x) :
    lift (K := K) D f x = f x :=
  lift_eval D f C (.leaf x) (leaf_on x hx)

theorem lift_one (x y : Nat) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    lift (K := K) D f (H.oneMeetLevel x y) =
      K.oneMeetLevel (lift (K := K) D f x) (lift (K := K) D f y) := by
  rw [lift_leaf D f C x hx,lift_leaf D f C y hy]
  exact lift_eval D f C (.one x y) (one_on x y hx hy)

theorem lift_two (x y z w : Nat) (hxy : x < y) (hzw : z < w)
    (hx : IsLeaf H x) (hy : IsLeaf H y) (hz : IsLeaf H z) (hw : IsLeaf H w) :
    lift (K := K) D f (H.twoMeetLevel x y z w) =
      K.twoMeetLevel (lift (K := K) D f x) (lift (K := K) D f y) (lift (K := K) D f z) (lift (K := K) D f w) := by
  rw [lift_leaf D f C x hx,lift_leaf D f C y hy,lift_leaf D f C z hz,lift_leaf D f C w hw]
  exact lift_eval D f C (.two x y z w) (two_on x y z w hxy hzw hx hy hz hw)

omit C in
theorem triple_card (s t u : SupportTerm) :
    ((s.leaves ∪ t.leaves) ∪ u.leaves).card ≤
      s.leaves.card + t.leaves.card + u.leaves.card := by
  have h1 := Finset.card_union_le s.leaves t.leaves
  have h2 := Finset.card_union_le (s.leaves ∪ t.leaves) u.leaves
  omega

theorem edge_lift (s t u : SupportTerm)
    (hs : OnLeaves H s) (ht : OnLeaves H t) (hu : OnLeaves H u)
    (hcard : ((s.leaves ∪ t.leaves) ∪ u.leaves).card ≤ 6) :
    H.edge (s.eval H) (t.eval H) (u.eval H) ↔
      K.edge (lift (K := K) D f (s.eval H)) (lift (K := K) D f (t.eval H)) (lift (K := K) D f (u.eval H)) := by
  rw [lift_eval D f C s hs,lift_eval D f C t ht,lift_eval D f C u hu]
  exact C.edge s t u hs ht hu hcard

theorem marker_edge_lift (a b : Fin 3) (x : Nat) :
    H.edge a.val b.val x ↔ K.edge a.val b.val (lift (K := K) D f x) := by
  let t := representative D x
  have ht := representative_spec D x
  have hc : (((SupportTerm.marker a).leaves ∪ (SupportTerm.marker b).leaves) ∪ t.leaves).card ≤ 6 := by
    have h := t.leaves_card
    simpa [SupportTerm.leaves] using h.trans (by decide : 4 ≤ 6)
  have he := edge_lift D f C (.marker a) (.marker b) t (marker_on H a) (marker_on H b) ht.1 hc
  change H.edge a.val b.val (t.eval H) ↔ K.edge (lift (K := K) D f a.val) (lift (K := K) D f b.val)
    (lift (K := K) D f (t.eval H)) at he
  rw [ht.2,lift_marker D f C a.val a.isLt,lift_marker D f C b.val b.isLt] at he
  exact he

theorem roles (i : Nat) :
    (IsLeaf H i ↔ IsLeaf K (lift (K := K) D f i)) ∧
      (IsOneSplit H i ↔ IsOneSplit K (lift (K := K) D f i)) ∧
      (IsTwoSplit H i ↔ IsTwoSplit K (lift (K := K) D f i)) := by
  have hge : 3 ≤ i ↔ 3 ≤ lift (K := K) D f i := by
    constructor
    · intro h
      have hlt := lift_mono D f C (show 2 < i by omega)
      rw [lift_marker D f C 2 (by decide)] at hlt
      omega
    · intro h
      by_contra hn
      have he := lift_marker D f C i (by omega)
      omega
  have h1 := marker_edge_lift D f C ⟨0,by decide⟩ ⟨1,by decide⟩ i
  have h2 := marker_edge_lift D f C ⟨0,by decide⟩ ⟨2,by decide⟩ i
  change (H.edge 0 1 i ↔ K.edge 0 1 (lift (K := K) D f i)) at h1
  change (H.edge 0 2 i ↔ K.edge 0 2 (lift (K := K) D f i)) at h2
  simp only [IsLeaf,IsOneSplit,IsTwoSplit,← hge,← h1,← h2,iff_self,and_self]

theorem one_incidence_lift (i x : Nat) (hx : IsLeaf H x) :
    H.edge 0 i x ↔ K.edge 0 (lift (K := K) D f i) (lift (K := K) D f x) := by
  let t := representative D i
  have ht := representative_spec D i
  let s : SupportTerm := .marker ⟨0,by decide⟩
  let u : SupportTerm := .leaf x
  have hc := triple_card s t u
  have htcard := t.leaves_card
  have hcard : ((s.leaves ∪ t.leaves) ∪ u.leaves).card ≤ 6 := by
    change ((s.leaves ∪ t.leaves) ∪ u.leaves).card ≤ 6
    have hs0 : s.leaves.card = 0 := rfl
    have hu1 : u.leaves.card = 1 := by change ({x} : Finset Nat).card = 1; simp
    rw [hs0,hu1] at hc
    omega
  have he := edge_lift D f C s t u (marker_on H _) ht.1 (leaf_on x hx) hcard
  change H.edge 0 (t.eval H) x ↔ K.edge (lift (K := K) D f 0) (lift (K := K) D f (t.eval H)) (lift (K := K) D f x) at he
  rw [ht.2,lift_marker D f C 0 (by decide)] at he
  exact he

theorem pair_incidence_lift (i x y : Nat) (hx : IsLeaf H x) (hy : IsLeaf H y) :
    H.edge i x y ↔ K.edge (lift (K := K) D f i) (lift (K := K) D f x) (lift (K := K) D f y) := by
  let s := representative D i
  have hs := representative_spec D i
  let t : SupportTerm := .leaf x
  let u : SupportTerm := .leaf y
  have hc := triple_card s t u
  have hscard := s.leaves_card
  have hcard : ((s.leaves ∪ t.leaves) ∪ u.leaves).card ≤ 6 := by
    have ht1 : t.leaves.card = 1 := by change ({x} : Finset Nat).card = 1; simp
    have hu1 : u.leaves.card = 1 := by change ({y} : Finset Nat).card = 1; simp
    rw [ht1,hu1] at hc
    omega
  have he := edge_lift D f C s t u hs.1 (leaf_on x hx) (leaf_on y hy) hcard
  change H.edge (s.eval H) x y ↔ K.edge (lift (K := K) D f (s.eval H)) (lift (K := K) D f x) (lift (K := K) D f y) at he
  rw [hs.2] at he
  exact he

theorem incidence_data : DiaryIncidenceEmbedding.Data H K (lift (K := K) D f) := by
  refine ⟨lift_mono D f C,lift_marker D f C,fun i => (roles D f C i).1,
    fun i => (roles D f C i).2.1,fun i => (roles D f C i).2.2,?_,?_,?_,?_⟩
  · intro i x _ _ hx
    exact one_incidence_lift D f C i x hx
  · intro i x y _ _ _ hx hy
    exact pair_incidence_lift D f C i x y hx hy
  · intro x y _ hx hy
    have he := pair_incidence_lift D f C 1 x y hx hy
    rw [lift_marker D f C 1 (by decide)] at he
    exact he
  · intro x y z _ _ hx hy hz
    exact pair_incidence_lift D f C x y z hy hz

theorem exact_lift (E : RoleDiary K) : ExactTR H K 3 (lift (K := K) D f) := by
  let P := incidence_data D f C
  let e : H.Embedding K := ⟨lift (K := K) D f,P.strictMono,by
    intro a b c hab hbc
    exact DiaryIncidenceEmbedding.induced D E _ P a b c hab hbc⟩
  obtain ⟨h1,h2⟩ := diary_embedding_of_leaf_meets D E e P.markers
    (fun x y hx hy => (lift_one D f C x y hx hy).symm)
    (fun x y z w hxy hzw hx hy hz hw => (lift_two D f C x y z w hxy hzw hx hy hz hw).symm)
  exact ⟨P.strictMono,P.markers,fun a b c hab hbc => e.edge_iff hab hbc,h1,h2⟩

omit C in
/-- The restriction to leaves of a genuine exact TR map
preserves all tests, even on support terms involving markers. -/
theorem tests_of_exactTR {H K : Ordered3Graph Nat} {g : Nat → Nat}
    (h : ExactTR H K 3 g) (ho : ∀ x y z, H.edge x y z → x < y ∧ y < z)
    (hk : ∀ x y z, K.edge x y z → x < y ∧ y < z) :
    Tests H K g := by
  have hterm (t : SupportTerm) (ht : OnLeaves H t) :
      g (t.eval H) = (t.map g).eval K :=
    SupportTerm.map_eval H K g h.2.1
      (fun a b => (h.2.2.2.1 a b).symm)
      (fun a b c d hab hcd => (h.2.2.2.2 a b c d hab hcd).symm) t ht.1
  refine ⟨fun x hx => (leaf_role_iff h.embedding h.2.1 hx.1).mp hx,?_,?_⟩
  · intro s t hs ht _
    rw [← hterm s hs,← hterm t ht]
    exact h.1.lt_iff_lt.symm
  · intro s t u hs ht hu _
    rw [← hterm s hs,← hterm t ht,← hterm u hu]
    constructor
    · intro he
      have ho' := ho _ _ _ he
      exact (h.2.2.1 _ _ _ ho'.1 ho'.2).mp he
    · intro he
      have hk' := hk _ _ _ he
      exact (h.2.2.1 _ _ _ (h.1.lt_iff_lt.mp hk'.1) (h.1.lt_iff_lt.mp hk'.2)).mpr he

include D in
theorem exists_unique_lift (E : RoleDiary K) :
    ∃! g : Nat → Nat, ExactTR H K 3 g ∧ ∀ x, IsLeaf H x → g x = f x := by
  refine ⟨lift (K := K) D f,⟨exact_lift D f C E,lift_leaf D f C⟩,?_⟩
  intro g hg
  have h := exact_lift D f C E
  exact diary_embedding_unique D g (lift (K := K) D f) hg.1.2.1 h.2.1
    (fun x y _ _ => (hg.1.2.2.2.1 x y).symm)
    (fun x y _ _ => (h.2.2.2.1 x y).symm)
    (fun x y z w hxy hzw _ _ _ _ => (hg.1.2.2.2.2 x y z w hxy hzw).symm)
    (fun x y z w hxy hzw _ _ _ _ => (h.2.2.2.2 x y z w hxy hzw).symm)
    (fun x hx => (hg.2 x hx).trans (lift_leaf D f C x hx).symm)

end SupportTestLift
end ThreeUniformDiaries.DenseMatrix
