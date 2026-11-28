import DenseMatrix.SupportLanguage

/-!
# Reconstruct a finite support from tests on its selected leaves

The local argument is deliberately independent of a global
extension of the leaf map. A term naming a support vertex can
be moved along the given finite leaf bijection; comparisons
ensure that this is well defined. For edge tests the permitted
edge forms allow marker/leaf representatives for all but at
most one of the vertices. This is the finite analogue of the
global support lift, needed for exact expansion type counts.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

namespace FiniteLocalSupport

def On (X : Finset Nat) (t : SupportTerm) : Prop :=
  t.Valid ∧ t.leaves ⊆ X

theorem eval_mem (H : Ordered3Graph Nat) (X : Finset Nat) (t : SupportTerm)
    (h : On X t) : t.eval H ∈ finiteLeafMeetSupport H X := by
  cases t with
  | marker i => exact mem_finiteLeafMeetSupport_marker H X i.val i.isLt
  | leaf a => exact mem_finiteLeafMeetSupport_leaf H X a (h.2 (by simp [SupportTerm.leaves]))
  | one a b =>
    have ha : a ∈ X := h.2 (by simp [SupportTerm.leaves])
    have hb : b ∈ X := h.2 (by simp [SupportTerm.leaves])
    by_cases he : a=b
    · subst b
      change H.oneMeetLevel a a ∈ finiteLeafMeetSupport H X
      rw [Ordered3Graph.oneMeetLevel_self]
      exact mem_finiteLeafMeetSupport_leaf H X a ha
    · exact mem_finiteLeafMeetSupport_oneMeet H X a b ha hb he
  | two a b c d =>
    exact mem_finiteLeafMeetSupport_twoMeet H X a b c d h.1.1 h.1.2
      (h.2 (by simp [SupportTerm.leaves])) (h.2 (by simp [SupportTerm.leaves]))
      (h.2 (by simp [SupportTerm.leaves])) (h.2 (by simp [SupportTerm.leaves]))

theorem exists_term (H : Ordered3Graph Nat) (X : Finset Nat) (v : Nat)
    (hv : v ∈ finiteLeafMeetSupport H X) :
    ∃ t : SupportTerm, On X t ∧ t.eval H = v := by
  classical
  change v ∈ (Finset.range 3 ∪ X) ∪ (finiteOneMeetSupport H X ∪ finiteTwoMeetSupport H X) at hv
  rcases Finset.mem_union.mp hv with hf | hm
  · rcases Finset.mem_union.mp hf with h | h
    · exact ⟨.marker ⟨v,Finset.mem_range.mp h⟩,⟨trivial,by simp [SupportTerm.leaves]⟩,rfl⟩
    · exact ⟨.leaf v,⟨trivial,by simpa [SupportTerm.leaves] using h⟩,rfl⟩
  · rcases Finset.mem_union.mp hm with h | h
    · unfold finiteOneMeetSupport at h
      obtain ⟨⟨a,b⟩,hab,he⟩ := Finset.mem_image.mp h
      have hh := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
      refine ⟨.one a b,⟨trivial,?_⟩,he⟩
      intro x hx
      simp [SupportTerm.leaves] at hx
      rcases hx with rfl | rfl
      · exact hh.1
      · exact hh.2
    · unfold finiteTwoMeetSupport at h
      obtain ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,hp,he⟩ := Finset.mem_image.mp h
      have hab := Finset.mem_filter.mp (Finset.mem_product.mp hp).1
      have hcd := Finset.mem_filter.mp (Finset.mem_product.mp hp).2
      have h1 := Finset.mem_product.mp hab.1
      have h2 := Finset.mem_product.mp hcd.1
      refine ⟨.two a b c d,⟨⟨hab.2,hcd.2⟩,?_⟩,he⟩
      intro x hx
      simp [SupportTerm.leaves] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2
      · exact h2.1
      · exact h2.2

structure Tests (H K : Ordered3Graph Nat) (X Y : Finset Nat) (f : Nat → Nat) : Prop where
  onto : ∀ y ∈ Y, ∃ x ∈ X, f x = y
  into : ∀ x ∈ X, f x ∈ Y
  order : ∀ x ∈ X, ∀ y ∈ X, (x < y ↔ f x < f y)
  compare : ∀ s t : SupportTerm, On X s → On X t →
    (s.eval H < t.eval H ↔ (s.map f).eval K < (t.map f).eval K)
  edge : ∀ s t u : SupportTerm, On X s → On X t → On X u →
    ((s.leaves ∪ t.leaves) ∪ u.leaves).card ≤ 6 →
      (H.edge (s.eval H) (t.eval H) (u.eval H) ↔
        K.edge ((s.map f).eval K) ((t.map f).eval K) ((u.map f).eval K))

variable {H K : Ordered3Graph Nat} {X Y : Finset Nat} {f : Nat → Nat}
variable (C : Tests H K X Y f)

include C in
theorem map_on (t : SupportTerm) (ht : On X t) : On Y (t.map f) := by
  refine ⟨?_,?_⟩
  · cases t with
    | marker i => trivial
    | leaf a => trivial
    | one a b => trivial
    | two a b c d =>
      exact ⟨(C.order a (ht.2 (by simp [SupportTerm.leaves])) b
        (ht.2 (by simp [SupportTerm.leaves]))).mp ht.1.1,
        (C.order c (ht.2 (by simp [SupportTerm.leaves])) d
          (ht.2 (by simp [SupportTerm.leaves]))).mp ht.1.2⟩
  · rw [SupportTerm.map_leaves]
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact C.into b (ht.2 hb)

include C in
theorem map_on_surjective (t : SupportTerm) (ht : On Y t) :
    ∃ s : SupportTerm, On X s ∧ s.map f = t := by
  cases t with
  | marker i => exact ⟨.marker i,⟨trivial,by simp [SupportTerm.leaves]⟩,rfl⟩
  | leaf a =>
    obtain ⟨x,hx,rfl⟩ := C.onto a (ht.2 (by simp [SupportTerm.leaves]))
    exact ⟨.leaf x,⟨trivial,by simpa [SupportTerm.leaves] using hx⟩,rfl⟩
  | one a b =>
    obtain ⟨x,hx,ha⟩ := C.onto a (ht.2 (by simp [SupportTerm.leaves]))
    obtain ⟨y,hy,hb⟩ := C.onto b (ht.2 (by simp [SupportTerm.leaves]))
    refine ⟨.one x y,⟨trivial,?_⟩,by simp [SupportTerm.map,ha,hb]⟩
    intro z hz
    simp [SupportTerm.leaves] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  | two a b c d =>
    obtain ⟨x,hx,ha⟩ := C.onto a (ht.2 (by simp [SupportTerm.leaves]))
    obtain ⟨y,hy,hb⟩ := C.onto b (ht.2 (by simp [SupportTerm.leaves]))
    obtain ⟨z,hz,hc⟩ := C.onto c (ht.2 (by simp [SupportTerm.leaves]))
    obtain ⟨w,hw,hd⟩ := C.onto d (ht.2 (by simp [SupportTerm.leaves]))
    have hxy : x<y := (C.order x hx y hy).mpr (by rw [ha,hb]; exact ht.1.1)
    have hzw : z<w := (C.order z hz w hw).mpr (by rw [hc,hd]; exact ht.1.2)
    refine ⟨.two x y z w,⟨⟨hxy,hzw⟩,?_⟩,by simp [SupportTerm.map,ha,hb,hc,hd]⟩
    intro v hv
    simp [SupportTerm.leaves] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
    · exact hw

abbrev Support (H : Ordered3Graph Nat) (X : Finset Nat) :=
  ↥(finiteLeafMeetSupport H X)

noncomputable def rep (v : Support H X) : SupportTerm :=
  Classical.choose (exists_term H X v.val v.property)

theorem rep_spec (v : Support H X) : On X (rep v) ∧ (rep v).eval H = v.val :=
  Classical.choose_spec (exists_term H X v.val v.property)

noncomputable def lift (v : Support H X) : Support K Y :=
  ⟨((rep v).map f).eval K,eval_mem K Y _ (map_on C _ (rep_spec v).1)⟩

theorem lift_eval (s : SupportTerm) (hs : On X s) :
    (lift C ⟨s.eval H,eval_mem H X s hs⟩).val = (s.map f).eval K := by
  let v : Support H X := ⟨s.eval H,eval_mem H X s hs⟩
  let t := rep v
  have ht := rep_spec v
  have he : t.eval H = s.eval H := ht.2
  have h1 := C.compare t s ht.1 hs
  have h2 := C.compare s t hs ht.1
  change (t.map f).eval K = (s.map f).eval K
  have hn1 : ¬ (t.map f).eval K < (s.map f).eval K := by
    intro h
    have hh := h1.mpr h
    omega
  have hn2 : ¬ (s.map f).eval K < (t.map f).eval K := by
    intro h
    have hh := h2.mpr h
    omega
  omega

theorem lift_order (v w : Support H X) :
    v.val < w.val ↔ (lift C v).val < (lift C w).val := by
  have hv := rep_spec v
  have hw := rep_spec w
  have h := C.compare (rep v) (rep w) hv.1 hw.1
  rw [hv.2,hw.2] at h
  exact h

theorem lift_injective : Function.Injective (lift C) := by
  intro v w he
  apply Subtype.ext
  have h := congrArg Subtype.val he
  rcases lt_trichotomy v.val w.val with hlt | heq | hgt
  · exact (ne_of_lt ((lift_order C v w).mp hlt) h).elim
  · exact heq
  · exact (ne_of_gt ((lift_order C w v).mp hgt) h).elim

theorem lift_surjective : Function.Surjective (lift C) := by
  intro v
  obtain ⟨t,ht,he⟩ := exists_term K Y v.val v.property
  obtain ⟨s,hs,hmap⟩ := map_on_surjective C t ht
  refine ⟨⟨s.eval H,eval_mem H X s hs⟩,Subtype.ext ?_⟩
  rw [lift_eval C s hs,hmap,he]

noncomputable def equiv : Support H X ≃ Support K Y :=
  Equiv.ofBijective (lift C) ⟨lift_injective C,lift_surjective C⟩

theorem lift_marker (i : Nat) (hi : i<3) :
    (lift C ⟨i,mem_finiteLeafMeetSupport_marker H X i hi⟩).val = i :=
  lift_eval C (.marker ⟨i,hi⟩) ⟨trivial,by simp [SupportTerm.leaves]⟩

theorem lift_leaf (i : Nat) (hi : i∈X) :
    (lift C ⟨i,mem_finiteLeafMeetSupport_leaf H X i hi⟩).val = f i :=
  lift_eval C (.leaf i) ⟨trivial,by simpa [SupportTerm.leaves] using hi⟩

theorem marker_reflect (v : Support H X) (h : (lift C v).val < 3) : v.val < 3 := by
  let m : Support H X := ⟨(lift C v).val,mem_finiteLeafMeetSupport_marker H X _ h⟩
  have he : lift C m = lift C v := Subtype.ext (lift_marker C _ h)
  have hv := congrArg Subtype.val (lift_injective C he)
  exact hv ▸ h

theorem leaf_reflect (v : Support H X) (h : (lift C v).val ∈ Y) : v.val ∈ X := by
  obtain ⟨x,hx,he⟩ := C.onto _ h
  let a : Support H X := ⟨x,mem_finiteLeafMeetSupport_leaf H X x hx⟩
  have ha : lift C a = lift C v := Subtype.ext ((lift_leaf C x hx).trans he)
  have hv := congrArg Subtype.val (lift_injective C ha)
  exact hv ▸ hx

theorem edge_from_reps (v w z : Support H X) (s t u : SupportTerm)
    (hs : On X s) (ht : On X t) (hu : On X u)
    (hv : s.eval H = v.val) (hw : t.eval H = w.val) (hz : u.eval H = z.val)
    (hc : ((s.leaves ∪ t.leaves) ∪ u.leaves).card ≤ 6) :
    H.edge v.val w.val z.val ↔ K.edge (lift C v).val (lift C w).val (lift C z).val := by
  have hv' : (lift C v).val = (s.map f).eval K := by
    have h : (⟨s.eval H,eval_mem H X s hs⟩ : Support H X) = v := Subtype.ext hv
    exact h ▸ lift_eval C s hs
  have hw' : (lift C w).val = (t.map f).eval K := by
    have h : (⟨t.eval H,eval_mem H X t ht⟩ : Support H X) = w := Subtype.ext hw
    exact h ▸ lift_eval C t ht
  have hz' : (lift C z).val = (u.map f).eval K := by
    have h : (⟨u.eval H,eval_mem H X u hu⟩ : Support H X) = z := Subtype.ext hz
    exact h ▸ lift_eval C u hu
  rw [hv',hw',hz',← hv,← hw,← hz]
  exact C.edge s t u hs ht hu hc

/-- The edge shape permits two marker representatives, or
one marker and one selected leaf, or two selected leaves.
The remaining term is arbitrary (at most four leaves). -/
theorem small_edge (v w z : Support H X)
    (h : (v.val < 3 ∧ w.val < 3) ∨ (v.val < 3 ∧ z.val ∈ X) ∨ (w.val ∈ X ∧ z.val ∈ X)) :
    H.edge v.val w.val z.val ↔ K.edge (lift C v).val (lift C w).val (lift C z).val := by
  rcases h with h | h | h
  · let s : SupportTerm := .marker ⟨v.val,h.1⟩
    let t : SupportTerm := .marker ⟨w.val,h.2⟩
    let u := rep z
    have hu := rep_spec z
    have hcard : ((s.leaves ∪ t.leaves) ∪ u.leaves).card ≤ 6 := by
      change ((∅ ∪ ∅ : Finset Nat) ∪ u.leaves).card ≤ 6
      simpa using u.leaves_card.trans (by decide : 4 ≤ 6)
    exact edge_from_reps C v w z s t u ⟨trivial,by simp [s,SupportTerm.leaves]⟩
      ⟨trivial,by simp [t,SupportTerm.leaves]⟩ hu.1 rfl rfl hu.2 hcard
  · let s : SupportTerm := .marker ⟨v.val,h.1⟩
    let t := rep w
    let u : SupportTerm := .leaf z.val
    have ht := rep_spec w
    have hcard : ((s.leaves ∪ t.leaves) ∪ u.leaves).card ≤ 6 := by
      have hc := SupportTestLift.triple_card s t u
      have h0 : s.leaves.card = 0 := rfl
      have h1 : u.leaves.card = 1 := by change ({z.val} : Finset Nat).card = 1; simp
      rw [h0,h1] at hc
      have hh := t.leaves_card
      omega
    exact edge_from_reps C v w z s t u ⟨trivial,by simp [s,SupportTerm.leaves]⟩
      ht.1 ⟨trivial,by simpa [u,SupportTerm.leaves] using h.2⟩ rfl ht.2 rfl hcard
  · let s := rep v
    let t : SupportTerm := .leaf w.val
    let u : SupportTerm := .leaf z.val
    have hs := rep_spec v
    have hcard : ((s.leaves ∪ t.leaves) ∪ u.leaves).card ≤ 6 := by
      have hc := SupportTestLift.triple_card s t u
      have h1 : t.leaves.card = 1 := by change ({w.val} : Finset Nat).card = 1; simp
      have h2 : u.leaves.card = 1 := by change ({z.val} : Finset Nat).card = 1; simp
      rw [h1,h2] at hc
      have hh := s.leaves_card
      omega
    exact edge_from_reps C v w z s t u hs.1
      ⟨trivial,by simpa [t,SupportTerm.leaves] using h.1⟩
      ⟨trivial,by simpa [u,SupportTerm.leaves] using h.2⟩ hs.2 rfl rfl hcard

theorem edge_iff (D : RoleDiary H) (E : RoleDiary K)
    (hX : ∀ x∈X, IsLeaf H x) (hY : ∀ y∈Y, IsLeaf K y)
    (v w z : Support H X) :
    H.edge v.val w.val z.val ↔ K.edge (lift C v).val (lift C w).val (lift C z).val := by
  have sourceLeaf (a : Support H X) (ha : IsLeaf H a.val) : a.val ∈ X :=
    finiteLeafMeetSupport_leaf_mem_L D hX a.property ha
  have targetLeaf (a : Support H X) (ha : IsLeaf K (lift C a).val) : a.val ∈ X :=
    leaf_reflect C a (finiteLeafMeetSupport_leaf_mem_L E hY (lift C a).property ha)
  constructor
  · intro he
    have h : (v.val < 3 ∧ w.val < 3) ∨ (v.val < 3 ∧ z.val ∈ X) ∨ (w.val ∈ X ∧ z.val ∈ X) := by
      rcases D.permitted_edge _ _ _ he with h | h | h | h | h
      · exact Or.inl ⟨by have h := h.1; omega,by rcases h.2.1 with h | h <;> omega⟩
      · exact Or.inr (Or.inl ⟨by have h := h.1; omega,sourceLeaf z h.2.2⟩)
      · exact Or.inr (Or.inr ⟨sourceLeaf w h.2.1,sourceLeaf z h.2.2⟩)
      · exact Or.inr (Or.inr ⟨sourceLeaf w h.2.1,sourceLeaf z h.2.2⟩)
      · exact Or.inr (Or.inr ⟨sourceLeaf w h.2.1,sourceLeaf z h.2.2⟩)
    exact (small_edge C v w z h).mp he
  · intro he
    have h : (v.val < 3 ∧ w.val < 3) ∨ (v.val < 3 ∧ z.val ∈ X) ∨ (w.val ∈ X ∧ z.val ∈ X) := by
      rcases E.permitted_edge _ _ _ he with h | h | h | h | h
      · exact Or.inl ⟨marker_reflect C v (by have h := h.1; omega),
          marker_reflect C w (by rcases h.2.1 with h | h <;> omega)⟩
      · exact Or.inr (Or.inl ⟨marker_reflect C v (by have h := h.1; omega),targetLeaf z h.2.2⟩)
      · exact Or.inr (Or.inr ⟨targetLeaf w h.2.1,targetLeaf z h.2.2⟩)
      · exact Or.inr (Or.inr ⟨targetLeaf w h.2.1,targetLeaf z h.2.2⟩)
      · exact Or.inr (Or.inr ⟨targetLeaf w h.2.1,targetLeaf z h.2.2⟩)
    exact (small_edge C v w z h).mpr he

include C in
/-- An actual local test-preserving leaf correspondence gives
equal cardinality and equal increasing induced support frames. -/
theorem support_graph_eq (D : RoleDiary H) (E : RoleDiary K)
    (hX : ∀ x∈X, IsLeaf H x) (hY : ∀ y∈Y, IsLeaf K y) :
    let S := finiteLeafMeetSupport H X
    let T := finiteLeafMeetSupport K Y
    S.card = T.card ∧ finiteSupportGraph H S = finiteSupportGraph K T := by
  classical
  let S := finiteLeafMeetSupport H X
  let T := finiteLeafMeetSupport K Y
  have hc : S.card = T.card := by
    have he := Fintype.card_congr (equiv C)
    simpa [S,T] using he
  let g : Nat → Nat := fun i =>
    if hi : i<S.card then (lift C ⟨finiteSupportIndex S i,finiteSupportIndex_mem S i hi⟩).val else 0
  have hg (i : Nat) (hi : i<S.card) :
      g i = (lift C ⟨finiteSupportIndex S i,finiteSupportIndex_mem S i hi⟩).val := by
    simp [g,hi]
  have hm (i j : Nat) (hij : i<j) (hj : j<S.card) : g i<g j := by
    have hi := hij.trans hj
    rw [hg i hi,hg j hj]
    exact (lift_order C _ _).mp (finiteSupportIndex_strictMono S i j hij hj)
  have hr : (Finset.range S.card).image g = T := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      rw [hg i (Finset.mem_range.mp hi)]
      exact (lift C _).property
    · intro ha
      obtain ⟨v,hv⟩ := lift_surjective C (⟨a,ha⟩ : Support K Y)
      obtain ⟨i,hi,he⟩ := finiteSupportIndex_surjective_on S v.val v.property
      refine Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,?_⟩
      rw [hg i hi]
      have hv' : (⟨finiteSupportIndex S i,finiteSupportIndex_mem S i hi⟩ : Support H X) = v :=
        Subtype.ext he
      rw [hv',hv]
  have hEnum := increasing_enum_unique T S.card (finiteSupportIndex T) g
    (fun i j hij hj => finiteSupportIndex_strictMono T i j hij (by omega)) hm
    (by rw [hc,support_index_range]) hr
  refine ⟨hc,finite_graph_eq_of_prefix (n := S.card)
    (finiteSupportGraph_edge_ordered H S) ?_ ?_⟩
  · intro x y z h
    have hh := finiteSupportGraph_edge_ordered K T x y z h
    exact ⟨hh.1,hh.2.1,by omega⟩
  · intro x y z hxy hyz hz
    have hx := hxy.trans (hyz.trans hz)
    have hy := hyz.trans hz
    have h1 := finiteSupportGraph_edge_iff H S x y z hxy hyz hz
    have h2 := finiteSupportGraph_edge_iff K T x y z hxy hyz (by omega)
    rw [hEnum x hx,hEnum y hy,hEnum z hz,hg x hx,hg y hy,hg z hz] at h2
    exact h1.trans ((edge_iff C D E hX hY _ _ _).trans h2.symm)

end FiniteLocalSupport
end ThreeUniformDiaries.DenseMatrix
