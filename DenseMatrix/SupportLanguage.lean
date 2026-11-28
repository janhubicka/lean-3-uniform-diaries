import DenseMatrix.SupportTestLift
import DenseMatrix.FiniteSupportShapes
import DenseMatrix.ModelTheory

/-!
# A concrete finite relational language of support tests

For each n, a term pattern names marker, leaf, singleton meet,
or full pair meet with indices in Fin n. Repeated indices are
allowed; a pair term is guarded by the two increasing-pair
conditions. Comparisons have arity at most 8, incidences at
most 6, and the original symmetric ternary relation is retained.
The total set of symbols is finite, not merely each arity.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

namespace SupportLanguage

abbrev Leaf (H : Ordered3Graph Nat) := {x : Nat // IsLeaf H x}

abbrev Pattern (n : Nat) :=
  Fin 3 ⊕ (Fin n ⊕ ((Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n × Fin n)))

def realize {n : Nat} (v : Fin n → Nat) : Pattern n → SupportTerm
  | .inl i => .marker i
  | .inr (.inl i) => .leaf (v i)
  | .inr (.inr (.inl (i,j))) => .one (v i) (v j)
  | .inr (.inr (.inr (i,j,k,l))) => .two (v i) (v j) (v k) (v l)

theorem realize_map {n : Nat} (v : Fin n → Nat) (f : Nat → Nat) (p : Pattern n) :
    realize (f ∘ v) p = (realize v p).map f := by
  rcases p with i | (i | (⟨i,j⟩ | ⟨i,j,k,l⟩)) <;> rfl

theorem realize_leaves {n : Nat} (v : Fin n → Nat) (p : Pattern n) :
    (realize v p).leaves ⊆ Finset.univ.image v := by
  classical
  have hv (i : Fin n) : v i ∈ Finset.univ.image v :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  intro a ha
  rcases p with i | (i | (⟨i,j⟩ | ⟨i,j,k,l⟩))
  · simp [realize,SupportTerm.leaves] at ha
  · simp only [realize,SupportTerm.leaves,Finset.mem_singleton] at ha
    rw [ha]
    exact hv i
  · simp only [realize,SupportTerm.leaves,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> apply hv
  · simp only [realize,SupportTerm.leaves,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> apply hv

theorem exists_pattern {n : Nat} (v : Fin n → Nat) (t : SupportTerm)
    (h : ∀ a ∈ t.leaves, ∃ i, v i = a) : ∃ p : Pattern n, realize v p = t := by
  cases t with
  | marker i => exact ⟨.inl i,rfl⟩
  | leaf a =>
    obtain ⟨i,hi⟩ := h a (by simp [SupportTerm.leaves])
    exact ⟨.inr (.inl i),by simp [realize,hi]⟩
  | one a b =>
    obtain ⟨i,hi⟩ := h a (by simp [SupportTerm.leaves])
    obtain ⟨j,hj⟩ := h b (by simp [SupportTerm.leaves])
    exact ⟨.inr (.inr (.inl (i,j))),by simp [realize,hi,hj]⟩
  | two a b c d =>
    obtain ⟨i,hi⟩ := h a (by simp [SupportTerm.leaves])
    obtain ⟨j,hj⟩ := h b (by simp [SupportTerm.leaves])
    obtain ⟨k,hk⟩ := h c (by simp [SupportTerm.leaves])
    obtain ⟨l,hl⟩ := h d (by simp [SupportTerm.leaves])
    exact ⟨.inr (.inr (.inr (i,j,k,l))),by simp [realize,hi,hj,hk,hl]⟩

abbrev Rel (n : Nat) :=
  {p : Pattern n × Pattern n // n ≤ 8} ⊕
    ({p : Pattern n × Pattern n × Pattern n // n ≤ 6} ⊕ {p : Unit // n = 3})

noncomputable instance (n : Nat) : Fintype (Rel n) := by
  classical
  infer_instance

def comparison (n : Nat) (h : n ≤ 8) (p q : Pattern n) : Rel n :=
  .inl ⟨(p,q),h⟩

def incidence (n : Nat) (h : n ≤ 6) (p q r : Pattern n) : Rel n :=
  .inr (.inl ⟨(p,q,r),h⟩)

def baseRel : Rel 3 := .inr (.inr ⟨(),rfl⟩)

theorem relation_arity (n : Nat) (r : Rel n) : n ≤ 8 := by
  rcases r with r | (r | r)
  · exact r.property
  · have h := r.property; omega
  · have h := r.property; omega

theorem finite_symbols : Finite (Σ n : Nat, Rel n) := by
  let f : (Σ n : Nat, Rel n) → (Σ i : Fin 9, Rel i.val) :=
    fun p => ⟨⟨p.1,by have h := relation_arity p.1 p.2; omega⟩,p.2⟩
  apply Finite.of_injective f
  intro a b h
  exact congrArg (fun z : (Σ i : Fin 9, Rel i.val) =>
    (⟨z.1.val,z.2⟩ : Σ n : Nat, Rel n)) h

def language : FirstOrder.Language where
  Functions := fun _ => Empty
  Relations := Rel

theorem language_finite_relations : Finite (Σ n : Nat, language.Relations n) :=
  finite_symbols

def relation (H : Ordered3Graph Nat) {n : Nat} (r : Rel n) (v : Fin n → Nat) : Prop :=
  match r with
  | .inl p =>
    let s := realize v p.val.1
    let t := realize v p.val.2
    s.Valid ∧ t.Valid ∧ s.eval H < t.eval H
  | .inr (.inl p) =>
    let s := realize v p.val.1
    let t := realize v p.val.2.1
    let u := realize v p.val.2.2
    s.Valid ∧ t.Valid ∧ u.Valid ∧ H.edge (s.eval H) (t.eval H) (u.eval H)
  | .inr (.inr p) => by
    have hn := p.property
    exact symmetricEdge H (v ⟨0,by omega⟩) (v ⟨1,by omega⟩) (v ⟨2,by omega⟩)

noncomputable def model (H : Ordered3Graph Nat) : language.Structure (Leaf H) where
  funMap := fun {_} r _ => Empty.elim r
  RelMap := fun {_} r v => relation H r (fun i => (v i).val)

/-- The original unordered hypergraph is literally a reduct. -/
theorem base_reduct (H : Ordered3Graph Nat) (v : Fin 3 → Leaf H) :
    (model H).RelMap baseRel v ↔ symmetricEdge H (v 0).val (v 1).val (v 2).val :=
  Iff.rfl

theorem realize_on_leaves {H : Ordered3Graph Nat} {n : Nat} (v : Fin n → Leaf H)
    (p : Pattern n) : ∀ x ∈ (realize (fun i => (v i).val) p).leaves, IsLeaf H x := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp
    (realize_leaves (fun i => (v i).val) p hx)
  exact (v i).property

noncomputable def leafTuple {H : Ordered3Graph Nat} (S : Finset Nat)
    (hS : ∀ a ∈ S, IsLeaf H a) : Fin S.card → Leaf H :=
  fun i => ⟨finiteSupportIndex S i.val,hS _ (finiteSupportIndex_mem S i.val i.isLt)⟩

theorem leafTuple_covers {H : Ordered3Graph Nat} (S : Finset Nat)
    (hS : ∀ a ∈ S, IsLeaf H a) (x : Nat) (hx : x ∈ S) :
    ∃ i : Fin S.card, (leafTuple S hS i).val = x := by
  obtain ⟨i,hi,he⟩ := finiteSupportIndex_surjective_on S x hx
  exact ⟨⟨i,hi⟩,he⟩

/-- A map on all leaves preserves the language if and only if
it preserves each atomic test on every finite leaf tuple. -/
def Preserves {H K : Ordered3Graph Nat} (f : Nat → Nat)
    (hf : ∀ x, IsLeaf H x → IsLeaf K (f x)) : Prop :=
  ∀ n (r : Rel n) (v : Fin n → Leaf H),
    relation H r (fun i => (v i).val) ↔ relation K r (fun i => f (v i).val)

theorem order_on_leaves {H K : Ordered3Graph Nat} {f : Nat → Nat}
    {hf : ∀ x, IsLeaf H x → IsLeaf K (f x)}
    (h : Preserves f hf) (a b : Nat) (ha : IsLeaf H a) (hb : IsLeaf H b) :
    a < b ↔ f a < f b := by
  let v : Fin 2 → Leaf H := fun i => if i.val = 0 then ⟨a,ha⟩ else ⟨b,hb⟩
  let p : Pattern 2 := .inr (.inl 0)
  let q : Pattern 2 := .inr (.inl 1)
  have he := h 2 (comparison 2 (by decide) p q) v
  change (True ∧ True ∧ a < b) ↔ (True ∧ True ∧ f a < f b) at he
  simpa only [true_and] using he

theorem map_valid_of_order {H : Ordered3Graph Nat} {f : Nat → Nat}
    (ho : ∀ a b, IsLeaf H a → IsLeaf H b → (a < b ↔ f a < f b))
    (t : SupportTerm) (ht : ∀ a ∈ t.leaves, IsLeaf H a) :
    t.Valid ↔ (t.map f).Valid := by
  cases t with
  | marker i => rfl
  | leaf a => rfl
  | one a b => rfl
  | two a b c d =>
    exact and_congr (ho a b (ht a (by simp [SupportTerm.leaves]))
      (ht b (by simp [SupportTerm.leaves])))
      (ho c d (ht c (by simp [SupportTerm.leaves]))
        (ht d (by simp [SupportTerm.leaves])))

theorem tests_of_preserves {H K : Ordered3Graph Nat} (f : Nat → Nat)
    (hf : ∀ x, IsLeaf H x → IsLeaf K (f x)) (h : Preserves f hf) :
    SupportTestLift.Tests H K f := by
  classical
  have horder := order_on_leaves h
  refine ⟨hf,?_,?_⟩
  · intro s t hs ht hb
    let S := s.leaves ∪ t.leaves
    have hS (x : Nat) (hx : x ∈ S) : IsLeaf H x := by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hs.2 x hx
      · exact ht.2 x hx
    let v := leafTuple S hS
    obtain ⟨p,hp⟩ := exists_pattern (fun i => (v i).val) s
      (fun a ha => leafTuple_covers S hS a (Finset.mem_union_left _ ha))
    obtain ⟨q,hq⟩ := exists_pattern (fun i => (v i).val) t
      (fun a ha => leafTuple_covers S hS a (Finset.mem_union_right _ ha))
    have hp' := realize_map (fun i => (v i).val) f p
    have hq' := realize_map (fun i => (v i).val) f q
    rw [hp] at hp'
    rw [hq] at hq'
    have hr := h S.card (comparison S.card hb p q) v
    change ((realize (fun i => (v i).val) p).Valid ∧
        (realize (fun i => (v i).val) q).Valid ∧
        (realize (fun i => (v i).val) p).eval H < (realize (fun i => (v i).val) q).eval H) ↔
      ((realize (f ∘ (fun i => (v i).val)) p).Valid ∧
        (realize (f ∘ (fun i => (v i).val)) q).Valid ∧
        (realize (f ∘ (fun i => (v i).val)) p).eval K < (realize (f ∘ (fun i => (v i).val)) q).eval K) at hr
    rw [hp,hq,hp',hq'] at hr
    simpa only [hs.1,ht.1,(map_valid_of_order horder s hs.2).mp hs.1,
      (map_valid_of_order horder t ht.2).mp ht.1,true_and] using hr
  · intro s t u hs ht hu hb
    let S := (s.leaves ∪ t.leaves) ∪ u.leaves
    have hS (x : Nat) (hx : x ∈ S) : IsLeaf H x := by
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · exact hs.2 x hx
        · exact ht.2 x hx
      · exact hu.2 x hx
    let v := leafTuple S hS
    obtain ⟨p,hp⟩ := exists_pattern (fun i => (v i).val) s
      (fun a ha => leafTuple_covers S hS a (Finset.mem_union_left _ (Finset.mem_union_left _ ha)))
    obtain ⟨q,hq⟩ := exists_pattern (fun i => (v i).val) t
      (fun a ha => leafTuple_covers S hS a (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))
    obtain ⟨r,hr⟩ := exists_pattern (fun i => (v i).val) u
      (fun a ha => leafTuple_covers S hS a (Finset.mem_union_right _ ha))
    have hp' := realize_map (fun i => (v i).val) f p
    have hq' := realize_map (fun i => (v i).val) f q
    have hr' := realize_map (fun i => (v i).val) f r
    rw [hp] at hp'
    rw [hq] at hq'
    rw [hr] at hr'
    have he := h S.card (incidence S.card hb p q r) v
    change ((realize (fun i => (v i).val) p).Valid ∧
      (realize (fun i => (v i).val) q).Valid ∧ (realize (fun i => (v i).val) r).Valid ∧
      H.edge ((realize (fun i => (v i).val) p).eval H)
        ((realize (fun i => (v i).val) q).eval H) ((realize (fun i => (v i).val) r).eval H)) ↔
      ((realize (f ∘ (fun i => (v i).val)) p).Valid ∧ (realize (f ∘ (fun i => (v i).val)) q).Valid ∧
      (realize (f ∘ (fun i => (v i).val)) r).Valid ∧
      K.edge ((realize (f ∘ (fun i => (v i).val)) p).eval K)
        ((realize (f ∘ (fun i => (v i).val)) q).eval K) ((realize (f ∘ (fun i => (v i).val)) r).eval K)) at he
    rw [hp,hq,hr,hp',hq',hr'] at he
    simpa only [hs.1,ht.1,hu.1,(map_valid_of_order horder s hs.2).mp hs.1,
      (map_valid_of_order horder t ht.2).mp ht.1,
      (map_valid_of_order horder u hu.2).mp hu.1,true_and] using he

theorem exactTR_symmetric {H K : Ordered3Graph Nat} {f : Nat → Nat}
    (hf : ExactTR H K 3 f) (a b c : Nat) :
    symmetricEdge H a b c ↔ symmetricEdge K (f a) (f b) (f c) := by
  have step (x y z : Nat) :
      (x < y ∧ y < z ∧ H.edge x y z) ↔
      (f x < f y ∧ f y < f z ∧ K.edge (f x) (f y) (f z)) := by
    constructor
    · rintro ⟨hxy,hyz,he⟩
      exact ⟨hf.1 hxy,hf.1 hyz,(hf.2.2.1 _ _ _ hxy hyz).mp he⟩
    · rintro ⟨hxy,hyz,he⟩
      have hxy' := hf.1.lt_iff_lt.mp hxy
      have hyz' := hf.1.lt_iff_lt.mp hyz
      exact ⟨hxy',hyz',(hf.2.2.1 _ _ _ hxy' hyz').mpr he⟩
  unfold symmetricEdge
  exact or_congr (step a b c) (or_congr (step a c b)
    (or_congr (step b a c) (or_congr (step b c a)
      (or_congr (step c a b) (step c b a)))))

theorem preserves_of_exactTR {H K : Ordered3Graph Nat} (D : RoleDiary H)
    (E : RoleDiary K) {f : Nat → Nat} (hf : ExactTR H K 3 f) :
    Preserves f (fun x hx => (leaf_role_iff hf.embedding hf.2.1 hx.1).mp hx) := by
  classical
  intro n r v
  let a : Fin n → Nat := fun i => (v i).val
  have hterm (t : SupportTerm) (ht : t.Valid) :
      f (t.eval H) = (t.map f).eval K :=
    SupportTerm.map_eval H K f hf.2.1 (fun x y => (hf.2.2.2.1 x y).symm)
      (fun x y z w hxy hzw => (hf.2.2.2.2 x y z w hxy hzw).symm) t ht
  have hvalid (p : Pattern n) : (realize a p).Valid ↔ ((realize a p).map f).Valid :=
    map_valid_of_order (fun x y _ _ => hf.1.lt_iff_lt.symm) _
      (realize_on_leaves v p)
  have hall (x y z : Nat) : H.edge x y z ↔ K.edge (f x) (f y) (f z) := by
    constructor
    · intro h
      have hh := D.edge_ordered x y z h
      exact (hf.2.2.1 _ _ _ hh.1 hh.2).mp h
    · intro h
      have hh := E.edge_ordered _ _ _ h
      exact (hf.2.2.1 _ _ _ (hf.1.lt_iff_lt.mp hh.1) (hf.1.lt_iff_lt.mp hh.2)).mpr h
  rcases r with ⟨⟨p,q⟩,hn⟩ | (⟨⟨p,q,r⟩,hn⟩ | r)
  · change ((realize a p).Valid ∧ (realize a q).Valid ∧
      (realize a p).eval H < (realize a q).eval H) ↔
      ((realize (f ∘ a) p).Valid ∧ (realize (f ∘ a) q).Valid ∧
      (realize (f ∘ a) p).eval K < (realize (f ∘ a) q).eval K)
    rw [realize_map,realize_map,← hvalid p,← hvalid q]
    constructor
    · rintro ⟨hp,hq,he⟩
      exact ⟨hp,hq,by rw [← hterm _ hp,← hterm _ hq]; exact hf.1 he⟩
    · rintro ⟨hp,hq,he⟩
      refine ⟨hp,hq,?_⟩
      rw [← hterm _ hp,← hterm _ hq] at he
      exact hf.1.lt_iff_lt.mp he
  · change ((realize a p).Valid ∧ (realize a q).Valid ∧ (realize a r).Valid ∧
      H.edge ((realize a p).eval H) ((realize a q).eval H) ((realize a r).eval H)) ↔
      ((realize (f ∘ a) p).Valid ∧ (realize (f ∘ a) q).Valid ∧ (realize (f ∘ a) r).Valid ∧
      K.edge ((realize (f ∘ a) p).eval K) ((realize (f ∘ a) q).eval K) ((realize (f ∘ a) r).eval K))
    rw [realize_map,realize_map,realize_map,← hvalid p,← hvalid q,← hvalid r]
    constructor
    · rintro ⟨hp,hq,hr,he⟩
      exact ⟨hp,hq,hr,by rw [← hterm _ hp,← hterm _ hq,← hterm _ hr]; exact (hall _ _ _).mp he⟩
    · rintro ⟨hp,hq,hr,he⟩
      refine ⟨hp,hq,hr,?_⟩
      rw [← hterm _ hp,← hterm _ hq,← hterm _ hr] at he
      exact (hall _ _ _).mpr he
  · have hn := r.property
    subst n
    exact exactTR_symmetric hf (a 0) (a 1) (a 2)

/-- A full TR diary embedding is an actual Mathlib embedding of
the finite relational expansion on its leaves. -/
noncomputable def toModelEmbedding {H K : Ordered3Graph Nat}
    (D : RoleDiary H) (E : RoleDiary K) {f : Nat → Nat} (hf : ExactTR H K 3 f) :
    @FirstOrder.Language.Embedding language (Leaf H) (Leaf K) (model H) (model K) := by
  letI : language.Structure (Leaf H) := model H
  letI : language.Structure (Leaf K) := model K
  have hl (x : Nat) (hx : IsLeaf H x) : IsLeaf K (f x) :=
    (leaf_role_iff hf.embedding hf.2.1 hx.1).mp hx
  refine {
    toFun := fun x => ⟨f x.val,hl x.val x.property⟩
    inj' := fun x y h => Subtype.ext (hf.1.injective (congrArg Subtype.val h))
    map_fun' := ?_
    map_rel' := ?_ }
  · intro n r
    exact Empty.elim r
  · intro n r v
    exact (preserves_of_exactTR D E hf n r v).symm

/-- Any map of the actual expansion extends uniquely to a full
diary map. Values on nonleaves of the auxiliary total map are
irrelevant; the resulting lift is determined by its leaf values. -/
theorem preserves_lift {H K : Ordered3Graph Nat} (D : RoleDiary H) (E : RoleDiary K)
    (f : Nat → Nat) (hf : ∀ x, IsLeaf H x → IsLeaf K (f x)) (h : Preserves f hf) :
    ∃! g : Nat → Nat, ExactTR H K 3 g ∧ ∀ x, IsLeaf H x → g x = f x :=
  SupportTestLift.exists_unique_lift D f (tests_of_preserves f hf h) E

end SupportLanguage
end ThreeUniformDiaries.DenseMatrix
