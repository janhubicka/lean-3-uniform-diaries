import DenseMatrix.BlockEventData
import DenseMatrix.RoleEdgeTable

/-!
# The actual countable ordered block graph

Terminal events are in bijection with the permitted triangular
labels. The order on their natural-number vertices is precisely
length-first, with the finite table rank as tie breaker.
The edge table is built from the real present split keys and
the exact label sign and normal edge functions. Its roles and
incidences are proved here, independently of the type partitions.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority BinaryRefinement

namespace BlockLabels

abbrev TerminalEvents := Σ n : Nat, Terminal (n+3)

def terminalAsLabel (x : TerminalEvents) : Label :=
  terminalLabel (x.1+3) (by omega) x.2

def terminalAsEvent (x : TerminalEvents) : AllEvents :=
  ⟨x.1,.leaf x.2⟩

theorem sigma_snd_eq {β : Nat → Type} {n : Nat} {x y : β n}
    (h : (⟨n,x⟩ : Sigma β) = ⟨n,y⟩) : x = y := by
  let f : Sigma β → Option (β n) := fun z =>
    if he : z.1 = n then some (he ▸ z.2) else none
  have he := congrArg f h
  have hh : some x = some y := by simpa [f] using he
  exact Option.some.inj hh

theorem terminalAsLabel_inj : Function.Injective terminalAsLabel := by
  intro x y h
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  have he : i+3 = j+3 := congrArg Label.length h
  have hidx : i = j := by omega
  subst j
  have hh : x.val = y.val := by
    have heq := congrArg (fun z : Label =>
      (⟨z.length,z.data⟩ : Σ n, Table n)) h
    exact sigma_snd_eq heq
  exact congrArg (Sigma.mk i) (Subtype.ext hh)

theorem terminalAsLabel_surj : Function.Surjective terminalAsLabel := by
  rintro ⟨n,t,hn,ht⟩
  have hex : ∃ i : Nat, n = i+3 := ⟨n-3,by omega⟩
  obtain ⟨i,rfl⟩ := hex
  exact ⟨⟨i,⟨t,ht⟩⟩,rfl⟩

noncomputable def labelEquiv : TerminalEvents ≃ Label :=
  Equiv.ofBijective terminalAsLabel ⟨terminalAsLabel_inj,terminalAsLabel_surj⟩

noncomputable def leafEvent (a : Label) : AllEvents :=
  terminalAsEvent (labelEquiv.symm a)

noncomputable def leafVertex (a : Label) : Nat := vertex (leafEvent a)

theorem leafEvent_eq (x : TerminalEvents) :
    leafEvent (terminalAsLabel x) = terminalAsEvent x := by
  unfold leafEvent
  have h : labelEquiv x = terminalAsLabel x := rfl
  rw [← h,Equiv.symm_apply_apply]

theorem leafEvent_grade (a : Label) : (leafEvent a).1+3 = a.length := by
  exact congrArg Label.length (labelEquiv.apply_symm_apply a)

theorem leafVertex_ge (a : Label) : 3 ≤ leafVertex a := vertex_ge_three _

theorem terminalAsEvent_inj : Function.Injective terminalAsEvent := by
  intro x y h
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  have he : i = j := congrArg Sigma.fst h
  subst j
  have hh : Event.leaf x = Event.leaf y := sigma_snd_eq (β := fun n => Event (n+3)) (n := i) h
  injection hh with he
  subst y
  rfl

theorem leafVertex_inj : Function.Injective leafVertex :=
  vertex_inj.comp (terminalAsEvent_inj.comp labelEquiv.symm.injective)

theorem terminal_vertex_lt_iff (x y : TerminalEvents) :
    vertex (terminalAsEvent x) < vertex (terminalAsEvent y) ↔
      Earlier (terminalAsLabel x) (terminalAsLabel y) := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  rcases lt_trichotomy i j with h | h | h
  · exact iff_of_true (vertex_grade_lt h) (Or.inl (show i+3 < j+3 by omega))
  · subst j
    rw [show terminalAsEvent ⟨i,x⟩ = ⟨i,.leaf x⟩ from rfl,
      show terminalAsEvent ⟨i,y⟩ = ⟨i,.leaf y⟩ from rfl,vertex_same_block]
    change (pairCap (i+3)+oneCap (i+3)+((Fintype.equivFin (Table (i+3))) x.val).val <
      pairCap (i+3)+oneCap (i+3)+((Fintype.equivFin (Table (i+3))) y.val).val) ↔
      ((i+3 < i+3) ∨ (i+3 = i+3 ∧
        ((Fintype.equivFin (Table (i+3))) x.val).val < ((Fintype.equivFin (Table (i+3))) y.val).val))
    omega
  · have hl : vertex (terminalAsEvent ⟨j,y⟩) < vertex (terminalAsEvent ⟨i,x⟩) :=
      vertex_grade_lt h
    apply iff_of_false (not_lt_of_ge hl.le)
    intro he
    have hb := he.length_le
    change i+3 ≤ j+3 at hb
    omega

theorem leafVertex_lt_iff (a b : Label) : leafVertex a < leafVertex b ↔ Earlier a b := by
  have h := terminal_vertex_lt_iff (labelEquiv.symm a) (labelEquiv.symm b)
  have ha : terminalAsLabel (labelEquiv.symm a) = a := labelEquiv.apply_symm_apply a
  have hb : terminalAsLabel (labelEquiv.symm b) = b := labelEquiv.apply_symm_apply b
  rw [ha,hb] at h
  exact h

theorem split_one_before_active (n : Nat) (p : OneEvent (n+3))
    (a : Active (n+3)) : vertex ⟨n,.one p⟩ < leafVertex a.val := by
  rcases he : labelEquiv.symm a.val with ⟨m,t⟩
  have hl := congrArg Label.length (labelEquiv.apply_symm_apply a.val)
  rw [he] at hl
  change m+3 = a.val.length at hl
  have hn : n ≤ m := by have h := a.property; omega
  have hevent : leafEvent a.val = ⟨m,.leaf t⟩ := by unfold leafEvent; rw [he]; rfl
  change vertex ⟨n,.one p⟩ < vertex (leafEvent a.val)
  rw [hevent]
  rcases lt_or_eq_of_le hn with h | h
  · exact vertex_grade_lt h
  · subst m
    exact vertex_one_before_leaf n p t

theorem split_pair_before_active (n : Nat) (p : PairEvent (n+3))
    (a : Active (n+3)) : vertex ⟨n,.pair p⟩ < leafVertex a.val := by
  rcases he : labelEquiv.symm a.val with ⟨m,t⟩
  have hl := congrArg Label.length (labelEquiv.apply_symm_apply a.val)
  rw [he] at hl
  change m+3 = a.val.length at hl
  have hn : n ≤ m := by have h := a.property; omega
  have hevent : leafEvent a.val = ⟨m,.leaf t⟩ := by unfold leafEvent; rw [he]; rfl
  change vertex ⟨n,.pair p⟩ < vertex (leafEvent a.val)
  rw [hevent]
  rcases lt_or_eq_of_le hn with h | h
  · exact vertex_grade_lt h
  · subst m
    exact vertex_pair_before_leaf n p t

def eventRole {n : Nat} : Event n → EventRole
  | .leaf _ => .leaf
  | .one _ => .one
  | .pair _ => .two

noncomputable def blockRole (i : Nat) : EventRole :=
  eventRole (eventAt i).2

theorem blockRole_vertex (e : AllEvents) : blockRole (vertex e) = eventRole e.2 := by
  unfold blockRole
  rw [eventAt_vertex]

def oneIncidence (i x : Nat) : Prop :=
  ∃ n : Nat, ∃ k : OneEvent (n+3), ∃ a : Active (n+3),
    i = vertex ⟨n,.one k⟩ ∧ x = leafVertex a.val ∧
      Positive (oldClass (n+3)) (n+4) (oneFeature (n+3)) k.val a

def pairIncidence (i x y : Nat) : Prop :=
  ∃ n : Nat, ∃ k : PairEvent (n+3), ∃ a : ActivePair (n+3),
    i = vertex ⟨n,.pair k⟩ ∧ x = leafVertex a.left.val ∧ y = leafVertex a.right.val ∧
      Positive (oldPair (n+3)) (pairWidth (n+3)) (pairFeature (n+3)) k.val a

def leafSign (x y : Nat) : Prop :=
  ∃ a b : Label, x = leafVertex a ∧ y = leafVertex b ∧ a.lex b

def normalIncidence (x y z : Nat) : Prop :=
  ∃ a b c : Label, x = leafVertex a ∧ y = leafVertex b ∧ z = leafVertex c ∧ normalEdge a b c = true

noncomputable def blockTable : RoleEdgeTable where
  role := blockRole
  oneBit := oneIncidence
  pairBit := pairIncidence
  sign := leafSign
  normal := normalIncidence

noncomputable def blockGraph : Ordered3Graph Nat := blockTable.graph

theorem leaf_role (a : Label) : IsLeaf blockGraph (leafVertex a) := by
  apply (blockTable.leaf_iff _).mpr
  refine ⟨leafVertex_ge a,?_⟩
  change blockRole (vertex (leafEvent a)) = .leaf
  rw [blockRole_vertex]
  rfl

theorem one_role (n : Nat) (k : OneEvent (n+3)) :
    IsOneSplit blockGraph (vertex ⟨n,.one k⟩) := by
  apply (blockTable.one_iff _).mpr
  refine ⟨vertex_ge_three _,?_⟩
  exact blockRole_vertex ⟨n,.one k⟩

theorem pair_role (n : Nat) (k : PairEvent (n+3)) :
    IsTwoSplit blockGraph (vertex ⟨n,.pair k⟩) := by
  apply (blockTable.two_iff _).mpr
  refine ⟨vertex_ge_three _,?_⟩
  exact blockRole_vertex ⟨n,.pair k⟩

theorem every_leaf_label (i : Nat) (hi : IsLeaf blockGraph i) :
    ∃ a : Label, i = leafVertex a := by
  have hrole := ((blockTable.leaf_iff i).mp hi).2
  have he : vertex (eventAt i) = i := vertex_eventAt i hi.1
  rcases hevent : eventAt i with ⟨n,p⟩
  rw [hevent] at he
  have hr : eventRole p = .leaf := by
    change eventRole (eventAt i).2 = .leaf at hrole
    rw [hevent] at hrole
    exact hrole
  cases p with
  | leaf t =>
    refine ⟨terminalAsLabel ⟨n,t⟩,?_⟩
    change i = vertex (leafEvent (terminalAsLabel ⟨n,t⟩))
    rw [leafEvent_eq,← he]
    rfl
  | one p => cases hr
  | pair p => cases hr

theorem leafSign_iff (a b : Label) :
    leafSign (leafVertex a) (leafVertex b) ↔ a.lex b := by
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    have hxa := leafVertex_inj hx
    have hyb := leafVertex_inj hy
    subst x
    subst y
    exact h
  · intro h
    exact ⟨a,b,rfl,rfl,h⟩

theorem normalIncidence_iff (a b c : Label) :
    normalIncidence (leafVertex a) (leafVertex b) (leafVertex c) ↔ normalEdge a b c = true := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    have hx' := leafVertex_inj hx
    have hy' := leafVertex_inj hy
    have hz' := leafVertex_inj hz
    subst x
    subst y
    subst z
    exact h
  · intro h
    exact ⟨a,b,c,rfl,rfl,rfl,h⟩

theorem oneIncidence_iff (n : Nat) (k : OneEvent (n+3)) (a : Active (n+3)) :
    oneIncidence (vertex ⟨n,.one k⟩) (leafVertex a.val) ↔
      Positive (oldClass (n+3)) (n+4) (oneFeature (n+3)) k.val a := by
  constructor
  · rintro ⟨m,l,b,hm,hb,h⟩
    have he := vertex_inj hm
    have hn : n = m := congrArg Sigma.fst he
    subst m
    have hk : Event.one k = Event.one l := sigma_snd_eq (β := fun n => Event (n+3)) (n := n) he
    injection hk with hkl
    subst l
    have ha : a = b := Subtype.ext (leafVertex_inj hb)
    subst b
    exact h
  · intro h
    exact ⟨n,k,a,rfl,rfl,h⟩

theorem pairIncidence_iff (n : Nat) (k : PairEvent (n+3)) (a : ActivePair (n+3)) :
    pairIncidence (vertex ⟨n,.pair k⟩) (leafVertex a.left.val) (leafVertex a.right.val) ↔
      Positive (oldPair (n+3)) (pairWidth (n+3)) (pairFeature (n+3)) k.val a := by
  constructor
  · rintro ⟨m,l,b,hm,hb,hc,h⟩
    have he := vertex_inj hm
    have hn : n = m := congrArg Sigma.fst he
    subst m
    have hk : Event.pair k = Event.pair l := sigma_snd_eq (β := fun n => Event (n+3)) (n := n) he
    injection hk with hkl
    subst l
    have ha : a.left = b.left := Subtype.ext (leafVertex_inj hb)
    have ha' : a.right = b.right := Subtype.ext (leafVertex_inj hc)
    have hab : a = b := by
      cases a
      cases b
      cases ha
      cases ha'
      rfl
    subst b
    exact h
  · intro h
    exact ⟨n,k,a,rfl,rfl,rfl,h⟩

theorem one_edge_iff (n : Nat) (k : OneEvent (n+3)) (a : Active (n+3)) :
    blockGraph.edge 0 (vertex ⟨n,.one k⟩) (leafVertex a.val) ↔
      Positive (oldClass (n+3)) (n+4) (oneFeature (n+3)) k.val a :=
  (blockTable.one_incidence _ _ ((blockTable.one_iff _).mp (one_role n k))
    ((blockTable.leaf_iff _).mp (leaf_role a.val)) (split_one_before_active n k a)).trans
      (oneIncidence_iff n k a)

theorem pair_edge_iff (n : Nat) (k : PairEvent (n+3)) (a : ActivePair (n+3)) :
    blockGraph.edge (vertex ⟨n,.pair k⟩) (leafVertex a.left.val) (leafVertex a.right.val) ↔
      Positive (oldPair (n+3)) (pairWidth (n+3)) (pairFeature (n+3)) k.val a :=
  (blockTable.two_incidence _ _ _ ((blockTable.two_iff _).mp (pair_role n k))
    ((blockTable.leaf_iff _).mp (leaf_role a.left.val))
    ((blockTable.leaf_iff _).mp (leaf_role a.right.val))
    (split_pair_before_active n k a.left) ((leafVertex_lt_iff _ _).mpr a.ordered)).trans
      (pairIncidence_iff n k a)

theorem marker_edge_iff (a b : Label) (h : Earlier a b) :
    blockGraph.edge 1 (leafVertex a) (leafVertex b) ↔ a.lex b :=
  (blockTable.sign_one _ _ ((blockTable.leaf_iff _).mp (leaf_role a))
    ((blockTable.leaf_iff _).mp (leaf_role b)) ((leafVertex_lt_iff _ _).mpr h)).trans (leafSign_iff a b)

theorem leaf_edge_iff (a b c : Label) (hab : Earlier a b) (hbc : Earlier b c) :
    blockGraph.edge (leafVertex a) (leafVertex b) (leafVertex c) ↔ normalEdge a b c = true :=
  (blockTable.normal_incidence _ _ _ ((blockTable.leaf_iff _).mp (leaf_role a))
    ((blockTable.leaf_iff _).mp (leaf_role b)) ((blockTable.leaf_iff _).mp (leaf_role c))
    ((leafVertex_lt_iff _ _).mpr hab) ((leafVertex_lt_iff _ _).mpr hbc)).trans
      (normalIncidence_iff a b c)

end BlockLabels
end ThreeUniformDiaries.DenseMatrix
