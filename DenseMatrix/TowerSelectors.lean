import DenseMatrix.HistoryTower
import Milliken.GeneralTree

/-!
# Extract the canonical selectors from actual strong subtrees.

The selector is total: when the parent is not selected, choose any
extension (which exists because the tower has no terminal nodes).
Only the selected-parent case is used in the canonical recursion.
The global extension law makes this total selector injective without
assuming that every ambient parent belongs to the strong subtree.
-/

namespace ThreeUniformDiaries.DenseMatrix
open Milliken Milliken.GeneralTree

namespace HistoryTower
variable (T : HistoryTower)

theorem restrict_surjective {i j : Nat} (h : i ≤ j) :
    Function.Surjective (restrictHistory T.parent i j h) := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    intro p
    exact ⟨p,restrictHistory_self T.parent 0 p⟩
  | succ j ih =>
    by_cases hi : i = j+1
    · subst i
      intro p
      exact ⟨p,restrictHistory_self T.parent (j+1) p⟩
    · have h' : i ≤ j := by omega
      intro p
      obtain ⟨q,hq⟩ := ih h' p
      obtain ⟨z,hz⟩ := T.parent_surj j q
      refine ⟨z,?_⟩
      rw [restrictHistory_step T.parent h',hz,hq]

def nodeAt (n : Nat) (p : T.F n) : T.Node := ⟨n,p⟩

theorem nodeAt_injective (n : Nat) : Function.Injective (T.nodeAt n) := by
  intro a b h
  change (Node.mk n a : T.Node) = Node.mk n b at h
  injection h <;> first | assumption | exact eq_of_heq (by assumption) | rfl

theorem nodeAt_ambient_rank (n : Nat) (p : T.F n) :
    T.ambient.level (T.nodeAt n p) = n :=
  T.ambient_rank (T.nodeAt n p)

theorem nodeAt_le_iff {i j : Nat} (p : T.F i) (q : T.F j) :
    T.nodeAt i p ≤ T.nodeAt j q ↔
      ∃ h : i ≤ j, restrictHistory T.parent i j h q = p := by
  constructor
  · intro h
    have hij := T.rank_mono h
    change i ≤ j at hij
    have he := T.eq_ancestor h
    change T.nodeAt i p = T.nodeAt i (restrictHistory T.parent i j hij q) at he
    exact ⟨hij,(T.nodeAt_injective i he).symm⟩
  · rintro ⟨h,he⟩
    apply (T.le_iff _ _).mpr
    refine ⟨h,?_⟩
    change T.nodeAt i p = T.nodeAt i (restrictHistory T.parent i j h q)
    rw [he]

theorem nodeAt_child (n : Nat) (p : T.F (n+1)) :
    T.nodeAt n (T.parent n p) ⋖ T.nodeAt (n+1) p := by
  apply (T.covBy_iff _ _).mpr
  refine ⟨(T.nodeAt_le_iff _ _).mpr ⟨Nat.le_succ n,?_⟩,rfl⟩
  rw [restrictHistory_step T.parent (le_refl n),restrictHistory_self]

theorem rootData_exists (S : StrongSubtree T.ambient) :
    ∃ p : T.F (S.levels 0), T.nodeAt (S.levels 0) p = S.root := by
  have hr := T.ambient_rank S.root
  have he : S.root.rank = S.levels 0 := hr.symm.trans S.root_level
  generalize hz : S.root = z at he ⊢
  cases z with
  | mk n p =>
    change n = S.levels 0 at he
    subst n
    exact ⟨p,rfl⟩

noncomputable def rootData (S : StrongSubtree T.ambient) : T.F (S.levels 0) :=
  Classical.choose (T.rootData_exists S)

theorem rootData_mem (S : StrongSubtree T.ambient) :
    T.nodeAt (S.levels 0) (T.rootData S) ∈ S.carrier := by
  rw [show T.nodeAt (S.levels 0) (T.rootData S) = S.root from
    Classical.choose_spec (T.rootData_exists S)]
  exact S.root_mem

theorem selector_exists (S : StrongSubtree T.ambient) (n : Nat)
    (p : T.F (S.levels n+1)) :
    ∃ q : T.F (S.levels (n+1)),
      restrictHistory T.parent (S.levels n+1) (S.levels (n+1))
        (S.levels_strictMono (Nat.lt_succ_self n)) q = p ∧
      (T.nodeAt (S.levels n) (T.parent (S.levels n) p) ∈ S.carrier →
        T.nodeAt (S.levels (n+1)) q ∈ S.carrier) := by
  classical
  let x := T.nodeAt (S.levels n) (T.parent (S.levels n) p)
  let y := T.nodeAt (S.levels n+1) p
  by_cases hx : x ∈ S.carrier
  · obtain ⟨z,hz,_⟩ := S.successor_unique n x hx
      (T.nodeAt_ambient_rank _ _) y (T.nodeAt_child _ p)
    have hr : z.rank = S.levels (n+1) := (T.ambient_rank z).symm.trans hz.2.1
    cases z with
    | mk k q =>
      change k = S.levels (n+1) at hr
      subst k
      have hle : T.nodeAt (S.levels n+1) p ≤ T.nodeAt (S.levels (n+1)) q := hz.2.2
      obtain ⟨hh,he⟩ := (T.nodeAt_le_iff _ _).mp hle
      exact ⟨q,he,fun _ => hz.1⟩
  · obtain ⟨q,hq⟩ := T.restrict_surjective (S.levels_strictMono (Nat.lt_succ_self n)) p
    exact ⟨q,hq,fun h => (hx h).elim⟩

noncomputable def selector (S : StrongSubtree T.ambient) (n : Nat)
    (p : T.F (S.levels n+1)) : T.F (S.levels (n+1)) :=
  Classical.choose (T.selector_exists S n p)

theorem selector_extends (S : StrongSubtree T.ambient) (n : Nat)
    (p : T.F (S.levels n+1)) :
    restrictHistory T.parent (S.levels n+1) (S.levels (n+1))
      (S.levels_strictMono (Nat.lt_succ_self n)) (T.selector S n p) = p :=
  (Classical.choose_spec (T.selector_exists S n p)).1

theorem selector_mem (S : StrongSubtree T.ambient) (n : Nat)
    (p : T.F (S.levels n+1))
    (hp : T.nodeAt (S.levels n) (T.parent (S.levels n) p) ∈ S.carrier) :
    T.nodeAt (S.levels (n+1)) (T.selector S n p) ∈ S.carrier :=
  (Classical.choose_spec (T.selector_exists S n p)).2 hp

theorem selector_injective (S : StrongSubtree T.ambient) (n : Nat) :
    Function.Injective (T.selector S n) := by
  intro p q h
  exact (T.selector_extends S n p).symm.trans
    ((congrArg (restrictHistory T.parent (S.levels n+1) (S.levels (n+1))
      (S.levels_strictMono (Nat.lt_succ_self n))) h).trans (T.selector_extends S n q))

/-- Reindex the selector along an explicitly shared selected-level map.
The equality proof is used only for dependent transports. -/
noncomputable def selectorAt (S : StrongSubtree T.ambient) (l : Nat → Nat)
    (hl : S.levels = l) (n : Nat) (p : T.F (l n+1)) : T.F (l (n+1)) := by
  subst l
  exact T.selector S n p

noncomputable def rootAt (S : StrongSubtree T.ambient) (l : Nat → Nat)
    (hl : S.levels = l) : T.F (l 0) := by
  subst l
  exact T.rootData S

theorem selectorAt_extends (S : StrongSubtree T.ambient) (l : Nat → Nat)
    (hl : S.levels = l) (hm : StrictMono l) (n : Nat) (p : T.F (l n+1)) :
    restrictHistory T.parent (l n+1) (l (n+1))
      (hm (Nat.lt_succ_self n)) (T.selectorAt S l hl n p) = p := by
  subst l
  exact T.selector_extends S n p

theorem selectorAt_injective (S : StrongSubtree T.ambient) (l : Nat → Nat)
    (hl : S.levels = l) (n : Nat) :
    Function.Injective (T.selectorAt S l hl n) := by
  subst l
  exact T.selector_injective S n

theorem rootAt_mem (S : StrongSubtree T.ambient) (l : Nat → Nat)
    (hl : S.levels = l) :
    T.nodeAt (l 0) (T.rootAt S l hl) ∈ S.carrier := by
  subst l
  exact T.rootData_mem S

theorem selectorAt_mem (S : StrongSubtree T.ambient) (l : Nat → Nat)
    (hl : S.levels = l) (n : Nat) (p : T.F (l n+1))
    (hp : T.nodeAt (l n) (T.parent (l n) p) ∈ S.carrier) :
    T.nodeAt (l (n+1)) (T.selectorAt S l hl n p) ∈ S.carrier := by
  subst l
  exact T.selector_mem S n p hp

end HistoryTower

/-- The three genuine synchronized strong subtrees supply exactly
the selectors required by the full-history recursion. -/
noncomputable def selectionOfStrong
    (P : StrongSubtree pairTower.ambient) (Q : StrongSubtree oneTower.ambient)
    (B : StrongSubtree enumTower.ambient) (hq : Q.levels = P.levels)
    (hb : B.levels = P.levels) : HistorySelection where
  level := P.levels
  increasing := P.levels_strictMono
  pairRoot := pairTower.rootData P
  oneRoot := oneTower.rootAt Q P.levels hq
  enumRoot := enumTower.rootAt B P.levels hb
  selectPair := pairTower.selector P
  selectOne := oneTower.selectorAt Q P.levels hq
  selectEnum := enumTower.selectorAt B P.levels hb
  pair_inj := pairTower.selector_injective P
  one_inj := oneTower.selectorAt_injective Q P.levels hq
  enum_inj := enumTower.selectorAt_injective B P.levels hb

theorem selectionOfStrong_extends
    (P : StrongSubtree pairTower.ambient) (Q : StrongSubtree oneTower.ambient)
    (B : StrongSubtree enumTower.ambient) (hq : Q.levels = P.levels)
    (hb : B.levels = P.levels) :
    (selectionOfStrong P Q B hq hb).Extends := by
  refine ⟨?_,?_,?_⟩
  · intro n p
    exact pairTower.selector_extends P n p
  · intro n p
    exact oneTower.selectorAt_extends Q P.levels hq P.levels_strictMono n p
  · intro n p
    exact enumTower.selectorAt_extends B P.levels hb P.levels_strictMono n p

/-- All recursively selected pair histories actually belong to the
specified strong subtree. The arbitrary extension outside its
carrier never appears in a canonical map. -/
theorem selectionOfStrong_pair_mem
    (P : StrongSubtree pairTower.ambient) (Q : StrongSubtree oneTower.ambient)
    (B : StrongSubtree enumTower.ambient) (hq : Q.levels = P.levels)
    (hb : B.levels = P.levels) (n : Nat) (p : PairHistory n) :
    pairTower.nodeAt (P.levels n)
      ((selectionOfStrong P Q B hq hb).mapPair n p) ∈ P.carrier := by
  induction n with
  | zero => exact pairTower.rootData_mem P
  | succ n ih =>
    let S := selectionOfStrong P Q B hq hb
    change pairTower.nodeAt (P.levels (n+1))
      (pairTower.selector P n (pairChild _ (S.mapPair n p.1)
        (S.mapPair n p.2.1) (S.mapPair n p.2.2.1) p.2.2.2)) ∈ P.carrier
    exact pairTower.selector_mem P n _ (ih p.1)

theorem selectionOfStrong_one_mem
    (P : StrongSubtree pairTower.ambient) (Q : StrongSubtree oneTower.ambient)
    (B : StrongSubtree enumTower.ambient) (hq : Q.levels = P.levels)
    (hb : B.levels = P.levels) (n : Nat) (p : OneHistory n) :
    oneTower.nodeAt (P.levels n)
      ((selectionOfStrong P Q B hq hb).mapOne n p) ∈ Q.carrier := by
  induction n with
  | zero => exact oneTower.rootAt_mem Q P.levels hq
  | succ n ih =>
    let S := selectionOfStrong P Q B hq hb
    change oneTower.nodeAt (P.levels (n+1))
      (oneTower.selectorAt Q P.levels hq n (oneChild _ (S.mapOne n p.1)
        (S.mapPair n p.2))) ∈ Q.carrier
    exact oneTower.selectorAt_mem Q P.levels hq n _ (ih p.1)

theorem selectionOfStrong_enum_mem
    (P : StrongSubtree pairTower.ambient) (Q : StrongSubtree oneTower.ambient)
    (B : StrongSubtree enumTower.ambient) (hq : Q.levels = P.levels)
    (hb : B.levels = P.levels) (n : Nat) (p : EnumHistory n) :
    enumTower.nodeAt (P.levels n)
      ((selectionOfStrong P Q B hq hb).mapEnum n p) ∈ B.carrier := by
  induction n with
  | zero => exact enumTower.rootAt_mem B P.levels hb
  | succ n ih =>
    let S := selectionOfStrong P Q B hq hb
    change enumTower.nodeAt (P.levels (n+1))
      (enumTower.selectorAt B P.levels hb n (enumChild _ (S.mapEnum n p.1)
        (S.mapOne n p.2))) ∈ B.carrier
    exact enumTower.selectorAt_mem B P.levels hb n _ (ih p.1)

end ThreeUniformDiaries.DenseMatrix
