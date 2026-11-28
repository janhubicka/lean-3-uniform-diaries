import DenseMatrix.HistoryRestriction
import Milliken.AmbientTree

/-!
# One genuine rooted-tree implementation for all history coordinates

The only input is a tower of finite types with a unique root and
surjective parent operations. The carrier contains ALL raw nodes,
not only those realized by hypergraphs. The actual ambient rank is
the dependent level index.
-/

namespace ThreeUniformDiaries.DenseMatrix

structure HistoryTower where
  F : Nat → Type
  parent : ∀ n, F (n+1) → F n
  root : F 0
  root_unique : ∀ x : F 0, x = root
  finite : ∀ n, Finite (F n)
  parent_surj : ∀ n, Function.Surjective (parent n)

namespace HistoryTower

structure Node (T : HistoryTower) where
  rank : Nat
  data : T.F rank

variable (T : HistoryTower)

def ancestor (x : T.Node) (n : Nat) (h : n ≤ x.rank) : T.Node :=
  ⟨n, restrictHistory T.parent n x.rank h x.data⟩

@[simp] theorem ancestor_rank (x : T.Node) (n : Nat) (h : n ≤ x.rank) :
    (T.ancestor x n h).rank = n := rfl

@[simp] theorem ancestor_self (x : T.Node) :
    T.ancestor x x.rank (le_refl _) = x := by
  cases x with
  | mk n a =>
    unfold ancestor
    simp only [restrictHistory_self]

theorem ancestor_trans (x : T.Node) {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ x.rank) :
    T.ancestor (T.ancestor x j hj) i hij =
      T.ancestor x i (hij.trans hj) := by
  unfold ancestor
  exact congrArg (Node.mk i) (restrictHistory_trans T.parent hij hj x.data)

instance : LE T.Node where
  le x y := ∃ h : x.rank ≤ y.rank, x = T.ancestor y x.rank h

theorem le_iff (x y : T.Node) :
    x ≤ y ↔ ∃ h : x.rank ≤ y.rank, x = T.ancestor y x.rank h := Iff.rfl

theorem rank_mono {x y : T.Node} (h : x ≤ y) : x.rank ≤ y.rank := by
  obtain ⟨hr,_⟩ := (T.le_iff x y).mp h
  exact hr

theorem eq_ancestor {x y : T.Node} (h : x ≤ y) :
    x = T.ancestor y x.rank (T.rank_mono h) := by
  obtain ⟨hr,he⟩ := (T.le_iff x y).mp h
  exact he

theorem ancestor_le (x : T.Node) {n : Nat} (h : n ≤ x.rank) :
    T.ancestor x n h ≤ x :=
  (T.le_iff _ _).mpr ⟨h, rfl⟩

theorem le_refl_node (x : T.Node) : x ≤ x :=
  (T.le_iff _ _).mpr ⟨le_refl _, (T.ancestor_self x).symm⟩

theorem le_trans_node {x y z : T.Node} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  have ha := T.rank_mono hxy
  have hb := T.rank_mono hyz
  apply (T.le_iff _ _).mpr
  refine ⟨ha.trans hb, ?_⟩
  calc
    x = T.ancestor y x.rank ha := T.eq_ancestor hxy
    _ = T.ancestor (T.ancestor z y.rank hb) x.rank ha := by
      congr 1
      exact T.eq_ancestor hyz
    _ = T.ancestor z x.rank (ha.trans hb) := T.ancestor_trans z ha hb

theorem eq_of_le_rank_eq {x y : T.Node} (h : x ≤ y) (hr : x.rank = y.rank) :
    x = y := by
  calc
    x = T.ancestor y x.rank (T.rank_mono h) := T.eq_ancestor h
    _ = T.ancestor y y.rank (le_refl _) := by
      congr 1
    _ = y := T.ancestor_self y

instance : PartialOrder T.Node where
  le_refl := T.le_refl_node
  le_trans := fun _ _ _ => T.le_trans_node
  le_antisymm := fun _ _ hxy hyx =>
    T.eq_of_le_rank_eq hxy (le_antisymm (T.rank_mono hxy) (T.rank_mono hyx))

theorem rank_lt {x y : T.Node} (h : x < y) : x.rank < y.rank := by
  have hl := T.rank_mono h.le
  by_contra hn
  exact h.ne (T.eq_of_le_rank_eq h.le (by omega))

theorem le_of_common_ancestor {x y z : T.Node} (hx : x ≤ z) (hy : y ≤ z)
    (h : x.rank ≤ y.rank) : x ≤ y := by
  apply (T.le_iff x y).mpr
  refine ⟨h, ?_⟩
  calc
    x = T.ancestor z x.rank (h.trans (T.rank_mono hy)) := T.eq_ancestor hx
    _ = T.ancestor (T.ancestor z y.rank (T.rank_mono hy)) x.rank h :=
      (T.ancestor_trans z h (T.rank_mono hy)).symm
    _ = T.ancestor y x.rank h := by
      congr 1
      exact (T.eq_ancestor hy).symm

def rootNode : T.Node := ⟨0,T.root⟩

theorem rank_zero_eq_root (x : T.Node) (h : x.rank = 0) : x = T.rootNode := by
  cases x with
  | mk n a =>
    change n = 0 at h
    subst n
    exact congrArg (Node.mk 0) (T.root_unique a)

instance : OrderBot T.Node where
  bot := T.rootNode
  bot_le x := by
    have h := T.ancestor_le x (Nat.zero_le x.rank)
    have he := T.rank_zero_eq_root (T.ancestor x 0 (Nat.zero_le x.rank)) rfl
    exact he ▸ h

theorem bot_rank : (⊥ : T.Node).rank = 0 := rfl

/-- Meet is the deepest common ancestor. This definition also works
for completely inconsistent raw history nodes. -/
noncomputable def commonRank (x y : T.Node) : Nat := by
  classical
  exact Nat.findGreatest (fun n => ∃ z : T.Node, z.rank = n ∧ z ≤ x ∧ z ≤ y)
    (min x.rank y.rank)

theorem commonRank_witness (x y : T.Node) :
    ∃ z : T.Node, z.rank = T.commonRank x y ∧ z ≤ x ∧ z ≤ y := by
  classical
  unfold commonRank
  apply Nat.findGreatest_spec (P := fun n => ∃ z : T.Node, z.rank = n ∧ z ≤ x ∧ z ≤ y) (m := 0)
  · omega
  · exact ⟨⊥, rfl, bot_le, bot_le⟩

noncomputable def meet (x y : T.Node) : T.Node :=
  Classical.choose (T.commonRank_witness x y)

theorem meet_spec (x y : T.Node) :
    (T.meet x y).rank = T.commonRank x y ∧ T.meet x y ≤ x ∧ T.meet x y ≤ y :=
  Classical.choose_spec (T.commonRank_witness x y)

theorem le_meet_node {x y z : T.Node} (hx : z ≤ x) (hy : z ≤ y) :
    z ≤ T.meet x y := by
  classical
  have hr : z.rank ≤ T.commonRank x y := by
    unfold commonRank
    exact Nat.le_findGreatest (le_min (T.rank_mono hx) (T.rank_mono hy)) ⟨z,rfl,hx,hy⟩
  apply T.le_of_common_ancestor hx (T.meet_spec x y).2.1
  rwa [(T.meet_spec x y).1]

noncomputable instance : SemilatticeInf T.Node where
  inf := T.meet
  inf_le_left := fun x y => (T.meet_spec x y).2.1
  inf_le_right := fun x y => (T.meet_spec x y).2.2
  le_inf := fun _ _ _ hx hy => T.le_meet_node hx hy

def predNode (x : T.Node) : T.Node :=
  T.ancestor x (x.rank-1) (Nat.sub_le _ _)

theorem pred_rank (x : T.Node) : (T.predNode x).rank = x.rank-1 := rfl

instance : PredOrder T.Node where
  pred := T.predNode
  pred_le x := T.ancestor_le x _
  min_of_le_pred := by
    intro x hx
    have h := T.rank_mono hx
    change x.rank ≤ x.rank-1 at h
    have he : x = (⊥ : T.Node) := T.rank_zero_eq_root x (by omega)
    rw [he]
    exact isMin_bot
  le_pred_of_lt := by
    intro x y h
    apply T.le_of_common_ancestor h.le (T.ancestor_le y _)
    have hr := T.rank_lt h
    change x.rank ≤ y.rank-1
    omega

instance : WellFoundedLT T.Node :=
  (measure Node.rank).wf.mono (fun _ _ h => T.rank_lt h)

theorem covBy_iff (x y : T.Node) :
    x ⋖ y ↔ x ≤ y ∧ y.rank = x.rank+1 := by
  constructor
  · intro h
    have hr := T.rank_lt h.lt
    refine ⟨h.le, ?_⟩
    by_contra hn
    have hk : x.rank+1 ≤ y.rank := by omega
    let z := T.ancestor y (x.rank+1) hk
    have hz : z ≤ y := T.ancestor_le y hk
    have hxz : x ≤ z := T.le_of_common_ancestor h.le hz (by
      change x.rank ≤ x.rank+1
      omega)
    have hxlt : x < z := lt_of_le_of_ne hxz (by
      intro he
      have hh := congrArg Node.rank he
      change x.rank = x.rank+1 at hh
      omega)
    have hzlt : z < y := lt_of_le_of_ne hz (by
      intro he
      have hh := congrArg Node.rank he
      change x.rank+1 = y.rank at hh
      omega)
    exact h.2 hxlt hzlt
  · rintro ⟨h,hr⟩
    have hlt : x < y := lt_of_le_of_ne h (by
      intro he
      have hh := congrArg Node.rank he
      omega)
    refine ⟨hlt, ?_⟩
    intro z hxz hzy
    have h1 := T.rank_lt hxz
    have h2 := T.rank_lt hzy
    omega

theorem level_finite (n : Nat) : ({x : T.Node | x.rank = n} : Set T.Node).Finite := by
  letI : Finite (T.F n) := T.finite n
  apply (Set.finite_range (fun a : T.F n => (Node.mk n a : T.Node))).subset
  intro x hx
  cases x with
  | mk k a =>
    change k = n at hx
    subst k
    exact ⟨a,rfl⟩

theorem children_finite (x : T.Node) : ({y : T.Node | x ⋖ y} : Set T.Node).Finite := by
  apply (T.level_finite (x.rank+1)).subset
  intro y hy
  exact (T.covBy_iff x y).mp hy |>.2

theorem has_child (x : T.Node) : ∃ y : T.Node, x ⋖ y := by
  obtain ⟨a,ha⟩ := T.parent_surj x.rank x.data
  let y : T.Node := ⟨x.rank+1,a⟩
  refine ⟨y,(T.covBy_iff x y).mpr ⟨?_,rfl⟩⟩
  apply (T.le_iff x y).mpr
  refine ⟨Nat.le_succ _, ?_⟩
  have he : T.ancestor y x.rank (Nat.le_succ _) = x := by
    cases x with
    | mk n b =>
      change T.parent n a = b at ha
      unfold ancestor
      change Node.mk n (restrictHistory T.parent n (n+1) _ a) = Node.mk n b
      rw [restrictHistory_step T.parent (le_refl n), restrictHistory_self, ha]
  exact he.symm

noncomputable def rootedTree : RootedTree where
  α := T.Node

noncomputable def ambient : Milliken.AmbientTree where
  toRootedTree := T.rootedTree
  finite_children := T.children_finite
  has_child := T.has_child

theorem ambient_rank (x : T.Node) : T.ambient.level x = x.rank := by
  have aux : ∀ n (x : T.Node), x.rank = n → T.ambient.level x = n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have he := T.rank_zero_eq_root x hx
      change x = (⊥ : T.Node) at he
      rw [he]
      exact T.ambient.level_root
    | succ n ih =>
      intro x hx
      let y := T.ancestor x n (by omega)
      have hy : y.rank = n := rfl
      have hcov : y ⋖ x := (T.covBy_iff y x).mpr ⟨T.ancestor_le x _, by omega⟩
      have hstep := T.ambient.level_covBy hcov
      have hn := ih y hy
      omega
  exact aux x.rank x rfl

end HistoryTower

def pairTower : HistoryTower where
  F := PairHistory
  parent := pairParent
  root := ()
  root_unique := by intro x; change Unit at x; cases x; rfl
  finite := fun n => inferInstance
  parent_surj := by intro n p; exact ⟨pairChild n p p p false,rfl⟩

def oneTower : HistoryTower where
  F := OneHistory
  parent := oneParent
  root := ()
  root_unique := by intro x; change Unit at x; cases x; rfl
  finite := fun n => inferInstance
  parent_surj := by
    intro n p
    have h : ∀ k, Nonempty (PairHistory k) := by
      intro k
      induction k with
      | zero => exact ⟨()⟩
      | succ k ih =>
        obtain ⟨q⟩ := ih
        exact ⟨pairChild k q q q false⟩
    obtain ⟨q⟩ := h n
    exact ⟨oneChild n p q,rfl⟩

def enumTower : HistoryTower where
  F := EnumHistory
  parent := enumParent
  root := ()
  root_unique := by intro x; change Unit at x; cases x; rfl
  finite := fun n => inferInstance
  parent_surj := by
    intro n p
    have h : ∀ k, Nonempty (OneHistory k) := by
      intro k
      induction k with
      | zero => exact ⟨()⟩
      | succ k ih =>
        obtain ⟨q⟩ := ih
        obtain ⟨p,hp⟩ := oneTower.parent_surj k q
        exact ⟨p⟩
    obtain ⟨q⟩ := h n
    exact ⟨enumChild n p q,rfl⟩

end ThreeUniformDiaries.DenseMatrix
