import DenseMatrix.WedgeCoordinates
import DenseMatrix.ConversePicture

/-!
# The actual selected history nodes

Bundle the already constructed selectors with their membership
in the three actual strong coordinate trees.  The maps used below
take values in the non-dependent Node types, so comparing two
reservoirs at different selected levels does not require repeated
dependent casts.  The root and child uniqueness lemmas are the
only geometric facts used by the converse and composition.
-/

namespace ThreeUniformDiaries.DenseMatrix
open Milliken Milliken.GeneralTree Ordered3Graph

namespace HistoryTower

variable (T : HistoryTower)

theorem source_zero_unique (S : StrongSubtree T.ambient) {x y : T.Node}
    (hx : x ∈ S.sourceLevel 0) (hy : y ∈ S.sourceLevel 0) : x = y := by
  rw [S.sourceLevel_zero_eq_singleton] at hx hy
  exact (show x = S.root from hx).trans (show y = S.root from hy).symm

theorem source_child_unique (S : StrongSubtree T.ambient) (n : Nat)
    {x c y z : T.Node} (hx : x ∈ S.sourceLevel n) (hc : x ⋖ c)
    (hy : y ∈ S.sourceLevel (n+1)) (hz : z ∈ S.sourceLevel (n+1))
    (hcy : c ≤ y) (hcz : c ≤ z) : y = z := by
  obtain ⟨w,hw,hu⟩ := S.successor_unique n x hx.1 hx.2 c hc
  exact (hu y ⟨hy.1,hy.2,hcy⟩).trans (hu z ⟨hz.1,hz.2,hcz⟩).symm

theorem restrict_node_le {i j : Nat} (h : i ≤ j) (p : T.F j) :
    T.nodeAt i (restrictHistory T.parent i j h p) ≤ T.nodeAt j p :=
  (T.nodeAt_le_iff _ _).mpr ⟨h,rfl⟩

end HistoryTower

namespace HistorySelection

def pairNode (S : HistorySelection) (i : Nat) (p : PairHistory i) : pairTower.Node :=
  pairTower.nodeAt (S.level i) (S.mapPair i p)

def oneNode (S : HistorySelection) (i : Nat) (p : OneHistory i) : oneTower.Node :=
  oneTower.nodeAt (S.level i) (S.mapOne i p)

def enumNode (S : HistorySelection) (i : Nat) (p : EnumHistory i) : enumTower.Node :=
  enumTower.nodeAt (S.level i) (S.mapEnum i p)

def hatNode (S : HistorySelection) (i : Nat) (p : EnumHistory (i+1)) : enumTower.Node :=
  enumTower.nodeAt (S.level i+1) (S.mapVertex i p)

/-- Immediate prescribed child, before skipping to the next
selected level. -/
def pairCone (S : HistorySelection) (i : Nat) (p : PairHistory (i+1)) :
    pairTower.Node :=
  pairTower.nodeAt (S.level i+1)
    (pairChild _ (S.mapPair i p.1) (S.mapPair i p.2.1) (S.mapPair i p.2.2.1) p.2.2.2)

def oneCone (S : HistorySelection) (i : Nat) (p : OneHistory (i+1)) :
    oneTower.Node :=
  oneTower.nodeAt (S.level i+1) (oneChild _ (S.mapOne i p.1) (S.mapPair i p.2))

theorem pairCone_child (S : HistorySelection) (i : Nat) (p : PairHistory (i+1)) :
    S.pairNode i p.1 ⋖ S.pairCone i p :=
  pairTower.nodeAt_child _ _

theorem oneCone_child (S : HistorySelection) (i : Nat) (p : OneHistory (i+1)) :
    S.oneNode i p.1 ⋖ S.oneCone i p :=
  oneTower.nodeAt_child _ _

theorem hatNode_child (S : HistorySelection) (i : Nat) (p : EnumHistory (i+1)) :
    S.enumNode i p.1 ⋖ S.hatNode i p :=
  enumTower.nodeAt_child _ _

theorem pairCone_le (S : HistorySelection) (hs : S.Extends)
    (i : Nat) (p : PairHistory (i+1)) :
    S.pairCone i p ≤ S.pairNode (i+1) p :=
  (pairTower.nodeAt_le_iff _ _).mpr ⟨S.increasing (Nat.lt_succ_self i),hs.pair i _⟩

theorem oneCone_le (S : HistorySelection) (hs : S.Extends)
    (i : Nat) (p : OneHistory (i+1)) :
    S.oneCone i p ≤ S.oneNode (i+1) p :=
  (oneTower.nodeAt_le_iff _ _).mpr ⟨S.increasing (Nat.lt_succ_self i),hs.one i _⟩

theorem hatNode_le (S : HistorySelection) (hs : S.Extends)
    (i : Nat) (p : EnumHistory (i+1)) :
    S.hatNode i p ≤ S.enumNode (i+1) p :=
  (enumTower.nodeAt_le_iff _ _).mpr ⟨S.increasing (Nat.lt_succ_self i),hs.enum i _⟩

end HistorySelection

/-- Congruence of immediate children with possibly different rank
indices.  The equality of rank is recovered from the parent node. -/
theorem pairChild_node_congr {i j : Nat}
    {p u v : PairHistory i} {p' u' v' : PairHistory j} {b b' : Bool}
    (hp : pairTower.nodeAt i p = pairTower.nodeAt j p')
    (hu : pairTower.nodeAt i u = pairTower.nodeAt j u')
    (hv : pairTower.nodeAt i v = pairTower.nodeAt j v')
    (hb : b = b') :
    pairTower.nodeAt (i+1) (pairChild i p u v b) =
      pairTower.nodeAt (j+1) (pairChild j p' u' v' b') := by
  have h : i = j := congrArg HistoryTower.Node.rank hp
  subst j
  rw [pairTower.nodeAt_injective _ hp,pairTower.nodeAt_injective _ hu,
    pairTower.nodeAt_injective _ hv,hb]

theorem oneChild_node_congr {i j : Nat}
    {q : OneHistory i} {q' : OneHistory j} {p : PairHistory i} {p' : PairHistory j}
    (hq : oneTower.nodeAt i q = oneTower.nodeAt j q')
    (hp : pairTower.nodeAt i p = pairTower.nodeAt j p') :
    oneTower.nodeAt (i+1) (oneChild i q p) =
      oneTower.nodeAt (j+1) (oneChild j q' p') := by
  have h : i = j := congrArg HistoryTower.Node.rank hq
  subst j
  rw [oneTower.nodeAt_injective _ hq,pairTower.nodeAt_injective _ hp]

theorem enumChild_node_congr {i j : Nat}
    {s : EnumHistory i} {s' : EnumHistory j} {q : OneHistory i} {q' : OneHistory j}
    (hs : enumTower.nodeAt i s = enumTower.nodeAt j s')
    (hq : oneTower.nodeAt i q = oneTower.nodeAt j q') :
    enumTower.nodeAt (i+1) (enumChild i s q) =
      enumTower.nodeAt (j+1) (enumChild j s' q') := by
  have h : i = j := congrArg HistoryTower.Node.rank hs
  subst j
  rw [enumTower.nodeAt_injective _ hs,oneTower.nodeAt_injective _ hq]

/-- A genuine realization of the recursion in actual strong trees.
The fields are proved by selectionOfWedge_realizes, not assumed
by the final Ramsey argument. -/
structure HistoryRealization where
  S : HistorySelection
  P : StrongSubtree pairTower.ambient
  Q : StrongSubtree oneTower.ambient
  B : StrongSubtree enumTower.ambient
  pLevels : P.levels = S.level
  qLevels : Q.levels = S.level
  bLevels : B.levels = S.level
  extension : S.Extends
  pair_mem : ∀ i p, S.pairNode i p ∈ P.sourceLevel i
  one_mem : ∀ i q, S.oneNode i q ∈ Q.sourceLevel i
  enum_mem : ∀ i s, S.enumNode i s ∈ B.sourceLevel i

noncomputable def HistoryRealization.ofWedge
    (U : StrongSubtree (wedge3 historyFactors)) (hroot : U.root = ⊥) :
    HistoryRealization where
  S := selectionOfWedge U hroot
  P := WedgeCoordinates.coordinate historyFactors U hroot 0
  Q := WedgeCoordinates.coordinate historyFactors U hroot 1
  B := WedgeCoordinates.coordinate historyFactors U hroot 2
  pLevels := rfl
  qLevels := rfl
  bLevels := rfl
  extension := selectionOfWedge_extends U hroot
  pair_mem := by
    intro i p
    exact ⟨selectionOfStrong_pair_mem
        (WedgeCoordinates.coordinate historyFactors U hroot 0)
        (WedgeCoordinates.coordinate historyFactors U hroot 1)
        (WedgeCoordinates.coordinate historyFactors U hroot 2) rfl rfl i p,
      pairTower.nodeAt_ambient_rank _ _⟩
  one_mem := by
    intro i p
    exact ⟨selectionOfStrong_one_mem
        (WedgeCoordinates.coordinate historyFactors U hroot 0)
        (WedgeCoordinates.coordinate historyFactors U hroot 1)
        (WedgeCoordinates.coordinate historyFactors U hroot 2) rfl rfl i p,
      oneTower.nodeAt_ambient_rank _ _⟩
  enum_mem := by
    intro i p
    exact ⟨selectionOfStrong_enum_mem
        (WedgeCoordinates.coordinate historyFactors U hroot 0)
        (WedgeCoordinates.coordinate historyFactors U hroot 1)
        (WedgeCoordinates.coordinate historyFactors U hroot 2) rfl rfl i p,
      enumTower.nodeAt_ambient_rank _ _⟩

end ThreeUniformDiaries.DenseMatrix
