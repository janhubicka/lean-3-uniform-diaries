import DenseMatrix.ActionEmbedding

/-!
# Full TR Ramsey theorem for finite enumerated hypergraphs

Colour finite tuples of images (equivalently, extend a colouring
of the genuine type-respecting embeddings arbitrarily off its
domain). The finite source is represented by the first h vertices
of any ordered graph on Nat. Only those vertices and their capped
meets enter the hypotheses or the monochromatic conclusion.

The proof is exactly the scalar rooted-wedge version of
thm:tr-ramsey: common universal raw-node map, fixed-stem scalar
Milliken, actual converse, actual composition, finite-stem
independence. There is no assumed Ramsey or factorization axiom.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Milliken Milliken.GeneralTree Ordered3Graph

def ExactTR (H K : Ordered3Graph Nat) (n : Nat) (f : Nat → Nat) : Prop :=
  StrictMono f ∧
  (∀ i < n, f i = i) ∧
  (∀ i x y, i < x → x < y → (H.edge i x y ↔ K.edge (f i) (f x) (f y))) ∧
  (∀ x y, K.oneMeetLevel (f x) (f y) = f (H.oneMeetLevel x y)) ∧
  (∀ x y z w, x < y → z < w →
    K.twoMeetLevel (f x) (f y) (f z) (f w) = f (H.twoMeetLevel x y z w))

def FiniteTR (H K : Ordered3Graph Nat) (h n : Nat) (a : Nat → Nat) : Prop :=
  StrictMono a ∧
  (∀ i < n, a i = i) ∧
  (∀ i x y, i < x → x < y → y < h → (H.edge i x y ↔ K.edge (a i) (a x) (a y))) ∧
  (∀ x < h, ∀ y < h, K.oneMeetLevel (a x) (a y) = a (H.oneMeetLevel x y)) ∧
  (∀ x < h, ∀ y < h, ∀ z < h, ∀ w < h, x < y → z < w →
    K.twoMeetLevel (a x) (a y) (a z) (a w) = a (H.twoMeetLevel x y z w))

theorem extendFinite_strictMono (h : Nat) (a : Fin h → Nat) (ha : StrictMono a) :
    ∃ f : Nat → Nat, StrictMono f ∧ ∀ i : Fin h, f i.val = a i := by
  classical
  by_cases hh : h = 0
  · subst h
    exact ⟨id,strictMono_id,fun i => Fin.elim0 i⟩
  · let top : Fin h := ⟨h-1,by omega⟩
    let f : Nat → Nat := fun i => if hi : i < h then a ⟨i,hi⟩ else a top + (i+1-h)
    refine ⟨f,?_,?_⟩
    · intro i j hij
      by_cases hj : j < h
      · have hi : i < h := hij.trans hj
        simp only [f,dif_pos hi,dif_pos hj]
        exact ha (show (⟨i,hi⟩ : Fin h) < ⟨j,hj⟩ from hij)
      · by_cases hi : i < h
        · have htop : (⟨i,hi⟩ : Fin h) ≤ top := by
            change i ≤ h-1
            omega
          have hle := ha.monotone htop
          simp only [f,dif_pos hi,dif_neg hj]
          omega
        · simp only [f,dif_neg hi,dif_neg hj]
          omega
    · intro i
      simp [f,i.isLt]

namespace HistoryRealization

noncomputable def finiteColour (G : GenericEnumerated3Graph) (H : Ordered3Graph Nat)
    (h n colors : Nat) [NeZero colors] (c : (Fin h → Nat) → Fin colors)
    (a : SFinite (wedge3 historyFactors) (h+1)) : Fin colors := by
  classical
  exact if he : ∃ U : StrongSubtree (wedge3 historyFactors),
      r (h+1) U = a ∧ U.root = ⊥ then
    c (fun i => (ofWedge (Classical.choose he) (Classical.choose_spec he).2).S.action G H n i.val)
  else ⟨0,Nat.pos_of_ne_zero (NeZero.ne colors)⟩

theorem finiteColour_eq (G : GenericEnumerated3Graph) (H : Ordered3Graph Nat)
    (h n colors : Nat) [NeZero colors] (c : (Fin h → Nat) → Fin colors)
    (U : StrongSubtree (wedge3 historyFactors)) (hu : U.root = ⊥) :
    finiteColour G H h n colors c (r (h+1) U) =
      c (fun i => (ofWedge U hu).S.action G H n i.val) := by
  classical
  unfold finiteColour
  have he : ∃ V : StrongSubtree (wedge3 historyFactors),
      r (h+1) V = r (h+1) U ∧ V.root = ⊥ := ⟨U,rfl,hu⟩
  rw [dif_pos he]
  apply congrArg c
  funext i
  exact HistorySelection.action_of_equal_hat _ _ G H H n i.val i.val
    (finite_hat_independent (Classical.choose he) U (Classical.choose_spec he).2 hu
      h (Classical.choose_spec he).1 i.val (enumHistory H (i.val+1)) i.isLt)

/-- The monochromatic factor is the literal composition of
the two actions on a finite source tuple. -/
theorem action_factorization
    (G : GenericEnumerated3Graph) (H : Ordered3Graph Nat) (h n : Nat)
    (a : Nat → Nat) (ha : FiniteTR H G.graph h n a)
    (U : StrongSubtree (wedge3 historyFactors)) (hu : U.root = ⊥)
    (hU : r (n+1) U = r (n+1) (identityStrongSubtree (wedge3 historyFactors))) :
    ∃ V : StrongSubtree (wedge3 historyFactors), ∃ hv : V.root = ⊥,
      V.Refines U ∧ r (n+1) V = r (n+1) (identityStrongSubtree (wedge3 historyFactors)) ∧
      (∀ i < h, (ofWedge V hv).S.action G H n i =
        (ofWedge U hu).S.action G G.graph n (a i)) := by
  let I : Set Nat := {i | i < h}
  have hd : ConversePicture.Downward I := fun x hx y hy => hy.trans_lt hx
  obtain ⟨S,hs,hstem,hlev,hhat⟩ :=
    converse_factorization H G.graph a ha.1 I hd
      (fun i x y hi hx hy hix hxy => ha.2.2.1 i x y hix hxy hy)
      ha.2.2.2.1 ha.2.2.2.2 n ha.2.1
  obtain ⟨V,hv,hVU,hVstem,hcomp⟩ := wedge_composition U S hu hs n hU hstem
  refine ⟨V,hv,hVU,hVstem,?_⟩
  intro i hi
  apply HistorySelection.action_of_equal_hat
  have hh := hhat i hi
  have hc := hcomp i (enumHistory H (i+1))
  -- Change to the nondependent raw-node action and use injectivity
  -- of the positive history-node representation.
  have hr : (ofWedge S hs).S.hatRaw (⟨i,enumHistory H (i+1)⟩ : RawBranchNode) =
      (⟨a i,enumHistory G.graph (a i+1)⟩ : RawBranchNode) :=
    RawBranchNode.asHistoryNode_injective hh
  have hraw := congrArg ((ofWedge U hu).S.hatRaw) hr
  exact hc.trans (congrArg RawBranchNode.asHistoryNode hraw)

end HistoryRealization

/-- Full (not merely auxiliary) finite TR Ramsey theorem.
The self-embedding preserves exact singleton and full pair meets.
The colouring is evaluated only on the first h vertices. -/
theorem fullTR_Ramsey
    (G : GenericEnumerated3Graph) (H : Ordered3Graph Nat)
    (h n colors : Nat) [NeZero colors]
    (c : (Fin h → Nat) → Fin colors)
    (he : ∀ i x y, i < x → x < y → y < n →
      (H.edge i x y ↔ G.graph.edge i x y)) :
    ∃ f : Nat → Nat, ExactTR G.graph G.graph n f ∧
      ∃ k : Fin colors, ∀ a : Nat → Nat, FiniteTR H G.graph h n a →
        c (fun i => f (a i.val)) = k := by
  obtain ⟨U,k,_,hstem,hmono⟩ := wedge3_fixedStem historyFactors n h colors
    (HistoryRealization.finiteColour G H h n colors c)
  have hu : U.root = ⊥ := WedgeCoordinates.root_of_fixedStem historyFactors U n hstem
  let R := HistoryRealization.ofWedge U hu
  let f := R.S.action G G.graph n
  have hf : ExactTR G.graph G.graph n f :=
    R.S.action_exact R.extension G G.graph n
      (HistoryRealization.wedge_selection_fixed U hu n hstem) (fun _ _ _ _ _ _ => Iff.rfl)
  refine ⟨f,hf,k,?_⟩
  intro a ha
  obtain ⟨V,hv,hVU,hVstem,hfactor⟩ :=
    HistoryRealization.action_factorization G H h n a ha U hu hstem
  have hcol := hmono V hVU hVstem
  rw [HistoryRealization.finiteColour_eq G H h n colors c V hv] at hcol
  have htuple : (fun i : Fin h => (HistoryRealization.ofWedge V hv).S.action G H n i.val) =
      (fun i : Fin h => f (a i.val)) := by
    funext i
    exact hfactor i.val i.isLt
  rwa [htuple] at hcol

end ThreeUniformDiaries.DenseMatrix
