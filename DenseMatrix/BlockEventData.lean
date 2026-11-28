import DenseMatrix.BlockEndClasses
import DenseMatrix.BinaryRefinement
import DenseMatrix.GradedEnumeration

/-!
# The actual finite events and their countable enumeration

There are no abstract existence hypotheses on events. Pair
features are the continuation bit followed by the two end
columns, singleton features are the end columns, and a split
is present exactly when both sides are nonempty. A finite
banded numeric code orders the pair splits before singleton
splits before coding, in increasing feature-bit order.
-/
namespace ThreeUniformDiaries.DenseMatrix
namespace BlockLabels

open BinaryRefinement

def pairWidth (n : Nat) : Nat := 1+2*(n+1)

noncomputable def pairFeature (n : Nat) (p : ActivePair n) :
    Fin (pairWidth n) → Bool :=
  fun j =>
    if j.val = 0 then continuationBit n p.left.val p.right.val
    else if hj : j.val < n+2 then endBits n p.left.val ⟨j.val-1,by omega⟩
    else endBits n p.right.val ⟨j.val-(n+2),by have h := j.isLt; unfold pairWidth at h; omega⟩

theorem pairFeature_first (n : Nat) (p : ActivePair n) :
    pairFeature n p ⟨0,by unfold pairWidth; omega⟩ =
      continuationBit n p.left.val p.right.val := by
  simp [pairFeature]

theorem pairFeature_left (n : Nat) (p : ActivePair n) (j : Fin (n+1)) :
    pairFeature n p ⟨j.val+1,by have h := j.isLt; unfold pairWidth; omega⟩ =
      endBits n p.left.val j := by
  have hj : j.val+1 < n+2 := by have h := j.isLt; omega
  simp [pairFeature,hj]

theorem pairFeature_right (n : Nat) (p : ActivePair n) (j : Fin (n+1)) :
    pairFeature n p ⟨n+2+j.val,by have h := j.isLt; unfold pairWidth; omega⟩ =
      endBits n p.right.val j := by
  have h0 : n+2+j.val ≠ 0 := by omega
  have hj : ¬ n+2+j.val < n+2 := by omega
  have he : n+2+j.val-(n+2) = j.val := by omega
  simp [pairFeature,h0,hj,he]

theorem pairFeature_eq_iff (n : Nat) (p q : ActivePair n) :
    pairFeature n p = pairFeature n q ↔
      continuationBit n p.left.val p.right.val = continuationBit n q.left.val q.right.val ∧
      endBits n p.left.val = endBits n q.left.val ∧
      endBits n p.right.val = endBits n q.right.val := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · have hh := congrFun h (⟨0,by unfold pairWidth; omega⟩ : Fin (pairWidth n))
      rw [pairFeature_first,pairFeature_first] at hh
      exact hh
    · funext j
      have hh := congrFun h (⟨j.val+1,by have h := j.isLt; unfold pairWidth; omega⟩ : Fin (pairWidth n))
      rw [pairFeature_left,pairFeature_left] at hh
      exact hh
    · funext j
      have hh := congrFun h (⟨n+2+j.val,by have h := j.isLt; unfold pairWidth; omega⟩ : Fin (pairWidth n))
      rw [pairFeature_right,pairFeature_right] at hh
      exact hh
  · rintro ⟨h0,h1,h2⟩
    funext j
    unfold pairFeature
    rw [h0,h1,h2]

theorem endPair_eq_iff (n : Nat) (p q : ActivePair n) :
    endPair n p = endPair n q ↔ oldPair n p = oldPair n q ∧ pairFeature n p = pairFeature n q := by
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h,(pairFeature_eq_iff n p q).mpr ?_⟩
    exact ⟨congrArg (fun x => x.2.1) h,congrArg (fun x => x.2.2.1) h,
      congrArg (fun x => x.2.2.2) h⟩
  · rintro ⟨h,hf⟩
    obtain ⟨h0,h1,h2⟩ := (pairFeature_eq_iff n p q).mp hf
    exact Prod.ext h (Prod.ext h0 (Prod.ext h1 h2))

abbrev PairKey (n : Nat) := Key (PairState n) (pairWidth n)
abbrev OneKey (n : Nat) := Key (Table n) (n+1)

def oneFeature (n : Nat) (a : Active n) : Fin (n+1) → Bool := endBits n a.val

abbrev PairEvent (n : Nat) :=
  {k : PairKey n // Present (oldPair n) (pairWidth n) (pairFeature n) k}

abbrev OneEvent (n : Nat) :=
  {k : OneKey n // Present (oldClass n) (n+1) (oneFeature n) k}

abbrev Terminal (n : Nat) := {t : Table n // Permitted n t}

inductive Event (n : Nat) where
  | pair : PairEvent n → Event n
  | one : OneEvent n → Event n
  | leaf : Terminal n → Event n

def terminalLabel (n : Nat) (hn : 3 ≤ n) (t : Terminal n) : Label :=
  ⟨n,t.val,hn,t.property⟩

/-- A bit-banded code for all keys, including absent keys.
Skipping unoccupied codes leaves exactly the present splits. -/
noncomputable def keyCap (C : Type) [Fintype C] (m : Nat) : Nat :=
  m * Fintype.card (Key C m)

noncomputable def keyCode {C : Type} [Fintype C] {m : Nat} (k : Key C m) : Nat :=
  k.atBit.val * Fintype.card (Key C m) +
    ((Fintype.equivFin (Key C m)) k).val

theorem keyCode_lt_cap {C : Type} [Fintype C] {m : Nat} (k : Key C m) :
    keyCode k < keyCap C m := by
  let N := Fintype.card (Key C m)
  have hr : ((Fintype.equivFin (Key C m)) k).val < N :=
    ((Fintype.equivFin (Key C m)) k).isLt
  have hb : (k.atBit.val+1)*N ≤ m*N :=
    Nat.mul_le_mul_right N k.atBit.isLt
  rw [Nat.add_mul,one_mul] at hb
  change k.atBit.val*N+((Fintype.equivFin (Key C m)) k).val < m*N
  omega

theorem keyCode_bit_lt {C : Type} [Fintype C] {m : Nat} {k l : Key C m}
    (h : k.atBit < l.atBit) : keyCode k < keyCode l := by
  let N := Fintype.card (Key C m)
  have hr : ((Fintype.equivFin (Key C m)) k).val < N :=
    ((Fintype.equivFin (Key C m)) k).isLt
  have hb : (k.atBit.val+1)*N ≤ l.atBit.val*N :=
    Nat.mul_le_mul_right N h
  rw [Nat.add_mul,one_mul] at hb
  change k.atBit.val*N+((Fintype.equivFin (Key C m)) k).val <
    l.atBit.val*N+((Fintype.equivFin (Key C m)) l).val
  omega

theorem keyCode_inj {C : Type} [Fintype C] {m : Nat} :
    Function.Injective (@keyCode C _ m) := by
  intro k l h
  have he : k.atBit = l.atBit := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact (ne_of_lt (keyCode_bit_lt hl)) h
    · exact (ne_of_gt (keyCode_bit_lt hl)) h
  apply (Fintype.equivFin (Key C m)).injective
  apply Fin.ext
  unfold keyCode at h
  rw [he] at h
  omega

noncomputable def pairCap (n : Nat) : Nat := keyCap (PairState n) (pairWidth n)
noncomputable def oneCap (n : Nat) : Nat := keyCap (Table n) (n+1)

noncomputable def eventCap (n : Nat) : Nat :=
  pairCap n + oneCap n + Fintype.card (Table n)

noncomputable def eventCode (n : Nat) : Event n → Nat
  | .pair p => keyCode p.val
  | .one p => pairCap n + keyCode p.val
  | .leaf t => pairCap n + oneCap n + ((Fintype.equivFin (Table n)) t.val).val

theorem eventCode_below (n : Nat) (e : Event n) :
    eventCode n e < eventCap n := by
  cases e with
  | pair p =>
    have h : keyCode p.val < pairCap n := keyCode_lt_cap p.val
    change keyCode p.val < pairCap n + oneCap n + Fintype.card (Table n)
    omega
  | one p =>
    have h : keyCode p.val < oneCap n := keyCode_lt_cap p.val
    change pairCap n + keyCode p.val < pairCap n + oneCap n + Fintype.card (Table n)
    omega
  | leaf p =>
    have h := ((Fintype.equivFin (Table n)) p.val).isLt
    change pairCap n + oneCap n + ((Fintype.equivFin (Table n)) p.val).val <
      pairCap n + oneCap n + Fintype.card (Table n)
    omega

theorem eventCode_pair_before_one (n : Nat) (p : PairEvent n) (q : OneEvent n) :
    eventCode n (.pair p) < eventCode n (.one q) := by
  have h : keyCode p.val < pairCap n := keyCode_lt_cap p.val
  change keyCode p.val < pairCap n+keyCode q.val
  omega

theorem eventCode_pair_before_leaf (n : Nat) (p : PairEvent n) (q : Terminal n) :
    eventCode n (.pair p) < eventCode n (.leaf q) := by
  have h : keyCode p.val < pairCap n := keyCode_lt_cap p.val
  change keyCode p.val < pairCap n+oneCap n+((Fintype.equivFin (Table n)) q.val).val
  omega

theorem eventCode_one_before_leaf (n : Nat) (p : OneEvent n) (q : Terminal n) :
    eventCode n (.one p) < eventCode n (.leaf q) := by
  have h : keyCode p.val < oneCap n := keyCode_lt_cap p.val
  change pairCap n+keyCode p.val < pairCap n+oneCap n+((Fintype.equivFin (Table n)) q.val).val
  omega

theorem eventCode_inj (n : Nat) : Function.Injective (eventCode n) := by
  intro x y h
  cases x with
  | pair p =>
    cases y with
    | pair q =>
      exact congrArg Event.pair (Subtype.ext (keyCode_inj h))
    | one q => exact ((ne_of_lt (eventCode_pair_before_one n p q)) h).elim
    | leaf q => exact ((ne_of_lt (eventCode_pair_before_leaf n p q)) h).elim
  | one p =>
    cases y with
    | pair q => exact ((ne_of_gt (eventCode_pair_before_one n q p)) h).elim
    | one q =>
      have he : keyCode p.val = keyCode q.val := by
        change pairCap n+keyCode p.val = pairCap n+keyCode q.val at h
        omega
      exact congrArg Event.one (Subtype.ext (keyCode_inj he))
    | leaf q => exact ((ne_of_lt (eventCode_one_before_leaf n p q)) h).elim
  | leaf p =>
    cases y with
    | pair q => exact ((ne_of_gt (eventCode_pair_before_leaf n q p)) h).elim
    | one q => exact ((ne_of_gt (eventCode_one_before_leaf n q p)) h).elim
    | leaf q =>
      have he : ((Fintype.equivFin (Table n)) p.val).val =
        ((Fintype.equivFin (Table n)) q.val).val := by
        change pairCap n+oneCap n+((Fintype.equivFin (Table n)) p.val).val =
          pairCap n+oneCap n+((Fintype.equivFin (Table n)) q.val).val at h
        omega
      exact congrArg Event.leaf (Subtype.ext ((Fintype.equivFin _).injective (Fin.ext he)))

abbrev AllEvents := Σ n : Nat, Event (n+3)

noncomputable def blockCode : GradedCode (fun n => Event (n+3)) where
  cap := fun n => eventCap (n+3)
  code := fun n => eventCode (n+3)
  below := fun n => eventCode_below (n+3)
  injective := fun n => eventCode_inj (n+3)
  witness := fun n => .leaf ⟨zeroTable (n+3),zero_permitted (n+3)⟩

noncomputable def vertex (e : AllEvents) : Nat :=
  blockCode.index e+3

noncomputable def eventAt (i : Nat) : AllEvents :=
  blockCode.enumeration (i-3)

theorem vertex_inj : Function.Injective vertex := by
  intro x y h
  apply blockCode.enumeration.symm.injective
  change blockCode.index x+3 = blockCode.index y+3 at h
  exact Nat.add_right_cancel h

theorem eventAt_vertex (e : AllEvents) : eventAt (vertex e) = e := by
  unfold eventAt vertex
  have h : blockCode.index e+3-3 = blockCode.index e := by omega
  rw [h]
  exact blockCode.enumeration.apply_symm_apply e

theorem vertex_eventAt (i : Nat) (hi : 3 ≤ i) : vertex (eventAt i) = i := by
  unfold vertex eventAt GradedCode.index
  rw [Equiv.symm_apply_apply]
  omega

theorem vertex_grade_lt {x y : AllEvents} (h : x.1 < y.1) :
    vertex x < vertex y := by
  have hh := blockCode.index_lt_of_grade h
  change blockCode.index x+3 < blockCode.index y+3
  omega

theorem vertex_same_block {n : Nat} (x y : Event (n+3)) :
    vertex ⟨n,x⟩ < vertex ⟨n,y⟩ ↔ eventCode (n+3) x < eventCode (n+3) y := by
  have h := blockCode.index_same_grade x y
  change blockCode.index ⟨n,x⟩+3 < blockCode.index ⟨n,y⟩+3 ↔ _
  change blockCode.index ⟨n,x⟩ < blockCode.index ⟨n,y⟩ ↔ eventCode (n+3) x < eventCode (n+3) y at h
  exact (show blockCode.index ⟨n,x⟩+3 < blockCode.index ⟨n,y⟩+3 ↔
    blockCode.index ⟨n,x⟩ < blockCode.index ⟨n,y⟩ from by omega).trans h

theorem vertex_ge_three (e : AllEvents) : 3 ≤ vertex e := by
  unfold vertex
  omega

theorem vertex_grade_le {x y : AllEvents} (h : vertex x ≤ vertex y) : x.1 ≤ y.1 := by
  by_contra hn
  exact (not_lt_of_ge h) (vertex_grade_lt (Nat.lt_of_not_ge hn))

theorem vertex_pair_before_one (n : Nat) (p : PairEvent (n+3)) (q : OneEvent (n+3)) :
    vertex ⟨n,.pair p⟩ < vertex ⟨n,.one q⟩ :=
  (vertex_same_block _ _).mpr (eventCode_pair_before_one _ p q)

theorem vertex_pair_before_leaf (n : Nat) (p : PairEvent (n+3)) (q : Terminal (n+3)) :
    vertex ⟨n,.pair p⟩ < vertex ⟨n,.leaf q⟩ :=
  (vertex_same_block _ _).mpr (eventCode_pair_before_leaf _ p q)

theorem vertex_one_before_leaf (n : Nat) (p : OneEvent (n+3)) (q : Terminal (n+3)) :
    vertex ⟨n,.one p⟩ < vertex ⟨n,.leaf q⟩ :=
  (vertex_same_block _ _).mpr (eventCode_one_before_leaf _ p q)

theorem keyCode_le_bit {C : Type} [Fintype C] {m : Nat} {k l : Key C m}
    (h : keyCode k < keyCode l) : k.atBit ≤ l.atBit := by
  by_contra hn
  exact (not_lt_of_ge (keyCode_bit_lt (lt_of_not_ge hn)).le) h

/-- The designated first pair split really is one of the
enumerated present keys, with no assumed event-selection axiom. -/
noncomputable def designatedKey (n : Nat) (R : PairState n) : PairKey n :=
  ⟨R,⟨0,by unfold pairWidth; omega⟩,fun _ => false⟩

theorem designated_present (n : Nat) (hn : 3 ≤ n) (s t : Table n)
    (hs : Permitted n s) (ht : Permitted n t) (sigma : Bool) (p : Fin n → Bool)
    (hp0 : p ⟨0,by omega⟩ = false) (hp1 : p ⟨1,by omega⟩ = sigma)
    (hp2 : p ⟨2,by omega⟩ = !sigma)
    (hcompat : s ≠ t → (tableLex n s t ↔ sigma = true)) :
    Present (oldPair n) (pairWidth n) (pairFeature n) (designatedKey n (s,t,p)) := by
  have hex (b : Bool) : ∃ q : ActivePair n,
      oldPair n q = (s,t,p) ∧ pairFeature n q (designatedKey n (s,t,p)).atBit = b := by
    obtain ⟨a,c,ha,hc,hpa,hpc,hw,hbit⟩ :=
      designated_pair_available n hn s t hs ht sigma p hp0 hp1 hp2 hcompat b
    let q : ActivePair n := ⟨⟨a,ha.le⟩,⟨c,ha.le.trans hc.le⟩,Or.inl hc⟩
    refine ⟨q,Prod.ext hpa (Prod.ext hpc hw),?_⟩
    change pairFeature n q ⟨0,by unfold pairWidth; omega⟩ = b
    rw [pairFeature_first]
    exact hbit
  obtain ⟨a,ha,hba⟩ := hex false
  obtain ⟨b,hb,hbb⟩ := hex true
  refine ⟨fun _ _ => rfl,⟨a,⟨ha,?_⟩,hba⟩,⟨b,⟨hb,?_⟩,hbb⟩⟩
  all_goals
    intro j hj
    have h : j.val < 0 := hj
    omega

end BlockLabels
end ThreeUniformDiaries.DenseMatrix
