import DenseMatrix.HistoryPictureMeets

/-!
# The meet-closed part of the finite and infinite converse

Allow any initial segment I of source indices, finite or infinite.
For a finite source only the exact-meet hypotheses on that segment
are used. The picture is formed in the target histories at the
image cuts, not in an abstract surrogate tree.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph

namespace ConversePicture

def Downward (I : Set Nat) : Prop :=
  ∀ x ∈ I, ∀ y ≤ x, y ∈ I

def one (K : Ordered3Graph Nat) (a : Nat → Nat) (I : Set Nat) :
    Set oneTower.Node :=
  {v | ∃ i x : Nat, i ∈ I ∧ x ∈ I ∧ i ≤ x ∧
    v = oneTower.nodeAt (a i) (oneHistory K (a i) (a x))}

def pair (K : Ordered3Graph Nat) (a : Nat → Nat) (I : Set Nat) :
    Set pairTower.Node :=
  {v | ∃ i x y : Nat, i ∈ I ∧ x ∈ I ∧ y ∈ I ∧ i ≤ x ∧ x < y ∧
    v = pairTower.nodeAt (a i) (pairHistory K (a i) (a x) (a y))}

def enumeration (K : Ordered3Graph Nat) (a : Nat → Nat) (I : Set Nat) :
    Set enumTower.Node :=
  {v | ∃ i : Nat, i ∈ I ∧ v = enumTower.nodeAt (a i) (enumHistory K (a i))}

theorem map_min_eq (a : Nat → Nat) (ha : Monotone a) (i j : Nat) :
    a (min i j) = min (a i) (a j) := by
  rcases le_total i j with h | h
  · simp [min_eq_left h,min_eq_left (ha h)]
  · simp [min_eq_right h,min_eq_right (ha h)]

theorem one_meet_closed (H K : Ordered3Graph Nat) (a : Nat → Nat)
    (ha : Monotone a) (I : Set Nat) (hI : Downward I)
    (hmeet : ∀ x ∈ I, ∀ y ∈ I,
      K.oneMeetLevel (a x) (a y) = a (H.oneMeetLevel x y)) :
    ∀ u ∈ one K a I, ∀ v ∈ one K a I, u ⊓ v ∈ one K a I := by
  rintro u ⟨i,x,hi,hx,hix,rfl⟩ v ⟨j,y,hj,hy,hjy,rfl⟩
  let k := min (min i j) (H.oneMeetLevel x y)
  have hki : k ≤ i := (min_le_left _ _).trans (min_le_left _ _)
  have hk : k ∈ I := hI i hi k hki
  have he : min (min (a i) (a j)) (K.oneMeetLevel (a x) (a y)) = a k := by
    rw [hmeet x hx y hy,← map_min_eq a ha,← map_min_eq a ha]
  refine ⟨k,x,hk,hx,hki.trans hix,?_⟩
  rw [oneHistory_inf K (a i) (a j) (a x) (a y) (ha hix) (ha hjy),he]

theorem pair_meet_closed (H K : Ordered3Graph Nat) (a : Nat → Nat)
    (ha : Monotone a) (I : Set Nat) (hI : Downward I)
    (hmeet : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, ∀ w ∈ I, x < y → z < w →
      K.twoMeetLevel (a x) (a y) (a z) (a w) = a (H.twoMeetLevel x y z w)) :
    ∀ u ∈ pair K a I, ∀ v ∈ pair K a I, u ⊓ v ∈ pair K a I := by
  rintro u ⟨i,x,y,hi,hx,hy,hix,hxy,rfl⟩ v ⟨j,z,w,hj,hz,hw,hjz,hzw,rfl⟩
  let k := min (min i j) (H.twoMeetLevel x y z w)
  have hki : k ≤ i := (min_le_left _ _).trans (min_le_left _ _)
  have hk : k ∈ I := hI i hi k hki
  have he : min (min (a i) (a j)) (K.twoMeetLevel (a x) (a y) (a z) (a w)) = a k := by
    rw [hmeet x hx y hy z hz w hw hxy hzw,← map_min_eq a ha,← map_min_eq a ha]
  refine ⟨k,x,y,hk,hx,hy,hki.trans hix,hxy,?_⟩
  rw [pairHistory_inf K (a i) (a j) (a x) (a y) (a z) (a w) (ha hix) (ha hjz),he]

theorem enum_meet_closed (K : Ordered3Graph Nat) (a : Nat → Nat)
    (ha : Monotone a) (I : Set Nat) (hI : Downward I) :
    ∀ u ∈ enumeration K a I, ∀ v ∈ enumeration K a I, u ⊓ v ∈ enumeration K a I := by
  rintro u ⟨i,hi,rfl⟩ v ⟨j,hj,rfl⟩
  refine ⟨min i j,hI i hi _ (min_le_left _ _),?_⟩
  rw [enumHistory_inf,← map_min_eq a ha]

theorem one_selected_rank (K : Ordered3Graph Nat) (a : Nat → Nat) (I : Set Nat)
    (v : oneTower.Node) (hv : v ∈ one K a I) :
    ∃ i ∈ I, v.rank = a i := by
  obtain ⟨i,x,hi,hx,hix,rfl⟩ := hv
  exact ⟨i,hi,rfl⟩

theorem pair_selected_rank (K : Ordered3Graph Nat) (a : Nat → Nat) (I : Set Nat)
    (v : pairTower.Node) (hv : v ∈ pair K a I) :
    ∃ i ∈ I, v.rank = a i := by
  obtain ⟨i,x,y,hi,hx,hy,hix,hxy,rfl⟩ := hv
  exact ⟨i,hi,rfl⟩

theorem enum_selected_rank (K : Ordered3Graph Nat) (a : Nat → Nat) (I : Set Nat)
    (v : enumTower.Node) (hv : v ∈ enumeration K a I) :
    ∃ i ∈ I, v.rank = a i := by
  obtain ⟨i,hi,rfl⟩ := hv
  exact ⟨i,hi,rfl⟩

theorem typeRespecting_pictures_closed (H K : Ordered3Graph Nat)
    (a : H.Embedding K) (ha : a.TypeRespecting) (I : Set Nat) (hI : Downward I) :
    (∀ u ∈ one K a I, ∀ v ∈ one K a I, u ⊓ v ∈ one K a I) ∧
    (∀ u ∈ pair K a I, ∀ v ∈ pair K a I, u ⊓ v ∈ pair K a I) ∧
    (∀ u ∈ enumeration K a I, ∀ v ∈ enumeration K a I, u ⊓ v ∈ enumeration K a I) :=
  ⟨one_meet_closed H K a a.strictMono.monotone I hI
    (fun x _ y _ => relationTypeRespecting_exactOneMeet H K a ha x y),
   pair_meet_closed H K a a.strictMono.monotone I hI
    (fun x _ y _ z _ w _ hxy hzw => relationTypeRespecting_exactTwoMeet H K a ha x y z w hxy hzw),
   enum_meet_closed K a a.strictMono.monotone I hI⟩

end ConversePicture
end ThreeUniformDiaries.DenseMatrix
