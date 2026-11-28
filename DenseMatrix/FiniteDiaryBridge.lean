import DenseMatrix.CountableUnavoidability
import DenseMatrix.DiaryEnvelopes
import ThreeUniformDiaries.DiaryFiniteFamilyCountableCompletion
import ThreeUniformDiaries.DiaryUpperBoundFiniteSupportActualCode
import ThreeUniformDiaries.DiaryFiniteSupportCardinality

/-! The bounded finite diary interface and the new proof.

Reuse only the previously proved local finite support extraction,
finite-to-countable completion and finite meet certificates.
In particular no old Ramsey-degree or ATR Ramsey theorem is
used. Convert local one/auxiliary-type agreements into exact
full meets using the actual finite meet theorems. The new
countable unavoidability theorem supplies the finite lower bound.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

theorem finiteAux_to_fullTR {H K : Ordered3Graph Nat} {h n : Nat} {f : Nat → Nat}
    (E : FiniteAuxEmbedding H K f h) (hfix : ∀ i < n, f i = i) :
    FiniteTR H K h n f := by
  refine ⟨E.strictMono,hfix,E.edge_iff,?_,?_⟩
  · intro x hx y hy
    exact E.oneMeetLevel_eq x y hx hy
  · intro x hx y hy z hz w hw hxy hzw
    have hmin (a b : Nat) : f (min a b) = min (f a) (f b) := by
      rcases le_total a b with h | h
      · simp [min_eq_left h,min_eq_left (E.strictMono.monotone h)]
      · simp [min_eq_right h,min_eq_right (E.strictMono.monotone h)]
    rw [K.twoMeetLevel_eq_min _ _ _ _ (E.strictMono hxy) (E.strictMono hzw),
      H.twoMeetLevel_eq_min _ _ _ _ hxy hzw,E.auxMeetLevel_eq _ _ _ _ hxy hzw hy hw,
      E.oneMeetLevel_eq _ _ hx hz,E.oneMeetLevel_eq _ _ hy hw,hmin,hmin]

/-- Marker-fixed full TR maps reflect each of the three roles,
including in a finite source interval. -/
theorem exactTR_roles {H K : Ordered3Graph Nat} {f : Nat → Nat}
    (E : ExactTR H K 3 f) (x : Nat) (hx : 3 ≤ x) :
    (IsLeaf H x ↔ IsLeaf K (f x)) ∧
    (IsOneSplit H x ↔ IsOneSplit K (f x)) ∧
    (IsTwoSplit H x ↔ IsTwoSplit K (f x)) := by
  have h0 := E.2.2.1 0 1 x (by decide) (by omega)
  have h1 := E.2.2.1 0 2 x (by decide) (by omega)
  rw [E.2.1 0 (by decide),E.2.1 1 (by decide)] at h0
  rw [E.2.1 0 (by decide),E.2.1 2 (by decide)] at h1
  have hm := E.1 (show 2 < x by omega)
  rw [E.2.1 2 (by decide)] at hm
  have hx' : 3 ≤ f x := by omega
  simp only [IsLeaf,IsOneSplit,IsTwoSplit,hx,hx',true_and,h0,h1,iff_self,and_self]

theorem finiteMeet_postcomp {H K L : Ordered3Graph Nat} {n : Nat} {f g : Nat → Nat}
    (E : FiniteMeetEmbedding H K n f) (F : ExactTR K L 3 g) :
    FiniteMeetEmbedding H L n (g ∘ f) := by
  refine ⟨F.1.comp E.strictMono,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change g (f 0) = 0
    rw [E.marker_zero,F.2.1 0 (by decide)]
  · change g (f 1) = 1
    rw [E.marker_one,F.2.1 1 (by decide)]
  · change g (f 2) = 2
    rw [E.marker_two,F.2.1 2 (by decide)]
  · intro a b c hab hbc hc
    exact (F.2.2.1 _ _ _ (E.strictMono hab) (E.strictMono hbc)).symm.trans
      (E.edge_iff a b c hab hbc hc)
  · intro u hu3 hu
    have hh := E.strictMono (show 2 < u by omega)
    rw [E.marker_two] at hh
    exact ((exactTR_roles F (f u) (by omega)).1).symm.trans (E.leaf_iff u hu3 hu)
  · intro u hu3 hu
    have hh := E.strictMono (show 2 < u by omega)
    rw [E.marker_two] at hh
    exact ((exactTR_roles F (f u) (by omega)).2.1).symm.trans (E.oneSplit_iff u hu3 hu)
  · intro u hu3 hu
    have hh := E.strictMono (show 2 < u by omega)
    rw [E.marker_two] at hh
    exact ((exactTR_roles F (f u) (by omega)).2.2).symm.trans (E.twoSplit_iff u hu3 hu)
  · intro u v hu3 hu hv3 hv
    change L.oneMeetLevel (g (f u)) (g (f v)) = g (f (H.oneMeetLevel u v))
    rw [F.2.2.2.1,E.oneMeet u v hu3 hu hv3 hv]
  · intro a b c d hab hcd ha3 ha hb3 hb hc3 hc hd3 hd
    change L.twoMeetLevel (g (f a)) (g (f b)) (g (f c)) (g (f d)) =
      g (f (H.twoMeetLevel a b c d))
    rw [F.2.2.2.2 _ _ _ _ (E.strictMono hab) (E.strictMono hcd),
      E.twoMeet a b c d hab hcd ha3 ha hb3 hb hc3 hc hd3 hd]

/-- Every actual bounded finite diary is realized in a genuine
countable diary, using only the earlier local completion lemma. -/
theorem finite_countable_completion {H : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) :
    ∃ K : Ordered3Graph Nat, RoleDiary K ∧ ∃ f : Nat → Nat, FiniteMeetEmbedding H K n f := by
  let d : FiniteDiaryInput := ⟨H,n,D⟩
  obtain ⟨K,hK,hmaps⟩ := exists_countableDiary_for_finiteFamily [d]
  obtain ⟨f,hf⟩ := hmaps d (by simp)
  exact ⟨K,hK,f,hf⟩

/-- The finite case of the unavoidability theorem follows from
the new countable theorem, not from the former finite absorption
or old ATR Ramsey route. -/
theorem finite_unavoidability {H K : Ordered3Graph Nat} {n : Nat}
    (D : FiniteRoleDiaryBlock H n) (E : RoleDiary K)
    (R : Set Nat) (hR : ∀ x ∈ R, IsLeaf K x) (hu : UniversalRange K R) :
    ∃ f : Nat → Nat, FiniteMeetEmbedding H K n f ∧
      ∀ x, x < n → IsLeaf H x → f x ∈ R := by
  obtain ⟨C,hC,p,hp⟩ := finite_countable_completion D
  obtain ⟨q,hq,hqr⟩ := countable_unavoidability hC E R hR hu
  refine ⟨q ∘ p,finiteMeet_postcomp hp hq,?_⟩
  intro x hx hl
  exact hqr (p x) ((hp.leaf_iff x hl.1 hx).mpr hl)

/-- The literal finite support is a genuine finite diary,
and its canonical increasing inclusion is FULL TR. -/
theorem finite_support_fullTR {G : Ordered3Graph Nat} (D : RoleDiary G)
    (L : Finset Nat) (hL : ∀ u ∈ L, IsLeaf G u) :
    let S := finiteLeafMeetSupport G L
    FiniteRoleDiaryBlock (finiteSupportGraph G S) S.card ∧
      FiniteTR (finiteSupportGraph G S) G S.card 3 (finiteSupportIndexTotal S) := by
  let S := finiteLeafMeetSupport G L
  have hd := finiteLeafMeetSupport_is_finiteDiary D hL
  have he := finiteLeafMeetSupport_unconditional_finiteAuxEmbedding D hL
  have hmark := finiteSupportIndexTotal_initial_markers S
    (mem_finiteLeafMeetSupport_marker G L 0 (by decide))
    (mem_finiteLeafMeetSupport_marker G L 1 (by decide))
    (mem_finiteLeafMeetSupport_marker G L 2 (by decide))
  refine ⟨hd,finiteAux_to_fullTR he ?_⟩
  intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · exact hmark.1
  · exact hmark.2.1
  · exact hmark.2.2

end ThreeUniformDiaries.DenseMatrix
