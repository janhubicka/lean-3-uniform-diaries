import DenseMatrix.SupportLanguage
import DenseMatrix.ActualLeafPresentations

/-! Bounded exact TR inclusions transport all atomic tests on
a finite tuple of source vertices. Unlike a global exact TR
map, the continuation outside the finite frame is irrelevant.
All term evaluations are bounded by the frame. -/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority SupportLanguage

namespace FiniteTR

theorem term_bound (H : Ordered3Graph Nat) (h : Nat) (hh : 3 ≤ h)
    (t : SupportTerm) (ht : ∀ x ∈ t.leaves, x < h) : t.eval H < h := by
  cases t with
  | marker i => exact i.isLt.trans_le hh
  | leaf a => exact ht a (by simp [SupportTerm.leaves])
  | one a b =>
    exact (H.oneMeetLevel_le_min a b).trans_lt
      ((min_le_left _ _).trans_lt (ht a (by simp [SupportTerm.leaves])))
  | two a b c d =>
    exact (H.twoMeetLevel_le_min a b c d).trans_lt
      ((min_le_left _ _).trans_lt (ht a (by simp [SupportTerm.leaves])))

theorem term_eval {H K : Ordered3Graph Nat} {h : Nat} {f : Nat → Nat}
    (F : FiniteTR H K h 3 f) (t : SupportTerm) (ht : t.Valid)
    (hb : ∀ x ∈ t.leaves, x < h) :
    f (t.eval H) = (t.map f).eval K := by
  cases t with
  | marker i => exact F.2.1 i.val i.isLt
  | leaf a => rfl
  | one a b =>
    exact (F.2.2.2.1 a (hb a (by simp [SupportTerm.leaves]))
      b (hb b (by simp [SupportTerm.leaves]))).symm
  | two a b c d =>
    exact (F.2.2.2.2 a (hb a (by simp [SupportTerm.leaves]))
      b (hb b (by simp [SupportTerm.leaves]))
      c (hb c (by simp [SupportTerm.leaves]))
      d (hb d (by simp [SupportTerm.leaves])) ht.1 ht.2).symm

theorem relation_iff_of_terms {H K : Ordered3Graph Nat} {h : Nat} {f : Nat → Nat}
    (hm : StrictMono f) (hh : 3 ≤ h)
    (ho : ∀ x y z, H.edge x y z → x < y ∧ y < z)
    (hk : ∀ x y z, K.edge x y z → x < y ∧ y < z)
    (hedge : ∀ x y z, x < y → y < z → z < h →
      (H.edge x y z ↔ K.edge (f x) (f y) (f z)))
    (n : Nat) (r : Rel n) (a : Fin n → Nat) (ha : ∀ i, a i < h)
    (hterm : ∀ p : Pattern n, (realize a p).Valid →
      f ((realize a p).eval H) = ((realize a p).map f).eval K) :
    relation H r a ↔ relation K r (f ∘ a) := by
  classical
  have hb (p : Pattern n) : ∀ x ∈ (realize a p).leaves, x < h := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (realize_leaves a p hx)
    exact ha i
  have hv (p : Pattern n) : (realize a p).Valid ↔ ((realize a p).map f).Valid := by
    cases realize a p with
    | marker i => rfl
    | leaf x => rfl
    | one x y => rfl
    | two x y z w =>
      exact and_congr hm.lt_iff_lt.symm hm.lt_iff_lt.symm
  have he (p : Pattern n) (hp : (realize a p).Valid) :
      f ((realize a p).eval H) = ((realize a p).map f).eval K :=
    hterm p hp
  have hall (x y z : Nat) (hz : z<h) :
      H.edge x y z ↔ K.edge (f x) (f y) (f z) := by
    constructor
    · intro e
      have ht := ho x y z e
      exact (hedge x y z ht.1 ht.2 hz).mp e
    · intro e
      have ht := hk _ _ _ e
      exact (hedge x y z (hm.lt_iff_lt.mp ht.1) (hm.lt_iff_lt.mp ht.2) hz).mpr e
  rcases r with ⟨⟨p,q⟩,hn⟩ | (⟨⟨p,q,r⟩,hn⟩ | r)
  · change ((realize a p).Valid ∧ (realize a q).Valid ∧
      (realize a p).eval H < (realize a q).eval H) ↔
      ((realize (f ∘ a) p).Valid ∧ (realize (f ∘ a) q).Valid ∧
      (realize (f ∘ a) p).eval K < (realize (f ∘ a) q).eval K)
    rw [realize_map,realize_map,← hv p,← hv q]
    constructor
    · rintro ⟨hp,hq,hr⟩
      exact ⟨hp,hq,by rw [← he p hp,← he q hq]; exact hm hr⟩
    · rintro ⟨hp,hq,hr⟩
      refine ⟨hp,hq,?_⟩
      rw [← he p hp,← he q hq] at hr
      exact hm.lt_iff_lt.mp hr
  · change ((realize a p).Valid ∧ (realize a q).Valid ∧ (realize a r).Valid ∧
      H.edge ((realize a p).eval H) ((realize a q).eval H) ((realize a r).eval H)) ↔
      ((realize (f ∘ a) p).Valid ∧ (realize (f ∘ a) q).Valid ∧ (realize (f ∘ a) r).Valid ∧
      K.edge ((realize (f ∘ a) p).eval K) ((realize (f ∘ a) q).eval K) ((realize (f ∘ a) r).eval K))
    rw [realize_map,realize_map,realize_map,← hv p,← hv q,← hv r]
    constructor
    · rintro ⟨hp,hq,hr,ht⟩
      refine ⟨hp,hq,hr,?_⟩
      rw [← he p hp,← he q hq,← he r hr]
      exact (hall _ _ _ (term_bound H h hh _ (hb r))).mp ht
    · rintro ⟨hp,hq,hr,ht⟩
      refine ⟨hp,hq,hr,?_⟩
      rw [← he p hp,← he q hq,← he r hr] at ht
      exact (hall _ _ _ (term_bound H h hh _ (hb r))).mpr ht
  · have hn := r.property
    subst n
    apply symmetricEdge_of_ordered_tests f
    · intro x y _ _
      exact hm.lt_iff_lt
    · intro x y z hx hy hz hxy hyz
      have hz' : z < h := by
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact ha 0
        · exact ha 1
        · exact ha 2
      exact hedge x y z hxy hyz hz'

theorem relation_iff {H K : Ordered3Graph Nat} {h : Nat} {f : Nat → Nat}
    (F : FiniteTR H K h 3 f) (hh : 3 ≤ h)
    (ho : ∀ x y z, H.edge x y z → x < y ∧ y < z)
    (hk : ∀ x y z, K.edge x y z → x < y ∧ y < z)
    (n : Nat) (r : Rel n) (a : Fin n → Nat) (ha : ∀ i, a i < h) :
    relation H r a ↔ relation K r (f ∘ a) := by
  apply relation_iff_of_terms F.1 hh ho hk F.2.2.1 n r a ha
  intro p hp
  apply term_eval F _ hp
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (realize_leaves a p hx)
  exact ha i

end FiniteTR
end ThreeUniformDiaries.DenseMatrix
