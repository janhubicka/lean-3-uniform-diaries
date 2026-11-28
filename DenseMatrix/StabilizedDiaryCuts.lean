import DenseMatrix.DiaryEnvelopes
import DenseMatrix.TypeStabilization
import DenseMatrix.CanonicalPrefix

/-!
# Applying full-TR stabilization to the actual diary envelopes

A common singleton envelope and a common two/three-tail envelope
give identical padded profiles by the new finite-colour theorem.
These profiles give exactly the comparisons J1--J3 at
L_i = F(g(psi(i)-1))+1. This module makes no assumption that a
finite envelope inclusion is type respecting on an infinite tail.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph DiaryLeafPriority

namespace TypeStabilization

def StableProfiles (G : GenericEnumerated3Graph) (K : Ordered3Graph Nat)
    (F g : Nat → Nat) (d : Nat) : Prop :=
  ∀ n, 0 < n → ∀ l ≤ d, ∀ H : Ordered3Graph Nat, ∀ a b : Nat → Nat,
    FiniteTR H G.graph (n+l) n a → FiniteTR H G.graph (n+l) n b →
    profile K F (F (g (n-1))+1) (n+d) (n+l) (fun t => g (a t.val)) =
      profile K F (F (g (n-1))+1) (n+d) (n+l) (fun t => g (b t.val))

theorem one_from_common (G : GenericEnumerated3Graph) (K : Ordered3Graph Nat)
    (F g : Nat → Nat) (n d x y : Nat) (hn : 0 < n) (hd : 1 ≤ d)
    (hs : StableProfiles G K F g d) (E : CommonOneEnvelope G.graph n x y) :
    K.SameOneTypeBelow (F (g (n-1))+1) (F (g x)) (F (g y)) := by
  let t : Fin (n+1) := ⟨n,by omega⟩
  have hh := hs n hn 1 hd E.source E.first E.second E.firstTR E.secondTR
  have he := profile_one_agree K F (F (g (n-1))+1) (n+d) (n+1)
    (fun t => g (E.first t.val)) (fun t => g (E.second t.val)) t (by change n < n+d; omega) hh
  change K.SameOneTypeBelow (F (g (n-1))+1) (F (g (E.first n))) (F (g (E.second n))) at he
  rw [E.firstLast,E.secondLast] at he
  exact he

theorem two_from_common (G : GenericEnumerated3Graph) (K : Ordered3Graph Nat)
    (F g : Nat → Nat) (n d a b c e : Nat) (hn : 0 < n) (hd : 3 ≤ d)
    (hs : StableProfiles G K F g d) (E : CommonPairEnvelope G.graph n a b c e) :
    K.SameTwoTypeBelow (F (g (n-1))+1)
      (F (g a)) (F (g b)) (F (g c)) (F (g e)) := by
  have hl := E.tail_lower
  have hu := E.tail_upper
  let s : Fin (n+E.tail) := ⟨n+E.tail-2,by omega⟩
  let t : Fin (n+E.tail) := ⟨n+E.tail-1,by omega⟩
  have hh := hs n hn E.tail (hu.trans hd) E.source E.first E.second E.firstTR E.secondTR
  have he := profile_two_agree K F (F (g (n-1))+1) (n+d) (n+E.tail)
    (fun t => g (E.first t.val)) (fun t => g (E.second t.val)) s t
    (by change n+E.tail-2 < n+d; omega)
    (by change n+E.tail-1 < n+d; omega) hh
  change K.SameTwoTypeBelow (F (g (n-1))+1)
    (F (g (E.first (n+E.tail-2)))) (F (g (E.first (n+E.tail-1))))
    (F (g (E.second (n+E.tail-2)))) (F (g (E.second (n+E.tail-1)))) at he
  rw [E.firstLeft,E.firstRight,E.secondLeft,E.secondRight] at he
  exact he

end TypeStabilization

/-- The exact interface needed for the subsequent pre-embedding.
The outer map is increasing and induced on all source test
vertices, not just the genuine leaves. The cuts are retained
separately to avoid treating it as TR. -/
structure DiaryCutData (H K : Ordered3Graph Nat) (a : H.Embedding K) (L : Nat → Nat) : Prop where
  separation : ∀ i j, i < j → 3 ≤ j → a i < L j
  upper : ∀ i, 3 ≤ i → L i ≤ a i
  marker_bound : ∀ i, 3 ≤ i → 2 < L i
  one : ∀ i x y, 3 ≤ i → i ≤ x → i ≤ y →
    IsLeaf H x → IsLeaf H y → H.SameOneTypeBelow i x y →
    K.SameOneTypeBelow (L i) (a x) (a y)
  two : ∀ i x y z w, 3 ≤ i → i ≤ x → x < y → i ≤ z → z < w →
    IsLeaf H x → IsLeaf H y → IsLeaf H z → IsLeaf H w →
    H.SameTwoTypeBelow i x y z w →
    K.SameTwoTypeBelow (L i) (a x) (a y) (a z) (a w)

/-- Restricting agreement to a smaller cut is valid even though
the cut and the target test vertices need not belong to the range. -/
theorem one_agreement_down {K : Ordered3Graph Nat} {i j x y : Nat}
    (h : i ≤ j) (he : K.SameOneTypeBelow j x y) :
    K.SameOneTypeBelow i x y :=
  fun _ _ hab hb => he hab (hb.trans_le h)

theorem two_agreement_down {K : Ordered3Graph Nat} {i j x y z w : Nat}
    (h : i ≤ j) (he : K.SameTwoTypeBelow j x y z w) :
    K.SameTwoTypeBelow i x y z w :=
  ⟨one_agreement_down h he.1,one_agreement_down h he.2.1,
    fun _ ha => he.2.2 (ha.trans_le h)⟩

/-- J1--J3 from the actual bounded-tail stabilization and the
common finite-envelope lemmas. The map a is the induced composite
of the diary-to-generic embedding and the ordered outer map. -/
theorem diaryCutData_of_profiles {H K : Ordered3Graph Nat}
    (D : RoleDiary H) (G : GenericEnumerated3Graph)
    (F g : Nat → Nat) (ψ : H.Embedding G.graph) (hψ : ψ.TypeRespecting)
    (a : H.Embedding K) (ha : ∀ i, a i = F (g (ψ i)))
    (hmono : StrictMono (F ∘ g))
    (hLeaf : ∀ i, IsLeaf K (a i))
    (hs : TypeStabilization.StableProfiles G K F g 3) :
    DiaryCutData H K a (fun i => F (g (ψ i-1))+1) := by
  have hpos (i : Nat) (hi : 3 ≤ i) : 0 < ψ i :=
    lt_of_le_of_lt (Nat.zero_le (ψ 0)) (ψ.strictMono (by omega))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j hij hj
    have hh : ψ i ≤ ψ j-1 := by
      have hlt := ψ.strictMono hij
      omega
    have hm := hmono.monotone hh
    change F (g (ψ i)) ≤ F (g (ψ j-1)) at hm
    rw [ha i]
    omega
  · intro i hi
    have hlt : ψ i-1 < ψ i := by have h := hpos i hi; omega
    have hh := hmono hlt
    change F (g (ψ i-1)) < F (g (ψ i)) at hh
    rw [ha i]
    omega
  · intro i hi
    have hh : ψ 2 ≤ ψ i-1 := by
      have hlt := ψ.strictMono (show 2 < i by omega)
      omega
    have hm := hmono.monotone hh
    change F (g (ψ 2)) ≤ F (g (ψ i-1)) at hm
    have h3 := (hLeaf 2).1
    rw [ha 2] at h3
    omega
  · intro i x y hi hix hiy hx hy hsame
    obtain ⟨E⟩ := common_one_envelope ψ hψ i x y hix hiy hsame
    have he := TypeStabilization.one_from_common G K F g (ψ i) 3
      (ψ x) (ψ y) (hpos i hi) (by omega) hs E
    rw [ha x,ha y]
    exact he
  · intro i x y z w hi hix hxy hiz hzw hx hy hz hw hsame
    obtain ⟨E⟩ := common_pair_envelope D ψ hψ i x y z w hi hix hiz hxy hzw hx hy hz hw hsame
    have he := TypeStabilization.two_from_common G K F g (ψ i) 3
      (ψ x) (ψ y) (ψ z) (ψ w) (hpos i hi) (by omega) hs E
    rw [ha x,ha y,ha z,ha w]
    exact he

end ThreeUniformDiaries.DenseMatrix
