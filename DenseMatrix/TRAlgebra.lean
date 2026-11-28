import DenseMatrix.DiaryEmbedding
import DenseMatrix.Histories

/-!
# Exact full-type-respecting maps and finite restriction algebra

This layer does not depend on the Ramsey theorem or on any tree
geometry. Exact capped meets and inducedness suffice for the
monoid, finite postcomposition, and finite-source equivalence laws.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph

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


namespace ExactTR

theorem identity (H : Ordered3Graph Nat) (n : Nat) : ExactTR H H n id :=
  ⟨strictMono_id,fun _ _ => rfl,fun _ _ _ _ _ => Iff.rfl,
    fun _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩

theorem comp {H K L : Ordered3Graph Nat} {f g : Nat → Nat} {n : Nat}
    (hf : ExactTR K L n f) (hg : ExactTR H K n g) :
    ExactTR H L n (f ∘ g) := by
  refine ⟨hf.1.comp hg.1,?_,?_,?_,?_⟩
  · intro i hi
    change f (g i) = i
    rw [hg.2.1 i hi,hf.2.1 i hi]
  · intro i x y hix hxy
    exact (hg.2.2.1 i x y hix hxy).trans
      (hf.2.2.1 (g i) (g x) (g y) (hg.1 hix) (hg.1 hxy))
  · intro x y
    change L.oneMeetLevel (f (g x)) (f (g y)) = f (g (H.oneMeetLevel x y))
    rw [hf.2.2.2.1,hg.2.2.2.1]
  · intro x y z w hxy hzw
    change L.twoMeetLevel (f (g x)) (f (g y)) (f (g z)) (f (g w)) =
      f (g (H.twoMeetLevel x y z w))
    rw [hf.2.2.2.2 _ _ _ _ (hg.1 hxy) (hg.1 hzw),hg.2.2.2.2 _ _ _ _ hxy hzw]

theorem weaken {H K : Ordered3Graph Nat} {f : Nat → Nat} {n m : Nat}
    (h : ExactTR H K n f) (hm : m ≤ n) : ExactTR H K m f :=
  ⟨h.1,fun i hi => h.2.1 i (hi.trans_le hm),h.2.2⟩

def embedding {H K : Ordered3Graph Nat} {n : Nat} {f : Nat → Nat}
    (h : ExactTR H K n f) : H.Embedding K :=
  ⟨f,h.1,by intro a b c hab hbc; exact h.2.2.1 a b c hab hbc⟩

theorem typeRespecting {H K : Ordered3Graph Nat} {n : Nat} {f : Nat → Nat}
    (h : ExactTR H K n f) : h.embedding.TypeRespecting := by
  refine ⟨?_,?_⟩
  · intro i x y hix hiy
    change H.SameOneTypeBelow i x y ↔ K.SameOneTypeBelow (f i) (f x) (f y)
    rw [oneAgreement_iff_le_meet H i x y (le_min hix hiy),
      oneAgreement_iff_le_meet K (f i) (f x) (f y)
        (le_min (h.1.monotone hix) (h.1.monotone hiy)),h.2.2.2.1 x y]
    exact h.1.le_iff_le.symm
  · intro i x y z w hix hxy hiz hzw
    change H.SameTwoTypeBelow i x y z w ↔ K.SameTwoTypeBelow (f i) (f x) (f y) (f z) (f w)
    rw [twoAgreement_iff_le_meet H i x y z w (le_min hix hiz),
      twoAgreement_iff_le_meet K (f i) (f x) (f y) (f z) (f w)
        (le_min (h.1.monotone hix) (h.1.monotone hiz)),h.2.2.2.2 x y z w hxy hzw]
    exact h.1.le_iff_le.symm

theorem of_typeRespecting {H K : Ordered3Graph Nat} (f : H.Embedding K)
    (h : f.TypeRespecting) (n : Nat) (hfix : ∀ i < n, f i = i) :
    ExactTR H K n f :=
  ⟨f.strictMono,hfix,fun _ _ _ hab hbc => f.edge_iff hab hbc,
    relationTypeRespecting_exactOneMeet H K f h,
    relationTypeRespecting_exactTwoMeet H K f h⟩

end ExactTR

namespace FiniteTR

theorem postcomp {H K L : Ordered3Graph Nat} {h n : Nat} {f a : Nat → Nat}
    (hf : ExactTR K L n f) (ha : FiniteTR H K h n a) :
    FiniteTR H L h n (f ∘ a) := by
  refine ⟨hf.1.comp ha.1,?_,?_,?_,?_⟩
  · intro i hi
    change f (a i) = i
    rw [ha.2.1 i hi,hf.2.1 i hi]
  · intro i x y hix hxy hy
    exact (ha.2.2.1 i x y hix hxy hy).trans
      (hf.2.2.1 (a i) (a x) (a y) (ha.1 hix) (ha.1 hxy))
  · intro x hx y hy
    change L.oneMeetLevel (f (a x)) (f (a y)) = f (a (H.oneMeetLevel x y))
    rw [hf.2.2.2.1,ha.2.2.2.1 x hx y hy]
  · intro x hx y hy z hz w hw hxy hzw
    change L.twoMeetLevel (f (a x)) (f (a y)) (f (a z)) (f (a w)) =
      f (a (H.twoMeetLevel x y z w))
    rw [hf.2.2.2.2 _ _ _ _ (ha.1 hxy) (ha.1 hzw),
      ha.2.2.2.2 x hx y hy z hz w hw hxy hzw]

theorem prefix_agreement {H K : Ordered3Graph Nat} {h n : Nat} {a : Nat → Nat}
    (ha : FiniteTR H K h n a) (hn : n ≤ h) :
    ∀ i x y, i < x → x < y → y < n → (H.edge i x y ↔ K.edge i x y) := by
  intro i x y hix hxy hy
  have he := ha.2.2.1 i x y hix hxy (hy.trans_le hn)
  rw [ha.2.1 i (hix.trans (hxy.trans hy)),ha.2.1 x (hxy.trans hy),ha.2.1 y hy] at he
  exact he

end FiniteTR

/-- The finite source equivalence relation used in the finite shape universe.
No edges on non-increasing triples need to be compared. -/
def SamePrefix (H K : Ordered3Graph Nat) (h : Nat) : Prop :=
  ∀ i x y, i < x → x < y → y < h → (H.edge i x y ↔ K.edge i x y)

theorem sameOne_prefix {H K : Ordered3Graph Nat} {h i x y : Nat}
    (he : SamePrefix H K h) (hx : x < h) (hy : y < h)
    (hix : i ≤ x) (hiy : i ≤ y) :
    H.SameOneTypeBelow i x y ↔ K.SameOneTypeBelow i x y := by
  constructor
  · intro hh a b hab hb
    exact (he a b x hab (hb.trans_le hix) hx).symm.trans
      ((hh hab hb).trans (he a b y hab (hb.trans_le hiy) hy))
  · intro hh a b hab hb
    exact (he a b x hab (hb.trans_le hix) hx).trans
      ((hh hab hb).trans (he a b y hab (hb.trans_le hiy) hy).symm)

theorem sameTwo_prefix {H K : Ordered3Graph Nat} {h i x y z w : Nat}
    (he : SamePrefix H K h) (hx : x < h) (hy : y < h) (hz : z < h) (hw : w < h)
    (hix : i ≤ x) (hiz : i ≤ z) (hxy : x < y) (hzw : z < w) :
    H.SameTwoTypeBelow i x y z w ↔ K.SameTwoTypeBelow i x y z w := by
  have h1 := sameOne_prefix he hx hz hix hiz
  have h2 := sameOne_prefix he hy hw (hix.trans hxy.le) (hiz.trans hzw.le)
  constructor
  · intro hh
    refine ⟨h1.mp hh.1,h2.mp hh.2.1,?_⟩
    intro a ha
    exact (he a x y (ha.trans_le hix) hxy hy).symm.trans
      ((hh.2.2 ha).trans (he a z w (ha.trans_le hiz) hzw hw))
  · intro hh
    refine ⟨h1.mpr hh.1,h2.mpr hh.2.1,?_⟩
    intro a ha
    exact (he a x y (ha.trans_le hix) hxy hy).trans
      ((hh.2.2 ha).trans (he a z w (ha.trans_le hiz) hzw hw).symm)

theorem oneMeet_prefix {H K : Ordered3Graph Nat} {h x y : Nat}
    (he : SamePrefix H K h) (hx : x < h) (hy : y < h) :
    H.oneMeetLevel x y = K.oneMeetLevel x y := by
  have hH := H.oneMeetLevel_le_min x y
  have hK := K.oneMeetLevel_le_min x y
  apply le_antisymm
  · exact (oneAgreement_iff_le_meet K _ x y hH).mp
      ((sameOne_prefix he hx hy (hH.trans (min_le_left _ _))
        (hH.trans (min_le_right _ _))).mp (H.oneMeetLevel_agree x y))
  · exact (oneAgreement_iff_le_meet H _ x y hK).mp
      ((sameOne_prefix he hx hy (hK.trans (min_le_left _ _))
        (hK.trans (min_le_right _ _))).mpr (K.oneMeetLevel_agree x y))

theorem twoMeet_prefix {H K : Ordered3Graph Nat} {h x y z w : Nat}
    (he : SamePrefix H K h) (hx : x < h) (hy : y < h) (hz : z < h) (hw : w < h)
    (hxy : x < y) (hzw : z < w) :
    H.twoMeetLevel x y z w = K.twoMeetLevel x y z w := by
  have hH := H.twoMeetLevel_le_min x y z w
  have hK := K.twoMeetLevel_le_min x y z w
  apply le_antisymm
  · exact (twoAgreement_iff_le_meet K _ x y z w hH).mp
      ((sameTwo_prefix he hx hy hz hw (hH.trans (min_le_left _ _))
        (hH.trans (min_le_right _ _)) hxy hzw).mp (H.twoMeetLevel_agree x y z w))
  · exact (twoAgreement_iff_le_meet H _ x y z w hK).mp
      ((sameTwo_prefix he hx hy hz hw (hK.trans (min_le_left _ _))
        (hK.trans (min_le_right _ _)) hxy hzw).mpr (K.twoMeetLevel_agree x y z w))

theorem FiniteTR.change_source {H H' K : Ordered3Graph Nat} {h n : Nat} {a : Nat → Nat}
    (he : SamePrefix H H' h) (ha : FiniteTR H K h n a) :
    FiniteTR H' K h n a := by
  refine ⟨ha.1,ha.2.1,?_,?_,?_⟩
  · intro i x y hix hxy hy
    exact (he i x y hix hxy hy).symm.trans (ha.2.2.1 i x y hix hxy hy)
  · intro x hx y hy
    rw [← oneMeet_prefix he hx hy]
    exact ha.2.2.2.1 x hx y hy
  · intro x hx y hy z hz w hw hxy hzw
    rw [← twoMeet_prefix he hx hy hz hw hxy hzw]
    exact ha.2.2.2.2 x hx y hy z hz w hw hxy hzw

/-- All finite source shapes, with redundant non-increasing bits.
The redundancy is harmless and avoids any separate finite-language
coding argument. -/
abbrev ShapeCode (h : Nat) := Fin h → Fin h → Fin h → Bool

def shapeGraph (h : Nat) (p : ShapeCode h) : Ordered3Graph Nat :=
  ⟨fun i x y => ∃ hi : i < h, ∃ hx : x < h, ∃ hy : y < h,
    p ⟨i,hi⟩ ⟨x,hx⟩ ⟨y,hy⟩ = true⟩

noncomputable def shapeCode (H : Ordered3Graph Nat) (h : Nat) : ShapeCode h :=
  fun i x y => edgeBit H i.val x.val y.val

theorem shapeCode_correct (H : Ordered3Graph Nat) (h : Nat) :
    SamePrefix H (shapeGraph h (shapeCode H h)) h := by
  intro i x y hix hxy hy
  classical
  constructor
  · intro he
    exact ⟨hix.trans (hxy.trans hy),hxy.trans hy,hy,by simp [shapeCode,edgeBit,he]⟩
  · rintro ⟨hi,hx,hy',he⟩
    simpa [shapeCode,edgeBit] using he

end ThreeUniformDiaries.DenseMatrix
