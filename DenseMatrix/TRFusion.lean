import DenseMatrix.TRAlgebra
import DenseMatrix.FiniteTailAvoidance

/-!
# Full TR fusion

A sequence of exact full-type-respecting refinements fixes a
growing initial segment. The limit is still full TR, and every
finite tuple in the limit is realized by a later composition
through any prescribed earlier reservoir. The proof does not
require the old auxiliary-type fusion API.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph

namespace TRFusion

variable (G : Ordered3Graph Nat)
variable (g : Nat → Nat → Nat)
variable (u : Nat → Nat → Nat)

def Coherent : Prop :=
  (∀ k, ExactTR G G 0 (g k)) ∧
  (∀ k, ExactTR G G (k+1) (u k)) ∧
  (∀ k, g (k+1) = g k ∘ u k)

theorem stable_step (hc : Coherent G g u) (k t : Nat) (ht : t < k+1) :
    g (k+1) t = g k t := by
  rw [hc.2.2 k]
  change g k (u k t) = g k t
  rw [(hc.2.1 k).2.1 t ht]

theorem stable (hc : Coherent G g u) (i k t : Nat)
    (hik : i ≤ k) (ht : t ≤ i) : g k t = g i t := by
  induction k,hik using Nat.le_induction with
  | base => rfl
  | succ k hik ih =>
    exact (stable_step G g u hc k t (by omega)).trans ih

def limit (t : Nat) : Nat := g t t

theorem limit_eq_stage (hc : Coherent G g u) (k t : Nat) (ht : t ≤ k) :
    limit g t = g k t :=
  (stable G g u hc t k t ht (le_refl _)).symm

theorem limit_exact (hc : Coherent G g u) :
    ExactTR G G 0 (limit g) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y hxy
    rw [limit_eq_stage G g u hc y x hxy.le,limit_eq_stage G g u hc y y (le_refl _)]
    exact (hc.1 y).1 hxy
  · intro i hi
    omega
  · intro i x y hix hxy
    rw [limit_eq_stage G g u hc y i (hix.trans hxy).le,
      limit_eq_stage G g u hc y x hxy.le,limit_eq_stage G g u hc y y (le_refl _)]
    exact (hc.1 y).2.2.1 i x y hix hxy
  · intro x y
    let k := max x y
    have hx : x ≤ k := le_max_left _ _
    have hy : y ≤ k := le_max_right _ _
    have hm : G.oneMeetLevel x y ≤ k := (G.oneMeetLevel_le_min x y).trans ((min_le_left _ _).trans hx)
    rw [limit_eq_stage G g u hc k x hx,limit_eq_stage G g u hc k y hy,
      limit_eq_stage G g u hc k _ hm]
    exact (hc.1 k).2.2.2.1 x y
  · intro x y z w hxy hzw
    let k := max y w
    have hy : y ≤ k := le_max_left _ _
    have hw : w ≤ k := le_max_right _ _
    have hx : x ≤ k := hxy.le.trans hy
    have hz : z ≤ k := hzw.le.trans hw
    have hm : G.twoMeetLevel x y z w ≤ k :=
      (G.twoMeetLevel_le_min x y z w).trans ((min_le_left _ _).trans hx)
    rw [limit_eq_stage G g u hc k x hx,limit_eq_stage G g u hc k y hy,
      limit_eq_stage G g u hc k z hz,limit_eq_stage G g u hc k w hw,
      limit_eq_stage G g u hc k _ hm]
    exact (hc.1 k).2.2.2.2 x y z w hxy hzw

/-- Later maps factor through an earlier stage by a genuine exact
TR refinement fixing the protected prefix. -/
theorem factor (hc : Coherent G g u) (i k : Nat) (hik : i ≤ k) :
    ∃ v : Nat → Nat, ExactTR G G (i+1) v ∧ g k = g i ∘ v := by
  induction k,hik using Nat.le_induction with
  | base => exact ⟨id,ExactTR.identity G (i+1),rfl⟩
  | succ k hik ih =>
    obtain ⟨v,hv,he⟩ := ih
    have hu := (hc.2.1 k).weaken (show i+1 ≤ k+1 by omega)
    refine ⟨v ∘ u k,hv.comp hu,?_⟩
    rw [hc.2.2 k,he]
    rfl

/-- Stabilized finite tuple colours survive fusion, including when
the tested tuple is not itself contained in the protected prefix. -/
theorem finite_colour_persists {C : Type*} (hc : Coherent G g u) (H : Ordered3Graph Nat)
    (i h n : Nat) (hn : n ≤ i+1) (c : (Fin h → Nat) → C)
    (hom : ∀ a b : Nat → Nat, FiniteTR H G h n a →
      FiniteTR H G h n b →
      c (fun t => g i (a t.val)) = c (fun t => g i (b t.val)))
    (a b : Nat → Nat) (ha : FiniteTR H G h n a)
    (hb : FiniteTR H G h n b) :
    c (fun t => limit g (a t.val)) = c (fun t => limit g (b t.val)) := by
  let k := max i (max (a h) (b h))
  have hik : i ≤ k := le_max_left _ _
  obtain ⟨v,hv,he⟩ := factor G g u hc i k hik
  have hta : (fun t : Fin h => limit g (a t.val)) =
      (fun t : Fin h => g i (v (a t.val))) := by
    funext t
    have ht : a t.val ≤ k :=
      (ha.1.monotone t.isLt.le).trans ((le_max_left _ _).trans (le_max_right _ _))
    rw [limit_eq_stage G g u hc k _ ht,he]
    rfl
  have htb : (fun t : Fin h => limit g (b t.val)) =
      (fun t : Fin h => g i (v (b t.val))) := by
    funext t
    have ht : b t.val ≤ k :=
      (hb.1.monotone t.isLt.le).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [limit_eq_stage G g u hc k _ ht,he]
    rfl
  rw [hta,htb]
  exact hom (v ∘ a) (v ∘ b)
    (FiniteTR.postcomp (hv.weaken hn) ha) (FiniteTR.postcomp (hv.weaken hn) hb)

end TRFusion
end ThreeUniformDiaries.DenseMatrix
