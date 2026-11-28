import Mathlib.Order.OrderIsoNat

/-!
# Enumerate a countable sequence of finite coded event blocks

Each block carries any injective finite numeric code, possibly
with gaps. A single increasing enumeration of the occupied
codes gives the actual natural-number order of all events.
This is the reusable form of the length-first raw-cone argument.
-/
namespace ThreeUniformDiaries.DenseMatrix

structure GradedCode (E : Nat → Type) where
  cap : Nat → Nat
  code : ∀ n, E n → Nat
  below : ∀ n x, code n x < cap n
  injective : ∀ n, Function.Injective (code n)
  witness : ∀ n, E n

namespace GradedCode
variable {E : Nat → Type} (C : GradedCode E)

def start : Nat → Nat
  | 0 => 0
  | n+1 => start n + C.cap n

theorem start_mono : Monotone C.start := by
  intro i j hij
  induction j,hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    change C.start i ≤ C.start j + C.cap j
    omega

def globalCode (x : Σ n, E n) : Nat := C.start x.1 + C.code x.1 x.2

theorem global_lt_of_grade {x y : Σ n, E n} (h : x.1 < y.1) :
    C.globalCode x < C.globalCode y := by
  have hs := C.start_mono (Nat.succ_le_of_lt h)
  change C.start x.1 + C.cap x.1 ≤ C.start y.1 at hs
  have hb := C.below x.1 x.2
  unfold globalCode
  omega

theorem global_injective : Function.Injective C.globalCode := by
  intro x y h
  have he : x.1 = y.1 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact (ne_of_lt (C.global_lt_of_grade hl)) h
    · exact (ne_of_gt (C.global_lt_of_grade hl)) h
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  change i = j at he
  subst j
  have hc : C.code i x = C.code i y := by
    change C.start i + C.code i x = C.start i + C.code i y at h
    omega
  exact congrArg (Sigma.mk i) (C.injective i hc)

theorem range_infinite : Infinite {v : Nat // v ∈ Set.range C.globalCode} := by
  let f : Nat → {v : Nat // v ∈ Set.range C.globalCode} :=
    fun n => ⟨C.globalCode ⟨n,C.witness n⟩,⟨⟨n,C.witness n⟩,rfl⟩⟩
  apply Infinite.of_injective f
  intro i j h
  have hc := C.global_injective (congrArg Subtype.val h)
  exact congrArg Sigma.fst hc

noncomputable def equivRange : (Σ n, E n) ≃ {v : Nat // v ∈ Set.range C.globalCode} := by
  classical
  let f : (Σ n, E n) → {v : Nat // v ∈ Set.range C.globalCode} :=
    fun x => ⟨C.globalCode x,⟨x,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    exact C.global_injective (congrArg Subtype.val h)
  · intro v
    obtain ⟨x,hx⟩ := v.property
    exact ⟨x,Subtype.ext hx⟩

noncomputable def orderIso : Nat ≃o {v : Nat // v ∈ Set.range C.globalCode} := by
  letI := C.range_infinite
  exact Nat.Subtype.orderIsoOfNat (Set.range C.globalCode)

noncomputable def enumeration : Nat ≃ (Σ n, E n) :=
  C.orderIso.toEquiv.trans C.equivRange.symm

theorem enumeration_code (i : Nat) :
    C.globalCode (C.enumeration i) = (C.orderIso i).val := by
  have h := C.equivRange.apply_symm_apply (C.orderIso i)
  exact congrArg Subtype.val h

theorem enumeration_code_strictMono : StrictMono (fun i => C.globalCode (C.enumeration i)) := by
  intro i j hij
  change C.globalCode (C.enumeration i) < C.globalCode (C.enumeration j)
  rw [C.enumeration_code,C.enumeration_code]
  exact C.orderIso.strictMono hij

noncomputable def index (x : Σ n, E n) : Nat := C.enumeration.symm x

theorem index_lt_iff (x y : Σ n, E n) :
    C.index x < C.index y ↔ C.globalCode x < C.globalCode y := by
  have hx : C.enumeration (C.index x) = x := C.enumeration.apply_symm_apply x
  have hy : C.enumeration (C.index y) = y := C.enumeration.apply_symm_apply y
  have h : C.globalCode (C.enumeration (C.index x)) < C.globalCode (C.enumeration (C.index y)) ↔
      C.index x < C.index y := C.enumeration_code_strictMono.lt_iff_lt
  change C.globalCode (C.enumeration (C.index x)) < C.globalCode (C.enumeration (C.index y)) ↔ _ at h
  rw [hx,hy] at h
  exact h.symm

theorem index_lt_of_grade {x y : Σ n, E n} (h : x.1 < y.1) :
    C.index x < C.index y :=
  (C.index_lt_iff x y).mpr (C.global_lt_of_grade h)

theorem index_same_grade {n : Nat} (x y : E n) :
    C.index ⟨n,x⟩ < C.index ⟨n,y⟩ ↔ C.code n x < C.code n y := by
  rw [C.index_lt_iff]
  change C.start n + C.code n x < C.start n + C.code n y ↔ _
  omega

end GradedCode
end ThreeUniformDiaries.DenseMatrix
