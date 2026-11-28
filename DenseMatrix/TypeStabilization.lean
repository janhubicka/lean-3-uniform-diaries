import DenseMatrix.OnePointAvoidance
import DenseMatrix.TRFusion

/-!
# Countable full-TR type stabilization (the new paper's I1/I2)

The color records the ordered edge table on a fixed target prefix
and the images of a finite tuple. A common padded length makes all
tail sizes at most d use the same finite color type. We first
avoid the bounded target region, homogenize every finite shape,
and then fuse these actual full-TR refinements.
-/
namespace ThreeUniformDiaries.DenseMatrix
open Ordered3Graph

namespace TypeStabilization

def readVertex (F : Nat → Nat) (N h : Nat) (v : Fin h → Nat) (j : Nat) : Nat :=
  if j < N then j else
    if hj : j-N < h then F (v ⟨j-N,hj⟩) else 0

noncomputable def profile (K : Ordered3Graph Nat) (F : Nat → Nat)
    (N M h : Nat) (v : Fin h → Nat) : ShapeCode (N+M) :=
  fun i j k => edgeBit K (readVertex F N h v i.val)
    (readVertex F N h v j.val) (readVertex F N h v k.val)

theorem profile_comp (K : Ordered3Graph Nat) (F p : Nat → Nat)
    (N M h : Nat) (v : Fin h → Nat) :
    profile K (F ∘ p) N M h v = profile K F N M h (fun t => p (v t)) := by
  funext i j k
  have he (l : Nat) : readVertex (F ∘ p) N h v l =
      readVertex F N h (fun t => p (v t)) l := by
    unfold readVertex
    split_ifs <;> rfl
  simp only [profile,he]

theorem profile_one_agree (K : Ordered3Graph Nat) (F : Nat → Nat)
    (N M h : Nat) (a b : Fin h → Nat) (t : Fin h) (ht : t.val < M)
    (he : profile K F N M h a = profile K F N M h b) :
    K.SameOneTypeBelow N (F (a t)) (F (b t)) := by
  intro i j hij hj
  let i' : Fin (N+M) := ⟨i,by omega⟩
  let j' : Fin (N+M) := ⟨j,by omega⟩
  let t' : Fin (N+M) := ⟨N+t.val,by omega⟩
  have hh := congrFun (congrFun (congrFun he i') j') t'
  have ht' : ¬ N+t.val < N := by omega
  apply (edgeBit_eq_iff K i j (F (a t)) i j (F (b t))).mp
  simpa [profile,readVertex,i',j',t',hij.trans hj,hj,ht',t.isLt] using hh

theorem profile_two_agree (K : Ordered3Graph Nat) (F : Nat → Nat)
    (N M h : Nat) (a b : Fin h → Nat) (s t : Fin h)
    (hs : s.val < M) (ht : t.val < M)
    (he : profile K F N M h a = profile K F N M h b) :
    K.SameTwoTypeBelow N (F (a s)) (F (a t)) (F (b s)) (F (b t)) := by
  refine ⟨profile_one_agree K F N M h a b s hs he,
    profile_one_agree K F N M h a b t ht he,?_⟩
  intro i hi
  let i' : Fin (N+M) := ⟨i,by omega⟩
  let s' : Fin (N+M) := ⟨N+s.val,by omega⟩
  let t' : Fin (N+M) := ⟨N+t.val,by omega⟩
  have hh := congrFun (congrFun (congrFun he i') s') t'
  have hs' : ¬ N+s.val < N := by omega
  have ht' : ¬ N+t.val < N := by omega
  apply (edgeBit_eq_iff K i (F (a s)) (F (a t)) i (F (b s)) (F (b t))).mp
  simpa [profile,readVertex,i',s',t',hi,hs',ht',s.isLt,t.isLt] using hh

theorem uniform_profile (G : GenericEnumerated3Graph) (K : Ordered3Graph Nat)
    (F : Nat → Nat) (n d N : Nat) :
    ∃ u : Nat → Nat, ExactTR G.graph G.graph n u ∧
      ∀ k ≤ d, ∀ H : Ordered3Graph Nat, ∀ a b : Nat → Nat,
        FiniteTR H G.graph (n+k) n a → FiniteTR H G.graph (n+k) n b →
        profile K F N (n+d) (n+k) (fun t => u (a t.val)) =
          profile K F N (n+d) (n+k) (fun t => u (b t.val)) := by
  classical
  let C := ShapeCode (N+(n+d))
  letI : Nonempty C := ⟨fun _ _ _ => false⟩
  letI : NeZero (Fintype.card C) := ⟨Fintype.card_ne_zero⟩
  let e := Fintype.equivFin C
  obtain ⟨u,hu,hm⟩ := bounded_tail_fullTR G n d (Fintype.card C)
    (fun h v => e (profile K F N (n+d) h v))
  refine ⟨u,hu,?_⟩
  intro k hk H a b ha hb
  exact e.injective (hm k hk H a b ha hb)

variable (G : GenericEnumerated3Graph) (K : Ordered3Graph Nat)
variable (F : Nat → Nat) (d : Nat)

def GoodStep (p : Nat → Nat) (k : Nat) (u : Nat → Nat) : Prop :=
  ExactTR G.graph G.graph (k+1) u ∧
  (∀ x, k+1 ≤ x → F (p k) < F (p (u x))) ∧
  (∀ l ≤ d, ∀ H : Ordered3Graph Nat, ∀ a b : Nat → Nat,
    FiniteTR H G.graph (k+1+l) (k+1) a →
    FiniteTR H G.graph (k+1+l) (k+1) b →
    profile K F (F (p k)+1) (k+1+d) (k+1+l) (fun t => p (u (a t.val))) =
      profile K F (F (p k)+1) (k+1+d) (k+1+l) (fun t => p (u (b t.val))))

theorem exists_goodStep (hF : Function.Injective F) (p : Nat → Nat)
    (hp : ExactTR G.graph G.graph 0 p) (k : Nat) :
    ∃ u, GoodStep G K F d p k u := by
  obtain ⟨v,hv,ha⟩ := fullTR_outer_avoids G (F ∘ p) (hF.comp hp.1.injective)
    (k+1) (F (p k))
  obtain ⟨u,hu,hm⟩ := uniform_profile G K (F ∘ p ∘ v) (k+1) d (F (p k)+1)
  refine ⟨v ∘ u,hv.comp hu,?_,?_⟩
  · intro x hx
    exact ha (u x) (hx.trans (strictMono_nat_ge u hu.1 x))
  · intro l hl H a b ha hb
    have hh := hm l hl H a b ha hb
    -- Rewrite both profiles with the same composite outer injection.
    simpa only [profile_comp,Function.comp_apply] using hh

structure Stage where
  map : Nat → Nat
  exactTR : ExactTR G.graph G.graph 0 map

noncomputable def chooseStep (hF : Function.Injective F) (k : Nat) (p : Stage G) : Nat → Nat :=
  Classical.choose (exists_goodStep G K F d hF p.map p.exactTR k)

theorem chooseStep_good (hF : Function.Injective F) (k : Nat) (p : Stage G) :
    GoodStep G K F d p.map k (chooseStep G K F d hF k p) :=
  Classical.choose_spec (exists_goodStep G K F d hF p.map p.exactTR k)

noncomputable def stages (hF : Function.Injective F) : Nat → Stage G
  | 0 => ⟨id,ExactTR.identity G.graph 0⟩
  | k+1 =>
    let p := stages hF k
    let u := chooseStep G K F d hF k p
    ⟨p.map ∘ u,p.exactTR.comp ((chooseStep_good G K F d hF k p).1.weaken (Nat.zero_le _))⟩

noncomputable def maps (hF : Function.Injective F) (k : Nat) : Nat → Nat :=
  (stages G K F d hF k).map

noncomputable def steps (hF : Function.Injective F) (k : Nat) : Nat → Nat :=
  chooseStep G K F d hF k (stages G K F d hF k)

theorem coherent (hF : Function.Injective F) :
    TRFusion.Coherent G.graph (maps G K F d hF) (steps G K F d hF) :=
  ⟨fun k => (stages G K F d hF k).exactTR,
    fun k => (chooseStep_good G K F d hF k _).1,
    fun _ => rfl⟩

/-- The actual countable stabilization, including ordering the
unordered outer injection. The profile statement is the complete
finite-envelope coloring, so singleton and pair agreements follow
by profile_one_agree/profile_two_agree at the relevant tail indices. -/
theorem exists_stabilised (hF : Function.Injective F) :
    ∃ g : Nat → Nat, ExactTR G.graph G.graph 0 g ∧ StrictMono (F ∘ g) ∧
      ∀ n, 0 < n → ∀ l ≤ d, ∀ H : Ordered3Graph Nat, ∀ a b : Nat → Nat,
        FiniteTR H G.graph (n+l) n a → FiniteTR H G.graph (n+l) n b →
        profile K F (F (g (n-1))+1) (n+d) (n+l) (fun t => g (a t.val)) =
          profile K F (F (g (n-1))+1) (n+d) (n+l) (fun t => g (b t.val)) := by
  let p := maps G K F d hF
  let u := steps G K F d hF
  have hc := coherent G K F d hF
  let g := TRFusion.limit p
  refine ⟨g,TRFusion.limit_exact G.graph p u hc,?_,?_⟩
  · apply strictMono_nat_of_lt_succ
    intro k
    change F (g k) < F (g (k+1))
    have hh := (chooseStep_good G K F d hF k (stages G K F d hF k)).2.1
      (k+1) (le_refl _)
    change F (p k k) < F (p (k+1) (k+1)) at hh
    exact hh
  · intro n hn l hl H a b ha hb
    let k := n-1
    have hkn : k+1 = n := by omega
    have hm := (chooseStep_good G K F d hF k (stages G K F d hF k)).2.2
    have hhom : ∀ a b : Nat → Nat, FiniteTR H G.graph (n+l) n a →
        FiniteTR H G.graph (n+l) n b →
        profile K F (F (g (n-1))+1) (n+d) (n+l) (fun t => p (k+1) (a t.val)) =
          profile K F (F (g (n-1))+1) (n+d) (n+l) (fun t => p (k+1) (b t.val)) := by
      intro a b ha hb
      have ha' : FiniteTR H G.graph (k+1+l) (k+1) a := by rw [hkn]; exact ha
      have hb' : FiniteTR H G.graph (k+1+l) (k+1) b := by rw [hkn]; exact hb
      have hh := hm l hl H a b ha' hb'
      change profile K F (F (p k k)+1) (k+1+d) (k+1+l) (fun t => p (k+1) (a t.val)) =
        profile K F (F (p k k)+1) (k+1+d) (k+1+l) (fun t => p (k+1) (b t.val)) at hh
      change profile K F (F (p k k)+1) (n+d) (n+l) (fun t => p (k+1) (a t.val)) =
        profile K F (F (p k k)+1) (n+d) (n+l) (fun t => p (k+1) (b t.val))
      simpa only [hkn] using hh
    exact TRFusion.finite_colour_persists G.graph p u hc H (k+1) (n+l) n
      (by omega) (profile K F (F (g (n-1))+1) (n+d) (n+l)) hhom a b ha hb

end TypeStabilization
end ThreeUniformDiaries.DenseMatrix
