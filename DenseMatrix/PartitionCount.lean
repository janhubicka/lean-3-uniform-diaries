import DenseMatrix.FiniteFullTREquivalence

/-! A finite partition accounting lemma.
Choose the least-ranked member of each class. Under refinement
old representatives survive; splitting one class into two adds
exactly one representative. No finite enumeration of hypergraphs
or external numerical oracle is involved. -/
namespace ThreeUniformDiaries.DenseMatrix
namespace PartitionCount

variable {α : Type*} [DecidableEq α]

noncomputable def reps (L : Finset α) (rank : α → Nat) (R : α → α → Prop) :
    Finset α := by
  classical
  exact L.filter (fun x => ∀ y ∈ L, R x y → rank x ≤ rank y)

theorem mem_reps (L : Finset α) (rank : α → Nat) (R : α → α → Prop) (x : α) :
    x ∈ reps L rank R ↔ x ∈ L ∧ ∀ y ∈ L, R x y → rank x ≤ rank y := by
  classical
  simp only [reps,Finset.mem_filter]

theorem reps_subset (L : Finset α) (rank : α → Nat) (R : α → α → Prop) :
    reps L rank R ⊆ L := fun x hx => ((mem_reps L rank R x).mp hx).1

theorem representative (L : Finset α) (rank : α → Nat) (R : α → α → Prop)
    (hR : Equivalence R) (x : α) (hx : x ∈ L) :
    ∃ r ∈ reps L rank R, R x r := by
  classical
  let C := L.filter (R x)
  let V := C.image rank
  have hxC : x ∈ C := Finset.mem_filter.mpr ⟨hx,hR.refl x⟩
  have hV : V.Nonempty := ⟨rank x,Finset.mem_image.mpr ⟨x,hxC,rfl⟩⟩
  obtain ⟨r,hr,he⟩ := Finset.mem_image.mp (Finset.min'_mem V hV)
  have hr' := Finset.mem_filter.mp hr
  refine ⟨r,(mem_reps L rank R r).mpr ⟨hr'.1,?_⟩,hr'.2⟩
  intro y hy h
  rw [he]
  exact Finset.min'_le V _ (Finset.mem_image.mpr
    ⟨y,Finset.mem_filter.mpr ⟨hy,hR.trans hr'.2 h⟩,rfl⟩)

theorem representative_unique (L : Finset α) (rank : α → Nat) (R : α → α → Prop)
    (hrank : Set.InjOn rank (↑L : Set α)) (hR : Equivalence R)
    {x y : α} (hx : x ∈ reps L rank R) (hy : y ∈ reps L rank R) (he : R x y) :
    x = y := by
  obtain ⟨hxL,hx'⟩ := (mem_reps L rank R x).mp hx
  obtain ⟨hyL,hy'⟩ := (mem_reps L rank R y).mp hy
  exact hrank hxL hyL (le_antisymm (hx' y hyL he) (hy' x hxL (hR.symm he)))

theorem reps_refine (L : Finset α) (rank : α → Nat) (R S : α → α → Prop)
    (h : ∀ x ∈ L, ∀ y ∈ L, S x y → R x y) :
    reps L rank R ⊆ reps L rank S := by
  intro x hx
  obtain ⟨hxL,hx'⟩ := (mem_reps L rank R x).mp hx
  exact (mem_reps L rank S x).mpr ⟨hxL,fun y hy he => hx' y hy (h x hxL y hy he)⟩

theorem reps_congr (L : Finset α) (rank : α → Nat) (R S : α → α → Prop)
    (h : ∀ x ∈ L, ∀ y ∈ L, R x y ↔ S x y) :
    reps L rank R = reps L rank S :=
  Finset.Subset.antisymm
    (reps_refine L rank R S (fun x hx y hy => (h x hx y hy).mpr))
    (reps_refine L rank S R (fun x hx y hy => (h x hx y hy).mp))

theorem reps_discrete (L : Finset α) (rank : α → Nat) (R : α → α → Prop)
    (h : ∀ x ∈ L, ∀ y ∈ L, R x y → x = y) : reps L rank R = L := by
  apply Finset.Subset.antisymm (reps_subset L rank R)
  intro x hx
  exact (mem_reps L rank R x).mpr ⟨hx,fun y hy he => by rw [h x hx y hy he]⟩

theorem reps_indiscrete_card (L : Finset α) (rank : α → Nat) (R : α → α → Prop)
    (hrank : Set.InjOn rank (↑L : Set α)) (hR : Equivalence R) (hL : L.Nonempty)
    (h : ∀ x ∈ L, ∀ y ∈ L, R x y) : (reps L rank R).card = 1 := by
  classical
  obtain ⟨x,hx⟩ := hL
  obtain ⟨r,hr,_⟩ := representative L rank R hR x hx
  have he : reps L rank R = {r} := by
    ext y
    constructor
    · intro hy
      have hrel := h y (reps_subset L rank R hy) r (reps_subset L rank R hr)
      exact Finset.mem_singleton.mpr (representative_unique L rank R hrank hR hy hr hrel)
    · intro hy
      rw [Finset.mem_singleton.mp hy]
      exact hr
  rw [he,Finset.card_singleton]

/-- A strict refinement increases the number of classes. -/
theorem reps_strict (L : Finset α) (rank : α → Nat) (R S : α → α → Prop)
    (hrank : Set.InjOn rank (↑L : Set α)) (hR : Equivalence R) (hS : Equivalence S)
    (href : ∀ x ∈ L, ∀ y ∈ L, S x y → R x y)
    (a b : α) (ha : a ∈ L) (hb : b ∈ L) (hab : R a b) (hn : ¬ S a b) :
    (reps L rank R).card < (reps L rank S).card := by
  classical
  obtain ⟨p,hp,hap⟩ := representative L rank S hS a ha
  obtain ⟨q,hq,hbq⟩ := representative L rank S hS b hb
  have hpL := reps_subset L rank S hp
  have hqL := reps_subset L rank S hq
  have hpq : R p q := hR.trans (hR.symm (href a ha p hpL hap))
    (hR.trans hab (href b hb q hqL hbq))
  have hne : p ≠ q := by
    intro he
    apply hn
    exact hS.trans hap (hS.symm (by simpa only [he] using hbq))
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨reps_refine L rank R S href,?_⟩
  intro he
  have hp' : p ∈ reps L rank R := by rw [he]; exact hp
  have hq' : q ∈ reps L rank R := by rw [he]; exact hq
  exact hne (representative_unique L rank R hrank hR hp' hq' hpq)

/-- Exactly one class splits when the new binary test is supported
on a single old class and takes both values on that class. -/
theorem reps_binary_split (L : Finset α) (rank : α → Nat) (R S : α → α → Prop)
    (bit : α → Prop) (hrank : Set.InjOn rank (↑L : Set α))
    (hR : Equivalence R) (hS : Equivalence S)
    (href : ∀ x ∈ L, ∀ y ∈ L, S x y ↔ R x y ∧ (bit x ↔ bit y))
    (hpos : ∀ x ∈ L, ∀ y ∈ L, bit x → bit y → R x y)
    (a b : α) (ha : a ∈ L) (hb : b ∈ L) (hab : R a b) (hba : bit a) (hbb : ¬ bit b) :
    (reps L rank S).card = (reps L rank R).card + 1 := by
  classical
  have href' : ∀ x ∈ L, ∀ y ∈ L, S x y → R x y :=
    fun x hx y hy h => ((href x hx y hy).mp h).1
  have hsub := reps_refine L rank R S href'
  obtain ⟨p,hp,hap⟩ := representative L rank R hR a ha
  have hpL := reps_subset L rank R hp
  have hbP : R b p := hR.trans (hR.symm hab) hap
  have hex : ∃ t ∈ L, R t p ∧ ¬ (bit t ↔ bit p) := by
    by_cases h : bit p
    · exact ⟨b,hb,hbP,fun h' => hbb (h'.mpr h)⟩
    · exact ⟨a,ha,hap,fun h' => h (h'.mp hba)⟩
  obtain ⟨t,ht,htp,htbit⟩ := hex
  obtain ⟨q,hq,htq⟩ := representative L rank S hS t ht
  have hqL := reps_subset L rank S hq
  have hqR : R q p := hR.trans (hR.symm (href' t ht q hqL htq)) htp
  have hqbit : ¬ (bit q ↔ bit p) :=
    fun h => htbit (((href t ht q hqL).mp htq).2.trans h)
  have hqnot : q ∉ reps L rank R := by
    intro hh
    have he := representative_unique L rank R hrank hR hh hp hqR
    exact hqbit (by rw [he])
  have he : reps L rank S = insert q (reps L rank R) := by
    ext x
    constructor
    · intro hx
      by_cases hxR : x ∈ reps L rank R
      · exact Finset.mem_insert_of_mem hxR
      · have hxL := reps_subset L rank S hx
        obtain ⟨r,hr,hxr⟩ := representative L rank R hR x hxL
        have hrL := reps_subset L rank R hr
        have hbit : ¬ (bit x ↔ bit r) := by
          intro h
          have hs := (href x hxL r hrL).mpr ⟨hxr,h⟩
          have hxr' := representative_unique L rank S hrank hS hx (hsub hr) hs
          exact hxR (hxr' ▸ hr)
        have hxa : R x a := by
          by_cases hh : bit x
          · exact hpos x hxL a ha hh hba
          · have hrbit : bit r := by
              by_contra hn
              exact hbit (iff_of_false hh hn)
            exact hR.trans hxr (hpos r hrL a ha hrbit hba)
        have hrp : R r p := hR.trans (hR.symm hxr) (hR.trans hxa hap)
        have her := representative_unique L rank R hrank hR hr hp hrp
        have hxp : R x p := hR.trans hxa hap
        have hxb : ¬ (bit x ↔ bit p) := by rwa [her] at hbit
        have hxqbit : bit x ↔ bit q := by
          by_cases hh : bit p
          · have hnx : ¬ bit x := fun h => hxb (iff_of_true h hh)
            have hnq : ¬ bit q := fun h => hqbit (iff_of_true h hh)
            exact iff_of_false hnx hnq
          · have hpx : bit x := by
              by_contra h
              exact hxb (iff_of_false h hh)
            have hpq : bit q := by
              by_contra h
              exact hqbit (iff_of_false h hh)
            exact iff_of_true hpx hpq
        have hxq := (href x hxL q hqL).mpr ⟨hR.trans hxp (hR.symm hqR),hxqbit⟩
        exact Finset.mem_insert.mpr (Or.inl (representative_unique L rank S hrank hS hx hq hxq))
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact hq
      · exact hsub h
  rw [he,Finset.card_insert_of_notMem hqnot]

/-- Freeze a class after its terminal level. Before termination it
is the ordinary live partition at the current cut. The relation
has no mixed active/inactive classes. -/
def frozen (cap : α → Nat) (R : Nat → α → α → Prop) (i : Nat) (x y : α) : Prop :=
  (i ≤ cap x ∧ i ≤ cap y ∧ R i x y) ∨
    (cap x = cap y ∧ cap x < i ∧ R (cap x) x y)

theorem frozen_equivalence (cap : α → Nat) (R : Nat → α → α → Prop)
    (hR : ∀ i, Equivalence (R i)) (i : Nat) : Equivalence (frozen cap R i) := by
  constructor
  · intro x
    by_cases hx : i ≤ cap x
    · exact Or.inl ⟨hx,hx,(hR i).refl x⟩
    · exact Or.inr ⟨rfl,by omega,(hR _).refl x⟩
  · intro x y h
    rcases h with ⟨hx,hy,hxy⟩ | ⟨he,hx,hxy⟩
    · exact Or.inl ⟨hy,hx,(hR i).symm hxy⟩
    · exact Or.inr ⟨he.symm,by omega,by rw [← he]; exact (hR _).symm hxy⟩
  · intro x y z hxy hyz
    rcases hxy with ⟨hx,hy,hxy⟩ | ⟨he,hx,hxy⟩ <;>
      rcases hyz with ⟨hy',hz,hyz⟩ | ⟨he',hy',hyz⟩
    · exact Or.inl ⟨hx,hz,(hR i).trans hxy hyz⟩
    · omega
    · omega
    · exact Or.inr ⟨he.trans he',hx,(hR _).trans hxy (by rwa [he])⟩

/-- A live-to-frozen transition changes no equality unless a
genuine refinement occurs on two surviving objects. -/
theorem frozen_step (L : Finset α) (cap : α → Nat) (R : Nat → α → α → Prop)
    (i : Nat) (bit : α → Prop)
    (hsep : ∀ x ∈ L, ∀ y ∈ L, i ≤ cap x → i ≤ cap y →
      R i x y → (cap x = i ↔ cap y = i))
    (hstep : ∀ x ∈ L, ∀ y ∈ L, i < cap x → i < cap y →
      (R (i+1) x y ↔ R i x y ∧ (bit x ↔ bit y)))
    (hzero : ∀ x ∈ L, cap x ≤ i → ¬ bit x)
    (x : α) (hx : x ∈ L) (y : α) (hy : y ∈ L) :
    frozen cap R (i+1) x y ↔ frozen cap R i x y ∧ (bit x ↔ bit y) := by
  constructor
  · intro h
    rcases h with ⟨hx',hy',h⟩ | ⟨he,hx',h⟩
    · have hh := (hstep x hx y hy hx' hy').mp h
      exact ⟨Or.inl ⟨by omega,by omega,hh.1⟩,hh.2⟩
    · have hbit := iff_of_false (hzero x hx (by omega)) (hzero y hy (by omega))
      by_cases hxi : cap x = i
      · exact ⟨Or.inl ⟨by omega,by omega,by rwa [← hxi]⟩,hbit⟩
      · exact ⟨Or.inr ⟨he,by omega,h⟩,hbit⟩
  · rintro ⟨h,hbit⟩
    rcases h with ⟨hx',hy',h⟩ | ⟨he,hx',h⟩
    · by_cases hxi : cap x = i
      · have hyi := (hsep x hx y hy hx' hy' h).mp hxi
        exact Or.inr ⟨hxi.trans hyi.symm,by omega,by rwa [hxi]⟩
      · have hyi : cap y ≠ i := fun hh => hxi ((hsep x hx y hy hx' hy' h).mpr hh)
        exact Or.inl ⟨by omega,by omega,(hstep x hx y hy (by omega) (by omega)).mpr ⟨h,hbit⟩⟩
    · exact Or.inr ⟨he,by omega,h⟩

/-- Count all binary split events from their exact increments. -/
theorem telescoping (c : Nat → Nat) (S : Nat → Prop) [DecidablePred S]
    (lo hi : Nat) (hlo : lo ≤ hi)
    (hstep : ∀ i, lo ≤ i → i < hi → c (i+1) = c i + if S i then 1 else 0) :
    c hi = c lo + ((Finset.Ico lo hi).filter S).card := by
  induction hi, hlo using Nat.le_induction with
  | base => simp
  | succ i hli ih =>
    have h := hstep i hli (Nat.lt_succ_self i)
    have hico : Finset.Ico lo (i+1) = insert i (Finset.Ico lo i) := by
      ext j
      simp only [Finset.mem_Ico,Finset.mem_insert]
      omega
    have hn : i ∉ (Finset.Ico lo i).filter S := by simp
    rw [h,ih (fun j hj hji => hstep j hj (hji.trans (Nat.lt_succ_self i))),hico,Finset.filter_insert]
    by_cases hs : S i
    · simp [hs,Finset.card_insert_of_notMem hn]
      omega
    · simp [hs]

end PartitionCount
end ThreeUniformDiaries.DenseMatrix
