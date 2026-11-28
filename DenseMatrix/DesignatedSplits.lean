import DenseMatrix.BlockEventData

/-! First-bit keys of actual occupied states. The singleton
version is realized by two continuing extensions. For pairs,
the actual old state itself supplies the sign and compatibility
premises of the designated-pair availability theorem. -/
namespace ThreeUniformDiaries.DenseMatrix
open BinaryRefinement
namespace BlockLabels

def designatedOneKey (n : Nat) (s : Table n) : OneKey n :=
  ⟨s,⟨0,by omega⟩,fun _ => false⟩

theorem designatedOne_present (n : Nat) (hn : 3 ≤ n) (s : Table n)
    (hs : Permitted n s) :
    Present (oldClass n) (n+1) (oneFeature n) (designatedOneKey n s) := by
  have hex (b : Bool) : ∃ a : Active n,
      InClass (oldClass n) (n+1) (oneFeature n) (designatedOneKey n s) a ∧
      oneFeature n a (designatedOneKey n s).atBit = b := by
    let a : Label := ⟨n+1,append n s (fun _ => b),by omega,
      permitted_append n hn s hs _⟩
    let x : Active n := ⟨a,Nat.le_succ n⟩
    have hc : oldClass n x = s := prefix_append n s _
    refine ⟨x,⟨hc,?_⟩,?_⟩
    · intro j hj
      have h : j.val < 0 := hj
      omega
    · change endBits n a ⟨0,by omega⟩ = b
      let j : Fin n := ⟨0,by omega⟩
      have he := endBits_column n a (show n < a.length from Nat.lt_succ_self n) j
      exact he.trans (columnBit_append_new n s (fun _ => b) 0 (by omega))
  obtain ⟨a,ha,hb⟩ := hex false
  obtain ⟨c,hc,hd⟩ := hex true
  exact ⟨fun _ _ => rfl,⟨a,ha,hb⟩,⟨c,hc,hd⟩⟩

theorem designatedOne_positive (n : Nat) (s : Table n) (a : Active n) :
    Positive (oldClass n) (n+1) (oneFeature n) (designatedOneKey n s) a ↔
      oldClass n a = s ∧ endBits n a.val ⟨0,by omega⟩ = true := by
  constructor
  · intro h
    exact ⟨h.1.1,h.2⟩
  · rintro ⟨h,hb⟩
    refine ⟨⟨h,?_⟩,hb⟩
    intro j hj
    have he : j.val < 0 := hj
    omega

theorem active_prefix_permitted (n : Nat) (a : Active n) :
    Permitted n (oldClass n a) := by
  intro hn
  change restrictTable 3 n hn (a.val.truncate n a.property) = zeroTable 3
  rw [a.val.truncate_trans hn a.property]
  exact a.val.permitted (hn.trans a.property)

theorem label_sign_true_iff (a b : Label) : a.sign b = true ↔ a.lex b := by
  classical
  unfold Label.sign
  by_cases h : a.lex b <;> simp [h]

/-- Any actual active pair state is admissible, including when
the two coordinate prefixes agree. -/
theorem designatedPair_present_of_active (n : Nat) (hn : 3 ≤ n) (p : ActivePair n) :
    Present (oldPair n) (pairWidth n) (pairFeature n) (designatedKey n (oldPair n p)) := by
  let a := p.left.val
  let b := p.right.val
  let s := oldClass n p.left
  let t := oldClass n p.right
  let w := pairWord n a b
  have h0 : w ⟨0,by omega⟩ = false := by simp [w,pairWord,pairWordBit]
  have h1 : w ⟨1,by omega⟩ = a.sign b := by simp [w,pairWord,pairWordBit]
  have h2 : w ⟨2,by omega⟩ = !(a.sign b) := by simp [w,pairWord,pairWordBit]
  have hc : s ≠ t → (tableLex n s t ↔ a.sign b = true) := by
    intro he
    exact (labelLex_of_distinct_cut a b n p.left.property p.right.property he).symm.trans
      (label_sign_true_iff a b).symm
  exact designated_present n hn s t (active_prefix_permitted n p.left)
    (active_prefix_permitted n p.right) (a.sign b) w h0 h1 h2 hc

theorem designatedPair_positive (n : Nat) (R : PairState n) (p : ActivePair n) :
    Positive (oldPair n) (pairWidth n) (pairFeature n) (designatedKey n R) p ↔
      oldPair n p = R ∧ continuationBit n p.left.val p.right.val = true := by
  constructor
  · intro h
    refine ⟨h.1.1,?_⟩
    have he : pairFeature n p ⟨0,by unfold pairWidth; omega⟩ = true := h.2
    exact (pairFeature_first n p).symm.trans he
  · rintro ⟨h,hb⟩
    refine ⟨⟨h,?_⟩,?_⟩
    · intro j hj
      have he : j.val < 0 := hj
      omega
    · change pairFeature n p ⟨0,by unfold pairWidth; omega⟩ = true
      rw [pairFeature_first]
      exact hb

end BlockLabels
end ThreeUniformDiaries.DenseMatrix
