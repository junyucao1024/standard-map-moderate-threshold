module

public import StandardMapModerateThreshold.High.Regular

/-!
# Greedy selection with independent length limits
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long

variable {Λ : ℝ} {d : ℤ → ℤ → ℝ} {w y z p e : ℤ → ℝ} {a : ℤ} {N : ℕ}

private theorem pay {F : ℤ → ℝ}
    (h : Regular Λ d w y z p e) (hb : ∀ i, F i ≤ 1)
    (hf : ∀ i, a ≤ i → i < a+N → 0 < F i → admits d w i (a+N-i).toNat) :
    0.32*seg F a (a+N) ≤ excess d a (a+N) + seg (surcharge y z) a (a+N) +
      0.32*seg (overhang p z e) a (a+N+8000) := by
  classical
  let b : ℤ := a+N
  let big (i : ℤ) := ∃ l : ℕ, 8000 ≤ l ∧ i+l ≤ b ∧ weak d w i l
  let f (i : ℤ) := if big i then F i else 0
  let g (i : ℤ) := if big i then 0 else F i
  have he : F = fun i => f i + g i := by
    ext i
    unfold f g
    split <;> simp
  rw [he,seg_add,mul_add,← seg_mul]
  apply add_le_add
  · refine (h.path.loss.add (Account.seg h.surcharge_nn)).count
      (w := 0.32) (by omega) le_rfl (by norm_num) ?_ ?_
    · intro i
      apply mul_le_of_le_one_right (by norm_num)
      unfold f
      split
      · exact hb i
      norm_num
    intro i _ _ hi
    have hl : big i := by
      by_contra hn
      simp [f,hn] at hi
    obtain ⟨l,h₁,h₂,h₃⟩ := hl
    refine ⟨i+l,by omega,h₂,?_⟩
    rw [Int.cast_add,Int.cast_natCast,add_sub_cancel_left]
    exact h.large h₁ h₃
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Account.seg h.overhang_nn).count (w := 1) (by omega) (by omega) zero_le_one ?_ ?_
  · intro i
    unfold g
    split
    · exact zero_le_one
    exact hb _
  intro i hi hi' hg
  have hnb : ¬big i := fun hl => by simp [g,hl] at hg
  rw [show g i = F i from ite_eq_right hnb] at hg
  obtain ⟨l,h₁,h₂,h₃⟩ := hf i hi hi' hg
  have hs : l ≤ 7999 := by
    by_contra! hn
    exact hnb ⟨l,hn,by unfold b; omega,h₃⟩
  refine ⟨i+l,by omega,by omega,?_⟩
  rw [Int.cast_add,Int.cast_natCast,add_sub_cancel_left,one_mul]
  exact h.small h₁ hs h₃

def readCost (y z p e : ℤ → ℝ) (a : ℤ) (N : ℕ) :=
  seg (surcharge y z) a (a+N) + 0.32*seg (overhang p z e) a (a+N+8000)

theorem Regular.tally (h : Regular Λ d w y z p e) (a : ℤ) (N : ℕ) {F : ℕ → ℝ}
    (hb : ∀ i, F i ≤ 1)
    (hf : ∀ i, i < N → 0 < F i → admits d w (a+i) (N-i)) :
    0.32*(∑ i ∈ range N, F i) ≤ excess d a (a+N) + readCost y z p e a N := by
  have h' := pay (a := a) (N := N) (F := fun i => F (i-a).toNat) h
    (fun _ => hb _) (fun i hi hi' hp => by
      convert hf (i-a).toNat (by omega) hp using 1 <;> omega)
  rw [seg_range] at h'
  simpa only [add_sub_cancel_left,Int.toNat_natCast,readCost,add_assoc] using h'

end StandardMapModerateThreshold.High
