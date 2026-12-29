module

public import StandardMapModerateThreshold.Charts.Uniform
public import StandardMapModerateThreshold.Large.Volume

/-!
# Uniform radius-five bound for the closed strips

Both readings of the same field are included. The detuning can be
either endpoint and the label has no parity restriction.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Low

open Set Charts Large MeasureTheory

variable {k : ℝ}

theorem price_split {S T : Set Torus} {l r : ℝ}
    (hs : R5 k ⊆ S ∪ T) (hl : amount (scale k * K k) S ≤ l) (hr : scaled k T ≤ r) {c a b : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : c ≤ a * (scale k * K k)) (h2 : c ≤ b * (K k)^2) :
    amount c (R5 k) ≤ a * l + b * r := by
  apply (amount_mono hc hs).trans ((amount_union hc _ _).trans _)
  apply add_le_add
  · apply le_trans _ (mul_le_mul_of_nonneg_left hl ha)
    unfold amount
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 measureReal_nonneg
  apply le_trans _ (mul_le_mul_of_nonneg_left hr hb)
  unfold amount scaled
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 measureReal_nonneg

theorem near_split (hk : 1550 ≤ K k) (hj : Near k) {c a b : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : c ≤ a * (scale k * K k)) (h2 : c ≤ b * (K k)^2) :
    amount c (R5 k) ≤ a * 0.0991 + b * 0.56 :=
  price_split (r5_cover k) (large_near hk hj) (small_bound hk hj).le hc ha hb h1 h2

end StandardMapModerateThreshold.Low
