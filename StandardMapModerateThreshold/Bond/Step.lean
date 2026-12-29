module

public import StandardMapModerateThreshold.Bond.Basic

/-!
# One-dimensional budget for retaining or deleting a row
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Bond

open Real Det MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {y a r L B : ℝ}

/-- The larger part of the loss is paid out only after the pivot has passed the ramp. -/
theorem pay {C : ℝ} (hC : 1.55 ≤ C) (hL : 7.3485 ≤ L) (hh : 0 ≤ a) (hr : 0 ≤ r)
    (hy : y ≤ 0.8) (ht : y * (0.8 - 0.6*a) ≤ r)
    (hb : 0.192*r ≤ B)
    (hx : 0.2 < y → 0.276*y + C*((y-0.2)/0.6) ≤ C*a+B) :
    C * ramp y + max 0 (-log (1-y)/L) ≤ C*a+B := by
  rcases le_or_gt y 0.2 with hs|hs
  · rw [ramp_zero hs, mul_zero, zero_add]
    have h : max 0 y ≤ 1.25*r + 0.75*a := by
      refine max_le (by positivity) ?_
      linarith only [ht, hh, mul_le_mul_of_nonneg_right hy hh]
    exact (max_le (by positivity) (mild hL hs)).trans
      (by linarith only [h,hr,hh,hb,mul_le_mul_of_nonneg_right hC hh] : 0.153*max 0 y ≤ C*a+B)
  have hu := severe hL hy
  rw [max_eq_right (show 0 ≤ y by linarith only [hs])] at hu
  have h₁ : 0 ≤ (y-0.2)/0.6 := div_nonneg (sub_nonneg.mpr hs.le) (by norm_num)
  rw [ramp,max_eq_right h₁]
  refine add_le_of_le_sub_left ?_
  exact max_le (by linarith only [hx hs,hs]) (by linarith only [hx hs,hu])

theorem cheap {C : ℝ} (hC : 1.55 ≤ C) (hL : 7.3485 ≤ L) (ha : a ∈ Icc (0:ℝ) 1)
    (hr : 0 ≤ r) (hr' : r ≤ 0.125) (ht : y * (0.8 - 0.6*a) ≤ r) (hb : 0.192*r ≤ B) :
    y ≤ 0.8 ∧ C*ramp y + max 0 (-log (1-y)/L) ≤ C*a+B := by
  have h : y ≤ 0.15625 + 0.46875*a := by
    apply le_of_mul_le_mul_right _ (show 0 < 0.8-0.6*a by linarith only [ha.2])
    linarith only [ht,hr',mul_nonneg ha.1 (sub_nonneg.mpr ha.2)]
  have hy : y ≤ 0.8 := by linarith only [h,ha.2]
  refine ⟨hy,pay hC hL ha.1 hr hy ht hb ?_⟩
  intro _
  rw [div_eq_mul_one_div, show (1:ℝ)/0.6 = 5/3 by norm_num]
  have hm : 0 ≤ a-(y-0.2)*(5/3) := by linarith only [h,ha.1]
  linarith only [h,ha.1,hb,hr,mul_le_mul_of_nonneg_right hC hm]

theorem afford (hL : 7.3485 ≤ L) (ha : a ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r)
    (ht : y * (0.8 - 0.6*a) ≤ r) :
    (0.125 < r ∧ 2.15 ≤ 2.15*a+tariff r) ∨
    (y ≤ 0.8 ∧ 2.15*ramp y + max 0 (-log (1-y)/L) ≤ 2.15*a+tariff r) := by
  rcases le_or_gt r 0.125 with hl|hl
  · refine .inr (cheap (by norm_num) hL ha hr hl ht ?_)
    rw [tariff, ite_eq_left hl]
    exact le_min (by linarith only [hl]) ((show 0.192*r ≤ 0.195*r by
      linarith only [hr]).trans (le_add_of_nonneg_left (mul_nonneg (by norm_num)
        (le_max_left ..))))
  rcases le_or_gt 2.15 (2.15*a+tariff r) with hf|hf
  · exact .inl ⟨hl,hf⟩
  have hB : tariff r = 2.15*slope r + 0.345*r := by
    rw [tariff,ite_eq_right hl.not_ge] at hf ⊢
    exact min_eq_right (by
      rcases le_total (2.15*slope r + 0.345*r) 2.15 with h|h
      · exact h
      rw [min_eq_left h] at hf
      linarith only [ha.1,hf])
  have hz : r - 0.16 ≤ slope r * 0.48 :=
    (div_le_iff₀ (by norm_num : (0:ℝ) < 0.48)).mp (le_max_right ..)
  rw [hB] at hf
  have hm : 0 < 0.8-0.6*a := by linarith only [ha.2]
  have hy : y ≤ 0.8 := le_of_mul_le_mul_right (by linarith only [ht,hf,hz,hr]) hm
  right
  refine ⟨hy,pay (by norm_num) hL ha.1 hr hy ht ?_ ?_⟩
  · rw [hB]
    have hp : 0 ≤ slope r := le_max_left ..
    linarith only [hr,hp]
  intro _
  rw [hB,div_eq_mul_one_div, show (1:ℝ)/0.6 = 5/3 by norm_num]
  apply le_of_mul_le_mul_right _ hm
  linarith only [ht, hz, mul_le_mul_of_nonneg_right hf.le ha.1]

end StandardMapModerateThreshold.Bond
