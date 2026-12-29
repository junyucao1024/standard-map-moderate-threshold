module

public import StandardMapModerateThreshold.Bond.Step

/-!
# The short-product cost for a pair of adjacent rows
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Trim

open Bond (ramp)
open Real Det MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x y a r L : ℝ}

def tariff (r : ℝ) := min 1.55 (max (0.192*r) (3.575*r - 1.55/3))
def fee (x y : ℝ) := tariff (max 0 (x*y)⁻¹)

theorem tariff_nn (hr : 0 ≤ r) : 0 ≤ tariff r :=
  le_min (by norm_num) ((mul_nonneg (by norm_num) hr).trans (le_max_left ..))

theorem fee_nn : 0 ≤ fee x y := tariff_nn (le_max_left ..)

theorem afford (hL : 7.3485 ≤ L) (ha : a ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r)
    (ht : y * (0.8 - 0.6*a) ≤ r) :
    (0.125 < r ∧ 1.55 ≤ 1.55*a+tariff r) ∨
    (y ≤ 0.8 ∧ 1.55*ramp y + max 0 (-log (1-y)/L) ≤ 1.55*a+tariff r) := by
  rcases le_or_gt r 0.125 with hl|hl
  · exact .inr (Bond.cheap le_rfl hL ha hr hl ht (le_min (by linarith only [hl]) (le_max_left ..)))
  rcases le_or_gt 1.55 (1.55*a+tariff r) with hf|hf
  · exact .inl ⟨hl,hf⟩
  have hB : tariff r = max (0.192*r) (3.575*r - 1.55/3) := by
    have ht : tariff r < 1.55 := by linarith only [hf,ha.1]
    rw [tariff] at ht ⊢
    exact min_eq_right ((min_lt_iff.mp ht).resolve_left (lt_irrefl _)).le
  rw [hB] at hf
  have hz := le_max_right (0.192*r) (3.575*r - 1.55/3)
  have hm : 0 < 0.8-0.6*a := by linarith only [ha.2]
  have hy : y ≤ 0.8 := le_of_mul_le_mul_right (by linarith only [ht,hf,hz,hr]) hm
  right
  rw [hB]
  refine ⟨hy,Bond.pay le_rfl hL ha.1 hr hy ht (le_max_left ..) ?_⟩
  intro _
  rw [div_eq_mul_one_div, show (1:ℝ)/0.6 = 5/3 by norm_num]
  apply le_of_mul_le_mul_right _ hm
  linarith only [ht, hz, hr, mul_le_mul_of_nonneg_right hf.le ha.1]

end StandardMapModerateThreshold.Trim
