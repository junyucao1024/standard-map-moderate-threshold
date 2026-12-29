module

public import StandardMapModerateThreshold.Comparison.Ray
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Signed charges and a potential for continuants
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Bond

open Real Det MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x y a r L d : ℝ}

/-- A pivot whose relative real loss is `y` carries this fraction of the deletion cost. -/
def ramp (y : ℝ) := max 0 ((y - 0.2) / 0.6)

def slope (r : ℝ) := max 0 ((r - 0.16) / 0.48)

def tariff (r : ℝ) := min 2.15 (2.15 * slope r + (if r ≤ 0.125 then 0.195 else 0.345) * r)

/-- Only bonds with equal signs can decrease the next real pivot. -/
def fee (x y : ℝ) := tariff (max 0 (x*y)⁻¹)

theorem ramp_nn : 0 ≤ ramp y := le_max_left _ _
theorem ramp_le (h : y ≤ 0.8) : ramp y ≤ 1 :=
  max_le (by norm_num) (by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.6)]; linarith only [h])

theorem ramp_zero (h : y ≤ 0.2) : ramp y = 0 := max_eq_left (by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.6)]; linarith only [h])

theorem tariff_nn (hr : 0 ≤ r) : 0 ≤ tariff r := by
  unfold tariff slope
  split <;> positivity

theorem fee_nn : 0 ≤ fee x y := tariff_nn (le_max_left ..)

private theorem chord (hL : 7.3485 ≤ L) (hd : 0 < d) (hd' : d < 1) (ha : 0 ≤ a)
    (h : -(7.3485*a*d) ≤ log (1-d)) (hy : y ≤ d) :
    -log (1-y) / L ≤ a * max 0 y := by
  have hL' : 0 < L := by linarith only [hL]
  by_cases h₀ : y ≤ 0
  · rw [max_eq_left h₀, mul_zero]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (log_nonneg (by linarith only [h₀]))) hL'.le
  rw [max_eq_right (le_of_not_ge h₀), div_le_iff₀ hL']
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1-d ∈ Ioi 0 from sub_pos.mpr hd') (show (1:ℝ) ∈ Ioi 0 from one_pos)
    (show 0 ≤ y/d from div_nonneg (le_of_not_ge h₀) hd.le) (sub_nonneg.mpr ((div_le_one hd).mpr hy)) (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, log_one, mul_zero, add_zero,
    show y/d*(1-d) + (1-y/d)*1 = 1-y by field_simp; ring] at hc
  have h₁ := mul_le_mul_of_nonneg_left h (div_nonneg (le_of_not_ge h₀) hd.le)
  rw [show y/d * -(7.3485*a*d) = -(7.3485*a*y) by field_simp] at h₁
  linarith only [h₁.trans hc, mul_le_mul_of_nonneg_right hL (mul_nonneg ha (le_of_not_ge h₀))]

theorem mild (hL : 7.3485 ≤ L) (hy : y ≤ 0.2) : -log (1-y) / L ≤ 0.153 * max 0 y := by
  apply chord hL (by norm_num : (0:ℝ) < 0.2) (by norm_num) (by norm_num) _ hy
  rw [show (1:ℝ)-0.2 = 2^2 / 5 by norm_num, log_div (by norm_num) (by norm_num), log_pow]
  norm_num
  linarith only [log_two_gt_d9, log_five_lt_d9]

theorem severe (hL : 7.3485 ≤ L) (hy : y ≤ 0.8) : -log (1-y) / L ≤ 0.276 * max 0 y := by
  apply chord hL (by norm_num : (0:ℝ) < 0.8) (by norm_num) (by norm_num) _ hy
  rw [show (1:ℝ)-0.8 = 5⁻¹ by norm_num, log_inv]
  linarith only [log_five_lt_d9]

end StandardMapModerateThreshold.Bond
