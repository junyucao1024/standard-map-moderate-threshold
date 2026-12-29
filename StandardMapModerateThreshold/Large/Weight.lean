module

public import StandardMapModerateThreshold.Charts.Cover
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

/-!
# A truncated reciprocal on the potential line

The two logarithmic constants are deliberately rounded. They only
bound integrals of a continuous function, with no singularities.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Large

open Real Set MeasureTheory intervalIntegral OAI.StandardMapEntropy

def W (x : ℝ) := 1 / max 1 |x|

theorem W_pos (x : ℝ) : 0 < W x := by unfold W; positivity

theorem W_ne (x : ℝ) : max 1 |x| ≠ 0 := by positivity

theorem W_cont : Continuous W := by
  exact continuous_const.div (continuous_const.max continuous_id.abs) W_ne

theorem W_neg (x : ℝ) : W (-x) = W x := by simp [W]

theorem W_mul (x : ℝ) : W x * |x| ≤ 1 := by
  rw [W,div_mul_eq_mul_div,one_mul,div_le_one (by positivity)]
  exact le_max_right _ _

theorem W_of_one {x : ℝ} (hx : 1 ≤ |x|) : W x = 1/|x| := by rw [W,max_eq_right hx]

private theorem exp_lower (n : ℕ) : (2.7:ℝ)^n ≤ Real.exp n := by
  rw [← mul_one (n:ℝ),Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _

theorem log_cap : Real.log 1603 ≤ 8 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  have h := exp_lower 8
  norm_num at h
  linarith only [h]

theorem log_high : Real.log (1603/70) ≤ 3.5 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [sq (Real.exp _),← Real.exp_add]
  have h := exp_lower 7
  norm_num at h ⊢
  linarith only [h]

theorem W_integral {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, W x) = Real.log (b/a) := by
  have hp : 0 < a := lt_of_lt_of_le one_pos ha
  have he : EqOn W (fun x => 1/x) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro x hx
    rw [W,abs_of_pos (hp.trans_le hx.1),max_eq_right (ha.trans hx.1)]
  rw [integral_congr he,integral_one_div (by
    rw [uIcc_of_le hab]
    exact fun h => hp.not_ge h.1)]

theorem W_zero_integral {r : ℝ} (hr : 1 ≤ r) : (∫ x in (0:ℝ)..r, W x) = 1 + log r := by
  have he : EqOn W (fun _ => 1) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    rw [W,abs_of_nonneg hx.1,max_eq_left hx.2,div_one]
  rw [← integral_add_adjacent_intervals (W_cont.intervalIntegrable 0 1)
    (W_cont.intervalIntegrable 1 r),integral_congr he,intervalIntegral.integral_const,
    W_integral le_rfl hr,div_one,smul_eq_mul]
  ring

theorem W_period_range {r : ℝ} (hr : 1 ≤ r) : (∫ x in -r..r, W x) = 2*(1+log r) := by
  have he := integral_comp_neg (a := 0) (b := r) W
  simp only [W_neg,neg_zero] at he
  rw [← integral_add_adjacent_intervals (W_cont.intervalIntegrable (-r) 0)
    (W_cont.intervalIntegrable 0 r),← he]
  rw [W_zero_integral hr,two_mul]

theorem W_cube_integral :
    (∫ x in (12:ℝ)..70, W x ^ 3) ≤ 1/288 := by
  have he : EqOn (fun x => W x ^ 3) (fun x => x ^ (-3:ℤ)) (uIcc 12 70) := by
    rw [uIcc_of_le (by norm_num : (12:ℝ) ≤ 70)]
    intro x hx
    have h : 1 ≤ x := by linarith only [hx.1]
    change W x ^ 3 = x ^ (-3:ℤ)
    rw [W,abs_of_pos (one_pos.trans_le h),max_eq_right h]
    simp
  rw [integral_congr he,integral_zpow (.inr ⟨by decide,by norm_num [uIcc]⟩)]
  norm_num

theorem integral_inside {a b l r : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) :
    |∫ t in a..b, f t| ≤ ∫ t in l..r, f t := by
  have h : 0 ≤ᵐ[volume.restrict (Ioc l r)] f := Filter.Eventually.of_forall hn
  rcases le_total a b with he|he
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg he fun t _ => hn t)]
    exact integral_mono_interval ha.1 he hb.2 h (hf.intervalIntegrable _ _)
  rw [integral_symm,abs_neg,abs_of_nonneg (intervalIntegral.integral_nonneg he fun t _ => hn t)]
  exact integral_mono_interval hb.1 he ha.2 h (hf.intervalIntegrable _ _)

end StandardMapModerateThreshold.Large
