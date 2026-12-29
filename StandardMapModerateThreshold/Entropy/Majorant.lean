module

public import StandardMapModerateThreshold.Entropy.RowLog

/-!
# A zero-free majorant for one transfer step

For `X ≥ 1550` put `e = 2/X` and consider

    p(z) = (X+e+3)/2 + 2z + (X+e-3)z²/2.

The constant dominates the other two coefficients. On the unit circle
`p(z)/z` has real part `2+(X+e) Re z` and imaginary part `-3 Im z`. Its
modulus dominates the Frobenius norm of the real step. The mean logarithm
is exactly the logarithm of the constant coefficient. This gives an
elementary O(1/K) estimate without integrating an arcsine density.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold

open Real MeasureTheory Metric OAI.StandardMapEntropy
open scoped ComplexConjugate

theorem transferStep_frobenius (w : ℝ) : ‖transferStep w‖ ≤ √(w^2 + 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _)
  intro z
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity), Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, transferStep_re, transferStep_im]
  nlinarith only [sq_nonneg (z.re + w*z.im), sq_nonneg z.im]

namespace Majorant

def p (X : ℝ) (z : ℂ) : ℂ :=
  ((X + 2/X + 3)/2 : ℝ) + (2*z + ((X + 2/X - 3)/2 : ℝ)*z^2)

theorem analytic (X : ℝ) : AnalyticOnNhd ℂ (p X) (closedBall 0 |(1 : ℝ)|) := by
  intro z _
  unfold p
  fun_prop

theorem zero_free {X : ℝ} (hx : 1550 ≤ X) (z : ℂ) (hz : z ∈ closedBall 0 |(1 : ℝ)|) :
    p X z ≠ 0 := by
  have hn : ‖z‖ ≤ 1 := by simpa using hz
  have hp : 0 < X := by linarith
  have he : 0 < 2/X := by positivity
  have h₁ : 0 ≤ (X+2/X+3)/2 := by linarith
  have h₂ : 0 ≤ (X+2/X-3)/2 := by linarith
  have h : ‖2*z + ((X+2/X-3)/2 : ℝ)*z^2‖ < ‖(↑((X+2/X+3)/2 : ℝ) : ℂ)‖ := by
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg h₂]
    have hs := pow_le_one₀ (norm_nonneg z) hn (n := 2)
    linarith [mul_le_of_le_one_right h₂ hs]
  intro hz'
  have ht := eq_neg_of_add_eq_zero_right (show _ + _ = (0 : ℂ) from hz')
  rw [ht, norm_neg] at h
  exact lt_irrefl _ h

private theorem scalar_bound {X x y : ℝ} (hX : 1550 ≤ X) (hxy : x^2 + y^2 = 1) :
    (2 + X*x)^2 + 2 ≤ (2 + (X+2/X)*x)^2 + (-3*y)^2 := by
  have hp : 0 < X := by linarith
  have hx : -1 ≤ x := by nlinarith [sq_nonneg y]
  have he : 2/X ≤ 1/4 := by rw [div_le_div_iff₀ hp (by norm_num)]; linarith
  have hxe : X * (2/X) = 2 := mul_div_cancel₀ _ hp.ne'
  have hxe' := congrArg (fun a => a*x^2) hxe
  have hl := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2/X by positivity)
  nlinarith only [hl, he, hxe', hxy, sq_nonneg (2/X*x), sq_nonneg y]

theorem identity (X : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    p X z = z * (↑((X + 2/X + 3)/2 : ℝ) * conj z + 2 + ↑((X+2/X-3)/2 : ℝ) * z) := by
  have hconj : z * conj z = 1 := by simp [Complex.mul_conj', hz]
  unfold p
  linear_combination - ((↑((X + 2/X + 3)/2 : ℝ) : ℂ)) * hconj

theorem dominates {X : ℝ} (hX : 1550 ≤ X) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖transferStep (2 + X*z.re)‖ ≤ ‖p X z‖ := by
  apply (transferStep_frobenius _).trans
  rw [identity X hz, norm_mul, hz, one_mul, sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hs : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.sq_norm_sub_sq_re z
    rw [hz] at h
    linarith
  apply (scalar_bound hX hs).trans_eq
  simp
  ring

theorem log_bound {X : ℝ} (hX : 1550 ≤ X) :
    log ‖p X 0‖ ≤ log (X/2) + 4 / X := by
  have hp : 0 < X := by linarith
  have hq : 0 < (X+2/X+3)/2 := by positivity
  simp only [p, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  rw [← sub_le_iff_le_add', ← log_div hq.ne' (by positivity)]
  apply (log_le_sub_one_of_pos (div_pos hq (by positivity))).trans
  have h : 2 / X ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  field_simp
  linarith

end Majorant

theorem logNorm_majorant {k : ℝ} (hk : 1550 ≤ K k) :
    circleAverage (logNorm k) 0 1 ≤ log (K k / 2) + 4 / K k := by
  have ha := Majorant.analytic (K k)
  apply le_trans _ (Majorant.log_bound hk)
  rw [← AnalyticOnNhd.circleAverage_log_norm_of_ne_zero ha (Majorant.zero_free hk)]
  have hn (z : ℂ) : 0 < ‖transferStep (2 + K k * z.re)‖ := by
    apply norm_pos_iff.mpr
    intro hz
    exact column_nonzero (2 + K k * z.re) (by rw [hz]; rfl)
  refine circleAverage_mono ?_
    ((ha.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm) ?_
  · apply ContinuousOn.circleIntegrable zero_le_one
    apply Continuous.continuousOn
    exact Continuous.log (continuous_transferStep.comp
      (continuous_const.add (continuous_const.mul Complex.continuous_re))).norm
      (fun z => (hn z).ne')
  · exact fun z hz => log_le_log (hn z) (Majorant.dominates hk (by simpa using hz))

/-- One-step bound in nats, independent of any finite-length comparison. -/
theorem single_step_upper {k : ℝ} (hk : 1550 ≤ K k) :
    log (M k) * distanceMean k 1 ≤ log (Real.pi * k) + 4 / K k := by
  have h := logNorm_majorant hk
  rw [mean_log_norm, show K k / 2 = Real.pi * k by unfold K; ring] at h
  have he (z : Torus) :
      log ‖torusSegmentTransfer k z 0 1‖ = log (M k) * productDistance k z 0 1 := by
    simpa only [Nat.cast_one, div_one, OAI.BoundedSubadditive.Cocycle.average,
      transferCocycle, M] using lognorm_average_eq k (kick_pos hk).le 1 z
  simp_rw [he] at h
  rw [integral_const_mul] at h
  simpa only [distanceMean, Nat.cast_one] using h

/-- Uniform error for replacing the one-step log norm by the diagonal log. -/
theorem row_error {k : ℝ} (hk : 1550 ≤ K k) :
    distanceMean k 1 - (∫ z, ell k z ∂OAI.StandardMapEntropy.area) ≤ 4 / (K k * 7) := by
  have hm := log_M_gt hk
  have hp : 0 < log (M k) := by linarith
  have hK : 0 < K k := by linarith
  have ht := (div_le_iff₀ hp).mp (ell_average (kick_pos hk))
  apply le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4)
    (mul_pos hK (by norm_num : (0 : ℝ) < 7)) (mul_le_mul_of_nonneg_left hm.le hK.le))
  rw [div_mul_eq_div_div, le_div_iff₀ hp]
  linarith only [ht, single_step_upper hk]

end StandardMapModerateThreshold
