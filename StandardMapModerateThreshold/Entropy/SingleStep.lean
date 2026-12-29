module

public import StandardMapModerateThreshold.Entropy.Transfer
public import Mathlib.Analysis.Complex.JensenFormula

/-!
# A scalar Jensen estimate for the mean logarithmic expansion

Multiplication by `z` removes the pole of the Laurent polynomial for
`2 + K cos θ + i`. On the unit circle its modulus is the length of
the image of the first unit vector. This avoids taking the logarithm
of the vanishing real potential and works for every positive kick.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold

open MeasureTheory Metric Real MeromorphicOn OAI.StandardMapEntropy
open scoped ComplexConjugate

lemma jensen_unit {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 |(1 : ℝ)|)) (h₀ : f 0 ≠ 0) :
    log ‖f 0‖ ≤ circleAverage (fun z => log ‖f z‖) 0 1 := by
  rw [hf.circleAverage_log_norm h₀]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro z
  by_cases hz : z ∈ closedBall (0 : ℂ) |(1 : ℝ)|
  · refine mul_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ divisor f _ z from hf.divisor_nonneg z)) ?_
    by_cases h : z = 0
    · simp [h]
    apply Real.log_nonneg
    rw [one_mul, one_le_inv₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h)))]
    simpa using hz
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
    simp

/-- Analytic polynomial with constant term `K/2`. -/
private def columnPolynomial (k : ℝ) (z : ℂ) : ℂ :=
  (Real.pi * k : ℝ) * (z ^ 2 + 1) + (2 + Complex.I) * z

private lemma column_identity (k : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    columnPolynomial k z = z * transferStep (2 + K k * z.re) 1 := by
  have hconj : z * conj z = 1 := by simp [Complex.mul_conj', hz]
  have hc : z ^ 2 + 1 = z * ((2 * z.re : ℝ) : ℂ) := by
    rw [← Complex.add_conj, mul_add, hconj, sq]
  have he (v : ℝ) : transferStep v 1 = (v : ℂ) + Complex.I := by
    apply Complex.ext <;> simp
  rw [columnPolynomial, hc, he]
  unfold K
  push_cast
  ring

lemma column_nonzero (v : ℝ) : transferStep v 1 ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

def logNorm (k : ℝ) (z : ℂ) : ℝ := log ‖transferStep (2 + K k * z.re)‖

private lemma column_average (k : ℝ) (hk : 0 < k) :
    log (Real.pi * k) ≤ circleAverage (logNorm k) 0 1 := by
  have ha : AnalyticOnNhd ℂ (columnPolynomial k) (closedBall 0 |(1 : ℝ)|) := by
    intro z _
    unfold columnPolynomial
    fun_prop
  have he : columnPolynomial k 0 = (↑(Real.pi * k : ℝ) : ℂ) := by simp [columnPolynomial]
  have hn : columnPolynomial k 0 ≠ 0 := by rw [he, Complex.ofReal_ne_zero]; positivity
  have h := jensen_unit ha hn
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  refine h.trans (circleAverage_mono
    ((ha.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm) ?_ ?_)
  · apply ContinuousOn.circleIntegrable zero_le_one
    apply Continuous.continuousOn
    apply Continuous.log
    · exact (continuous_transferStep.comp
        (continuous_const.add (continuous_const.mul Complex.continuous_re))).norm
    · intro z
      apply norm_ne_zero_iff.mpr
      intro hz
      exact column_nonzero (2 + K k * z.re) (by rw [hz]; rfl)
  · intro z hz
    have hu : ‖z‖ = 1 := by simpa using hz
    rw [column_identity k hu, norm_mul, hu, one_mul, logNorm]
    apply Real.log_le_log (norm_pos_iff.mpr (column_nonzero _))
    simpa using (transferStep (2 + K k * z.re)).le_opNorm (1 : ℂ)

theorem one_step_transfer (k : ℝ) (z : Torus) :
    torusSegmentTransfer k z 0 1 = transferStep (torusPotential k z.1) := by
  ext v
  simp [torusSegmentTransfer, transferProduct, torusSegmentCoefficient]

lemma mean_log_norm (k : ℝ) :
    circleAverage (logNorm k) 0 1 =
      ∫ z, log ‖torusSegmentTransfer k z 0 1‖ ∂OAI.StandardMapEntropy.area := by
  simp_rw [one_step_transfer]
  unfold OAI.StandardMapEntropy.area
  rw [integral_fun_fst (fun q => log ‖transferStep (torusPotential k q)‖)]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [← UnitAddCircle.intervalIntegral_preimage 0, circleAverage_def]
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun θ => logNorm k (circleMap 0 1 θ)) (show 2 * Real.pi ≠ 0 by positivity)
  rw [mul_zero, mul_one] at h
  rw [← h, zero_add]
  simp only [logNorm, circleMap_zero_re, one_mul, torusPotential, cosine_coe, K]

/-- A one-step lower bound in natural logarithms, valid for all positive kicks. -/
theorem single_step_lower {k : ℝ} (hk : 0 < k) :
    Real.log (Real.pi * k) ≤ Real.log (M k) * distanceMean k 1 := by
  have h := column_average k hk
  rw [mean_log_norm] at h
  have he (z : Torus) :
      log ‖torusSegmentTransfer k z 0 1‖ = log (M k) * productDistance k z 0 1 := by
    simpa only [Nat.cast_one, div_one, OAI.BoundedSubadditive.Cocycle.average,
      transferCocycle, M] using lognorm_average_eq k hk.le 1 z
  simp_rw [he] at h
  rw [integral_const_mul] at h
  simpa only [distanceMean, Nat.cast_one] using h

end StandardMapModerateThreshold
