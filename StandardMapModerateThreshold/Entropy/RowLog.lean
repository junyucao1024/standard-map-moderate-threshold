module

public import StandardMapModerateThreshold.Entropy.Bounds
public import StandardMapModerateThreshold.Fields.Peak
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Logarithm of a diagonal entry

Jensen's inequality applies even when the real potential has a zero on the
circle. A positive lower bound on the integral also proves integrability,
since the Bochner integral of a non-integrable function in Lean is zero.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold

open Real MeasureTheory Set Metric OAI.StandardMapEntropy
open scoped ComplexConjugate

theorem log_M_gt {k : ℝ} (hk : 1550 ≤ K k) : 7 < log (M k) := by
  have hx : exp 1 < 2.72 := by linarith [exp_one_lt_d9]
  have h := pow_lt_pow_left₀ hx (exp_pos _).le (by decide : 7 ≠ 0)
  rw [← exp_natCast_mul, mul_one] at h
  norm_num at h
  rw [M_eq, lt_log_iff_exp_lt (by linarith)]
  linarith

def ell (k : ℝ) (z : Torus) := log |torusPotential k z.1| / log (M k)

theorem ell_shift (k : ℝ) (z : Torus) (i : ℤ) :
    ell k (torusIter k i z) = log |v k z i| / log (M k) := rfl

private def diagonal (k : ℝ) (z : ℂ) : ℂ :=
  (Real.pi * k : ℝ) * (z ^ 2 + 1) + 2*z

private theorem diagonal_identity (k : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    diagonal k z = z * ((2 + K k * z.re : ℝ) : ℂ) := by
  have hconj : z * conj z = 1 := by simp [Complex.mul_conj', hz]
  have hc : z ^ 2 + 1 = z * ((2 * z.re : ℝ) : ℂ) := by
    rw [← Complex.add_conj, mul_add, hconj, sq]
  rw [diagonal, hc, K]
  push_cast
  ring

theorem potential_average {k : ℝ} (hk : 0 < k) :
    log (Real.pi * k) ≤ ∫ z, log |torusPotential k z.1| ∂OAI.StandardMapEntropy.area := by
  have ha : AnalyticOnNhd ℂ (diagonal k) (closedBall 0 |(1 : ℝ)|) := by
    intro z _
    unfold diagonal
    fun_prop
  have h0 : diagonal k 0 = (↑(Real.pi * k : ℝ) : ℂ) := by simp [diagonal]
  have hn : diagonal k 0 ≠ 0 := by rw [h0, Complex.ofReal_ne_zero]; positivity
  have h := jensen_unit ha hn
  rw [h0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  refine h.trans_eq ?_
  have hg : EqOn (fun z => log ‖diagonal k z‖) (fun z => log |2 + K k * z.re|)
      (sphere 0 |(1 : ℝ)|) := by
    intro z hz
    have hu : ‖z‖ = 1 := by simpa using hz
    dsimp only
    rw [diagonal_identity k hu, norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [circleAverage_congr_sphere hg]
  unfold OAI.StandardMapEntropy.area
  rw [integral_fun_fst (fun q => log |torusPotential k q|)]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [← UnitAddCircle.intervalIntegral_preimage 0, circleAverage_def]
  have hm := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun θ => log |2 + K k * (circleMap 0 1 θ).re|) (show 2 * Real.pi ≠ 0 by positivity)
  rw [mul_zero, mul_one] at hm
  rw [← hm, zero_add]
  simp only [circleMap_zero_re, one_mul, torusPotential, cosine_coe, K]

theorem ell_average {k : ℝ} (hk : 0 < k) :
    log (Real.pi * k) / log (M k) ≤ ∫ z, ell k z ∂OAI.StandardMapEntropy.area := by
  unfold ell
  rw [integral_div]
  exact div_le_div_of_nonneg_right (potential_average hk) (log_growthBase_pos k hk.le).le

theorem ell_integrable {k : ℝ} (hk : 1550 ≤ K k) :
    Integrable (ell k) OAI.StandardMapEntropy.area := by
  have h : 1 < Real.pi * k := by unfold K at hk; linarith
  have hpos := (div_pos (log_pos h) (log_growthBase_pos k (kick_pos hk).le)).trans_le
    (ell_average (kick_pos hk))
  exact by_contra fun hn => hpos.ne' (integral_undef hn)

end StandardMapModerateThreshold
