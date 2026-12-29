module

public import StandardMapModerateThreshold.Certificate.Area
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Direct sector integrals

The center table uses an elementary parabola. For positive detuning
the positive and negative parts separate at the exact root √(2d).
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Cert

open Real MeasureTheory Set
open scoped ENNReal

/-- A vertical height estimate without a measurable choice of graph. -/
theorem area_by_height {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b))
    (hn : ∀ x ∈ Icc a b, 0 ≤ f x) (hx : ∀ p ∈ S, p.1 ∈ Icc a b)
    (hy : ∀ p ∈ S, p.2 ∈ Icc 0 (f p.1)) :
    volume.real S ≤ ∫ x in a..b, f x := by
  have hi : IntegrableOn f (Icc a b) volume := hf.integrableOn_Icc
  have hp : 0 ≤ᵐ[volume.restrict (Icc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hn x hx
  have hv : volume S ≤ ENNReal.ofReal (∫ x in Icc a b, f x) := by
    rw [Measure.volume_eq_prod,Measure.prod_apply hS,
      ofReal_integral_eq_lintegral_ofReal hi hp,← lintegral_indicator measurableSet_Icc]
    apply lintegral_mono
    intro x
    dsimp only
    by_cases h : x ∈ Icc a b
    · rw [indicator_of_mem h]
      have he : Prod.mk x ⁻¹' S ⊆ Icc 0 (f x) := fun y h => hy (x,y) h
      simpa only [Real.volume_Icc,sub_zero] using measure_mono (μ := volume) he
    rw [indicator_of_notMem h]
    have he : Prod.mk x ⁻¹' S = ∅ := eq_empty_iff_forall_notMem.mpr
      fun y he => h (hx (x,y) he)
    rw [he,measure_empty]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hp),integral_Icc_eq_integral_Ioc] at h
  rw [intervalIntegral.integral_of_le hab]
  exact h

def minus (d x : ℝ) := max (x^2/2-d) 0 / 2
theorem continuous_minus (d : ℝ) : Continuous (minus d) := by unfold minus; fun_prop
theorem parabolic (d a b : ℝ) :
    ∫ x in a..b, (x^2/2-d)/2 = (b^3-a^3)/12 - (b-a)*d/2 := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (by exact (show Continuous (fun x : ℝ => x^2/2) by fun_prop).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_div,intervalIntegral.integral_const,
    integral_pow,smul_eq_mul]
  push_cast
  ring

theorem minus_integral {d : ℝ} (hl : 0 ≤ d) (hu : d ≤ 2) :
    ∫ x in (0:ℝ)..2, minus d x = 2/3-d+2*d*√(2*d)/6 := by
  let r := √(2*d)
  have hs : r^2 = 2*d := sq_sqrt (by positivity)
  have hr : 0 ≤ r := sqrt_nonneg _
  have hr' : r ≤ 2 := by nlinarith
  have h₀ : (∫ x in (0:ℝ)..r, minus d x) = ∫ _ in (0:ℝ)..r, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr]
    intro x hx
    simp only [minus]
    rw [max_eq_right (by nlinarith [hx.1,hx.2] : x^2/2-d ≤ 0), zero_div]
  have h₁ : (∫ x in r..2, minus d x) = ∫ x in r..2, (x^2/2-d)/2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr']
    intro x hx
    simp only [minus]
    rw [max_eq_left (by nlinarith [hx.1] : 0 ≤ x^2/2-d)]
  have h := continuous_minus d
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 r)
    (h.intervalIntegrable r 2),h₀,h₁,parabolic,intervalIntegral.integral_const,smul_zero]
  linarith only [congrArg (fun x => r*x) hs]

end StandardMapModerateThreshold.Cert
