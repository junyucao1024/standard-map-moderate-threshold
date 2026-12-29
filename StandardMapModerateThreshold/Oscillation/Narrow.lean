module

public import StandardMapModerateThreshold.Oscillation.Periods

/-!
# Periodic cost of a narrow cosine band
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Oscillation

open Expansion Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k z s t a r B : ℝ} {h : ℕ} {u : Arm k B}

def thin (r : ℝ) := {t | |cosine t| ≤ r}

theorem thin_meas (r : ℝ) : MeasurableSet (thin r) := by
  unfold thin cosine
  exact measurableSet_le (by fun_prop) measurable_const

theorem thin_period (r : ℝ) : periodic (thin r) 0.5 := by
  intro z
  simp only [thin,mem_ofPred_eq,cosine,show 2*π*(z+0.5) = 2*π*z+π by ring,cos_add_pi,abs_neg]

theorem thin_pos (hr : 0 < r) (hc : r ≤ 0.18) : r < sin (1.01*r) := by
  apply lt_of_lt_of_le _ (sin_ge_sub_cube (by positivity))
  have hp := pow_le_pow_left₀ hr.le hc 2
  linarith only [mul_le_mul_of_nonneg_right hp hr.le,hr]

theorem thin_interval (hr : 0 < r) (hc : r ≤ 0.18)
    (ht : t ∈ Ioo 0 0.5) (hn : t ∈ thin r) :
    t ∈ Icc (0.25-0.162*r) (0.25+0.162*r) := by
  have he := thin_pos hr hc
  have hp : |sin (2*π*t-π/2)| ≤ r := by rw [sin_sub_pi_div_two,abs_neg]; exact hn
  have hh : 2*π*t ≤ π := by linarith only [mul_le_mul_of_nonneg_left ht.2.le pi_pos.le]
  have hl : 0 ≤ 2*π*t := by have := ht.1; positivity
  have ha : 2*π*t-π/2 < 1.01*r := by
    by_contra! hu
    exact he.not_ge ((sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [hr,pi_pos]) (by linarith only [hh]) hu).trans (abs_le.mp hp).2)
  have hb : -(2*π*t-π/2) < 1.01*r := by
    by_contra! hu
    have h := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hr,pi_pos])
      (by linarith only [hl]) hu
    rw [sin_neg] at h
    linarith only [h,he,(abs_le.mp hp).1]
  constructor <;> apply le_of_mul_le_mul_left _ pi_pos <;>
    linarith only [ha,hb,mul_le_mul_of_nonneg_right pi_gt_d4.le hr.le,hr]

theorem thin_length (hr : 0 < r) (hc : r ≤ 0.18) (hst : s ≤ t) :
    len (thin r) s t ≤ (t-s+0.5) * (0.648*r) := by
  have he : Ioo 0 0.5 ∩ thin r ⊆ Icc (0.25-0.162*r) (0.25+0.162*r) :=
    fun _ h => thin_interval hr hc h.1 h.2
  have hh : len (thin r) 0 0.5 ≤ 0.324*r :=
    (measureReal_mono he measure_Icc_lt_top.ne).trans (by
      rw [volume_real_Icc]; exact max_le (by linarith only) (by positivity))
  rw [len_integral (thin_meas r)] at hh ⊢
  apply (Pressure.half_period ((pay_const zero_le_one).ind (thin_meas r))
    (thin_period r).ind hst).trans
  exact (mul_le_mul_of_nonneg_left hh (by linarith only [hst] :
    0 ≤ 2*(t-s)+1)).trans_eq (by ring)

def narrow (u : Arm k B) (r : ℝ) := {t | |u.wave t| ≤ r}

theorem phase_cont (u : Arm k B) : Continuous u.phase :=
  continuous_iff_continuousAt.mpr fun z => (u.phase_deriv z).hasDerivAt.continuousAt

theorem narrow_meas (u : Arm k B) (r : ℝ) : MeasurableSet (narrow u r) :=
  (thin_meas r).preimage (phase_cont u).measurable

theorem narrow_cost (H : Curve u.phase u.rate s t)
    (ha : ∀ z ∈ Ioo s t, a ≤ u.rate z) (hr : 0 < r) (hc : r ≤ 0.18) :
    a * len (narrow u r) s t ≤ (u.phase t-u.phase s+0.5)*(0.648*r) :=
  (H.band (narrow_meas u r) (thin_meas r) ha (fun _ _ h => h)).trans
    (thin_length hr hc H.ends)

end StandardMapModerateThreshold.Oscillation
