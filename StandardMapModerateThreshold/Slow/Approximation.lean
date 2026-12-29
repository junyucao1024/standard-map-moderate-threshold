module

public import StandardMapModerateThreshold.Oscillation.Basic

/-!
# Analytic bounds for the slower coefficient
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Slow

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x z t B : ℝ} {v : Arm k B}

open Metric

def span (v : Arm k B) := v.ρ * turns k

structure Range (v : Arm k B) : Prop where
  slow : v.ρ ≤ 0.125

def model (v : Arm k B) (t : ℝ) :=
  (v.rate t / v.ρ)^2 * (v.wave t + 2/K k)

def complexModel (v : Arm k B) (z : ℂ) :=
  (v.rateZ z / (v.ρ:ℂ))^2 * (Complex.cos (↑(2*π:ℝ)*v.phaseZ z) + (↑(2/K k:ℝ) : ℂ))

theorem model_real (v : Arm k B) (t : ℝ) : complexModel v t = (model v t : ℂ) := by
  unfold complexModel model Arm.wave
  rw [Arm.rate_real,Arm.phase_real,← Complex.ofReal_div,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,← Complex.ofReal_cos,← Complex.ofReal_add,← Complex.ofReal_mul]

theorem model_diff (v : Arm k B) : Differentiable ℂ (complexModel v) :=
  ((v.rateZ_diff.div_const _).pow 2).mul
    ((Complex.differentiable_cos.comp (Differentiable.const_mul
      (fun z => (v.phaseZ_deriv z).differentiableAt) _)).add (differentiable_const _))

theorem span_pos (v : Arm k B) : 0 < span v := mul_pos v.posρ (turns_pos v.hi)
theorem span_ge (v : Arm k B) : 1 ≤ span v := v.minρ

variable (hs : Range v)
include hs

theorem Range.short : span v ≤ 0.125*turns k :=
  mul_le_mul_of_nonneg_right hs.slow (turns_pos v.hi).le

theorem Range.kick : span v ≤ 0.001251*K k := by
  linarith only [hs.short,turns_factor v.hi,kick_scale v.hi,v.hi]

theorem Range.fine {Z : ℂ} (hz : ‖Z‖ ≤ 1.421 * turns k) : ‖v.rateZ Z‖ ≤ 1.061*v.ρ := by
  have hq : v.ρ * ‖Z‖ ≤ 0.001777*M k := by
    apply (mul_le_mul hs.slow hz (norm_nonneg _) (by norm_num)).trans
    linarith only [turns_factor v.hi,sizeP v.hi]
  have ht := v.small_rate (hq.trans (by linarith only [sizeP v.hi]))
  have hh : 34.2 * v.ρ ^ 2 / M k * ‖Z‖ ≤ 0.061*v.ρ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (sizeP v.hi)]
    linarith only [mul_le_mul_of_nonneg_left hq v.posρ.le,mul_pos (sizeP v.hi) v.posρ]
  have he := norm_sub_norm_le (v.rateZ Z) (v.ρ:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos v.posρ] at he
  linarith only [ht,hh,he]

theorem Range.imaginary {Z : ℂ} (hx : Centered k x) (hz : ‖Z-(x:ℂ)‖ ≤ 0.92 * turns k) :
    |(v.phaseZ Z).im| ≤ 1.061 * v.ρ * (0.92 * turns k) := by
  have hr : (Z.re:ℂ) ∈ closedBall (x:ℂ) (0.92 * turns k) := by
    rw [mem_closedBall_iff_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    simpa using (Complex.abs_re_le_norm _).trans hz
  have hv : ‖v.phaseZ Z - v.phaseZ (Z.re:ℂ)‖ ≤ 1.061*v.ρ * ‖Z-(Z.re:ℂ)‖ := by
    apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (v.phaseZ_deriv z).hasDerivWithinAt) _ (convex_closedBall _ _) hr
      (mem_closedBall_iff_norm.mpr hz)
    intro z ht
    apply hs.fine
    rw [mem_closedBall_iff_norm] at ht
    have hh := (norm_sub_norm_le z (x:ℂ)).trans ht
    rw [Complex.norm_real,Real.norm_eq_abs] at hh
    unfold Centered at hx
    linarith only [hx,hh]
  have ha := (Complex.abs_im_le_norm _).trans hv
  rw [Complex.sub_im,Arm.phase_real,Complex.ofReal_im,sub_zero] at ha
  apply ha.trans
  apply mul_le_mul_of_nonneg_left _ (by have := v.posρ; positivity)
  rw [show Z - (Z.re:ℂ) = (Z.im:ℂ)*Complex.I by
    rw [sub_eq_iff_eq_add,add_comm,Complex.re_add_im],norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  simpa using (Complex.abs_im_le_norm _).trans hz

theorem Range.cos {Z : ℂ} (hx : Centered k x) (hz : ‖Z-(x:ℂ)‖ ≤ 0.92 * turns k) :
    ‖Complex.cos (↑(2*π:ℝ)*v.phaseZ Z)‖ ≤ exp (6.14 * span v) := by
  have hc : |((↑(2*π:ℝ) : ℂ)*v.phaseZ Z).im| ≤ 6.14*span v := by
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul,
      abs_of_pos (by positivity : 0 < 2*π)]
    apply (mul_le_mul (by linarith only [pi_lt_d4] : 2*π ≤ 6.284)
      (hs.imaginary hx hz) (abs_nonneg _) (by norm_num)).trans
    unfold span
    linarith only [mul_pos v.posρ (turns_pos v.hi)]
  apply (cos_size _).trans
  rw [cosh_eq]
  linarith only [exp_le_exp.mpr (le_of_abs_le hc),exp_le_exp.mpr ((neg_le_abs _).trans hc)]

theorem Range.disk (hx : Centered k x) :
    Disk (complexModel v) x (0.92 * turns k) (1.13 * exp (6.14 * span v)) := by
  have ht := turns_pos v.hi
  refine ⟨by positivity,by positivity,fun z _ => model_diff v z,?_⟩
  intro z hz
  have hh := (norm_sub_norm_le z (x:ℂ)).trans hz
  rw [Complex.norm_real,Real.norm_eq_abs] at hh
  have h₁ := hs.fine (by unfold Centered at hx; linarith only [hx,hh] : ‖z‖ ≤ 1.421 * turns k)
  have h₂ : ‖v.rateZ z / (v.ρ:ℂ)‖ ≤ 1.061 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos v.posρ,div_le_iff₀ v.posρ]
    exact h₁
  have hk : 0 < K k := by linarith only [v.hi]
  have h₃ : ‖(↑(2 / K k : ℝ) : ℂ)‖ ≤ 0.0002 * exp (6.14 * span v) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (show 2 / K k ≤ 0.0002 from (div_le_iff₀ hk).mpr
      (by linarith only [v.hi])).trans (le_mul_of_one_le_right (by norm_num)
        (one_le_exp_iff.mpr (by have := span_pos v; positivity)))
  rw [complexModel,norm_mul,norm_pow]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)
    ((norm_add_le _ _).trans (add_le_add (hs.cos hx hz) h₃)) (norm_nonneg _) (by norm_num)).trans
  linarith only [exp_pos (6.14 * span v)]

end StandardMapModerateThreshold.Slow

/-!
## The degree budget for a slow phase
-/

namespace StandardMapModerateThreshold.Slow

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x t B : ℝ} {n : ℕ} {v : Arm k B}

def degree (v : Arm k B) := ⌈5.1 * span v + 15 + 0.02*(turns k-100)⌉₊ - 1

theorem degree_cap (v : Arm k B) :
    (degree v:ℝ) ≤ 5.1 * span v + 15 + 0.02*(turns k-100) := by
  have hg : 0 < 5.1 * span v + 15 + 0.02*(turns k-100) := by
    linarith only [span_pos v,turns_min v.hi]
  rw [degree,Nat.cast_sub (Nat.ceil_pos.mpr hg),Nat.cast_one]
  linarith only [Nat.ceil_lt_add_one hg.le]

private theorem log_growth : 1.21 ≤ log 3.375 := by
  rw [show (3.375:ℝ) = (3/2)^3 by norm_num,log_pow,log_div (by norm_num) (by norm_num)]
  push_cast
  linarith only [log_three_gt_d9,log_two_lt_d9]

private theorem big_exp (T : ℝ) (hp : 0 < T) : 5000 * T^2 ≤ exp (18+0.02*(T-100)) := by
  rw [exp_add,show (18:ℝ) = ↑(18:ℕ)*1 by norm_num,exp_natCast_mul,
    show 0.02*(T-100) = ↑(2:ℕ)*(0.01*(T-100)) by push_cast; ring, exp_natCast_mul]
  have ht : 0.01*|T| ≤ exp (0.01*(T-100)) := by
    rw [abs_of_pos hp]
    linarith only [add_one_le_exp (0.01*(T-100))]
  have he : (50000000:ℝ) ≤ exp 1 ^ 18 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _)
  have hh := mul_le_mul he (pow_le_pow_left₀ (by positivity) ht 2)
    (by positivity) (by positivity)
  rw [mul_pow,sq_abs] at hh
  linarith only [hh]

private theorem power_cost (v : Arm k B)
    (hn : 5.1*span v+15+0.02*(turns k-100) ≤ (n:ℝ)) :
    5000 * M k * exp (6.14 * span v) ≤ 3.375^n := by
  rw [← turns_sq v.hi]
  apply (mul_le_mul_of_nonneg_right (big_exp (turns k) (turns_pos v.hi)) (exp_pos _).le).trans
  rw [← exp_add,← exp_log (show (0:ℝ) < 3.375 by norm_num),← exp_natCast_mul]
  apply exp_le_exp.mpr
  have hi := mul_le_mul_of_nonneg_left log_growth (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hi,hn,span_pos v,turns_min v.hi]

theorem model_approx (hs : Range v) (hx : Centered k x) :
    Approx (degree v) (model v) (patch k x) (0.001/M k) := by
  let n := ⌈5.1 * span v + 15 + 0.02*(turns k-100)⌉₊
  have ht := turns_pos v.hi
  have hT : turns k/2 < 0.92 * turns k := by linarith only [ht]
  have he : turns k/2 * (3.375+3.375⁻¹) ≤ 2 * (0.92 * turns k) := by linarith only [ht]
  obtain ⟨P,hP,hq⟩ := (hs.disk hx).chebyshev (half_pos ht) hT (by norm_num) he n
  refine ⟨P,hP,?_⟩
  intro t hy
  have hh := hq t hy
  simp only [model_real,Complex.ofReal_re] at hh
  apply hh.trans
  have hp := sizeP v.hi
  have hm : turns k/2 / (0.92 * turns k) = 0.5/0.92 := by field_simp; ring
  have hl := power_cost v (n := n) (Nat.le_ceil _)
  rw [hm]
  field_simp
  linarith only [hl,mul_pos hp (exp_pos (6.14*span v))]

end StandardMapModerateThreshold.Slow
