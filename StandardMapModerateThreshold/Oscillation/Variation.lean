module

public import StandardMapModerateThreshold.Oscillation.Basic

/-!
# Stability across the enlargement of a retained point
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Oscillation

open Expansion Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x s t r B : ℝ} {u : Arm k B}

theorem trig_lip (s t : ℝ) :
    |cos (2*π*t) - cos (2*π*s)| ≤ 6.284*|t-s| := by
  apply (abs_cos_sub_cos_le _ _).trans
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  exact mul_le_mul_of_nonneg_right (by linarith only [pi_lt_d4]) (abs_nonneg _)

theorem wave_diff (u : Arm k B) (hx : Centered k x)
    (hs : s ∈ patch k x) (ht : t ∈ patch k x) (hd : |t-s| ≤ margin k) :
    |u.wave t-u.wave s| ≤ 8.5*u.ρ*margin k := by
  have hm := margin_pos u.hi
  have hr := u.posρ
  apply (trig_lip _ _).trans
  apply (mul_le_mul_of_nonneg_left (u.phase_lip (hx.bound hs) (hx.bound ht))
    (by norm_num : (0:ℝ) ≤ 6.284)).trans
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul (by linarith only [hr]) hd (abs_nonneg _) (by positivity)

theorem wave_fine (u : Arm k B) (hx : Centered k x)
    (hs : s ∈ patch k x) (ht : t ∈ patch k x) (hd : |t-s| ≤ margin k) :
    |u.wave t-u.wave s| ≤ 0.000002 := by
  apply (wave_diff u hx hs ht hd).trans
  exact (mul_le_mul (mul_le_mul_of_nonneg_left u.maxρ (by norm_num : (0:ℝ) ≤ 8.5))
    (margin_le u.hi) (margin_pos u.hi).le (by norm_num)).trans (by norm_num)

theorem potential_max (hk : 10000 ≤ K k) (t : ℝ) : |potential k t| ≤ K k + 2 := by
  change |2+K k*cos (2*π*t)| ≤ _
  apply (abs_add_le _ _).trans
  have hp : 0 < K k := by linarith only [hk]
  rw [abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : 0 < (2:ℝ)),add_comm]
  exact add_le_add_left (mul_le_of_le_one_right hp.le (abs_cos_le_one _)) _

def after (u : Arm k B) (t : ℝ) := phi k (u.phase t)-u.previous t

theorem after_deriv (u : Arm k B) (t : ℝ) : HasStrictDerivAt (after u)
    (potential k (u.phase t)*u.rate t-u.prevRate t) t := by
  have hp : ContDiff ℝ 1 (phi k) := by unfold phi; fun_prop
  have hd := hp.contDiffAt.hasStrictDerivAt (hasDerivAt_phi k (u.phase t)) one_ne_zero
  exact (hd.comp t (u.phase_deriv t)).sub (u.previous_deriv t)

theorem after_le (u : Arm k B) (ht : |t| ≤ 1.001*turns k) :
    |potential k (u.phase t)*u.rate t-u.prevRate t| ≤ M k*(1.35*u.ρ) := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (u.rate_pos ht)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (u.speed_range ht).2 (sizeP u.hi).le)
  rw [M_eq]
  linarith only [mul_le_mul_of_nonneg_right (potential_max u.hi (u.phase t))
    (u.rate_pos ht).le,u.vs_previous ht,u.rate_pos ht]

theorem future_diff (u : Arm k B) (hx : Centered k x)
    (hs : s ∈ patch k x) (ht : t ∈ patch k x) (hd : |t-s| ≤ margin k) :
    |u.future t-u.future s| ≤ 102*u.ρ := by
  have he := (patch_convex k x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (after_deriv u r).hasDerivAt.hasDerivWithinAt)
    (fun r hr => (Real.norm_eq_abs _).le.trans (after_le u (hx.bound hr))) hs ht
  simp only [Real.norm_eq_abs] at he
  have hm := sizeP u.hi
  have hr := u.posρ
  apply (Zoom.second u.hi (after u s) (after u t)).trans
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 6.284*M k)).trans
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
    (show 0 ≤ M k*(1.35*u.ρ) by positivity)) (by positivity))
  rw [margin]
  field_simp
  norm_num

end StandardMapModerateThreshold.Oscillation
