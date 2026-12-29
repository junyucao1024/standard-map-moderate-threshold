module

public import StandardMapModerateThreshold.Decay.Scale

/-!
# Real lifted phases with variable first coordinate
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Zoom

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Decay
open scoped Topology ENNReal

variable {k x y z t : ℝ} {i : ℕ} {hk : 10000 ≤ K k}

def qn (k x t : ℝ) (i : ℕ) := liftedOrbit k x t (i+1)
def last (k x t : ℝ) (i : ℕ) := liftedOrbit k x t i
def coeff (k x t : ℝ) := tape k (slice t x)

@[simp] theorem qn_zero (k x t : ℝ) : qn k x t 0 = t := rfl
@[simp] theorem last_zero (k x t : ℝ) : last k x t 0 = x := rfl
@[simp] theorem last_succ (k x t : ℝ) (i : ℕ) : last k x t (i+1) = qn k x t i := rfl

theorem qn_succ (k x t : ℝ) (i : ℕ) :
    qn k x t (i+1) = phi k (qn k x t i)-last k x t i := rfl

theorem coeff_eq (k x t : ℝ) (i : ℕ) :
    coeff k x t i = potential k (qn k x t i) := by
  rw [coeff,slice,tape_lift]; rfl

theorem derivs (k x t : ℝ) (i : ℕ) :
    HasStrictDerivAt (fun z => qn k x z i) (speed (coeff k x t) i) t ∧
    HasStrictDerivAt (fun z => last k x z i) (old (coeff k x t) i) t := by
  induction i with
  | zero =>
    simpa only [qn_zero,last_zero,speed_zero,old_zero] using!
      And.intro (hasStrictDerivAt_id (𝕜 := ℝ) t) (hasStrictDerivAt_const t x)
  | succ i ih =>
    have hp : ContDiff ℝ 1 (phi k) := by unfold phi; fun_prop
    have ht := hp.contDiffAt.hasStrictDerivAt (hasDerivAt_phi k (qn k x t i)) one_ne_zero
    rw [speed_succ,coeff_eq]
    refine ⟨?_,ih.1⟩
    simpa only [qn_succ,Pi.sub_def,Function.comp_def] using! (ht.comp t ih.1).sub ih.2

theorem second (hk : 10000 ≤ K k) (x t : ℝ) :
    |potential k t-potential k x| ≤ 6.284 * M k * |t-x| := by
  have hh : 1550 ≤ K k := by linarith only [hk]
  exact (potential_lipschitz k x t (kick_pos hh).le).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [pi_lt_d4] : 2*π ≤ 6.284) (by change 0 ≤ M k; rw [M_eq]; linarith only [hk]))
      (abs_nonneg _))

theorem remainder (hk : 10000 ≤ K k) (x y : ℝ) :
    |phi k y-phi k x-potential k x*(y-x)| ≤ 3.142 * M k * |y-x|^2 := by
  let f (t : ℝ) := phi k (x+t*(y-x))-phi k x-potential k x*(t*(y-x))
  let g (t : ℝ) := (potential k (x+t*(y-x))-potential k x)*(y-x)
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have hm := (hasDerivAt_id' t).mul_const (y-x)
    have h := ((hasDerivAt_phi k _).comp t (hm.const_add x)).sub_const (phi k x)
    simpa only [f,g,sub_mul,one_mul,Function.comp_def] using! h.sub (hm.const_mul (potential k x))
  have hc : Continuous g := by unfold g potential; fun_prop
  have hf : (∫ t in (0:ℝ)..1, g t) = phi k y-phi k x-potential k x*(y-x) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f)
      (fun t _ => hd t) (hc.intervalIntegrable _ _)]
    simp [f]
  rw [← hf,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t => 6.284*M k*|y-x|^2*t)
    zero_le_one ?_ (by exact (continuous_const.mul continuous_id).intervalIntegrable _ _)).trans ?_
  · filter_upwards with t ht
    unfold g
    rw [Real.norm_eq_abs,abs_mul]
    apply (mul_le_mul_of_nonneg_right (second hk _ _) (abs_nonneg _)).trans
    rw [add_sub_cancel_left,abs_mul,abs_of_pos ht.1]
    apply le_of_eq; ring
  rw [intervalIntegral.integral_const_mul,integral_id]
  apply le_of_eq; ring

end StandardMapModerateThreshold.Zoom
