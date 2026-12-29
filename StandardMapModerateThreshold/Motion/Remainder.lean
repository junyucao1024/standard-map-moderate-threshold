module

public import OAI.Dynamics.StandardMap.NonlinearDirichlet

/-!
# Nonlinear row errors with uniform constants
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy

def rem (k x d : ℝ) := phi k (x+d)-phi k x - potential k x*d

variable {k x y C : ℝ} {f g : ℝ → ℝ}

private theorem second_value (h : ∀ z, HasDerivAt f (g z) z) (h₀ : f 0 = 0)
    (hy : y ≠ 0) : ∃ z : ℝ, z ≠ 0 ∧ y^2 * g z = f y * (2*z) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (h z).continuousAt
  have hd (a b : ℝ) (hab : a < b) := exists_ratio_hasDerivAt_eq_ratio_slope f g hab
    hc.continuousOn (fun z _ => h z) (fun z => z^2) (fun z => 2*z)
      (by fun_prop) (by intro z _; simpa using! (hasDerivAt_id' z).pow 2)
  rcases lt_or_gt_of_ne hy with hy|hy
  · obtain ⟨z,hz,he⟩ := hd y 0 hy
    exact ⟨z,hz.2.ne,by simpa [h₀] using he⟩
  obtain ⟨z,hz,he⟩ := hd 0 y hy
  exact ⟨z,hz.1.ne',by simpa [h₀] using he⟩

theorem quadratic (h : ∀ z, HasDerivAt f (g z) z) (h₀ : f 0 = 0)
    (hg : ∀ z, |g z| ≤ 2*C*|z|) (y : ℝ) : |f y| ≤ C*|y|^2 := by
  by_cases hy : y = 0
  · simp [hy,h₀]
  obtain ⟨z,hz,he⟩ := second_value h h₀ hy
  have ha := congrArg abs he
  rw [abs_mul,abs_pow,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at ha
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hz)
  linarith only [ha,mul_le_mul_of_nonneg_left (hg z) (sq_nonneg |y|)]

theorem rem_deriv (k x z : ℝ) :
    HasDerivAt (rem k x) (potential k (x+z)-potential k x) z := by
  have h := ((hasDerivAt_phi k _).comp z ((hasDerivAt_id' z).const_add x)).sub_const (phi k x)
  simpa using! h.sub ((hasDerivAt_id' z).const_mul (potential k x))

theorem rem_bound (hk : 0 ≤ k) (x d : ℝ) :
    |rem k x d| ≤ (3.142 * growthBase k)*|d|^2 := by
  apply quadratic (rem_deriv _ _) (by simp [rem])
  intro z
  refine (potential_lipschitz k x _ hk).trans ?_
  rw [add_sub_cancel_left,← mul_assoc 2]
  have hp : 0 ≤ growthBase k := by linarith only [growthBase_ge_four k hk]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [pi_lt_d4]) hp) (abs_nonneg _)

theorem step_bound (hk : 0 ≤ k) (x d : ℝ) :
    |potential k (x+d)-potential k x| ≤ 6.284 * growthBase k * |d| := by
  refine (potential_lipschitz k x _ hk).trans ?_
  rw [add_sub_cancel_left]
  have hp : 0 ≤ growthBase k := by linarith only [growthBase_ge_four k hk]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [pi_lt_d4]) hp) (abs_nonneg _)

theorem second_constant (hk : 0 ≤ k) :
    (2*π)^2*k ≤ 6.284 * growthBase k := by
  have hs : 2*π*k ≤ growthBase k := by unfold growthBase; linarith
  rw [sq,mul_assoc]
  exact mul_le_mul (by linarith only [pi_lt_d4]) hs (by positivity) (by norm_num)

theorem second_bound (hk : 0 ≤ k) (x : ℝ) : |phiSecond k x| ≤ 6.284 * growthBase k := by
  rw [phiSecond,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_nonneg hk]
  exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans (second_constant hk)

def deltaV (k x d : ℝ) := potential k (x+d) - potential k x - phiSecond k x*d

theorem potential_error (hk : 0 ≤ k) (x d : ℝ) :
    |deltaV k x d| ≤ 20 * growthBase k * |d|^2 := by
  have hd (z : ℝ) : HasDerivAt (deltaV k x) (phiSecond k (x+z)-phiSecond k x) z := by
    have h := ((hasDerivAt_potential k _).comp z ((hasDerivAt_id' z).const_add x)).sub_const
      (potential k x)
    simpa using! h.sub ((hasDerivAt_id' z).const_mul (phiSecond k x))
  apply quadratic hd (by simp [deltaV])
  intro z
  rw [phiSecond,phiSecond,← mul_sub,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg hk]
  refine (mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le _ _) (by positivity)).trans ?_
  rw [← mul_sub,add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < 2*π),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hp : 0 ≤ growthBase k := by linarith only [growthBase_ge_four k hk]
  linarith only [mul_le_mul (second_constant hk) (show 2*π ≤ 6.284 by linarith only [pi_lt_d4])
    (by positivity) (by positivity),hp]

theorem rem_cubic (hk : 0 ≤ k) (x d : ℝ) :
    |rem k x d - phiSecond k x*d^2/2| ≤ 20 * growthBase k * |d|^3 := by
  let f := fun z => rem k x z - phiSecond k x*z^2/2
  have hd (z : ℝ) : HasDerivAt f (deltaV k x z) z := by
    have h := (rem_deriv k x z).sub
      ((((hasDerivAt_id' z).pow 2).const_mul (phiSecond k x)).div_const 2)
    convert h using 1
    simp [deltaV]
    ring
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := deltaV k x) (s := Set.uIcc 0 d) (C := 20*growthBase k*|d|^2)
    (fun z _ => (hd z).hasDerivWithinAt)
    (by
      intro z hz
      have h₁ := abs_sub_left_of_mem_uIcc _ _ _ hz
      rw [sub_zero,sub_zero] at h₁
      have hp : 0 ≤ growthBase k := by linarith only [growthBase_ge_four k hk]
      rw [Real.norm_eq_abs]
      exact (potential_error hk _ _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) h₁ _) (by positivity)))
    (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [show f 0 = 0 by simp [f,rem],sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_assoc,← pow_succ] at he
  exact he

end StandardMapModerateThreshold.Motion
