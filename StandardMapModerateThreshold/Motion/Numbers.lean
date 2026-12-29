module

public import StandardMapModerateThreshold.Motion.Fundamental

/-!
# Integer certificates for logarithmic weights
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy

def pw (L x : ℝ) := exp (L*x)

structure Regime (L : ℝ) : Prop where
  size : 10000 ≤ exp L
  base : 9.21 < L

variable {L x y : ℝ}

@[simp] theorem pw_zero (L : ℝ) : pw L 0 = 1 := by simp [pw]
@[simp] theorem pw_one (L : ℝ) : pw L 1 = exp L := by simp [pw]
theorem pw_pos (L x : ℝ) : 0 < pw L x := exp_pos _
theorem pw_add (L x y : ℝ) : pw L (x+y) = pw L x * pw L y := by rw [pw,mul_add,exp_add]; rfl
theorem pw_sub (L x y : ℝ) : pw L (x-y) = pw L x / pw L y := by rw [pw,mul_sub,exp_sub]; rfl
theorem pw_neg (L x : ℝ) : pw L (-x) = (pw L x)⁻¹ := by rw [pw,mul_neg,exp_neg]; rfl
theorem pw_nat (L x : ℝ) (n : ℕ) : pw L (n*x) = pw L x ^ n := by
  rw [pw,mul_left_comm,exp_natCast_mul]; rfl
theorem pw_sq (L x : ℝ) : pw L x ^ 2 = pw L (2*x) := by rw [sq,← pw_add,two_mul]

theorem Regime.pos (h : Regime L) : 0 < L := by linarith only [h.base]

theorem Regime.mono (h : Regime L) : Monotone (pw L) :=
  fun _ _ hxy => exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy h.pos.le)

theorem Regime.iff (h : Regime L) : pw L x ≤ pw L y ↔ x ≤ y :=
  exp_le_exp.trans (mul_le_mul_iff_right₀ h.pos)

theorem Regime.pow_cert (h : Regime L) (m n a b : ℕ) (hn : 0 < n) (hb : 0 < b)
    (he : b^n ≤ a^n * 10000^m) (hx : x*n ≤ -(m:ℝ)) (hy : (a:ℝ)/b ≤ y) : pw L x ≤ y := by
  have h₁ : (b:ℝ)^n ≤ (a:ℝ)^n * 10000^m := by exact_mod_cast he
  have h₂ : (b:ℝ)^n ≤ (a:ℝ)^n * exp L ^ m :=
    h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h.size _) (by positivity))
  apply le_trans _ hy
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [← pw_nat,mul_comm (n:ℝ),div_pow]
  apply (h.mono hx).trans
  rw [pw_neg,show pw L (m:ℝ) = exp L ^ m by rw [pw,mul_comm,exp_natCast_mul],
    inv_le_iff_one_le_mul₀' (by positivity),mul_comm,div_mul_eq_mul_div,one_le_div (by positivity)]
  exact h₂

theorem geometric (n : ℕ) {a q : ℝ} (ha : pw L (-a) ≤ q)
    (hq : q < 1) :
    ∑ j ∈ range n, pw L (-a*j) ≤ 1 / (1-q) := by
  have hs (j : ℕ) : pw L (-a*j) = pw L (-a) ^ j := by rw [mul_comm,pw_nat]
  simp_rw [hs]
  apply le_trans (sum_le_sum fun j _ => pow_le_pow_left₀ (pw_pos _ _).le ha j)
  have hh := geom_sum_mul q n
  rw [le_div_iff₀ (by linarith only [hq] : 0 < 1-q)]
  have hp := pow_nonneg ((pw_pos _ _).le.trans ha) n
  linarith only [hh,hp]

end StandardMapModerateThreshold.Motion

/-!
## Scalar bounds checked by integer powers
-/

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy

variable {L : ℝ} (h : Regime L)
include h

theorem Regime.head0 : pw L (-0.2705) ≤ 0.0831 :=
  h.pow_cert 541 2000 831 10000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Regime.headRate : pw L (-0.4455) ≤ 0.0167 :=
  h.pow_cert 891 2000 167 10000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Regime.mixed0 : pw L (-0.67075) ≤ 0.0021 :=
  h.pow_cert 2683 4000 21 10000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Regime.mixedRate : pw L (-0.25575) ≤ 0.096 :=
  h.pow_cert 1023 4000 12 125 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Regime.middle0 : pw L (-1.071) ≤ 0.000053 :=
  h.pow_cert 1071 1000 53 1000000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Regime.middleRate : pw L (-0.066) ≤ 0.546 :=
  h.pow_cert 33 500 273 500 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Regime.last0 : pw L (-3.83325) ≤ 0.000000000000001 :=
  h.pow_cert 15333 4000 1 1000000000000000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Regime.lastRate : pw L (-0.00825) ≤ 0.93 :=
  h.pow_cert 33 4000 93 100 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Regime.hStart : pw L (-0.63525) ≤ 0.002889 :=
  h.pow_cert 2541 4000 2889 1000000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Regime.hMid : pw L (-1.0355) ≤ 0.000073 :=
  h.pow_cert 2071 2000 73 1000000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Regime.hEnd : pw L (-2.416625) ≤ 0.000000001 :=
  h.pow_cert 19333 8000 1 1000000000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Regime.early : pw L (-1.2705) ≤ 0.00001 :=
  h.pow_cert 2541 2000 1 100000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Regime.late : pw L (-0.004125) ≤ 0.964 :=
  h.pow_cert 33 8000 241 250 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Regime.gap : pw L (-0.005) ≤ 0.96 :=
  h.pow_cert 1 200 24 25 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Regime.margin : pw L (-0.9) ≤ 0.000255 :=
  h.pow_cert 9 10 51 200000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Regime.prior : pw L (-0.5) ≤ 0.01 :=
  h.pow_cert 1 2 1 100 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Regime.endRate : pw L (-0.99) ≤ 0.00012 :=
  h.pow_cert 99 100 3 25000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Regime.contraction : pw L (-0.416625) ≤ 0.022 :=
  h.pow_cert 3333 8000 11 500 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Regime.earlyDiff : pw L (-3) ≤ 0.000000000001 :=
  h.pow_cert 3 1 1 1000000000000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

end StandardMapModerateThreshold.Motion
