module

public import StandardMapModerateThreshold.Motion.Fundamental

/-!
# Real terminal levels and the common Wronskian identity
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy
open Complex (I)

variable (c b : ℕ → ℝ) (n : ℕ)

theorem product_change (r : ℂ) :
    F b n * prior c r n - P b n * wave c r n =
      1 + ∑ j ∈ range n, ((b j:ℂ) - c j)*F b j*wave c r j := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [F_succ,prior_succ,P_succ,wave_succ,sum_range_succ]
    linear_combination ih

theorem A_change :
    A b n / A c n = 1 + ∑ j ∈ range n, ((b j:ℂ)-c j)*F b j*wave c (ratio c n) j := by
  rw [← product_change, sub_eq_zero.mp (wave_end c n), prior_end,div_eq_mul_inv]
  unfold A
  ring

def line (c : ℕ → ℝ) (r : ℝ) (i : ℕ) := (F c i).im + r*(F c i).re
def lag (c : ℕ → ℝ) (r : ℝ) (i : ℕ) := (P c i).im + r*(P c i).re
def B (c : ℕ → ℝ) (t : ℝ) (n : ℕ) := (F c n).re + t*(P c n).re
def slope (c : ℕ → ℝ) (t : ℝ) (n : ℕ) :=
  -((F c n).im + t*(P c n).im) / B c t n

@[simp] theorem line_zero (r : ℝ) : line c r 0 = r := by simp [line]
@[simp] theorem lag_zero (r : ℝ) : lag c r 0 = 1 := by simp [lag]
@[simp] theorem lag_succ (r : ℝ) : lag c r (n+1) = line c r n := rfl

theorem line_succ (r : ℝ) : line c r (n+1) = c n * line c r n - lag c r n := by
  simp [line,lag,F_succ]
  ring

variable {c n} {t : ℝ}

theorem line_end (h : B c t n ≠ 0) :
    line c (slope c t n) n = -t * lag c (slope c t n) n := by
  have hl : slope c t n * B c t n = -((F c n).im+t*(P c n).im) := div_mul_cancel₀ _ h
  rw [B] at hl
  unfold line lag
  linear_combination hl

theorem lag_end (h : B c t n ≠ 0) : lag c (slope c t n) n = (B c t n)⁻¹ := by
  apply mul_right_cancel₀ h
  rw [inv_mul_cancel₀ h,B]
  have hl := line_end h
  unfold line lag at *
  linear_combination W c n + (P c n).re * hl

theorem real_change (c b : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    (F b n).re * lag c r n - (P b n).re * line c r n =
      1 + ∑ j ∈ range n, (b j - c j)*(F b j).re*line c r j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [F_succ,lag_succ,P_succ,line_succ,sum_range_succ]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    linear_combination ih

theorem B_change (h : B c t n ≠ 0) :
    B b t n / B c t n = 1 + ∑ j ∈ range n, (b j-c j)*(F b j).re*line c (slope c t n) j := by
  rw [← real_change,line_end h,lag_end h,div_eq_mul_inv]
  unfold B
  ring

def correct (u : ℂ) (s : ℝ) := (1 + u*I)*s - u

private theorem line_eq (w u : ℂ) (s : ℝ) :
    (1+u*I)*((w.im+s*w.re:ℝ):ℂ) = w.im + u*w + correct u s * w.re := by
  have hw : (w.re:ℂ)+w.im*I = w := w.re_add_im
  rw [Complex.ofReal_add,Complex.ofReal_mul,correct]
  linear_combination u * hw

theorem line_eq_wave (r : ℂ) (s : ℝ) (j : ℕ) :
    (1+r*I)*(line c s j:ℂ) = wave c r j + correct r s * (F c j).re := line_eq _ _ _

theorem lag_eq_prior (r : ℂ) (s : ℝ) (j : ℕ) :
    (1+r*I)*(lag c s j:ℂ) = prior c r j + correct r s * (P c j).re := line_eq _ _ _

theorem correct_end (h : B c t n ≠ 0) :
    correct (ratio c n) (slope c t n) * (B c t n:ℂ) =
      -(I+t)*(A c n)⁻¹ := by
  have h₁ := line_eq_wave (c := c) (ratio c n) (slope c t n) n
  have h₂ := lag_eq_prior (c := c) (ratio c n) (slope c t n) n
  rw [line_end h,Complex.ofReal_mul,Complex.ofReal_neg,sub_eq_zero.mp (wave_end c n),prior_end] at h₁
  rw [prior_end] at h₂
  rw [B,Complex.ofReal_add,Complex.ofReal_mul]
  linear_combination -h₁ - (t:ℂ)*h₂

theorem A_re (c : ℕ → ℝ) (n : ℕ) :
    (1+ratio c n*I)*A c n = (F c n).re - I*(P c n).re := by
  have hr : ratio c n * A c n = -((F c n).im-I*(P c n).im) := div_mul_cancel₀ _ (A_ne c n)
  rw [add_mul,one_mul,mul_right_comm,hr,A]
  linear_combination - (Complex.re_add_im (F c n)) + I * (Complex.re_add_im (P c n))

def column (c : ℕ → ℝ) (n : ℕ) : ℂ := ⟨(F c n).re,(P c n).re⟩

theorem column_norm (c : ℕ → ℝ) (n : ℕ) :
    ‖column c n‖ = ‖1+ratio c n*I‖ * ‖A c n‖ := by
  rw [← norm_mul,A_re]
  have he : ((F c n).re:ℂ) - I*(P c n).re = (starRingEnd ℂ) (column c n) := by
    apply Complex.ext <;> simp [column]
  rw [he,Complex.norm_conj]

end StandardMapModerateThreshold.Motion
