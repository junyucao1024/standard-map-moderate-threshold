module

public import StandardMapModerateThreshold.Determinant.Ends

/-!
# The two fundamental rows and complex terminal values
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy
open Complex (I)

def T (c : ℕ → ℝ) (n : ℕ) := transferProduct (fun j => c (j-1)) n

def F (c : ℕ → ℝ) (n : ℕ) := Det.first (T c n)
def P (c : ℕ → ℝ) (n : ℕ) := Det.second (T c n)
def A (c : ℕ → ℝ) (n : ℕ) := F c n - I * P c n

variable (c : ℕ → ℝ) (n : ℕ)

theorem area : PlaneAreaPreserving (T c n) := transferProduct_area _ n

theorem norm_one : 1 ≤ ‖T c n‖ := (area c n).singular_pair.choose_spec.2.2.2.2

theorem positive : 0 < ‖T c n‖ := zero_lt_one.trans_le (norm_one _ _)

theorem A_norm : ‖A c n‖ = ‖T c n‖ + ‖T c n‖⁻¹ := Det.ends_norm (area c n)

theorem below_A : ‖T c n‖ ≤ ‖A c n‖ := by
  rw [A_norm]
  exact le_add_of_nonneg_right (by positivity)

theorem A_pos : 0 < ‖A c n‖ := (positive _ _).trans_le (below_A _ _)

theorem A_ne : A c n ≠ 0 := norm_pos_iff.mp (A_pos c n)

@[simp] theorem F_zero : F c 0 = 1 := rfl
@[simp] theorem P_zero : P c 0 = I := rfl
@[simp] theorem P_succ : P c (n+1) = F c n := rfl

theorem F_succ : F c (n+1) = (c n:ℂ)*F c n - P c n := Det.first_step _ _

theorem W : (F c n).re*(P c n).im - (F c n).im*(P c n).re = 1 := by
  have ht := area c n 1 I
  rw [show wedge 1 I = 1 by simp [wedge]] at ht
  change (F c n).re*(P c n).im - (P c n).re*(F c n).im = 1 at ht
  rwa [mul_comm (P c n).re] at ht

theorem split (B : ℂ →L[ℝ] ℂ) (z : ℂ) :
    B z = z.re • B 1 + z.im • B I := by
  rw [← map_smul,← map_smul,← map_add,Complex.real_smul,Complex.real_smul,mul_one,
    Complex.re_add_im]

theorem first_norm (B : ℂ →L[ℝ] ℂ) : ‖Det.first B‖ ≤ ‖B‖ := by
  rcases (norm_nonneg (Det.first B)).eq_or_lt with h|h
  · exact h.symm.le.trans (norm_nonneg _)
  apply le_of_mul_le_mul_right _ h
  apply le_trans _ ((Complex.abs_re_le_norm (B (Det.first B))).trans (B.le_opNorm _))
  apply le_trans _ (le_abs_self _)
  rw [← sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,split]
  simp [Det.first]

theorem second_norm (B : ℂ →L[ℝ] ℂ) : ‖Det.second B‖ ≤ ‖B‖ := by
  rcases (norm_nonneg (Det.second B)).eq_or_lt with h|h
  · exact h.symm.le.trans (norm_nonneg _)
  apply le_of_mul_le_mul_right _ h
  apply le_trans _ ((Complex.abs_im_le_norm (B (Det.second B))).trans (B.le_opNorm _))
  apply le_trans _ (le_abs_self _)
  rw [← sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,split]
  simp [Det.second]

theorem F_le : ‖F c n‖ ≤ ‖T c n‖ := first_norm _
theorem F_le_next : ‖F c n‖ ≤ ‖T c (n+1)‖ := second_norm (T c (n+1))

def ratio (c : ℕ → ℝ) (n : ℕ) :=
  -((F c n).im - I*(P c n).im)/A c n

def wave (c : ℕ → ℝ) (r : ℂ) (i : ℕ) := ↑(F c i).im + r * F c i
def prior (c : ℕ → ℝ) (r : ℂ) (i : ℕ) := ↑(P c i).im + r * P c i

@[simp] theorem wave_zero (r : ℂ) : wave c r 0 = r := by simp [wave]
@[simp] theorem prior_zero (r : ℂ) : prior c r 0 = 1 + r*I := by simp [prior]
@[simp] theorem prior_succ (r : ℂ) : prior c r (n+1) = wave c r n := rfl

theorem wave_succ (r : ℂ) : wave c r (n+1) = (c n:ℂ)*wave c r n-prior c r n := by
  simp [wave,prior,F_succ]
  ring

theorem wave_end : wave c (ratio c n) n - I*prior c (ratio c n) n = 0 := by
  rw [wave,prior]
  have hh : ratio c n * (F c n - I*P c n) = -((F c n).im - I*(P c n).im) :=
    div_mul_cancel₀ _ (A_ne c n)
  linear_combination hh

theorem wronskian (r : ℂ) : F c n * prior c r n - P c n * wave c r n = 1 := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [F_succ,prior_succ,P_succ,wave_succ]
    linear_combination ih

theorem prior_end : prior c (ratio c n) n = (A c n)⁻¹ := by
  apply mul_right_cancel₀ (A_ne c n)
  rw [inv_mul_cancel₀ (A_ne c n)]
  rw [A]
  linear_combination (wronskian c n (ratio c n)) + P c n * (wave_end c n)

theorem change_ratio (r : ℂ) :
    wave c r n - I*prior c r n = (r-ratio c n)*A c n := by
  have he := wave_end c n
  rw [wave,prior] at he
  rw [wave,prior,A]
  linear_combination he

theorem ratio_step :
    (ratio c n - ratio c (n+1)) * A c (n+1) = I*(c n:ℂ)*(A c n)⁻¹ := by
  rw [← change_ratio,wave_succ,prior_succ,sub_eq_zero.mp (wave_end c n),prior_end]
  have hi : I^2 = -1 := Complex.I_sq
  linear_combination -((A c n)⁻¹ * hi)

theorem ratio_step_norm :
    ‖ratio c n - ratio c (n+1)‖ = |c n| / (‖A c n‖ * ‖A c (n+1)‖) := by
  rw [div_mul_eq_div_div,eq_div_iff (A_pos c _).ne',← norm_mul,ratio_step,
    norm_mul,norm_mul,norm_inv,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,div_eq_mul_inv]

end StandardMapModerateThreshold.Motion
