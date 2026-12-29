module

public import StandardMapModerateThreshold.Motion.Waves
public import StandardMapModerateThreshold.Motion.Terminal

/-!
# Selection of a real terminal boundary condition
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy
open Complex (I)

variable {L s t : ℝ} {c w : ℕ → ℝ} {n p : ℕ}

structure Retained (c : ℕ → ℝ) (t : ℝ) (n : ℕ) : Prop where
  unit : |t| ≤ 1
  lower : 0.00099 * ‖A c n‖ ≤ |B c t n|

theorem Retained.ne (h : Retained c t n) : B c t n ≠ 0 :=
  abs_pos.mp ((mul_pos (by norm_num) (A_pos _ _)).trans_le h.lower)

theorem Growth.small (h : Growth L c w n) : 0.997 ≤ ‖1+ratio c n*I‖ := by
  have he := norm_sub_norm_le (1:ℂ) (1+ratio c n*I)
  rw [show ‖(1:ℂ)‖ = 1 by simp,← sub_sub,sub_self,zero_sub,norm_neg,norm_mul,Complex.norm_I,mul_one] at he
  linarith only [he,h.ratio_small (by have := h.long; omega) (le_refl n)]

theorem Growth.column (h : Growth L c w n) :
    0.997 * ‖A c n‖ ≤ |(F c n).re| + |(P c n).re| := by
  have h₁ := Complex.norm_le_abs_re_add_abs_im (Motion.column c n)
  rw [column_norm] at h₁
  exact (mul_le_mul_of_nonneg_right h.small (norm_nonneg _)).trans h₁

theorem Growth.unique_rejection (h : Growth L c w n)
    (hs : |s| ≤ 1) (hs' : ¬ Retained c s n)
    (ht : |t| ≤ 1) (ht' : ¬ Retained c t n) : |s-t| < 0.004 := by
  have h₁ : |B c s n| < 0.00099 * ‖A c n‖ := lt_of_not_ge fun h₁ => hs' ⟨hs,h₁⟩
  have h₂ : |B c t n| < 0.00099 * ‖A c n‖ := lt_of_not_ge fun h₂ => ht' ⟨ht,h₂⟩
  have h₃ : |(F c n).re| ≤ |B c s n| + |(P c n).re| := by
    have he := abs_sub (B c s n) (s*(P c n).re)
    rw [abs_mul] at he
    unfold B at he ⊢
    rw [add_sub_cancel_right] at he
    exact he.trans (add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) hs) _)
  have h₄ : |s-t| * |(P c n).re| ≤ |B c s n| + |B c t n| := by
    rw [← abs_mul,show (s-t)*(P c n).re = B c s n - B c t n by unfold B; ring]
    exact abs_sub _ _
  by_contra! hf
  linarith only [h₁,h₂,h₃,h₄,h.column,mul_le_mul_of_nonneg_right hf (abs_nonneg (P c n).re),
    A_pos c n]

theorem Retained.correct (h : Retained c t n) :
    ‖Motion.correct (ratio c n) (slope c t n)‖ ≤ 3000*(‖A c n‖⁻¹)^2 := by
  have ha := A_pos c n
  have h₁ := congrArg norm (correct_end h.ne)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_neg,norm_inv] at h₁
  have h₂ := norm_add_le I (t:ℂ)
  rw [Complex.norm_I,Complex.norm_real,Real.norm_eq_abs] at h₂
  apply le_of_mul_le_mul_right _ (mul_pos (by norm_num : (0:ℝ) < 0.00099) ha)
  refine (mul_le_mul_of_nonneg_left h.lower (norm_nonneg _)).trans ?_
  rw [h₁,show 3000*(‖A c n‖⁻¹)^2*(0.00099*‖A c n‖) =
    (3000*0.00099)*‖A c n‖⁻¹ by
      generalize ‖A c n‖ = x at ha ⊢
      field_simp]
  exact mul_le_mul_of_nonneg_right (by linarith only [h₂,h.unit]) (by positivity)

theorem Growth.line_bound (h : Growth L c w n) (ht : Retained c t n) (hp : p < n) :
    |line c (slope c t n) p| ≤ width L w p := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 0.997 by norm_num)
  refine (mul_le_mul_of_nonneg_right h.small (abs_nonneg _)).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,line_eq_wave]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add_right (mul_le_mul ht.correct (Complex.abs_re_le_norm _) (abs_nonneg _)
    (by positivity)) _).trans ?_
  rw [mul_assoc,mul_comm ((‖A c n‖⁻¹)^2)]
  refine (h.cost hp (by have := h.long; omega) le_rfl).trans ?_
  unfold width
  linarith only [core_pos L (acc w (p+1))]

end StandardMapModerateThreshold.Motion

/-!
## An inverse with one real terminal condition
-/

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy

def kernel (c : ℕ → ℝ) (r : ℝ) (i j : ℕ) :=
  if i ≤ j then (F c i).re * line c r j else (F c j).re * line c r i

def behind (c : ℕ → ℝ) (r : ℝ) (i j : ℕ) :=
  if i ≤ j then (P c i).re * line c r j else (F c j).re * lag c r i

variable {c w d : ℕ → ℝ} {L r t s : ℝ} {n i j : ℕ}

@[simp] theorem kernel_zero (c : ℕ → ℝ) (r : ℝ) (j : ℕ) :
    kernel c r 0 j = line c r j := by simp [kernel]

@[simp] theorem behind_zero (c : ℕ → ℝ) (r : ℝ) (j : ℕ) :
    behind c r 0 j = 0 := by simp [behind]

theorem behind_succ (c : ℕ → ℝ) (r : ℝ) (i j : ℕ) :
    behind c r (i+1) j = kernel c r i j := by
  unfold behind kernel
  rw [P_succ,lag_succ]
  rcases lt_trichotomy i j with h|rfl|h
  · rw [ite_eq_left (show i+1 ≤ j from h),ite_eq_left h.le]
  · simp
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem wronskian_re (c : ℕ → ℝ) (r : ℝ) (i : ℕ) :
    (F c i).re * lag c r i - (P c i).re * line c r i = 1 := by
  unfold line lag
  linear_combination W c i

theorem kernel_step (c : ℕ → ℝ) (r : ℝ) (i j : ℕ) :
    kernel c r (i+1) j = c i*kernel c r i j - behind c r i j - (if i=j then 1 else 0) := by
  unfold kernel behind
  rcases lt_trichotomy i j with h|rfl|h
  · rw [ite_eq_left (show i+1 ≤ j from h),ite_eq_left h.le,ite_eq_left h.le,ite_eq_right h.ne,F_succ]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  · rw [ite_eq_right (by omega),ite_eq_left le_rfl,ite_eq_left le_rfl,ite_eq_left rfl,line_succ]
    linear_combination -(wronskian_re c r i)
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right h.not_ge,ite_eq_right h.ne',line_succ]
  ring

theorem Growth.kernel_bound (h : Growth L c w n) (ht : Retained c t n) (hi : i < n)
    (hj : j < n) :
    |kernel c (slope c t n) i j| ≤ width L w i * pw L (acc w j) := by
  have hf (p : ℕ) : |(F c p).re| ≤ pw L (acc w p) :=
    (Complex.abs_re_le_norm _).trans ((F_le _ _).trans (h.bound _))
  unfold kernel
  split_ifs with hij
  · rw [abs_mul,mul_comm]
    exact mul_le_mul ((h.line_bound ht hj).trans (h.decreasing h.toWeights hij))
      ((hf i).trans (h.mono (h.increasing hij))) (abs_nonneg _) (width_pos _ _ _).le
  rw [abs_mul,mul_comm]
  exact mul_le_mul (h.line_bound ht hi) (hf j) (abs_nonneg _) (width_pos _ _ _).le

def response (c : ℕ → ℝ) (r : ℝ) (n : ℕ) (s : ℝ) (d : ℕ → ℝ) (i : ℕ) :=
  line c r i * s - ∑ j ∈ range n, kernel c r i j * d j

def prev (c : ℕ → ℝ) (r : ℝ) (n : ℕ) (s : ℝ) (d : ℕ → ℝ) (i : ℕ) :=
  lag c r i * s - ∑ j ∈ range n, behind c r i j * d j

@[simp] theorem prev_zero (c d : ℕ → ℝ) (r s : ℝ) (n : ℕ) : prev c r n s d 0 = s := by
  simp [prev]

theorem prev_succ (c d : ℕ → ℝ) (r s : ℝ) (i n : ℕ) :
    prev c r n s d (i+1) = response c r n s d i := by
  simp only [prev,lag_succ,behind_succ,response]

theorem response_step (c d : ℕ → ℝ) (r s : ℝ) (hi : i < n) :
    response c r n s d (i+1) =
      c i * response c r n s d i - prev c r n s d i + d i := by
  have he (j : ℕ) : kernel c r (i+1) j * d j =
      c i * (kernel c r i j * d j) - behind c r i j * d j - (if i=j then d j else 0) := by
    rw [kernel_step,sub_mul,sub_mul,mul_assoc,ite_mul,one_mul,zero_mul]
  unfold response prev
  simp only [line_succ,he,sum_sub_distrib,← mul_sum,sum_ite_eq,ite_eq_left (mem_range.mpr hi)]
  ring

theorem response_end (ht : Retained c t n) (s : ℝ) (d : ℕ → ℝ) :
    response c (slope c t n) n s d n = -t*prev c (slope c t n) n s d n := by
  have he : ∑ j ∈ range n, kernel c (slope c t n) n j * d j =
      -t * ∑ j ∈ range n, behind c (slope c t n) n j * d j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := (mem_range.mp hj).not_ge
    rw [kernel,behind,ite_eq_right hj',ite_eq_right hj',line_end ht.ne]
    ring
  rw [response,prev,he,line_end ht.ne]
  ring

end StandardMapModerateThreshold.Motion
