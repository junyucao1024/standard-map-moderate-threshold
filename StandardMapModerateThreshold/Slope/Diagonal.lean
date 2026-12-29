module

public import StandardMapModerateThreshold.Slope.Tangent

/-!
# A varying weighted norm for the backward recurrence
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Slope

open Real MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x : ℝ}
variable {i n : ℕ} {r L : ℤ}

open Motion Glide Finset
open Decay (point_pos Final)

variable {L r x : ℝ} {c : ℕ → ℝ}

def cushion (L x : ℝ) := max (exp (-L)) (max (exp (-L)) |x|)⁻¹

def pad (L : ℝ) (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => exp (-L)
  | i+1 => cushion L (c i)

theorem pad_min (L : ℝ) (c : ℕ → ℝ) (i : ℕ) : exp (-L) ≤ pad L c i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact le_max_left _ _

theorem pad_pos (L : ℝ) (c : ℕ → ℝ) (i : ℕ) : 0 < pad L c i :=
  (exp_pos _).trans_le (pad_min ..)

theorem pad_max (h : 0 < L) (c : ℕ → ℝ) (i : ℕ) : pad L c i ≤ exp L := by
  have ht : exp (-L) ≤ exp L := exp_le_exp.mpr (by linarith only [h])
  cases i with
  | zero => exact ht
  | succ i =>
    refine max_le ht ?_
    have hv := one_div_le_one_div_of_le (exp_pos (-L)) (le_max_left _ |c i|)
    simpa only [one_div,← exp_neg,neg_neg] using hv

theorem pad_step (L : ℝ) (c : ℕ → ℝ) (i : ℕ) :
    1 ≤ (|c i|+pad L c i)*pad L c (i+1) := by
  have hh : max (exp (-L)) |c i| ≤ |c i|+pad L c i :=
    max_le ((pad_min ..).trans (le_add_of_nonneg_left (abs_nonneg _)))
      (le_add_of_nonneg_right (pad_pos ..).le)
  have hn : 0 < max (exp (-L)) |c i| := (exp_pos _).trans_le (le_max_left ..)
  apply le_trans (mul_inv_cancel₀ hn.ne').ge
  exact mul_le_mul hh (le_max_right ..) (by positivity) (hn.trans_le hh).le

def gauge (L : ℝ) (c : ℕ → ℝ) (r : ℝ) (i : ℕ) :=
  |lag c r i| + pad L c i * |line c r i|

theorem gauge_pos (L : ℝ) (c : ℕ → ℝ) (r : ℝ) (i : ℕ) : 0 < gauge L c r i := by
  rcases eq_or_ne (line c r i) 0 with h|h
  · have hy : lag c r i ≠ 0 := by
      intro hv
      exact (norm_pos_iff.mp (point_pos c r i)) (Complex.ext h hv)
    simp only [gauge,h,abs_zero,mul_zero,add_zero,abs_pos.mpr hy]
  exact add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos (pad_pos ..) (abs_pos.mpr h))

theorem contract (L : ℝ) (c : ℕ → ℝ) (r : ℝ) (i : ℕ) :
    gauge L c r i ≤ (|c i|+pad L c i)*gauge L c r (i+1) := by
  have hx : lag c r i = c i * line c r i - line c r (i+1) := by
    rw [line_succ,sub_sub_cancel]
  have hv := abs_sub (c i*line c r i) (line c r (i+1))
  rw [← hx,abs_mul] at hv
  rw [gauge,gauge,lag_succ]
  linarith only [hv,mul_le_mul_of_nonneg_right (pad_step L c i) (abs_nonneg (line c r (i+1)))]

def tariff (L : ℝ) (c : ℕ → ℝ) (i : ℕ) := log (|c i| + 2*pad L c i) / L
def gaugeLog (L : ℝ) (c : ℕ → ℝ) (r : ℝ) (i : ℕ) := log (gauge L c r i) / L

def due (L : ℝ) (c : ℕ → ℝ) (r : ℝ) (i : ℕ) :=
  tariff L c i + (gaugeLog L c r (i+1) - gaugeLog L c r i)

theorem due_nn (h : Base L) (c : ℕ → ℝ) (r : ℝ) (i : ℕ) : 0 ≤ due L c r i := by
  have hp : 0 < 2*pad L c i := mul_pos (by norm_num) (pad_pos ..)
  have hv := (contract L c r i).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_mul_of_one_le_left (pad_pos ..).le
      (by norm_num : (1:ℝ) ≤ 2))) (gauge_pos ..).le)
  have ht := log_le_log (gauge_pos ..) hv
  rw [log_mul (add_pos_of_nonneg_of_pos (abs_nonneg _) hp).ne'
    (gauge_pos ..).ne'] at ht
  rw [due,tariff,gaugeLog,gaugeLog,← sub_div,← add_div]
  exact div_nonneg (by linarith only [ht]) h.pos.le

theorem gauge_start (h : Base L) (c : ℕ → ℝ) (r : ℝ) : 0 ≤ gaugeLog L c r 0 := by
  unfold gaugeLog
  apply div_nonneg _ h.pos.le
  apply log_nonneg
  rw [gauge,lag_zero,abs_one]
  exact le_add_of_nonneg_right (mul_nonneg (pad_pos ..).le (abs_nonneg _))

theorem due_sum {E : ℝ} (h : Base L) (he : 0 < E) (hf : Final c r n E) :
    ∑ i ∈ range n, due L c r i ≤ acc (tariff L c) n + 1 - (-log E/L) + 0.095 := by
  have hb : gauge L c r n ≤ 2 * exp L * E := by
    have hh := mul_le_mul (pad_max h.pos c n) hf.1 (abs_nonneg _) (exp_pos _).le
    have hi := le_mul_of_one_le_left he.le (one_le_exp h.pos.le)
    rw [gauge]
    linarith only [hf.2,hh,hi]
  have ht := log_le_log (gauge_pos ..) hb
  rw [log_mul (by positivity) he.ne',log_mul (by norm_num) (exp_pos L).ne',log_exp] at ht
  have hu := div_le_div_of_nonneg_right ht h.pos.le
  rw [add_div,add_div,div_self h.pos.ne'] at hu
  have hs : gaugeLog L c r n ≤ log 2/L + 1 + log E/L := hu
  unfold due
  rw [sum_add_distrib,sum_range_sub,neg_div]
  unfold acc
  linarith only [gauge_start h c r,hs,log_two h]

end StandardMapModerateThreshold.Slope
