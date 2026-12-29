module

public import StandardMapModerateThreshold.Match.Entry

/-!
# Weights for backward propagation and complex neighborhoods
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y : ℝ} {i j m l : ℕ}

def prod (k x y : ℝ) (m i : ℕ) := pw (base k) (row k x y m i)
def radiusFactor (k x y : ℝ) (m i : ℕ) := pw (base k) (0.12 * row k x y m i)

variable (hk : 10000 ≤ K k)
include hk

theorem size_min : 10000 ≤ M k := by rw [M_eq]; linarith only [hk]
theorem sizeP : 0 < M k := lt_of_lt_of_le (by norm_num) (size_min hk)

theorem row_nn (x y : ℝ) (hi : i < m) : 0 ≤ row k x y m i :=
  sub_nonneg.mpr ((row_weights hk x y).increasing hi)

theorem radius_ge (x y : ℝ) (hi : i < m) : 1 ≤ radiusFactor k x y m i := by
  rw [← pw_zero (base k)]
  exact (regime hk).mono (mul_nonneg (by norm_num) (row_nn hk x y hi))

theorem radius_mono (x y : ℝ) (m : ℕ) : Antitone (radiusFactor k x y m) := by
  intro i j hij
  exact (regime hk).mono (mul_le_mul_of_nonneg_left
    (sub_le_sub_left ((row_weights hk x y).increasing (Nat.succ_le_succ hij)) _) (by norm_num))

theorem prod_step (x y : ℝ) (m i : ℕ) :
    prod k x y m i = wall k x y (i+1) * prod k x y m (i+1) := by
  rw [prod,prod,← wall_eq hk,← pw_add,Match.row,Match.row,acc_succ _ (i+1)]
  congr 1
  ring

theorem amp_pos (x y : ℝ) (m i : ℕ) : 0 < amp k x y m i :=
  mul_pos (div_pos (by norm_num) (sizeP hk)) (pw_pos _ _)

theorem amp_distance (x y : ℝ) (hi : i < m) :
    amp k x y m i * (M k/14000 * radiusFactor k x y m i) ≤ 16/14000 := by
  rw [amp,radiusFactor,mul_mul_mul_comm,← pw_add]
  have hp : pw (base k) (-0.56 * row k x y m i + 0.12 * row k x y m i) ≤ 1 := by
    rw [← pw_zero (base k)]
    exact (regime hk).mono (by linarith only [row_nn hk x y hi])
  apply le_trans (mul_le_mul_of_nonneg_left hp (by have := sizeP hk; positivity))
  rw [mul_one,div_mul_div_cancel₀ (sizeP hk).ne']

omit hk in
theorem weighted_amp (x y : ℝ) (m i : ℕ) :
    prod k x y m i * (amp k x y m i)^2 * radiusFactor k x y m i = (16/M k)^2 := by
  rw [prod,amp,radiusFactor,mul_pow,pw_sq,mul_left_comm, mul_assoc,← pw_add,← pw_add]
  rw [show row k x y m i + 2 * (-0.56 * row k x y m i) + 0.12 * row k x y m i = 0 by ring,
    pw_zero,mul_one]

theorem amp_step (x y : ℝ) (m i : ℕ) :
    wall k x y (i+1) * (amp k x y m i)^2 ≤ 0.404 * (amp k x y m (i+1))^2 := by
  have he (l : ℕ) : amp k x y m l = 16/M k * Zoom.envelope k x y m (l+1) := by
    rw [amp,Zoom.envelope,Match.row,neg_mul,← mul_neg,neg_sub]
  rw [he,he,mul_pow,mul_pow, mul_left_comm, mul_left_comm (0.404:ℝ)]
  exact mul_le_mul_of_nonneg_left (env_decay hk x y m (i+1)) (sq_nonneg _)

end StandardMapModerateThreshold.Expansion

/-!
## Complex extension of the lifted orbit and the variational equation
-/

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x z t u v : ℝ} {c : ℕ → ℝ} {i : ℕ}

def action (k : ℝ) (z : ℂ) : ℂ := 2*z + (k:ℂ) * Complex.sin ((↑(2*π:ℝ))*z)
def freq (k : ℝ) (z : ℂ) : ℂ := 2 + (K k:ℂ) * Complex.cos ((↑(2*π:ℝ))*z)

variable {Z : ℂ}

@[simp] theorem action_real (k t : ℝ) : action k (t:ℂ) = phi k t := by
  simp [phi,action]

@[simp] theorem freq_real (k t : ℝ) : freq k (t:ℂ) = potential k t := by
  simp [potential,freq,K]

theorem action_deriv (k : ℝ) (z : ℂ) : HasDerivAt (action k) (freq k z) z := by
  have hd := (hasDerivAt_id' z).const_mul (↑(2*π:ℝ) : ℂ)
  have he := ((hasDerivAt_id' z).const_mul 2).add
    (((Complex.hasDerivAt_sin _).comp z hd).const_mul (k:ℂ))
  simp only [mul_one,Function.comp_def] at he
  unfold action freq
  convert he using 1
  rw [K,Complex.ofReal_mul]
  ring

theorem freq_deriv (k : ℝ) (z : ℂ) :
    HasDerivAt (freq k) ((K k:ℂ)*(-Complex.sin ((↑(2*π:ℝ))*z) * (↑(2*π:ℝ)))) z := by
  have hd := (hasDerivAt_id' z).const_mul (↑(2*π:ℝ) : ℂ)
  have he := (((Complex.hasDerivAt_cos _).comp z hd).const_mul (K k:ℂ)).const_add 2
  simpa only [mul_one,Function.comp_def,freq] using! he

def track (k x : ℝ) (z : ℂ) : ℕ → ℂ × ℂ
  | 0 => (z,x)
  | i+1 => (action k (track k x z i).1 - (track k x z i).2, (track k x z i).1)

def pos (k x : ℝ) (z : ℂ) (i : ℕ) : ℂ := (track k x z i).1
def past (k x : ℝ) (z : ℂ) (i : ℕ) : ℂ := (track k x z i).2
def tapeC (k x : ℝ) (z : ℂ) (i : ℕ) := freq k (pos k x z i)

def seqC (c : ℕ → ℂ) (u v : ℂ) : ℕ → ℂ × ℂ
  | 0 => (u,v)
  | i+1 => (c i * (seqC c u v i).1 - (seqC c u v i).2, (seqC c u v i).1)
def vel (c : ℕ → ℂ) (i : ℕ) := (seqC c 1 0 i).1
def prev (c : ℕ → ℂ) (i : ℕ) := (seqC c 1 0 i).2

variable (k x : ℝ) (z : ℂ) (C : ℕ → ℂ) (i : ℕ)
theorem pos_step : pos k x z (i+1) = action k (pos k x z i) - past k x z i := rfl
@[simp] theorem past_step : past k x z (i+1) = pos k x z i := rfl
theorem vel_step : vel C (i+1) = C i * vel C i - prev C i := rfl
@[simp] theorem prev_step : prev C (i+1) = vel C i := rfl
theorem tracks_real (t : ℝ) :
    pos k x (t:ℂ) i = qn k x t i ∧ past k x (t:ℂ) i = Zoom.last k x t i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [pos_step,past_step,ih.1,ih.2,action_real,qn_succ,last_succ,Complex.ofReal_sub]
    exact ⟨rfl,rfl⟩

@[simp] theorem tapeC_real (t : ℝ) : tapeC k x (t:ℂ) i = coeff k x t i := by
  rw [tapeC,(tracks_real k x i t).1,freq_real,coeff_eq]

theorem vel_real (t : ℝ) : vel (tapeC k x (t:ℂ)) i = speed (coeff k x t) i ∧
    prev (tapeC k x (t:ℂ)) i = old (coeff k x t) i := by
  induction i with
  | zero => simp [vel,prev,seqC]
  | succ i ih =>
    rw [vel_step,prev_step,ih.1,ih.2,tapeC_real,speed_succ,old_succ,
      Complex.ofReal_sub,Complex.ofReal_mul]
    exact ⟨rfl,rfl⟩

theorem pos_deriv :
    HasDerivAt (fun Z => pos k x Z i) (vel (tapeC k x z) i) z ∧
    HasDerivAt (fun Z => past k x Z i) (prev (tapeC k x z) i) z := by
  induction i with
  | zero => exact ⟨hasDerivAt_id' z,hasDerivAt_const z _⟩
  | succ i ih => exact ⟨((action_deriv k _).comp z ih.1).sub ih.2,ih.1⟩

theorem tapeC_diff : Differentiable ℂ (fun Z => tapeC k x Z i) :=
  fun z => ((freq_deriv k _).comp z (pos_deriv k x z i).1).differentiableAt

end StandardMapModerateThreshold.Expansion
