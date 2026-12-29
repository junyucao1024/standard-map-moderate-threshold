module

public import StandardMapModerateThreshold.Motion.Coupling

/-!
# Transfer growth in the mixed length
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Glide

open Real Finset OAI.StandardMapEntropy Motion

structure Base (L : ℝ) : Prop where
  size : 1554 ≤ exp L
  log : 7.3485 < L

structure Pace (w : ℕ → ℝ) : Prop where
  low : ∀ j, 0 ≤ w j
  high : ∀ j, w j ≤ 1
  first : ∀ j, j < 36 → 0.756 ≤ w j
  tail : ∀ j, 0.454*j ≤ acc w j

def startRate (i : ℕ) : ℝ := if 2 ≤ i ∧ i ≤ 5 then 0.7365 else 0.73

theorem startRate_bounds (i : ℕ) : 0.73 ≤ startRate i ∧ startRate i ≤ 0.7365 := by
  unfold startRate
  split <;> norm_num

structure Growth (L : ℝ) (c w : ℕ → ℝ) (n : ℕ) : Prop extends Base L, Pace w where
  long : 36 ≤ n
  ctrl : ∀ j, ‖transferStep (c j)‖ ≤ pw L (w j)
  early : ∀ i, i ≤ 36 → startRate i*acc w i ≤ spanSize L c i
  late : ∀ i, 36 ≤ i → i ≤ n → 0.601*max (acc w i) (0.756*i) + 3.25 ≤ spanSize L c i

variable {L s x y : ℝ} {c b w : ℕ → ℝ} {i j n m : ℕ}

theorem Base.pos (h : Base L) : 0 < L := by linarith only [h.log]
theorem Base.mono (h : Base L) : Monotone (pw L) :=
  fun _ _ hxy => exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy h.pos.le)

theorem Base.pw_size (h : Base L) (c : ℕ → ℝ) (n : ℕ) :
    pw L (spanSize L c n) = ‖A c n‖ := by
  rw [pw,spanSize,mul_div_cancel₀ _ h.pos.ne',exp_log (A_pos _ _)]

theorem Base.cert (h : Base L) (m n a b : ℕ) (hn : 0 < n) (hb : 0 < b)
    (he : b^n ≤ a^n * 1554^m) (hx : x*n ≤ -(m:ℝ)) (hy : (a:ℝ)/b ≤ y) : pw L x ≤ y := by
  have h₁ : (b:ℝ)^n ≤ (a:ℝ)^n * 1554^m := by exact_mod_cast he
  have h₂ : (b:ℝ)^n ≤ (a:ℝ)^n * exp L ^ m :=
    h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h.size _) (by positivity))
  apply le_trans _ hy
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [← pw_nat,mul_comm (n:ℝ),div_pow]
  apply (h.mono hx).trans
  rw [pw_neg,show pw L (m:ℝ) = exp L ^ m by rw [pw,mul_comm,exp_natCast_mul],
    inv_le_iff_one_le_mul₀' (by positivity),mul_comm,div_mul_eq_mul_div,one_le_div (by positivity)]
  exact h₂

theorem Pace.increasing (h : Pace w) : Monotone (acc w) :=
  monotone_nat_of_le_succ fun j => by rw [acc_succ]; exact le_add_of_nonneg_right (h.low j)
theorem Pace.nn (h : Pace w) (i : ℕ) : 0 ≤ acc w i :=
  (show 0 ≤ 0.454*(i:ℝ) by positivity).trans (h.tail i)
theorem Pace.max (h : Pace w) (i : ℕ) : acc w i ≤ i := by
  simpa [acc] using sum_le_sum (s := range i) (fun j _ => h.high j)
theorem Pace.gap (h : Pace w) (hij : i ≤ j) (hj : j ≤ 36) :
    acc w i + 0.756*((j:ℝ)-i) ≤ acc w j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [acc_succ,Nat.cast_succ]
    linarith only [h.first j hj,ih (by omega)]
theorem Pace.head (h : Pace w) (hi : i ≤ 36) : 0.756*i ≤ acc w i := by
  simpa only [acc_zero,Nat.cast_zero,sub_zero,zero_add] using h.gap (Nat.zero_le _) hi
theorem Pace.offset (h : Pace w) (hi : 20 ≤ i) :
    15+0.27*((i:ℝ)-20) ≤ acc w i := by
  rcases le_total i 36 with hx|hx
  · linarith only [h.head hx,show (20:ℝ) ≤ i by exact_mod_cast hi]
  have he := (h.head (by decide : 36 ≤ 36)).trans (h.increasing hx)
  push_cast at he
  rcases le_total (i:ℝ) 53 with hs|hs <;> linarith only [he,hs,h.tail i]

theorem coeff_le (x : ℝ) : |x| ≤ ‖transferStep x‖ := by
  have he := (transferStep x).le_opNorm 1
  rw [show ‖(1:ℂ)‖ = 1 by simp,mul_one] at he
  simpa [transferStep] using (Complex.abs_re_le_norm _).trans he

theorem Growth.entry (h : Growth L c w n) (i : ℕ) : |c i| ≤ pw L (w i) :=
  (coeff_le _).trans (h.ctrl i)

theorem Growth.bound (h : Growth L c w n) (i : ℕ) : ‖T c i‖ ≤ pw L (acc w i) := by
  induction i with
  | zero =>
    rw [acc_zero,pw_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ i ih =>
    rw [acc_succ,pw_add,mul_comm,T_step]
    exact ((transferStep _).opNorm_comp_le _).trans
      (mul_le_mul (h.ctrl _) ih (norm_nonneg _) (pw_pos _ _).le)

theorem Growth.backward (h : Growth L c w n) (hij : i ≤ j) :
    ‖T c i‖ ≤ pw L (acc w j-acc w i)*‖T c j‖ := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have he : ‖transferStepInv (c j)‖ ≤ pw L (w j) := by
      rw [← (transferStep_area _).norm_inverse (transferStepInv_area _)
        (transferStep_inv _) (transferStepInv_inv _)]
      exact h.ctrl _
    rw [acc_succ,add_sub_right_comm,pw_add,mul_assoc]
    refine ih.trans (mul_le_mul_of_nonneg_left (le_trans ?_
      (mul_le_mul_of_nonneg_right he (norm_nonneg _))) (pw_pos _ _).le)
    exact (Motion.area _ _).norm_le_product (fun z => transferStepInv_inv _ _)

theorem Growth.large (h : Growth L c w n) (hi : 36 ≤ i) (hn : i ≤ n) :
    0.601 * acc w i + 3.25 ≤ spanSize L c i :=
  (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num : (0:ℝ) ≤ 0.601))
    _).trans (h.late i hi hn)

theorem Growth.high_floor (h : Growth L c w n) (hi : 36 ≤ i) (hn : i ≤ n) :
    0.454*i + 3.25 ≤ spanSize L c i := by
  linarith only [h.late i hi hn,le_max_right (acc w i) (0.756*i),Nat.cast_nonneg (α:=ℝ) i]

theorem Growth.relaxed (h : Growth L c w n) (hi : i ≤ 36) : 0.73*acc w i ≤ spanSize L c i :=
  (mul_le_mul_of_nonneg_right (startRate_bounds i).1 (h.nn i)).trans (h.early i hi)

theorem Growth.faster (h : Growth L c w n) (h₁ : 2 ≤ i) (h₂ : i ≤ 5) :
    0.7365 * acc w i ≤ spanSize L c i := by
  simpa only [startRate,ite_eq_left (And.intro h₁ h₂)] using h.early i (by omega)

end StandardMapModerateThreshold.Glide
