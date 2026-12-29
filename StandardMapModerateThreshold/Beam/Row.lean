module

public import StandardMapModerateThreshold.Beam.Local

/-!
# Trading the input velocity against the gain across a single row
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y r : ℝ} {i j n m : ℕ}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Zoom (coeff)
open Steer (base_rule)
open Expansion (scale0)

variable {h : ℕ}
open Expansion (change)
open Decay (speed)
open Decay (old old_succ speed_succ)
open OAI.StandardMapEntropy hiding cosine

variable {f : ℝ}
variable (H : Entry k x y m)

include H

theorem slope_inc : Monotone (slope k x y m) := by
  intro i j hij
  apply mul_le_mul_of_nonneg_left _ (Entry_base H).le
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) (sizeP H.hi).le)
  apply (base_rule H.hi).mono
  unfold row
  linarith only [increasing H.hi x y (Nat.succ_le_succ hij)]

theorem slope_at (hi : i < m) :
    |speed (coeff k x y) i| ≤ slope k x y m i :=
  (H.before _ hi).trans (mul_le_of_le_one_right (slope_pos H i).le
    (max_le (decay_small H.hi x y hi) (by norm_num)))

theorem slope_prior (hi : i < m) : |old (coeff k x y) i| ≤ slope k x y m i := by
  cases i with
  | zero => simpa [Decay.old_zero] using (slope_pos H 0).le
  | succ i =>
    rw [old_succ]
    exact (slope_at H (by omega : i < m)).trans (slope_inc H (Nat.le_succ i))

def quota (k x y : ℝ) (i : ℕ) : ℝ :=
  if wall k x y i ≤ M k/6 then 5.39 else 5.88

def room (k x y : ℝ) (i : ℕ) : ℝ :=
  if wall k x y (i+1) ≤ M k/6 then 0.076 else 0.18

omit H in
theorem quota_le (k x y : ℝ) (i : ℕ) : quota k x y i ≤ 5.88 := by
  unfold quota; split <;> norm_num

omit H in
theorem quota_nn (k x y : ℝ) (i : ℕ) : 0 ≤ quota k x y i := by
  unfold quota; split <;> norm_num

theorem slope_after (i : ℕ) :
    slope k x y m (i+1) ≤ (room k x y i - 0.008) * wall k x y i * slope k x y m i := by
  have hl : pw (base k) (0.511*Lens.weight k x y (i+1)) ≤
      (room k x y i - 0.008)*wall k x y i := by
    unfold room
    split
    next he =>
      have h := (base_rule H.hi).mono (show 0.511*Lens.weight k x y (i+1) ≤
          -0.369 + Lens.weight k x y (i+1) by linarith only [gain H.hi x y (i+1)])
      rw [pw_add,wall_eq H.hi] at h
      linarith only [mul_le_mul_of_nonneg_right (env_power (base_rule H.hi))
        (wall_pos k x y (i+1)).le,wall_base k x y i,he,wall_pos k x y i,h]
    have hc : pw (base k) (-0.489) ≤ 0.028 :=
      (base_rule H.hi).cert 21 43 28 1000 (by decide) (by decide) (by decide +kernel)
        (by norm_num) (by norm_num)
    have h := (base_rule H.hi).mono (show 0.511*Lens.weight k x y (i+1) ≤ -0.489 + 1 by
      linarith only [(row_weights H.hi x y).hi (i+1)])
    rw [pw_add,pw_one H.hi] at h
    linarith only [mul_le_mul_of_nonneg_right hc (sizeP H.hi).le,wall_base k x y i,wall_pos k x y i,h]
  apply le_trans _ (mul_le_mul_of_nonneg_right hl (slope_pos H i).le)
  rw [slope,slope,amp,amp,mul_left_comm _ (scale0 _ _ _ _),mul_left_comm (pw _ _) (17.7/_),←pw_add]
  rw [row,row,acc_succ _ (i+1)]
  apply le_of_eq
  congr 3
  ring

def share (k x y : ℝ) (i : ℕ) := (|coeff k x y i|+1)/wall k x y i
def fill (k x y : ℝ) (m i : ℕ) := |speed (coeff k x y) i|/slope k x y m i

omit H in
theorem share_ok (k x y : ℝ) (i : ℕ) : share k x y i ∈ Icc 0 1 :=
  ⟨div_nonneg (by positivity) (wall_pos _ _ _ _).le,
    (div_le_one (wall_pos _ _ _ _)).mpr (wall_coeff _ _ _ _)⟩

theorem fill_ok (hi : i < m) : fill k x y m i ∈ Icc 0 1 :=
  ⟨div_nonneg (abs_nonneg _) (slope_pos H i).le,
    (div_le_one (slope_pos H i)).mpr (slope_at H hi)⟩

theorem share_limit (hi : i < m) :
    share k x y i * fill k x y m i ≤ if i+1 < m then room k x y i else 0.347 := by
  have hw : 259 ≤ wall k x y i := by linarith only [wall_base k x y i,size_min H.hi]
  have hs := slope_pos H i
  have hh : |coeff k x y i| * |speed (coeff k x y) i| ≤
      |speed (coeff k x y) (i+1)| + |old (coeff k x y) i| := by
    rw [← abs_mul,speed_succ]
    exact sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
  have h₂ := mul_le_mul_of_nonneg_right hw hs.le
  rw [share,fill,div_mul_div_comm,div_le_iff₀ (mul_pos (wall_pos _ _ _ _) hs)]
  split
  next he =>
    linarith only [slope_at H hi,slope_prior H hi,hh,slope_at H he,slope_after H i,h₂,hs]
  next he =>
    have hv : 17.7 * |speed (coeff k x y) (i+1)| = M k * slope k x y m i := by
      have hn := sizeP H.hi
      rw [slope,amp,row,show i+1=m by omega,sub_self,mul_zero,pw_zero,mul_one]
      change 17.7 * scale0 k x y m = _
      field_simp
    linarith only [slope_at H hi,slope_prior H hi,hh,hv,h₂,hs,
      mul_le_mul_of_nonneg_right (wall_base k x y i) hs.le]

theorem fill_short (hi : i+1 < m) : fill k x y m i ≤ 0.901 := by
  have he : decay k x y m i ≤ 0.901 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by norm_num)
    linarith only [decay_step H.hi x y m i,
      pow_le_one₀ (show 0 ≤ decay k x y m (i+1) from (pw_pos _ _).le)
        (decay_small H.hi x y hi) (n:=2)]
  rw [fill,div_le_iff₀ (slope_pos H i),mul_comm]
  exact (H.before i (by omega)).trans (mul_le_mul_of_nonneg_left (max_le he (by norm_num))
    (slope_pos H i).le)

omit H in
private theorem first_budget (hr : r ∈ Icc 0 1) (hf : f ∈ Icc 0 0.901)
    (hc : r*f ≤ room k x y i) :
    5.88*(r+0.023) + 6.3*(f+0.018)^2 ≤ quota k x y (i+1) / 0.886 := by
  have he := mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hf.2)
  unfold quota
  unfold room at hc
  split
  next hh =>
    rw [ite_eq_left hh] at hc
    rcases le_total f 0.085 with h|h
    · linarith only [hr.2,pow_le_pow_left₀ (by linarith only [hf.1] : 0 ≤ f+0.018)
        (add_le_add_left h 0.018) 2]
    linarith only [he,hc,h,hf.2,mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr h) (sub_nonpos.mpr hf.2)]
  next hh =>
    rw [ite_eq_right hh] at hc
    rcases le_total f 0.2 with h|h
    · linarith only [hr.2,pow_le_pow_left₀ (by linarith only [hf.1] : 0 ≤ f+0.018)
        (add_le_add_left h 0.018) 2]
    linarith only [he,hc,h,hf.2,mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr h) (sub_nonpos.mpr hf.2)]

theorem shares_cost (hi : i < m) :
    quota k x y i*(share k x y i+0.023) + 6.3*(fill k x y m i+0.018)^2 ≤
      if i+1 < m then quota k x y (i+1)/0.886 else 8.53 := by
  have hr := share_ok k x y i
  have hf := fill_ok H hi
  have hc := share_limit H hi
  split
  next hh =>
    rw [ite_eq_left hh] at hc
    exact (add_le_add_left (mul_le_mul_of_nonneg_right (quota_le k x y i)
      (by linarith only [hr.1] : 0 ≤ share k x y i + 0.023)) _).trans
      (first_budget hr ⟨hf.1,fill_short H hh⟩ hc)
  next hh =>
    rw [ite_eq_right hh] at hc
    unfold quota
    split
    next hw =>
      have he := mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hf.2)
      rcases le_total (fill k x y m i) 0.347 with h|h
      · linarith only [hr.2,pow_le_pow_left₀ (by linarith only [hf.1] :
          0 ≤ fill k x y m i+0.018) (add_le_add_left h 0.018) 2]
      linarith only [he,hc,h,hf.2,mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr h) (sub_nonpos.mpr hf.2)]
    next hw =>
      have h : 0.99 ≤ share k x y i := by
        rw [share,le_div_iff₀ (wall_pos k x y i)]
        have ht := lt_of_not_ge hw
        have ha : M k/6 ≤ |coeff k x y i|+2 := le_of_lt ((lt_max_iff.mp ht).resolve_left (lt_irrefl _))
        rw [wall,max_eq_right ha]
        linarith only [ha,size_min H.hi]
      have hd : fill k x y m i ≤ 0.36 := by
        linarith only [hc,mul_le_mul_of_nonneg_right h hf.1]
      linarith only [hr.2,pow_le_pow_left₀ (by linarith only [hf.1] :
        0 ≤ fill k x y m i+0.018) (add_le_add_left hd 0.018) 2]

end StandardMapModerateThreshold.Beam

/-!
## Propagation estimates that retain the row constraint
-/

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z : ℝ} {i m : ℕ}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Zoom (qn)
open Steer (base_rule)
open Expansion (tapeC vel pos tapeC_real freq_deriv tracks_real pos_deriv sin_size imag_angle
  norm_angle small_cosh displacement err err_zero vel_le vel_norm scale0)

variable {h : ℕ} {Z : ℂ}

open OAI.StandardMapEntropy hiding cosine

variable {f : ℝ}
variable {Y : ℂ}
variable (H : Entry k x y m)

def Close (k x y : ℝ) (m : ℕ) (Z : ℂ) :=
  scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ 0.043

def Feed (k x y : ℝ) (m i : ℕ) := ∀ {Y Z : ℂ}, Close k x y m Y → Close k x y m Z →
  wall k x y i * err (tapeC k x Z) (tapeC k x Y) i ≤
    quota k x y i*(M k * slope k x y m i ^ 2 * ‖Z-Y‖)

include H

theorem close_scale (hi : i < m) (hZ : Close k x y m Z) :
    scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ M k / 20000 * radiusFactor k x y m i :=
  le_trans hZ (le_trans (by linarith only [size_min H.hi] : (0.043:ℝ) ≤ M k/20000)
    (le_mul_of_one_le_right (div_nonneg (sizeP H.hi).le (by norm_num)) (radius_ge H.hi x y hi)))

theorem close_tiny (hi : i < m) (hZ : Close k x y m Z) :
    slope k x y m i * ‖Z-(y:ℂ)‖ ≤ 0.00049 := by
  have hh : pw (base k) (-0.511 * row k x y m i) ≤ 1 := by
    rw [← pw_zero (base k)]
    exact (base_rule H.hi).mono (by linarith only [row_nn H.hi x y hi])
  have hm := sizeP H.hi
  have ha : amp k x y m i ≤ 17.7 / M k := mul_le_of_le_one_right (by positivity) hh
  rw [slope,mul_comm (scale0 _ _ _ _),mul_assoc]
  apply (mul_le_mul ha hZ (mul_nonneg (Entry_base H).le (norm_nonneg _)) (by positivity)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ hm]
  linarith only [size_min H.hi]

theorem feed_fill (hi : i < m) (hi' : Feed k x y m i) (hZ : Close k x y m Z) :
    ‖vel (tapeC k x Z) i‖ ≤ (fill k x y m i+0.018)*slope k x y m i := by
  have hy : Close k x y m y := by norm_num [Close]
  have hh := (hi' hy hZ).trans (mul_le_mul_of_nonneg_right (quota_le k x y i)
    (mul_nonneg (mul_nonneg (sizeP H.hi).le (sq_nonneg _)) (norm_nonneg _)))
  have hp := slope_pos H i
  have hd : err (tapeC k x Z) (tapeC k x (y:ℂ)) i ≤ 0.018*slope k x y m i := by
    apply le_of_mul_le_mul_left _ (wall_pos k x y i)
    have he := mul_le_mul_of_nonneg_left (close_tiny H hi hZ)
      (mul_pos (wall_pos k x y i) hp).le
    have h := mul_le_mul_of_nonneg_right (wall_base k x y i)
      (mul_nonneg (sq_nonneg (slope k x y m i)) (norm_nonneg (Z-(y:ℂ))))
    linarith only [hh,he,h,mul_pos (wall_pos k x y i) hp]
  apply (vel_le _ (tapeC k x (y:ℂ)) _).trans
  rw [vel_norm,add_mul,fill,div_mul_cancel₀ _ hp.ne']
  exact add_le_add_right hd _

theorem share_move (hi : i < m) (hY : Close k x y m Y) :
    ‖tapeC k x Y i‖+1 ≤ (share k x y i+0.023)*wall k x y i := by
  have hd := displacement k x i (fun U hu => local_velocity H hi
    (close_scale H hi ((mul_le_mul_of_nonneg_left hu (Entry_base H).le).trans hY)))
    (le_refl ‖Y-(y:ℂ)‖)
  have hc : ‖pos k x Y i - (qn k x y i:ℂ)‖ ≤ 0.00058 :=
    hd.trans (by linarith only [close_tiny H hi hY])
  have hh : ‖tapeC k x Y i‖ - ‖tapeC k x (y:ℂ) i‖ ≤ 0.00372*M k := by
    apply (norm_sub_norm_le _ _).trans
    rw [tapeC,tapeC,(tracks_real k x i y).1]
    exact (freq_close H.hi (hc.trans (by norm_num))).trans (by
      linarith only [mul_le_mul_of_nonneg_left hc (sizeP H.hi).le,sizeP H.hi])
  rw [tapeC_real,Complex.norm_real,Real.norm_eq_abs] at hh
  rw [share,add_mul,div_mul_cancel₀ _ (wall_pos _ _ _ _).ne']
  linarith only [hh,wall_base k x y i,wall_pos k x y i]

theorem coeff_step (hi : i < m) (hi' : Feed k x y m i)
    (hY : Close k x y m Y) (hZ : Close k x y m Z) :
    ‖tapeC k x Z i-tapeC k x Y i‖ ≤
      6.3*M k*((fill k x y m i+0.018)*slope k x y m i)*‖Z-Y‖ := by
  have hs := Entry_base H
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=fun U => tapeC k x U i)
    (fun U _ => ((freq_deriv k _).comp U (pos_deriv k x U i).1).hasDerivWithinAt) ?_
    (convex_closedBall (y:ℂ) (0.043/scale0 k x y m)) ?_ ?_
  · intro U hU
    rw [mem_closedBall_iff_norm,le_div_iff₀' hs] at hU
    have hd : ‖pos k x U i-(qn k x y i:ℂ)‖ ≤ 0.0012 := by
      have hh := displacement k x i (fun z hz => local_velocity H hi
        (close_scale H hi (le_trans (mul_le_mul_of_nonneg_left hz hs.le) hU)))
        (le_refl ‖U-(y:ℂ)‖)
      exact hh.trans (by linarith only [slope_tiny H hi (close_scale H hi hU)])
    have hp := (sin_size _).trans (small_cosh ((imag_angle hd).trans (by norm_num)))
    rw [norm_mul,norm_mul,norm_mul,norm_neg]
    apply mul_le_mul _ (feed_fill H hi hi' hU) (norm_nonneg _) (by have := sizeP H.hi; positivity)
    rw [← mul_assoc]
    exact (mul_le_mul (mul_le_mul (norm_K H.hi) hp (norm_nonneg _) (sizeP H.hi).le)
      norm_angle (norm_nonneg _) (mul_nonneg (sizeP H.hi).le ((norm_nonneg _).trans hp))).trans
        (by linarith only [sizeP H.hi])
  · rw [mem_closedBall_iff_norm,le_div_iff₀' hs]; exact hY
  rw [mem_closedBall_iff_norm,le_div_iff₀' hs]; exact hZ

theorem feed_advance (hi : i < m) (hi' : Feed k x y m i)
    (hY : Close k x y m Y) (hZ : Close k x y m Z) :
    err (tapeC k x Z) (tapeC k x Y) (i+1) ≤
      (if i+1 < m then quota k x y (i+1)/0.886 else 8.53)*(M k * slope k x y m i ^ 2 * ‖Z-Y‖) := by
  apply (Expansion.advance _ _ (share_move H hi hY)).trans
  have hr := share_ok k x y i
  have hf := fill_ok H hi
  have hl := mul_le_mul_of_nonneg_left (hi' hY hZ) (by linarith only [hr.1] :
    0 ≤ share k x y i+0.023)
  have hh := coeff_step H hi hi' hY hZ
  have hx := mul_le_mul hh (feed_fill H hi hi' hZ) (norm_nonneg _) ((norm_nonneg _).trans hh)
  have he := mul_le_mul_of_nonneg_right (shares_cost H hi)
    (mul_nonneg (mul_nonneg (sizeP H.hi).le (sq_nonneg (slope k x y m i))) (norm_nonneg (Z-Y)))
  linarith only [hl,hx,he]

theorem feed (hi : i < m) : Feed k x y m i := by
  induction i with
  | zero =>
    intro Y Z _ _
    rw [err_zero,mul_zero]; have := sizeP H.hi
    have := quota_nn k x y 0; positivity
  | succ i ih =>
    intro Y Z hY hZ
    have hh := feed_advance H (by omega : i < m) (ih (by omega)) hY hZ
    rw [ite_eq_left hi,show ∀ x : ℝ, x/0.886 = x*500/443 by intro x; ring] at hh
    have ha := mul_le_mul_of_nonneg_left hh (wall_pos k x y (i+1)).le
    have hb := mul_le_mul_of_nonneg_left (slope_step H i)
      (mul_nonneg (sizeP H.hi).le (norm_nonneg (Z-Y)))
    linarith only [ha,mul_le_mul_of_nonneg_left hb (quota_nn k x y (i+1)),mul_nonneg (mul_nonneg (sizeP H.hi).le
      (norm_nonneg (Z-Y))) (sq_nonneg (slope k x y m (i+1)))]

theorem close_pair (hY : Close k x y m Y) (hZ : Close k x y m Z) :
    err (tapeC k x Z) (tapeC k x Y) m ≤ 1.72*scale0 k x y m^2*‖Z-Y‖ := by
  cases m with
  | zero =>
    rw [err_zero]
    positivity
  | succ i =>
    have hi := Nat.lt_succ_self i
    have he := feed_advance H hi (feed H hi) hY hZ
    rw [ite_eq_right (lt_irrefl _),slope,amp,row,sub_self,mul_zero,pw_zero,mul_one] at he
    apply he.trans
    have hm := sizeP H.hi
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (size_min H.hi)
      (mul_nonneg (sq_nonneg (scale0 k x y (i+1))) (norm_nonneg (Z-Y))),
      mul_nonneg (sq_nonneg (scale0 k x y (i+1))) (norm_nonneg (Z-Y))]

end StandardMapModerateThreshold.Beam
