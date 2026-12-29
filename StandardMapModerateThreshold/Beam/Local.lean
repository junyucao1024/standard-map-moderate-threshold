module

public import StandardMapModerateThreshold.Rhythm.Entry
public import StandardMapModerateThreshold.Expansion.Polynomial

/-!
# Two decay rates for the variation of a segment
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y : ℝ} {i j n m : ℕ} {hk : 1550 ≤ K k}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Steer (base_rule)

variable {h : ℕ}
def prod (k x y : ℝ) (m i : ℕ) := pw (base k) (row k x y m i)
def radiusFactor (k x y : ℝ) (m i : ℕ) := pw (base k) (0.022 * row k x y m i)

variable (hk)
include hk

theorem size_min : 1554 ≤ M k := by rw [M_eq]; linarith only [hk]
theorem sizeP : 0 < M k := lt_of_lt_of_le (by norm_num) (size_min hk)

theorem increasing (x y : ℝ) : Monotone (acc (weight k x y)) := (tr hk x y).B_mono

theorem row_nn (x y : ℝ) (hi : i < m) : 0 ≤ row k x y m i :=
  sub_nonneg.mpr (increasing hk x y hi)

theorem radius_ge (x y : ℝ) (hi : i < m) : 1 ≤ radiusFactor k x y m i := by
  rw [← pw_zero (base k)]
  exact (base_rule hk).mono (mul_nonneg (by norm_num) (row_nn hk x y hi))

theorem radius_mono (x y : ℝ) (m : ℕ) : Antitone (radiusFactor k x y m) := by
  intro i j hij
  exact (base_rule hk).mono (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (increasing hk x y (Nat.succ_le_succ hij)) _) (by norm_num))

theorem prod_step (x y : ℝ) (m i : ℕ) :
    prod k x y m i = wall k x y (i+1) * prod k x y m (i+1) := by
  rw [prod,prod,← wall_eq hk,← pw_add,Rhythm.row,Rhythm.row,acc_succ _ (i+1)]
  congr 1
  ring

theorem amp_pos (x y : ℝ) (m i : ℕ) : 0 < amp k x y m i :=
  mul_pos (div_pos (by norm_num) (sizeP hk)) (pw_pos _ _)

theorem amp_distance (x y : ℝ) (hi : i < m) :
    amp k x y m i * (M k/20000 * radiusFactor k x y m i) ≤ 17.7/20000 := by
  rw [amp,radiusFactor,mul_mul_mul_comm,← pw_add]
  have hp : pw (base k) (-0.511 * row k x y m i + 0.022 * row k x y m i) ≤ 1 := by
    rw [← pw_zero (base k)]
    exact (base_rule hk).mono (by linarith only [row_nn hk x y hi])
  apply le_trans (mul_le_mul_of_nonneg_left hp (by have := sizeP hk; positivity))
  rw [mul_one,div_mul_div_cancel₀ (sizeP hk).ne']

omit hk in
theorem weighted_amp (x y : ℝ) (m i : ℕ) :
    prod k x y m i * (amp k x y m i)^2 * radiusFactor k x y m i = (17.7/M k)^2 := by
  rw [prod,amp,radiusFactor,mul_pow,pw_sq,mul_left_comm, mul_assoc,← pw_add,← pw_add]
  rw [show row k x y m i + 2 * (-0.511 * row k x y m i) + 0.022 * row k x y m i = 0 by ring,
    pw_zero,mul_one]

theorem amp_step (x y : ℝ) (m i : ℕ) :
    wall k x y (i+1) * (amp k x y m i)^2 ≤ 0.886 * (amp k x y m (i+1))^2 := by
  have hd : pw (base k) (-0.01663) ≤ 0.886 :=
    (base_rule hk).cert 4 241 886 1000 (by decide) (by decide) (by decide +kernel)
      (by norm_num) (by norm_num)
  rw [amp,amp,mul_pow,mul_pow,mul_left_comm,mul_left_comm (0.886:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [pw_sq,pw_sq,← wall_eq hk,← pw_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right hd (pw_pos _ _).le)
  rw [← pw_add,row,row,acc_succ _ (i+1)]
  exact (base_rule hk).mono (by linarith only [gain hk x y (i+1)])

theorem decay_small (x y : ℝ) (hi : i < m) : decay k x y m i ≤ 1 := by
  rw [← pw_zero (base k)]
  exact (base_rule hk).mono (by linarith only [row_nn hk x y hi] :
    -0.019 * row k x y m i ≤ 0)

theorem decay_step (x y : ℝ) (m i : ℕ) :
    decay k x y m i ^ 2 ≤ 0.811 * decay k x y m (i+1) ^ 2 := by
  have hd : pw (base k) (-0.0286) ≤ 0.811 :=
    (base_rule hk).cert 1 35 811 1000 (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) (by norm_num)
  rw [decay,decay,pw_sq,pw_sq,row,row,acc_succ _ (i+1)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hd (pw_pos _ _).le)
  rw [← pw_add]
  exact (base_rule hk).mono (by linarith only [gain hk x y (i+1)])

def cost (k x y : ℝ) (m i : ℕ) := 31*decay k x y m i ^ 2 + 7
def limit (k x y : ℝ) (m i : ℕ) := gauge k x y m i + 0.18

omit hk in
theorem cost_nn (k x y : ℝ) (m i : ℕ) : 0 ≤ cost k x y m i := by unfold cost; positivity
theorem cost_max (x y : ℝ) (hi : i < m) : cost k x y m i ≤ 38 := by
  unfold cost
  linarith only [pow_le_one₀ (show 0 ≤ decay k x y m i from (pw_pos _ _).le) (decay_small hk x y hi) (n:=2)]

theorem limit_max (x y : ℝ) (hi : i < m) : limit k x y m i ≤ 1.18 := by
  have he := max_le (decay_small hk x y hi) (by norm_num : (0.05:ℝ) ≤ 1)
  unfold limit Rhythm.gauge; linarith only [he]

omit hk in
private theorem budget {p q : ℝ} (hi : p^2 ≤ 0.811*q^2) :
    0.886*(31*p^2+7)+6.4*(max q 0.05+0.18)^2 ≤ 31*q^2 + 7 := by
  rcases le_total q 0.05 with h|h
  · rw [max_eq_right h]; linarith only [hi,sq_nonneg q]
  rw [max_eq_left h]
  linarith only [hi,sq_nonneg (q-0.5),sq_nonneg q]

theorem cost_step (x y : ℝ) (m i : ℕ) :
    0.886*cost k x y m i + 6.4*limit k x y m (i+1)^2 ≤ cost k x y m (i+1) :=
  budget (decay_step hk x y m i)

end StandardMapModerateThreshold.Beam

/-!
## Error carried between consecutive prefix lengths
-/

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z t b r : ℝ} {i m : ℕ} {hk : 1550 ≤ K k}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Expansion (freq tapeC vel tapeC_real freq_deriv sin_size imag_angle norm_angle along_disk
  small_cosh err err_zero vel_le vel_norm scale0)

variable {h : ℕ} {Z : ℂ}
theorem norm_K (hk : 1550 ≤ K k) : ‖(K k:ℂ)‖ ≤ M k := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith only [hk]),M_eq]
  linarith only

theorem freq_change (hk : 1550 ≤ K k) (hc : ∀ y : ℝ, |y| ≤ 6.284*r → cosh y ≤ b)
    (hZ : ‖Z-(t:ℂ)‖ ≤ r) :
    ‖freq k Z - freq k (t:ℂ)‖ ≤ M k * b * 6.284 * ‖Z-(t:ℂ)‖ := by
  apply along_disk (freq_deriv k) _ hZ
  intro z hz
  have hs := (sin_size _).trans (hc _ (imag_angle hz))
  rw [norm_mul,norm_mul,norm_neg,← mul_assoc]
  exact mul_le_mul (mul_le_mul (norm_K hk) hs (norm_nonneg _) (sizeP hk).le)
    norm_angle (norm_nonneg _) (mul_nonneg (sizeP hk).le ((norm_nonneg _).trans hs))

theorem freq_close (hk : 1550 ≤ K k) (hZ : ‖Z-(t:ℂ)‖ ≤ 0.0012) :
    ‖freq k Z - freq k (t:ℂ)‖ ≤ 6.4 * M k * ‖Z-(t:ℂ)‖ := by
  apply (freq_change hk (fun _ h => small_cosh (h.trans (by norm_num))) hZ).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [sizeP hk]) (norm_nonneg _)

theorem tape_wall (k x y : ℝ) (i : ℕ) : ‖tapeC k x (y:ℂ) i‖+1 ≤ wall k x y i := by
  rw [tapeC_real,Complex.norm_real,Real.norm_eq_abs]
  exact wall_coeff _ _ _ _

def slope (k x y : ℝ) (m i : ℕ) := scale0 k x y m * amp k x y m i

variable (H : Entry k x y m)
include H

theorem Entry_base : 0 < scale0 k x y m := H.nz

theorem slope_pos (i : ℕ) : 0 < slope k x y m i :=
  mul_pos H.nz (amp_pos H.hi _ _ _ _)

theorem slope_step (i : ℕ) :
    wall k x y (i+1) * slope k x y m i ^ 2 ≤ 0.886 * slope k x y m (i+1) ^ 2 := by
  rw [slope,slope,mul_pow,mul_pow,mul_left_comm,mul_left_comm (0.886:ℝ)]
  exact mul_le_mul_of_nonneg_left (amp_step H.hi x y m i) (sq_nonneg _)

theorem slope_tiny (hi : i < m)
    (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ M k / 20000 * radiusFactor k x y m i) :
    slope k x y m i * ‖Z-(y:ℂ)‖ ≤ 17.7/20000 := by
  rw [slope,mul_comm (scale0 _ _ _ _),mul_assoc]
  exact (mul_le_mul_of_nonneg_left hZ (amp_pos H.hi x y m i).le).trans (amp_distance H.hi _ _ hi)

def price (k x y : ℝ) (m i : ℕ) (Z : ℂ) :=
  M k * slope k x y m i ^ 2 * ‖Z - (y:ℂ)‖

def Spent (k x y : ℝ) (m i : ℕ) (Z : ℂ) :=
  wall k x y i * err (tapeC k x Z) (tapeC k x (y:ℂ)) i ≤
    (cost k x y m i - 6.4 * limit k x y m i ^ 2) * price k x y m i Z

theorem price_nn (i : ℕ) (Z : ℂ) : 0 ≤ price k x y m i Z :=
  mul_nonneg (mul_nonneg (sizeP H.hi).le (sq_nonneg _)) (norm_nonneg _)

theorem spend_zero (Z : ℂ) : Spent k x y m 0 Z := by
  rw [Spent,err_zero,mul_zero]
  apply mul_nonneg _ (price_nn H 0 Z)
  unfold cost limit Rhythm.gauge
  generalize decay k x y m 0 = w
  rcases le_total w 0.05 with hh|hh
  · rw [max_eq_right hh]; linarith only [sq_nonneg w]
  rw [max_eq_left hh]; linarith only [sq_nonneg (w-0.05),sq_nonneg w]

theorem spend_step
    (he : err (tapeC k x Z) (tapeC k x (y:ℂ)) (i+1) ≤ cost k x y m i * price k x y m i Z) :
    Spent k x y m (i+1) Z := by
  apply (mul_le_mul_of_nonneg_left he (wall_pos _ _ _ _).le).trans
  have hl := mul_le_mul_of_nonneg_left (slope_step H i)
    (mul_nonneg (cost_nn k x y m i) (mul_nonneg (sizeP H.hi).le (norm_nonneg (Z-(y:ℂ)))))
  have hh := mul_le_mul_of_nonneg_right (cost_step H.hi x y m i) (price_nn H (i+1) Z)
  unfold price at *
  linarith only [hl,hh]

theorem slope_scale (hi : i < m)
    (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ M k / 20000 * radiusFactor k x y m i)
    (he : Spent k x y m i Z) :
    ‖vel (tapeC k x Z) i‖ ≤ limit k x y m i*slope k x y m i := by
  have hp := slope_pos H i
  have hb : _ ≤ slope k x y m i * Rhythm.gauge k x y m i := H.before i hi
  have hs := mul_le_mul_of_nonneg_left (slope_tiny H hi hZ) hp.le
  have ht : err (tapeC k x Z) (tapeC k x (y:ℂ)) i ≤ 0.18*slope k x y m i := by
    apply le_of_mul_le_mul_left _ (wall_pos k x y i)
    apply he.trans
    have hl : decay k x y m i ≤ limit k x y m i := by
      apply (le_max_left _ (0.05:ℝ)).trans
      exact le_add_of_nonneg_right (by norm_num)
    have hb : cost k x y m i - 6.4 * limit k x y m i ^ 2 ≤ 29.2 := by
      have hd : 0 ≤ decay k x y m i := (pw_pos _ _).le
      have hq := decay_small H.hi x y hi
      have hl' : decay k x y m i + 0.18 ≤ limit k x y m i :=
        add_le_add (le_max_left _ (0.05:ℝ)) le_rfl
      unfold cost
      linarith only [pow_le_pow_left₀ (by linarith only [hd]) hl' 2, mul_le_mul_of_nonneg_right hq hd,hq]
    apply (mul_le_mul_of_nonneg_right hb (price_nn H i Z)).trans
    have hm := mul_le_mul_of_nonneg_right (wall_base k x y i)
      (mul_nonneg (sq_nonneg (slope k x y m i)) (norm_nonneg (Z-(y:ℂ))))
    unfold price
    linarith only [hm,mul_le_mul_of_nonneg_left hs (wall_pos k x y i).le,
      mul_pos (wall_pos k x y i) hp]
  have hv := vel_le (tapeC k x Z) (tapeC k x (y:ℂ)) i
  rw [vel_norm,scale0] at hv
  unfold limit
  linarith only [hv,hb,ht]

end StandardMapModerateThreshold.Beam

/-!
## Perturbed velocity on the complex disks
-/

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y : ℝ} {i m : ℕ}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Zoom (qn)
open Expansion (tapeC vel pos tracks_real displacement err scale0)

variable {Z : ℂ}
variable (H : Entry k x y m)
include H

theorem local_step (hi : i < m)
    (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ M k / 20000 * radiusFactor k x y m i)
    (he : ∀ U : ℂ, ‖U-(y:ℂ)‖ ≤ ‖Z-(y:ℂ)‖ → Spent k x y m i U) :
    err (tapeC k x Z) (tapeC k x (y:ℂ)) (i+1) ≤ cost k x y m i * price k x y m i Z := by
  have hs (U : ℂ) (hu : ‖U-(y:ℂ)‖ ≤ ‖Z-(y:ℂ)‖) :
      ‖vel (tapeC k x U) i‖ ≤ limit k x y m i*slope k x y m i :=
    slope_scale H hi ((mul_le_mul_of_nonneg_left hu (Entry_base H).le).trans hZ) (he U hu)
  have hd := displacement k x i hs (le_refl ‖Z-(y:ℂ)‖)
  have ha : limit k x y m i*slope k x y m i * ‖Z-(y:ℂ)‖ ≤ 0.0012 := by
    rw [mul_assoc]
    exact (mul_le_mul (limit_max H.hi x y hi) (slope_tiny H hi hZ)
      (mul_nonneg (slope_pos H i).le (norm_nonneg _)) (by norm_num)).trans (by norm_num)
  have hc : ‖tapeC k x Z i - tapeC k x (y:ℂ) i‖ ≤
      6.4 * M k * (limit k x y m i*slope k x y m i * ‖Z-(y:ℂ)‖) := by
    rw [tapeC,tapeC,(tracks_real k x i y).1]
    exact (freq_close H.hi (hd.trans ha)).trans
      (mul_le_mul_of_nonneg_left hd (by have := sizeP H.hi; positivity))
  apply (Expansion.advance _ _ (tape_wall k x y i)).trans
  have ht := mul_le_mul hc (hs Z le_rfl) (norm_nonneg _) ((norm_nonneg _).trans hc)
  have hp := he Z le_rfl
  unfold Spent price at hp
  unfold price
  linarith only [hp,ht]

theorem local_bound (hi : i < m) (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤
    M k / 20000 * radiusFactor k x y m i) :
    err (tapeC k x Z) (tapeC k x (y:ℂ)) (i+1) ≤ cost k x y m i * price k x y m i Z := by
  induction i generalizing Z with
  | zero => exact local_step H hi hZ (fun U _ => spend_zero H U)
  | succ i ih =>
    apply local_step H hi hZ
    intro U hu
    have ha := ((mul_le_mul_of_nonneg_left hu (Entry_base H).le).trans hZ).trans
      (mul_le_mul_of_nonneg_left (radius_mono H.hi x y m (Nat.le_succ i))
        (div_nonneg (sizeP H.hi).le (by norm_num)))
    exact spend_step H (ih (by omega) ha)

theorem local_velocity (hi : i < m) (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤
    M k / 20000 * radiusFactor k x y m i) :
    ‖vel (tapeC k x Z) i‖ ≤ 1.18*slope k x y m i := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (limit_max H.hi x y hi) (slope_pos H i).le)
  apply slope_scale H hi hZ
  cases i with
  | zero => exact spend_zero H _
  | succ i =>
    have ha := hZ.trans (mul_le_mul_of_nonneg_left (radius_mono H.hi x y m (Nat.le_succ i))
      (div_nonneg (sizeP H.hi).le (by norm_num)))
    exact spend_step H (local_bound H (by omega) ha)
theorem local_coeff (hi : i < m) (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤
    M k / 20000 * radiusFactor k x y m i) :
    ‖tapeC k x Z i - tapeC k x (y:ℂ) i‖ ≤ 0.00756 * M k := by
  have hd := displacement k x i (fun U hu => local_velocity H hi
    ((mul_le_mul_of_nonneg_left hu (Entry_base H).le).trans hZ)) (le_refl ‖Z-(y:ℂ)‖)
  have hc : ‖pos k x Z i - (qn k x y i:ℂ)‖ ≤ 0.00118 :=
    hd.trans (by linarith only [slope_tiny H hi hZ])
  rw [tapeC,tapeC,(tracks_real k x i y).1]
  exact (freq_close H.hi (hc.trans (by norm_num))).trans (by
    linarith only [mul_le_mul_of_nonneg_left hc (sizeP H.hi).le,sizeP H.hi])

end StandardMapModerateThreshold.Beam
