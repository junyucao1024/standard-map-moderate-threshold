module

public import StandardMapModerateThreshold.Beam.Motion

/-!
# A one-sided bound for the next velocity
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z t a b s R B : ℝ} {m : ℕ}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Zoom (coeff qn)
open Expansion (tapeC vel_real tracks_real pos_deriv err scale0)

variable {h : ℕ} {v : ℝ}
open Expansion (change)
open Decay (speed_succ)
open Zoom (coeff_eq)
open Oscillation (cosine)
open OAI.StandardMapEntropy hiding cosine
variable {d : ℝ}
variable {e : ℝ}
variable {S : ℝ}
variable (H : Entry k x y m)

private theorem speed_floor {s t v V o a y z R d : ℝ}
    (hs : 0 < |s|) (ho : |o| ≤ |s|) (hb : 0 < B)
    (hu : |t-s| ≤ 0.00333*d*|s|) (hw : |a-o| ≤ 0.00333*d*|s|)
    (hy : |y-z| * |s| ≤ (0.0364*d*(1+0.00167*d))*B)
    (hf : |s| ≤ 0.002*B) (hv : v = z*s-o) (hV : V = y*t-a)
    (hd : 0 ≤ d) (hm : d ≤ 18.02) (hr : R=|v|/B) (hg : 1 ≤ R) :
    R-(0.03642+0.00333*R)*d ≤ (if 0 ≤ v then (1:ℝ) else -1)*V/B := by
  let e := t/s
  have eh : |e-1| ≤ 0.00333*d := by
    rw [show e-1=(t-s)/s by unfold e; rw [sub_div,div_self (abs_pos.mp hs)],
      abs_div,div_le_iff₀ hs]; exact hu
  have hh := (abs_le.mp eh).1
  have eq : V-e*v = e*((y-z)*s) + ((e-1)*o - (a-o)) := by
    rw [hV,hv]
    unfold e
    have hn := abs_pos.mp hs
    field_simp
    ring
  have he : |(e-1)*o - (a-o)| ≤ 0.000014*d*B := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact (add_le_add (mul_le_mul eh ho (abs_nonneg _) (by positivity)) hw).trans
      (by linarith only [mul_le_mul_of_nonneg_left hf hd,mul_nonneg hd hb.le])
  have ht : |V-e*v| ≤ e*(0.0364*d*(1+0.00167*d)*B)+0.000014*d*B := by
    rw [eq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by linarith only [hh,hm] : 0 < e),abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hy (by linarith only [hh,hm])) he
  have ha : 0 ≤ |v| - 0.0364*d*(1+0.00167*d)*B := by
    have hy : B ≤ |v| := (one_le_div hb).mp (hr ▸ hg)
    linarith only [hy,mul_le_mul_of_nonneg_right (mul_le_mul hm
      (show 1+0.00167*d ≤ 1.031 by linarith only [hm]) (by positivity) (by norm_num)) hb.le,hb]
  have hl := mul_le_mul_of_nonneg_right hh ha
  have h₁ := mul_nonneg (sq_nonneg d) hb.le
  have h₂ := mul_nonneg (pow_nonneg hd 3) hb.le
  have h₃ := mul_nonneg hd hb.le
  rw [le_div_iff₀ hb,sub_mul,mul_right_comm _ d,add_mul, mul_assoc (0.00333:ℝ) R, (eq_div_iff hb.ne').mp hr]
  split
  next h =>
    rw [abs_of_nonneg h] at hl ⊢
    linarith only [hl,h₁,h₂,h₃,(abs_le.mp ht).1]
  next h =>
    rw [abs_of_neg (lt_of_not_ge h)] at hl ⊢
    linarith only [hl,h₁,h₂,h₃,(abs_le.mp ht).2]

include H in
theorem displacement_real (ht : scale0 k x y m * |t-y| ≤ d) (hd : d ≤ 0.035) :
    |qn k x t m-qn k x y m| ≤ d*(1+0.86*d) := by
  have hz : scale0 k x y m * ‖(t:ℂ)-(y:ℂ)‖ ≤ d := by
    rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hp := Entry_base H
  have hd' := (mul_nonneg hp.le (norm_nonneg _)).trans hz
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,← (tracks_real k x m t).1,
    ← (tracks_real k x m y).1]
  refine (Arm.segment (a:=d) (b:=1.72*d^2) (fun _ => (pos_deriv k x _ m).1) ?_).trans_eq
    (by ring)
  intro v hv
  have he : scale0 k x y m * ‖(y:ℂ)+(v:ℂ)*((t:ℂ)-y)-y‖ ≤ v * d := by
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hv.1,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hz hv.1
  have ht' := prior_upper H he ((mul_le_of_le_one_left hd' hv.2.le).trans (by linarith only [hd]))
  apply (mul_le_mul_of_nonneg_right ht' (norm_nonneg _)).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hz (by have := hv.1; positivity)).trans_eq (by ring)

namespace Arm
variable (u : Arm k B)

theorem step_scaled (t : ℝ) : u.S * |u.realArg t - u.y| ≤ 0.00193051*|t| := by
  rw [u.real_size,div_le_iff₀ u.bp]
  linarith only [mul_le_mul_of_nonneg_right (show M k*u.S ≤ 3*B from u.max) (abs_nonneg t),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (size_min u.hi) u.sp.le)
      (abs_nonneg t),mul_nonneg u.bp.le (abs_nonneg t)]

theorem last_change (ht : |t| ≤ 18.02) :
    |u.tapeAt t u.m - coeff k u.x u.y u.m| * u.S ≤ 0.0364*|t| * (1+0.00167*|t|)*B := by
  have hh := displacement_real u.entry (u.step_scaled t) (by linarith only [ht])
  have hc := second' u.hi (qn k u.x (u.realArg t) u.m) (qn k u.x u.y u.m)
  rw [tapeAt,coeff_eq,coeff_eq]
  apply (mul_le_mul_of_nonneg_right hc u.sp.le).trans
  have hb := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 6.284)
  linarith only [mul_le_mul_of_nonneg_left hb (mul_pos (sizeP u.hi) u.sp).le,
    mul_le_mul_of_nonneg_right (show M k*u.S ≤ 3*B from u.max) (abs_nonneg t),
    mul_le_mul_of_nonneg_right (show M k*u.S ≤ 3*B from u.max) (sq_nonneg |t|),mul_nonneg (abs_nonneg t) u.bp.le,
    mul_nonneg (sq_nonneg |t|) u.bp.le]

theorem floor (ht : |t| ≤ 18.02) (hr : 1 ≤ u.ρ) :
    u.ρ-(0.03642+0.00333*u.ρ)*|t| ≤ u.rate t := by
  have hz : u.S * ‖(u.realArg t:ℂ)-(u.y:ℂ)‖ ≤ 0.035 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact u.prior_step_size ht
  have he : err (tapeC k u.x (u.realArg t:ℂ)) (tapeC k u.x (u.y:ℂ)) u.m ≤
      0.00333*|t| * u.S := by
    apply (prior_small u.entry (hz.trans (by norm_num))).trans
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    change 1.72*u.S*(u.S*_) ≤ _
    linarith only [mul_le_mul_of_nonneg_left (u.step_scaled t) u.sp.le,
      mul_nonneg u.sp.le (abs_nonneg t)]
  rw [err,(vel_real _ _ _ _).1,(vel_real _ _ _ _).1,(vel_real _ _ _ _).2,(vel_real _ _ _ _).2,
    ← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at he
  have hh : u.S ≤ 0.002*B := by
    linarith only [show M k*u.S ≤ 3*B from u.max,
      mul_le_mul_of_nonneg_right (size_min u.hi) u.sp.le,u.sp]
  exact speed_floor u.sp (previous_size u.entry) u.bp he.1 he.2 (u.last_change ht) hh
    (speed_succ _ _) (speed_succ _ _) (abs_nonneg t) ht rfl hr

end Arm

end StandardMapModerateThreshold.Beam
