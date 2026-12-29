module

public import StandardMapModerateThreshold.Beam.Rates

/-!
# The boundary value before the last two sites
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y t C R B : ℝ} {m : ℕ} {hk : 1550 ≤ K k}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt

variable {h : ℕ}

open Expansion (Approx root)

def patch (x : ℝ) := {t : ℝ | |t-x| ≤ 9}
def Centered (x : ℝ) := |x| ≤ 9.02

theorem Centered.bound (hx : Centered x) (ht : t ∈ patch x) :
    |t| ≤ 18.02 := by
  exact (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub t x)).trans (by linarith only [show |x| ≤ 9.02 from hx,
    show |t-x| ≤ 9 from ht])

namespace Arm

variable (u : Arm k B)

def early (t : ℝ) := K k * B^2 * root k u.x (u.realArg t) u.m

open Polynomial

theorem early_approx (hx : Centered x) :
    Approx 101 u.early (patch x) 3e-23 := by
  have hp := u.bp
  have hm := sizeP u.hi
  have hk : 0 < K k := by linarith only [u.hi]
  let w := 18.02 / B
  have hw : 0 < w := by unfold w; positivity
  have hs : u.S*w ≤ 0.035 := by
    have he : u.S/B * 18.02 ≤ 0.035 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hp]
      have h : M k*u.S ≤ 3*u.V := u.entry.fast
      linarith only [h,mul_le_mul_of_nonneg_right (size_min u.hi) u.sp.le,show M k*u.S ≤ 3*B from u.max,u.sp]
    unfold w
    exact le_trans (by ring_nf; exact le_rfl) he
  let R := Polynomial.C u.y + Polynomial.C (u.side/B)*X
  have hd : R.natDegree ≤ 1 := natDegree_add_le_of_degree_le (by simp)
    ((natDegree_C_mul_le _ _).trans natDegree_X.le)
  let Q := firstPoly k u.x u.y u.m
  refine ⟨Polynomial.C (K k*B^2) * Q.comp R, (natDegree_C_mul_le _ _).trans
    (natDegree_comp_le.trans ((Nat.mul_le_mul (first_degree _ _ _ _) hd).trans (by decide))),?_⟩
  intro t ht'
  have he : R.eval t = u.realArg t := by
    rw [realArg]; simp [R,div_mul_eq_mul_div]
  have ha : |u.realArg t - u.y| ≤ w := by
    rw [realArg,add_sub_cancel_left,abs_div,abs_mul,u.unit,one_mul,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hx.bound ht') hp.le
  have hc := first_error u.entry hw hs ha
  rw [eval_mul,eval_C,eval_comp,he,early,← mul_sub,abs_mul,abs_of_pos (by positivity)]
  apply (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ K k*B^2)).trans
  have h₁ := size_min u.hi
  have h₂ := pow_le_pow_left₀ (by norm_num) h₁ 2
  have h₃ := mul_le_mul_of_nonneg_right h₂ hm.le
  unfold w
  field_simp
  have h₄ : K k ≤ M k := by rw [M_eq]; linarith only
  linarith only [h₃,h₁,hk,h₄]

end Arm

end StandardMapModerateThreshold.Beam

/-!
## Control of the phase along a complex radius
-/

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x a b r B : ℝ}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Expansion (imag_angle)

variable {h : ℕ} {v : ℝ} {Z : ℂ}

namespace Arm

variable (u : Arm k B)

theorem norm_center (hx : Centered x) (hz : ‖Z-(x:ℂ)‖ ≤ 13) : ‖Z‖ ≤ 22.02 := by
  have he := norm_sub_norm_le Z (x:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at he
  linarith only [he,hz,show |x| ≤ 9.02 from hx]

theorem rate_norm_le (hz : ‖Z‖ ≤ 22.02) :
    ‖u.rateZ Z‖ ≤ u.ρ + changeBound u.ρ * ‖Z‖ := by
  have he := norm_sub_norm_le (u.rateZ Z) (u.ρ:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos u.posρ] at he
  linarith only [he,u.disk_rate hz]

theorem phase_change (hx : Centered x) (hz : ‖Z-(x:ℂ)‖ ≤ 13) :
    ‖u.phaseZ Z - u.phaseZ x‖ ≤ 13*u.ρ+202*changeBound u.ρ := by
  apply (segment (a:=13*(u.ρ+changeBound u.ρ*9.02)) (b:=13*changeBound u.ρ*13) u.phaseZ_deriv ?_).trans
  · linarith only [u.cb_pos]
  intro v hv
  have h : ‖(x:ℂ)+(v:ℂ)*(Z-x)‖ ≤ 9.02 + v*13 := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hv.1]
    exact add_le_add hx (mul_le_mul_of_nonneg_left hz hv.1)
  have ht := u.rate_norm_le (h.trans (by linarith only [hv.2]))
  have hu := ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left h (u.cb_pos.le)) _)
  exact (mul_le_mul hu hz (norm_nonneg _) ((norm_nonneg _).trans hu)).trans_eq (by ring)

def power (r : ℝ) := 82*r+1270*changeBound r

theorem phase_im (hx : Centered x) (hz : ‖Z-(x:ℂ)‖ ≤ 13) :
    |((↑(2*π:ℝ) : ℂ) * u.phaseZ Z).im| ≤ power u.ρ := by
  have he := u.phase_change hx hz
  rw [phase_real] at he
  refine (imag_angle he).trans ?_
  unfold power
  linarith only [u.cb_pos,u.posρ]

theorem power_pos : 0 < power u.ρ := by have := u.posρ; have := u.cb_pos; unfold power; positivity
theorem power_le {r : ℝ} (hr : u.ρ ≤ r) : power u.ρ ≤ power r :=
  add_le_add (by gcongr) (mul_le_mul_of_nonneg_left
    (min_le_min (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.posρ.le hr 2) (by norm_num))
      (by linarith only [hr])) (by norm_num))

end Arm
end StandardMapModerateThreshold.Beam

/-!
## Rescaled derivatives of the preceding and following phase
-/

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x z t B : ℝ} {m : ℕ} {hk : 1550 ≤ K k}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Expansion (freq tapeC vel tapeC_real vel_real tapeC_diff cos_size)

variable {h : ℕ} {Z : ℂ}
open Expansion (vel_step prev_step)
open Decay (speed)
namespace Arm

variable (u : Arm k B)

include u in
theorem kp : 0 < K k := by linarith only [u.hi]

def cuZ (z : ℂ) := u.tapeZ z (u.m+1) / (K k:ℂ)
def cu (t : ℝ) := u.tapeAt t (u.m+1) / K k
def headZ (z : ℂ) := (M k:ℂ) * ((u.slopeSign:ℂ) * vel (u.tapeZ z) u.m / (B:ℂ))
def head (t : ℝ) := M k * u.prevRate t
def fluxZ (z : ℂ) := (u.slopeSign:ℂ) * vel (u.tapeZ z) (u.m+1+1) / (↑(K k*B:ℝ))
def flux (t : ℝ) := u.slopeSign * speed (u.tapeAt t) (u.m+1+1) / (K k*B)
def jointZ (z : ℂ) := u.headZ z * u.fluxZ z
def joint (t : ℝ) := u.head t * u.flux t

@[simp] theorem cu_real (t : ℝ) : u.cuZ t = (u.cu t:ℂ) := by
  rw [cuZ,tapeZ,arg_real,cu,tapeAt,tapeC_real,Complex.ofReal_div]

@[simp] theorem head_real (t : ℝ) : u.headZ t = (u.head t:ℂ) := by
  rw [headZ,tapeZ,arg_real,(vel_real _ _ _ _).1,head,prevRate,tapeAt,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_mul]

@[simp] theorem flux_real (t : ℝ) : u.fluxZ t = (u.flux t:ℂ) := by
  rw [fluxZ,tapeZ,arg_real,(vel_real _ _ _ _).1,flux,tapeAt,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_mul]

@[simp] theorem joint_real (t : ℝ) : u.jointZ t = (u.joint t:ℂ) := by
  rw [jointZ,head_real,flux_real,joint,Complex.ofReal_mul]

theorem cu_diff : Differentiable ℂ u.cuZ :=
  ((tapeC_diff k u.x (u.m+1)).comp (fun z => (u.arg_deriv z).differentiableAt)).div_const _

theorem head_diff : Differentiable ℂ u.headZ :=
  (((u.vel_diff u.m).const_mul _).div_const _).const_mul _

theorem flux_diff : Differentiable ℂ u.fluxZ :=
  ((u.vel_diff (u.m+1+1)).const_mul _).div_const _

theorem joint_diff : Differentiable ℂ u.jointZ := u.head_diff.mul u.flux_diff

theorem flux_formula (z : ℂ) :
    u.fluxZ z = u.cuZ z * u.rateZ z - u.headZ z/((M k:ℂ)*K k) := by
  have hp := u.bp
  have hk := u.kp
  have hm := sizeP u.hi
  rw [fluxZ,cuZ,rateZ,headZ,vel_step,prev_step,Complex.ofReal_mul]
  have h : (M k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have h' : (K k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have h'' : (B:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp

theorem head_range (hz : ‖Z‖ ≤ 22.02) :
    0.74*u.ρ ≤ ‖u.headZ Z‖ ∧ ‖u.headZ Z‖ ≤ 4*u.ρ := by
  have hm := sizeP u.hi
  rw [headZ,norm_mul,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hm,abs_of_pos u.bp,
    u.slopeSign_abs,one_mul,ρ,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  have hv : u.V ≤ M k*u.S ∧ M k*u.S ≤ 3*u.V := rapid_ratio u.entry
  rw [div_le_div_iff_of_pos_right u.bp,div_le_div_iff_of_pos_right u.bp]
  constructor
  · linarith only [hv.1,mul_le_mul_of_nonneg_left (u.vel_m hz).1 hm.le]
  linarith only [hv.2,mul_le_mul_of_nonneg_left (u.vel_m hz).2 hm.le,u.vp]

theorem head_cap (hz : ‖Z‖ ≤ 22.02) : ‖u.headZ Z‖ ≤ 4 := by
  have hm := sizeP u.hi
  rw [headZ,norm_mul,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hm,abs_of_pos u.bp,
    u.slopeSign_abs,one_mul,← mul_div_assoc,div_le_iff₀ u.bp]
  have hv : M k*u.S ≤ 3*B := u.max
  linarith only [hv,mul_le_mul_of_nonneg_left (u.vel_m hz).2 hm.le,u.bp]

theorem norm_exp : 1 ≤ exp (power u.ρ) := one_le_exp u.power_pos.le

theorem trig (z : ℂ) :
    u.cuZ z = (2:ℂ)/K k + Complex.cos ((↑(2*π:ℝ) : ℂ)*u.phaseZ z) := by
  have hk : (K k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr u.kp.ne'
  rw [cuZ,tapeZ,tapeC,freq,add_div,mul_div_cancel_left₀ _ hk,phaseZ]
  rcases eq_or_eq_neg_of_abs_eq u.orient_abs with h|h
  · simp [h]
  simp [h]

theorem norm_cu (hx : Centered x) (hz : ‖Z-(x:ℂ)‖ ≤ 13) :
    ‖u.cuZ Z‖ ≤ 1.002 * exp (power u.ρ) := by
  rw [trig]
  apply (norm_add_le _ _).trans
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos u.kp]
  have hb : ‖(2:ℂ)‖ / K k ≤ 0.002 := by
    rw [div_le_iff₀ u.kp]
    norm_num; linarith only [u.hi]
  have ht := abs_le.mp (u.phase_im hx hz)
  have hs := cos_size ((↑(2*π:ℝ) : ℂ)*u.phaseZ Z)
  rw [cosh_eq] at hs
  linarith only [hb,hs,exp_le_exp.mpr ht.2,exp_le_exp.mpr (neg_le.mp ht.1),u.norm_exp]

theorem norm_flux (hx : Centered x) (hz : ‖Z-(x:ℂ)‖ ≤ 13) :
    ‖u.fluxZ Z‖ ≤ 6 * exp (power u.ρ) := by
  rw [flux_formula]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos u.kp,abs_of_pos (sizeP u.hi)]
  have hu := norm_center hx hz
  have ht : ‖u.rateZ Z‖ ≤ 5.2 := by
    apply (u.rate_norm_le hu).trans
    have hb : changeBound u.ρ ≤ 0.099 := (min_le_right _ _).trans (by linarith only [u.maxρ])
    linarith only [u.maxρ,mul_le_mul hb hu (norm_nonneg _) (by norm_num)]
  have hh : ‖u.headZ Z‖/(M k*K k) ≤ 0.000002 := by
    rw [div_le_iff₀ (mul_pos (sizeP u.hi) u.kp)]
    linarith only [u.head_cap hu,mul_le_mul (size_min u.hi) u.hi (by norm_num) (sizeP u.hi).le]
  linarith only [hh,u.norm_exp,mul_le_mul (u.norm_cu hx hz) ht (norm_nonneg _)
    ((norm_nonneg _).trans (u.norm_cu hx hz))]

theorem norm_joint (hx : Centered x) (hz : ‖Z-(x:ℂ)‖ ≤ 13) :
    ‖u.jointZ Z‖ ≤ 24*exp (power u.ρ) := by
  rw [jointZ,norm_mul,show (24:ℝ) = 4*6 by norm_num,mul_assoc]
  exact mul_le_mul (u.head_cap (norm_center hx hz))
    (u.norm_flux hx hz) (norm_nonneg _) (by norm_num)

end Arm

end StandardMapModerateThreshold.Beam

/-!
## Clearing the two denominators before approximation
-/

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x z t a B : ℝ} {hk : 1550 ≤ K k}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt

variable {l : ℕ} {v : ℝ}
open Expansion (Disk)
open Polynomial
variable (u v : Arm k B)

def weightZ (z : ℂ) := u.jointZ z*v.jointZ z
def weight (t : ℝ) := u.joint t*v.joint t

def freeZ (c : ℝ) (z : ℂ) :=
  ((c/K k^3:ℝ):ℂ)*(u.headZ z*v.headZ z) -
  ((K k*M k:ℝ):ℂ)*(u.cuZ z*v.jointZ z+v.cuZ z*u.jointZ z)
def free (c t : ℝ) :=
  c/K k^3*(u.head t*v.head t) - K k*M k*(u.cu t*v.joint t+v.cu t*u.joint t)

def initial (a t : ℝ) := K k*B^2*a - u.early t - v.early t
def signal (a c t : ℝ) := initial u v a t * weight u v t + free u v c t

@[simp] theorem weight_real (t : ℝ) : weightZ u v t = (weight u v t:ℂ) := by
  simp only [weightZ,Arm.joint_real,weight,Complex.ofReal_mul]
@[simp] theorem free_real (c t : ℝ) : freeZ u v c t = (free u v c t:ℂ) := by
  simp only [freeZ,Arm.joint_real,Arm.head_real,Arm.cu_real,free,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_sub]

def exponent := Arm.power u.ρ + Arm.power v.ρ

theorem weight_disk (hx : Centered x) :
    Disk (weightZ u v) x 13 (576 * exp (exponent u v)) := by
  refine ⟨by norm_num,by positivity,fun z _ => (u.joint_diff.mul v.joint_diff) z,?_⟩
  intro z hz
  rw [weightZ,norm_mul,exponent,exp_add,show (576:ℝ) = 24*24 by norm_num,mul_mul_mul_comm]
  exact mul_le_mul (u.norm_joint hx hz) (v.norm_joint hx hz) (norm_nonneg _) (by positivity)

theorem free_disk (hK : K k ≤ 10000) (hx : Centered x) {c : ℝ} (hc : |c| ≤ 64) :
    Disk (freeZ u v c) x 13 (6e9 * exp (exponent u v)) := by
  refine ⟨by norm_num,by positivity,fun z _ => ?_,?_⟩
  · exact ((((u.head_diff.mul v.head_diff).const_mul _).sub
      (((u.cu_diff.mul v.joint_diff).add (v.cu_diff.mul u.joint_diff)).const_mul _))) z
  intro z hz
  have hp := sizeP u.hi
  have hk := u.kp
  have he : 1 ≤ exp (exponent u v) := one_le_exp (add_nonneg u.power_pos.le v.power_pos.le)
  have hb : |c/K k^3| ≤ 1 := by
    rw [abs_div,abs_of_pos (pow_pos hk _),div_le_iff₀ (pow_pos hk _)]
    linarith only [hc,pow_le_pow_left₀ (by norm_num) u.hi 3]
  have hm : K k*M k ≤ 1.01e8 := by
    apply (mul_le_mul hK (show M k ≤ 10004 by rw [M_eq]; linarith only [hK]) hp.le
      (by norm_num)).trans (by norm_num)
  have hu (w : Arm k B) : ‖w.headZ z‖ ≤ 4 :=
    w.head_cap (Arm.norm_center hx hz)
  have ht (w l : Arm k B) : ‖w.cuZ z*l.jointZ z‖ ≤ 24.1*exp (exponent w l) := by
    rw [norm_mul,exponent,exp_add]
    apply (mul_le_mul (w.norm_cu hx hz) (l.norm_joint hx hz) (norm_nonneg _) (by positivity)).trans
    rw [mul_mul_mul_comm]
    gcongr
    norm_num
  have hr := (norm_add_le _ _).trans (add_le_add (ht u v) (ht v u))
  rw [show exponent v u = exponent u v from add_comm _ _] at hr
  rw [freeZ]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (mul_pos hk hp)]
  have h₁ := mul_le_mul hb (mul_le_mul (hu u) (hu v) (norm_nonneg _) (by norm_num))
    (by positivity) zero_le_one
  have h₂ := mul_le_mul hm hr (norm_nonneg _) (by norm_num)
  linarith only [h₁,h₂,he]

end StandardMapModerateThreshold.Beam

/-!
## A sign detector with a degree bound independent of the two dates
-/

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y t a b C R D B : ℝ} {i n : ℕ}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt

variable {h : ℕ} {v : ℝ}
open Expansion (Disk)
open Expansion (Approx)
open Polynomial
variable (u v : Arm k B)

private theorem log_growth : 0.89 ≤ log 2.45 := by
  have he := log_le_log (by norm_num : (0:ℝ)<6) (by norm_num : (6:ℝ) ≤ 2.45^2)
  rw [show (6:ℝ) = 2*3 by norm_num,log_mul (by norm_num) (by norm_num),log_pow] at he
  push_cast at he
  linarith only [he,log_three_gt_d9,log_two_gt_d9]

private theorem power_bound (hn : t+98 ≤ 0.89*n) :
    1e42*exp t ≤ 2.45^n := by
  have he : 1e42 ≤ exp 98 := by
    rw [show (98:ℝ) = ↑(98:ℕ)*1 by norm_num,exp_natCast_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 98)
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
  rw [← exp_add,← exp_log (show (0:ℝ) < 2.45 by norm_num),← exp_natCast_mul]
  apply exp_le_exp.mpr
  linarith only [hn,mul_le_mul_of_nonneg_left log_growth (Nat.cast_nonneg (α:=ℝ) n)]

theorem constants {g : ℂ → ℂ} {p : ℝ} (D : Disk g x 13 (p*exp t)) (hp : 0 ≤ p)
    (hn : t+98 ≤ 0.89*n) :
    Approx (n-1) (fun y => (g y).re) (patch x) (p*1e-41) := by
  obtain ⟨P,hP,hq⟩ := D.chebyshev (by norm_num : (0:ℝ)<9) (by norm_num)
    (by norm_num : (1:ℝ)≤2.45) (by norm_num) n
  refine ⟨P,hP,fun y hy => (hq y hy).trans ?_⟩
  have h := mul_le_mul_of_nonneg_left (power_bound hn) hp
  field_simp
  linarith only [h,mul_nonneg hp (exp_pos t).le]

theorem initial_approx (hx : Centered x) (a : ℝ) :
    Approx 101 (initial u v a) (patch x) 6e-23 := by
  obtain ⟨P,hP,hp⟩ := u.early_approx hx
  obtain ⟨Q,hQ,hq⟩ := v.early_approx hx
  refine ⟨Polynomial.C (K k*B^2*a)-P-Q,?_,?_⟩
  · exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (by rw [natDegree_C]; decide) hP)) hQ)
  intro t ht
  rw [eval_sub,eval_sub,eval_C,initial,sub_sub_sub_comm,sub_sub_sub_cancel_left]
  apply (abs_sub _ _).trans
  rw [abs_sub_comm (u.early t)]
  exact (add_le_add (hp _ ht) (hq _ ht)).trans (by norm_num)

private theorem combination {p q w a b i : ℝ} (hp : |p-i| ≤ 6e-23)
    (hq : |q-w| ≤ 576*1e-41) (ha : |a-b| ≤ 6e9*1e-41)
    (hi : |i| ≤ 1e18) (hw : |w| ≤ 700) :
    |p*q+a-(i*w+b)| ≤ 1e-19 := by
  have he : |q| ≤ 701 := by linarith only [hw,hq,abs_sub_abs_le_abs_sub q w]
  rw [show p*q+a-(i*w+b) = ((p-i)*q+i*(q-w))+(a-b) by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) ha).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add_left (add_le_add (mul_le_mul hp he (abs_nonneg _) (by norm_num))
    (mul_le_mul hi hq (abs_nonneg _) (by norm_num))) _).trans (by norm_num)

theorem detector (hK : K k ≤ 10000) (hx : Centered x) (a : ℝ) {c : ℝ} (hc : |c| ≤ 64)
    (hn : exponent u v + 98 ≤ 0.89*n) :
    ∃ P : ℝ[X], P.natDegree ≤ 100+n ∧ ∀ t ∈ patch x, |initial u v a t| ≤ 1e18 →
      |weight u v t| ≤ 700 → |P.eval t - signal u v a c t| ≤ 1e-19 := by
  obtain ⟨A,hA,ha⟩ := initial_approx u v hx a
  obtain ⟨Q,hQ,hq⟩ := constants (weight_disk u v hx) (by norm_num) hn
  obtain ⟨R,hR,hr⟩ := constants (free_disk u v hK hx hc) (by norm_num) hn
  have hp : 1 ≤ n := by
    by_contra! hh
    rw [show n = 0 by omega,Nat.cast_zero,exponent] at hn
    linarith only [hn,u.power_pos,v.power_pos]
  refine ⟨A*Q+R,natDegree_add_le_of_degree_le ((natDegree_mul_le).trans ?_) (by omega),?_⟩
  · omega
  intro t ht hi hw
  rw [eval_add,eval_mul,signal]
  have hq' := hq t ht
  have hr' := hr t ht
  simp only [weight_real,Complex.ofReal_re] at hq'
  simp only [free_real,Complex.ofReal_re] at hr'
  exact combination (ha _ ht) hq' hr' hi hw

end StandardMapModerateThreshold.Beam
