module

public import StandardMapModerateThreshold.Beam.Tail
public import StandardMapModerateThreshold.Beam.Row

/-!
# The row immediately before the two phases
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y t b r : ℝ} {m : ℕ}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Zoom (coeff qn)
open Expansion (tapeC vel pos tapeC_real tracks_real displacement err vel_norm scale0)

variable {h : ℕ} {Z : ℂ}
open Expansion (change)
open Expansion (rapid)

variable (H : Entry k x y m)
include H

theorem rapid_pos : 0 < rapid k x y m := by
  have h : M k * scale0 k x y m ≤ 3 * rapid k x y m := H.fast
  linarith only [h,mul_pos (sizeP H.hi) (Entry_base H)]

theorem rapid_ratio : rapid k x y m ≤ M k * scale0 k x y m ∧
    M k * scale0 k x y m ≤ 3 * rapid k x y m := ⟨H.lo,H.fast⟩

theorem prior_small (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ 0.043) :
    err (tapeC k x Z) (tapeC k x (y:ℂ)) m ≤
      1.72 * scale0 k x y m * (scale0 k x y m * ‖Z-(y:ℂ)‖) := by
  apply (close_pair H (Y:=(y:ℂ)) (by norm_num [Close]) hZ).trans
  exact le_of_eq (by ring)

theorem prior_dist (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ r) (hr : r ≤ 0.043) :
    ‖vel (tapeC k x Z) m - vel (tapeC k x (y:ℂ)) m‖ ≤
      1.72 * scale0 k x y m * r :=
  (le_max_left _ _).trans ((prior_small H (hZ.trans hr)).trans
    (mul_le_mul_of_nonneg_left hZ (by have := Entry_base H; positivity)))

theorem prior_upper (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ r) (hr : r ≤ 0.043) :
    ‖vel (tapeC k x Z) m‖ ≤ (1+1.72*r) * scale0 k x y m := by
  have hm := prior_dist H hZ hr
  have ht := norm_sub_norm_le (vel (tapeC k x Z) m) (vel (tapeC k x (y:ℂ)) m)
  rw [vel_norm] at ht
  linarith only [ht,hm]

theorem prior_lower (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ r) (hr : r ≤ 0.043) :
    (1-1.72*r) * scale0 k x y m ≤ ‖vel (tapeC k x Z) m‖ := by
  have hm := prior_dist H hZ hr
  have ht := norm_sub_norm_le (vel (tapeC k x (y:ℂ)) m) (vel (tapeC k x Z) m)
  rw [vel_norm,norm_sub_rev] at ht
  linarith only [ht,hm]

theorem prior_change (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ r) (hr : r ≤ 0.043) :
    ‖pos k x Z m - (qn k x y m:ℂ)‖ ≤
      (1+1.72*r) * scale0 k x y m * ‖Z-(y:ℂ)‖ :=
  displacement k x m (fun _ hz => prior_upper H
    ((mul_le_mul_of_nonneg_left hz (Entry_base H).le).trans hZ) hr) le_rfl

theorem previous_size : |Decay.old (coeff k x y) m| ≤ scale0 k x y m := by
  cases m with
  | zero => rw [Decay.old_zero,abs_zero]; exact (Entry_base H).le
  | succ m =>
    have hi := Nat.lt_succ_self m
    have hb := H.before m hi
    have hg : Rhythm.gauge k x y (m+1) m ≤ 1 := max_le (decay_small H.hi x y hi) (by norm_num)
    rw [Decay.old_succ]
    apply hb.trans
    apply (mul_le_of_le_one_right (mul_nonneg (Entry_base H).le
      (amp_pos H.hi _ _ _ _).le) hg).trans
    apply mul_le_of_le_one_right (Entry_base H).le
    rw [amp,row,sub_self,mul_zero,pw_zero,mul_one,div_le_iff₀ (sizeP H.hi)]
    linarith only [size_min H.hi]

theorem base_freq : ‖tapeC k x (y:ℂ) m‖+1 ≤ 1.004*rapid k x y m / scale0 k x y m := by
  rw [tapeC_real,Complex.norm_real,Real.norm_eq_abs,le_div_iff₀ (Entry_base H)]
  have hh := abs_sub_abs_le_abs_sub (coeff k x y m * Decay.speed (coeff k x y) m)
    (Decay.old (coeff k x y) m)
  rw [abs_mul,← Decay.speed_succ] at hh
  change |coeff k x y m| *scale0 k x y m - _ ≤ rapid k x y m at hh
  linarith only [hh,Entry_base H,previous_size H,(rapid_ratio H).2,
    mul_le_mul_of_nonneg_right (size_min H.hi) (Entry_base H).le]

theorem end_change (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ r) (hr : r ≤ 0.043)
    (hb : ∀ t : ℝ, |t| ≤ 6.284*((1+1.72*r)*r) → cosh t ≤ b) :
    ‖vel (tapeC k x Z) (m+1) - vel (tapeC k x (y:ℂ)) (m+1)‖ ≤
      (6.284*b*(1+1.72*r)^2 * M k * scale0 k x y m+1.73*rapid k x y m)*scale0 k x y m * ‖Z-(y:ℂ)‖ := by
  have hm := sizeP H.hi
  have hs := Entry_base H
  have hv := prior_upper H hZ hr
  have hd := prior_change H hZ hr
  have hr' := le_trans (mul_nonneg hs.le (norm_nonneg _)) hZ
  have hu : 0 ≤ 1+1.72*r := by positivity
  have h₁ : ‖pos k x Z m - (qn k x y m:ℂ)‖ ≤ (1+1.72*r)*r := hd.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hZ hu)
  have hh : 0 ≤ b := (cosh_pos 0).le.trans (hb 0 (by rw [abs_zero]; positivity))
  have ht : ‖tapeC k x Z m - tapeC k x (y:ℂ) m‖ ≤ M k*b*6.284*
      ((1+1.72*r) * scale0 k x y m * ‖Z-(y:ℂ)‖) := by
    rw [tapeC,tapeC,(tracks_real k x m y).1]
    exact (freq_change H.hi hb h₁).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  apply (le_max_left _ _).trans ((Expansion.advance (tapeC k x Z) _ (base_freq H)).trans _)
  apply (add_le_add (mul_le_mul_of_nonneg_left (prior_small H (hZ.trans hr)) (by have := rapid_pos H; positivity))
    (mul_le_mul ht hv (norm_nonneg _) (by positivity))).trans
  field_simp
  linarith only [mul_nonneg (rapid_pos H).le (norm_nonneg (Z-(y:ℂ)))]

end StandardMapModerateThreshold.Beam

/-!
## The expanding row in oriented coordinates
-/

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z t C B : ℝ} {i m : ℕ} {hk : 1550 ≤ K k}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Zoom (coeff qn)
open Expansion (tapeC vel pos vel_real tracks_real pos_deriv tapeC_diff scale0)

variable {h : ℕ}

open Expansion (rapid)
open Expansion (seq_diff)
open Decay (speed)
def ratioLimit (k : ℝ) := Real.sqrt (M k/3)

theorem ratioLimit_min (hk : 1550 ≤ K k) : 22 ≤ ratioLimit k := by
  rw [ratioLimit,le_sqrt (by norm_num) (div_nonneg (sizeP hk).le (by norm_num))]
  linarith only [size_min hk]

theorem ratioLimit_pos (hk : 1550 ≤ K k) : 0 < ratioLimit k := lt_of_lt_of_le (by norm_num) (ratioLimit_min hk)
theorem ratioLimit_sq (hk : 1550 ≤ K k) : ratioLimit k ^ 2 = M k/3 := sq_sqrt (div_nonneg (sizeP hk).le (by norm_num))

structure Arm (k B : ℝ) where
  x : ℝ
  y : ℝ
  m : ℕ
  side : ℝ
  unit : |side| = 1
  entry : Entry k x y m
  max : M k * scale0 k x y m ≤ 3*B
  min : B ≤ ratioLimit k * rapid k x y m

namespace Arm

variable (u : Arm k B)

def S := scale0 k u.x u.y u.m
def V := rapid k u.x u.y u.m
def ρ := u.V / B
def realArg (h : ℝ) := u.y + u.side * h/B
def arg (z : ℂ) := (u.y:ℂ) + (u.side:ℂ)*z/(B:ℂ)
def tapeAt (h : ℝ) := coeff k u.x (u.realArg h)
def tapeZ (z : ℂ) := tapeC k u.x (u.arg z)
def slopeSign := if 0 ≤ speed (coeff k u.x u.y) (u.m+1) then (1:ℝ) else -1
def orientation := u.side*u.slopeSign
def phase (h : ℝ) := u.orientation * qn k u.x (u.realArg h) (u.m+1)
def phaseZ (z : ℂ) := (u.orientation:ℂ) * pos k u.x (u.arg z) (u.m+1)
def rate (h : ℝ) := u.slopeSign * speed (u.tapeAt h) (u.m+1) / B
def rateZ (z : ℂ) := (u.slopeSign:ℂ) * vel (u.tapeZ z) (u.m+1) / (B:ℂ)

include u
theorem hi : 1550 ≤ K k := u.entry.hi
theorem sp : 0 < u.S := Entry_base u.entry
theorem vp : 0 < u.V := rapid_pos u.entry
theorem bound : u.V ≤ 3*B := (rapid_ratio u.entry).1.trans u.max
theorem bp : 0 < B := by linarith only [u.vp,u.bound]
theorem posρ : 0 < u.ρ := div_pos u.vp u.bp
theorem maxρ : u.ρ ≤ 3 := (div_le_iff₀ u.bp).mpr u.bound
theorem minρ : 1 ≤ u.ρ * ratioLimit k := by
  rw [ρ,div_mul_eq_mul_div,one_le_div u.bp,mul_comm]
  exact u.min

theorem slopeSign_abs : |u.slopeSign| = 1 := by unfold slopeSign; split <;> norm_num

theorem orient_abs : |u.orientation| = 1 := by rw [orientation,abs_mul,u.unit,u.slopeSign_abs,mul_one]
theorem orient_side : u.orientation*u.side = u.slopeSign := by
  rw [orientation,mul_right_comm,← sq,← sq_abs,u.unit,one_pow,one_mul]

@[simp] theorem real_zero : u.realArg 0 = u.y := by simp [realArg]
@[simp] theorem arg_real (t : ℝ) : u.arg (t:ℂ) = (u.realArg t:ℂ) := by simp [arg,realArg]
@[simp] theorem arg_zero : u.arg 0 = (u.y:ℂ) := by simp [arg]
@[simp] theorem phase_real (t : ℝ) : u.phaseZ (t:ℂ) = (u.phase t:ℂ) := by
  rw [phaseZ,arg_real,(tracks_real _ _ _ _).1,phase,Complex.ofReal_mul]
@[simp] theorem rate_real (t : ℝ) : u.rateZ (t:ℂ) = (u.rate t:ℂ) := by
  rw [rateZ,tapeZ,arg_real,(vel_real _ _ _ _).1,rate,tapeAt,Complex.ofReal_div,Complex.ofReal_mul]
@[simp] theorem rate_zero : u.rate 0 = u.ρ := by
  rw [rate,tapeAt,real_zero,ρ,V,rapid,scale0,slopeSign]
  split
  next h => rw [abs_of_nonneg h,one_mul]
  next h => rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]

theorem norm_arg (z : ℂ) : ‖u.arg z - (u.y:ℂ)‖ = ‖z‖ / B := by
  rw [arg,add_sub_cancel_left,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,u.unit,one_mul,abs_of_pos u.bp]

theorem real_size (h : ℝ) : u.S * |u.realArg h-u.y| = u.S * |h| / B := by
  rw [realArg,add_sub_cancel_left,abs_div,abs_mul,u.unit,one_mul,abs_of_pos u.bp,mul_div_assoc]

theorem rate_dist (z : ℂ) : ‖u.rateZ z - (u.ρ:ℂ)‖ =
    ‖vel (u.tapeZ z) (u.m+1) - vel (tapeC k u.x (u.y:ℂ)) (u.m+1)‖ / B := by
  rw [← rate_zero,← rate_real,rateZ,rateZ,Complex.ofReal_zero,tapeZ,tapeZ,arg_zero,← sub_div,← mul_sub,
    norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos u.bp,u.slopeSign_abs,one_mul]

theorem phase_deriv (h : ℝ) : HasStrictDerivAt u.phase (u.rate h) h := by
  have ha : HasStrictDerivAt u.realArg (u.side/B) h := by
    simpa only [realArg,mul_one] using!
      (((hasStrictDerivAt_id (𝕜 := ℝ) h).const_mul u.side).div_const B).const_add u.y
  convert (((Zoom.derivs k u.x (u.realArg h) (u.m+1)).1.comp h ha).const_mul u.orientation)
    using 1 <;> try rfl
  rw [rate,tapeAt,← u.orient_side]
  ring

theorem arg_deriv (z : ℂ) : HasDerivAt u.arg ((u.side:ℂ)/B) z := by
  simpa only [arg,mul_one] using!
    (((hasDerivAt_id' z).const_mul (u.side:ℂ)).div_const (B:ℂ)).const_add (u.y:ℂ)

theorem phaseZ_deriv (z : ℂ) : HasDerivAt u.phaseZ (u.rateZ z) z := by
  convert (((pos_deriv k u.x (u.arg z) (u.m+1)).1.comp z (u.arg_deriv z)).const_mul
    (u.orientation:ℂ)) using 1 <;> try rfl
  rw [rateZ,tapeZ,← u.orient_side,Complex.ofReal_mul]
  ring

theorem vel_diff (i : ℕ) :
    Differentiable ℂ (fun z => vel (u.tapeZ z) i) :=
  (seq_diff (C := u.tapeZ) (fun i => (tapeC_diff k u.x i).comp
    (fun z => (u.arg_deriv z).differentiableAt)) 1 0 i).1

theorem rateZ_diff : Differentiable ℂ u.rateZ :=
  ((u.vel_diff (u.m+1)).const_mul _).div_const _
def previous (h : ℝ) := u.orientation * qn k u.x (u.realArg h) u.m
def prevRate (h : ℝ) := u.slopeSign * speed (u.tapeAt h) u.m / B

theorem previous_deriv (h : ℝ) : HasStrictDerivAt u.previous (u.prevRate h) h := by
  have ha : HasStrictDerivAt u.realArg (u.side/B) h := by
    simpa only [realArg,mul_one] using!
      (((hasStrictDerivAt_id (𝕜 := ℝ) h).const_mul u.side).div_const B).const_add u.y
  convert (((Zoom.derivs k u.x (u.realArg h) u.m).1.comp h ha).const_mul u.orientation)
    using 1 <;> try rfl
  rw [prevRate,tapeAt,← u.orient_side]
  ring

end Arm

end StandardMapModerateThreshold.Beam

/-!
## Real bounds without summing relative errors at the last step
-/

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z t a b s B : ℝ} {m : ℕ} {hk : 1550 ≤ K k}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Zoom (coeff qn)
open Expansion (pos vel_real tracks_real pos_deriv err scale0)

variable {h : ℕ} {v : ℝ} {Z : ℂ}
open Expansion (change)
open Expansion (rapid)
open Decay (speed)
open Decay (speed_succ)

variable {p q w V X : ℝ}
theorem Arm.segment {F G : ℂ → ℂ} {X : ℂ} (h : ∀ z, HasDerivAt F (G z) z)
    (hs : ∀ v ∈ Ico (0:ℝ) 1, ‖G (X+(v:ℂ)*(Z-X))‖ * ‖Z-X‖ ≤ a+b*v) :
    ‖F Z - F X‖ ≤ a+b/2 := by
  let f := fun z => F (X+z*(Z-X)) - F X
  have hd (z : ℂ) : HasDerivAt f (G (X+z*(Z-X)) * (Z-X)) z := by
    have hh := ((hasDerivAt_id' z).mul_const (Z-X)).const_add X
    simpa only [one_mul] using! ((h _).comp z hh).sub_const (F X)
  have hg (v : ℝ) : HasDerivAt (fun v : ℝ => a*v+b/2*v^2) (a+b*v) v := by
    convert ((hasDerivAt_id' v).const_mul a).add (((hasDerivAt_id' v).pow 2).const_mul (b/2)) using 1
    norm_num; ring
  have he := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f:=fun s : ℝ => f s) (a:=0) (b:=1) (show Continuous (fun s : ℝ => f s) from continuous_iff_continuousAt.mpr
      (fun s => (hd s).comp_ofReal.continuousAt)).continuousOn
    (fun s _ => (hd s).comp_ofReal.hasDerivWithinAt) (B:=fun v : ℝ => a*v+b/2*v^2)
    (by simp [f]) hg (fun v hv => by rw [norm_mul]; exact hs v hv)
    (x:=1) (right_mem_Icc.mpr zero_le_one)
  simpa [f] using he

private theorem reverse {M s t v V o a y z : ℝ}
    (hs : 0 < |s|) (hab : M * |s| ≤ 3*|v|) (ho : |o| ≤ |s|)
    (hu : |t-s| ≤ 0.214*|s|) (hw : |a-o| ≤ 0.214*|s|)
    (hy : |y-z| ≤ 0.244*M) (hv : v = z*s-o) (hV : V = y*t-a)
    (hM : 1554 ≤ M) :
    0.20 * |v| ≤ (if 0 ≤ v then (1:ℝ) else -1)*V ∧
      (if 0 ≤ v then (1:ℝ) else -1)*V ≤ 2.11 * |v| := by
  let e := t/s
  have eh : |e-1| ≤ 0.214 := by
    rw [show e-1=(t-s)/s by unfold e; rw [sub_div,div_self (abs_pos.mp hs)],
      abs_div,div_le_iff₀ hs]; exact hu
  have hh : 0.786 ≤ e ∧ e ≤ 1.214 := by constructor <;> linarith only [abs_le.mp eh]
  have eq : V-e*v = e*((y-z)*s) + ((e-1)*o - (a-o)) := by
    rw [hV,hv]
    unfold e
    have hn := abs_pos.mp hs
    field_simp
    ring
  have he : |(e-1)*o - (a-o)| ≤ 0.428*|s| := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact (add_le_add (mul_le_mul eh ho (abs_nonneg _) (by norm_num)) hw).trans (by linarith only)
  have hk : |(y-z)*s| ≤ 0.732*|v| := by
    rw [abs_mul]; linarith only [mul_le_mul_of_nonneg_right hy hs.le,hab]
  have ht : |V-e*v| ≤ e*(0.732*|v|)+0.428*|s| := by
    rw [eq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by linarith only [hh] : 0 < e)]
    exact add_le_add (mul_le_mul_of_nonneg_left hk (by linarith only [hh])) he
  have hl := mul_le_mul_of_nonneg_right hh.1 (abs_nonneg v)
  have hr := mul_le_mul_of_nonneg_right hh.2 (abs_nonneg v)
  have hf := mul_le_mul_of_nonneg_right hM hs.le
  split
  next h =>
    rw [abs_of_nonneg h] at hab hl hr ht ⊢
    constructor <;> linarith only [hab,hl,hr,abs_le.mp ht,hf,hs]
  next h =>
    rw [abs_of_neg (lt_of_not_ge h)] at hab hl hr ht ⊢
    constructor <;> linarith only [hab,hl,hr,abs_le.mp ht,hf,hs]

variable (H : Entry k x y m)
include H

theorem drift (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ 0.035) :
    ‖pos k x Z m - (qn k x y m:ℂ)‖ ≤ 0.035+0.0075/2 := by
  rw [← (tracks_real k x m y).1]
  apply Arm.segment (fun _ => (pos_deriv k x _ m).1)
  intro v hv
  have he : scale0 k x y m * ‖(y:ℂ)+(v:ℂ)*(Z-y)-y‖ ≤ v * 0.035 := by
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv.1,
      mul_left_comm]
    exact mul_le_mul_of_nonneg_left hZ hv.1
  have ha := prior_upper H he (by linarith only [hv.2])
  apply (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
  rw [mul_assoc]
  linarith only [mul_le_mul_of_nonneg_left hZ
    (by linarith only [hv.1] : 0 ≤ 1+1.72*(v*0.035)),hv.1]

theorem tape_drift (ht : scale0 k x y m * |t-y| ≤ 0.035) :
    |coeff k x t m - coeff k x y m| ≤ 0.244*M k := by
  have hz : scale0 k x y m * ‖(t:ℂ)-(y:ℂ)‖ ≤ 0.035 := by
    rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have h := drift H hz
  rw [(tracks_real _ _ _ _).1,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  have hc (p q : ℝ) : |cos (2*π*p)-cos (2*π*q)| ≤ 6.284*|p-q| := by
    apply (abs_cos_sub_cos_le _ _).trans
    rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    exact mul_le_mul_of_nonneg_right (by linarith only [pi_lt_d4]) (abs_nonneg _)
  rw [Zoom.coeff_eq,Zoom.coeff_eq]
  change |2+K k*cos _-(2+K k*cos _)| ≤ _
  have hp : 0 < K k := by linarith only [H.hi]
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hp,M_eq]
  linarith only [mul_le_mul_of_nonneg_left (hc (qn k x t m) (qn k x y m)) hp.le,
    mul_le_mul_of_nonneg_left h hp.le,hp]

theorem real_bounds (ht : scale0 k x y m * |t-y| ≤ 0.035) :
    let w := if 0 ≤ speed (coeff k x y) (m+1) then (1:ℝ) else -1
    0.20 * rapid k x y m ≤ w*speed (coeff k x t) (m+1) ∧
      w*speed (coeff k x t) (m+1) ≤ 2.11 * rapid k x y m := by
  have hz : scale0 k x y m * ‖(t:ℂ)-(y:ℂ)‖ ≤ 0.035 := by
    rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have he := (prior_small H (hz.trans (by norm_num))).trans
    (show _ ≤ 0.214 * scale0 k x y m by linarith only [mul_le_mul_of_nonneg_left hz (Entry_base H).le,Entry_base H])
  rw [err,(vel_real _ _ _ _).1,(vel_real _ _ _ _).1,(vel_real _ _ _ _).2,(vel_real _ _ _ _).2,
    ← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at he
  exact reverse (Entry_base H) (rapid_ratio H).2 (previous_size H)
    he.1 he.2 (tape_drift H ht) (speed_succ _ _) (speed_succ _ _) (size_min H.hi)

end StandardMapModerateThreshold.Beam

/-!
## Bounds on the two rescaled derivatives
-/

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k y t a b r C D B : ℝ} {m : ℕ}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Expansion (vel)

variable {h : ℕ} {Z : ℂ}
open Expansion (change)
open Expansion (cosh_estimate)

namespace Arm

variable (u : Arm k B)
theorem rate_cont : Continuous u.rate := by
  have ht : u.rate = fun t : ℝ => (u.rateZ t).re := by ext1; simp
  rw [ht]
  exact Complex.continuous_re.comp (u.rateZ_diff.continuous.comp Complex.continuous_ofReal)

theorem small (hz : ‖Z‖ ≤ a) : u.S*‖u.arg Z-(u.y:ℂ)‖ ≤ 3*(a/M k) := by
  rw [norm_arg,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ u.bp (sizeP u.hi)]
  have hm : M k*u.S ≤ 3*B := u.max
  linarith only [mul_le_mul_of_nonneg_right hm (norm_nonneg Z),
    mul_le_mul_of_nonneg_left hz u.bp.le]

def changeBound (r : ℝ) := Min.min (0.0487*r^2) (0.0453+0.0034*r)
theorem cb_pos : 0 < changeBound u.ρ := by
  have := u.posρ
  unfold changeBound; positivity

theorem disk_rate (hZ : ‖Z‖ ≤ 22.02) :
    ‖u.rateZ Z - (u.ρ:ℂ)‖ ≤ changeBound u.ρ * ‖Z‖ := by
  have hm := sizeP u.hi
  have h := (u.small hZ).trans (show 3*(22.02/M k) ≤ 0.0426 by
    rw [← mul_div_assoc,div_le_iff₀ hm]; linarith only [size_min u.hi])
  have ht := end_change u.entry h (by norm_num)
    (cosh_estimate (b:=1.07) (by norm_num) (by norm_num) (by norm_num))
  rw [rate_dist]
  apply (div_le_div_of_nonneg_right ht u.bp.le).trans
  rw [norm_arg,ρ]
  have hs := u.sp
  have hp := u.bp
  have hv := u.vp
  let D : ℝ := 6.284*1.07*(1+1.72*0.0426)^2
  have hf {C : ℝ} (hc : M k*u.S ≤ 3*C) (he : 0 < C) :
      (D*M k*u.S+1.73*u.V)*u.S ≤ 0.0453*C^2+0.0034*u.V*C := by
    have hd : D ≤ 7.8 := by unfold D; norm_num
    have hw := mul_le_mul (mul_le_mul hd hc (by positivity) (by norm_num))
      hc (by positivity) (by positivity)
    apply le_of_mul_le_mul_left _ hm
    linarith only [hw,mul_le_mul_of_nonneg_left hc hv.le,
      mul_le_mul_of_nonneg_right (size_min u.hi) (sq_nonneg C),
      mul_le_mul_of_nonneg_right (size_min u.hi) (mul_pos hv he).le,sq_nonneg C,mul_pos hv he]
  change (D*M k*u.S+1.73*u.V)*u.S*(‖Z‖/B)/B ≤ _
  rw [changeBound,min_mul_of_nonneg _ _ (norm_nonneg Z)]
  apply le_min
  · rw [← mul_div_assoc,div_div,← sq B,div_pow,← mul_div_assoc,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right (hf (C:=u.V) (rapid_ratio u.entry).2 hv) (norm_nonneg Z),
      mul_nonneg (sq_nonneg u.V) (norm_nonneg Z)]
  · have hw := mul_le_mul_of_nonneg_right (hf u.max hp) (norm_nonneg Z)
    field_simp
    linarith only [hw]

theorem real_rate (ht : |t| ≤ 18.02) :
    |u.rate t - u.ρ| ≤ 0.0487 * u.ρ^2 * |t| := by
  have he := u.disk_rate (Z:=(t:ℂ)) (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith only [ht])
  rw [rate_real,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_eq_abs] at he
  exact he.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))

theorem prior_step_size (ht : |t| ≤ 18.02) :
    u.S * |u.realArg t - u.y| ≤ 0.035 := by
  rw [u.real_size,div_le_iff₀ u.bp]
  have h : M k*u.S ≤ 3*u.V := u.entry.fast
  linarith only [h,mul_le_mul_of_nonneg_right (size_min u.hi) u.sp.le,
    show M k * u.S ≤ 3*B from u.max,u.sp,mul_le_mul_of_nonneg_left ht u.sp.le]

theorem rate_range (ht : |t| ≤ 18.02) :
    0.20*u.ρ ≤ u.rate t ∧ u.rate t ≤ 2.11*u.ρ := by
  have he := real_bounds u.entry (u.prior_step_size ht)
  rw [ρ,rate,← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right u.bp,
    div_le_div_iff_of_pos_right u.bp]
  exact he

theorem rate_pos (ht : |t| ≤ 18.02) : 0 < u.rate t :=
  lt_of_lt_of_le (mul_pos (by norm_num) u.posρ) (u.rate_range ht).1

theorem vel_m (hz : ‖Z‖ ≤ 22.02) :
    0.74*u.S ≤ ‖vel (u.tapeZ Z) u.m‖ ∧ ‖vel (u.tapeZ Z) u.m‖ ≤ 1.26*u.S := by
  have hs := (u.small hz).trans (show 3*(22.02/M k) ≤ 0.0426 by
    rw [← mul_div_assoc,div_le_iff₀ (sizeP u.hi)]; linarith only [size_min u.hi])
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) u.sp.le)
      (prior_lower u.entry hs (by norm_num))
  exact le_trans (prior_upper u.entry hs (by norm_num))
    (mul_le_mul_of_nonneg_right (by norm_num) u.sp.le)

end Arm

end StandardMapModerateThreshold.Beam
