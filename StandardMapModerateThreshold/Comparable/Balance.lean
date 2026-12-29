module

public import StandardMapModerateThreshold.Slow.Gap
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Polynomial velocities and their integrated phases
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Comparable

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x z s t B p : ℝ} {n h : ℕ} {u : Arm k B}

open Polynomial

structure Fit (u : Arm k B) (x : ℝ) where
  center : Centered k x
  poly : ℝ[X]
  deg : poly.natDegree ≤ 5
  error : ∀ t ∈ patch k x, |poly.eval t-u.rate t| ≤ 0.003*u.ρ/(M k*turns k)

theorem has_fit (u : Arm k B) (hx : Centered k x) : Nonempty (Fit u x) := by
  obtain ⟨p,hp,he⟩ := u.rate_approx hx
  exact ⟨hx,p,hp,he⟩

namespace Fit

variable (F : Fit u x)

def speed (t : ℝ) := F.poly.eval t
def phase (t : ℝ) := (∫ z in x..t, F.speed z) + u.phase x

theorem cont : Continuous F.speed := Polynomial.continuous F.poly

theorem der (t : ℝ) : HasDerivAt F.phase (F.speed t) t :=
  (intervalIntegral.integral_hasDerivAt_right (F.cont.intervalIntegrable x t)
    F.cont.stronglyMeasurable.stronglyMeasurableAtFilter F.cont.continuousAt).add_const _

theorem close (ht : t ∈ patch k x) : |F.phase t - u.phase t| ≤ 0.0015*u.ρ/M k := by
  have hm := sizeP u.hi
  have hr := u.posρ
  have hw := turns_pos u.hi
  have hh : x ∈ patch k x := by
    rw [patch,mem_ofPred_eq,sub_self,abs_zero]; positivity
  have he := (patch_convex k x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => ((F.der z).sub (u.phase_deriv z).hasDerivAt).hasDerivWithinAt)
    (fun z hz => show ‖F.speed z - u.rate z‖ ≤ _ by rw [Real.norm_eq_abs]; exact F.error z hz)
    hh ht
  have h0 : F.phase x = u.phase x := by simp [phase]
  simp only [Pi.sub_apply,Real.norm_eq_abs,h0,sub_self,sub_zero] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (show |t-x| ≤ turns k / 2 from ht)
    (by positivity)).trans_eq ?_)
  field_simp
  ring

theorem err (ht : t ∈ patch k x) :
    |F.speed t-u.rate t| ≤ 0.000000003*u.ρ := by
  apply (F.error t ht).trans
  have hm := sizeP u.hi
  have hw := turns_pos u.hi
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul (size_min u.hi) (turns_min u.hi) (by norm_num) hm.le) u.posρ.le]

theorem bounds (ht : t ∈ patch k x) :
    0.655*u.ρ ≤ F.speed t ∧ F.speed t ≤ 1.345*u.ρ := by
  have he := abs_le.mp (F.err ht)
  have hg := abs_le.mp (u.real_coarse (F.center.bound ht))
  have hd := mul_le_mul_of_nonneg_left u.maxρ u.posρ.le
  constructor <;> linarith only [he.1,he.2,hg.1,hg.2,hd,u.posρ]

theorem pos (ht : t ∈ patch k x) : 0 < F.speed t :=
  lt_of_lt_of_le (mul_pos (by norm_num) u.posρ) (F.bounds ht).1

theorem upper (ht : t ∈ patch k x) : F.speed t ≤ 1.345 :=
  (F.bounds ht).2.trans (by linarith only [u.maxρ])

theorem curve (hs : s ∈ patch k x) (ht : t ∈ patch k x) (hst : s ≤ t) :
    Curve F.phase F.speed s t :=
  ⟨hst,fun _ _ => F.der _,F.cont.continuousOn,fun _ h => F.pos (between hs ht h)⟩

end Fit

namespace Fit

variable (F : Fit u x)

include F in
theorem rate_var (hs : s ∈ patch k x) (ht : t ∈ patch k x) :
    |u.rate t-u.rate s| ≤ 0.0034*u.ρ^2 * |t-s| := by
  apply (u.rate_lip (F.center.bound hs) (F.center.bound ht)).trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [div_le_iff₀ (sizeP u.hi)]
  linarith only [mul_le_mul_of_nonneg_left (size_min u.hi) (sq_nonneg u.ρ)]

theorem variation (hs : s ∈ patch k x) (ht : t ∈ patch k x) :
    |F.speed t-F.speed s| ≤ 0.0034*u.ρ^2 * |t-s| + 0.000000006*u.ρ := by
  have h1 := F.err hs
  have h2 := F.err ht
  have h3 := F.rate_var hs ht
  rw [abs_sub_comm (F.speed s)] at h1
  linarith only [h1,h2,h3,abs_sub_le (F.speed t) (u.rate t) (F.speed s),
    abs_sub_le (u.rate t) (u.rate s) (F.speed s)]

theorem lip (hs : s ∈ patch k x) (ht : t ∈ patch k x) :
    |F.speed t-F.speed s| ≤ 0.0034 * |t-s| + 0.000000006 := by
  have h := pow_le_one₀ u.posρ.le u.maxρ (n:=2)
  linarith only [F.variation hs ht,mul_le_mul_of_nonneg_right h (abs_nonneg (t-s)),u.maxρ]

theorem speed_range {c : ℝ} (hc : 0 ≤ c) (ht : t ∈ patch k x) (ha : |t| ≤ c*turns k) :
    |F.speed t-u.ρ| ≤ 0.342*c*u.ρ^2 + 0.000000003*u.ρ := by
  apply (abs_sub_le _ (u.rate t) _).trans
  refine (add_le_add (F.err ht) (u.real_rate (F.center.bound ht))).trans ?_
  rw [add_comm,add_le_add_iff_right,div_mul_eq_mul_div,div_le_iff₀ (sizeP u.hi)]
  linarith only [mul_le_mul_of_nonneg_left (show |t| ≤ c*(0.01*M k) from ha.trans
    (mul_le_mul_of_nonneg_left (turns_factor u.hi) hc)) (sq_nonneg u.ρ)]

end Fit

end StandardMapModerateThreshold.Comparable

/-!
## Stability of both denominators under enlargement
-/

namespace StandardMapModerateThreshold.Comparable

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter Motion Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y t a B d : ℝ} {h : ℕ} {u : Arm k B}

def eps (k : ℝ) := 2/K k

theorem eps_pos (hk : 10000 ≤ K k) : 0 < eps k :=
  div_pos (by norm_num) (by linarith only [hk])

theorem eps_max (hk : 10000 ≤ K k) : eps k ≤ 0.0002 := by
  rw [eps,div_le_iff₀ (by linarith only [hk] : 0 < K k)]
  linarith only [hk]

theorem eps_one (hk : 10000 ≤ K k) : 1/M k ≤ eps k/2 := by
  rw [eps,div_right_comm]
  rw [div_self (by norm_num : (2:ℝ) ≠ 0)]
  exact one_div_le_one_div_of_le (by linarith only [hk]) (by rw [M_eq]; linarith only)

theorem eps_margin (hk : 10000 ≤ K k) : margin k ≤ 0.000605*eps k := by
  rw [eps,← mul_div_assoc,le_div_iff₀ (by linarith only [hk] : 0 < K k)]
  linarith only [margin_scale hk]

namespace Fit

variable (F : Fit u x)

theorem phase_err (ht : t ∈ patch k x) :
    |F.phase t-u.phase t| ≤ 0.00075*eps k := by
  apply (F.close ht).trans
  have he := mul_le_mul_of_nonneg_right u.maxρ (div_nonneg zero_le_one (sizeP u.hi).le)
  rw [div_eq_mul_one_div]
  linarith only [he,eps_one u.hi]

theorem near_phase (ht : t ∈ patch k x) (hy : y ∈ patch k x)
    (h : |t-y| ≤ margin k) :
    |F.phase t-F.phase y| ≤ 0.000001 := by
  have he := u.phase_lip (F.center.bound hy) (F.center.bound ht)
  linarith only [abs_sub_le (F.phase t) (u.phase t) (F.phase y),
    abs_sub_le (u.phase t) (u.phase y) (F.phase y),F.phase_err ht,
    (abs_sub_comm _ _).trans_le (F.phase_err hy),eps_max u.hi,
    he,mul_le_mul_of_nonneg_right u.maxρ (abs_nonneg (t-y)),h,margin_le u.hi]

theorem near_wave (ht : t ∈ patch k x) (hy : y ∈ patch k x)
    (h : |t-y| ≤ margin k) :
    |cosine (F.phase t)-u.wave y| ≤ 0.010*eps k := by
  apply (abs_sub_le _ (u.wave t) _).trans
  have he := wave_diff u F.center hy ht h
  have hg := mul_le_mul_of_nonneg_right u.maxρ (margin_pos u.hi).le
  have hl := trig_lip (u.phase t) (F.phase t)
  change |cosine (F.phase t) - u.wave t| ≤ _ at hl
  linarith only [he,hg,hl,F.phase_err ht,eps_margin u.hi,eps_pos u.hi]

theorem near_rate (ht : t ∈ patch k x) (hy : y ∈ patch k x)
    (h : |t-y| ≤ margin k) :
    |u.rate y / F.speed t - 1| ≤ 0.0001*eps k := by
  have hp := F.pos ht
  have hr := u.posρ
  have hm := sizeP u.hi
  have ha : |F.speed t-u.rate t| ≤ 0.000015*eps k*u.ρ := by
    apply (F.error _ ht).trans
    rw [← div_div,div_le_iff₀ (turns_pos u.hi),div_eq_mul_one_div]
    linarith only [mul_le_mul_of_nonneg_right (eps_one u.hi) hr.le,
      mul_le_mul_of_nonneg_left (turns_min u.hi) (mul_pos (eps_pos u.hi) hr).le]
  have hb : |u.rate t-u.rate y| ≤ 0.0034*u.ρ*(0.000605*eps k) := by
    refine (F.rate_var hy ht).trans (mul_le_mul ?_ (h.trans (eps_margin u.hi))
      (abs_nonneg _) (by positivity))
    linarith only [mul_le_mul_of_nonneg_right u.maxρ hr.le]
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_sub_comm]
  linarith only [ha,hb,abs_sub_le (F.speed t) (u.rate t) (u.rate y),
    mul_le_mul_of_nonneg_left (F.bounds ht).1 (eps_pos u.hi).le,mul_pos (eps_pos u.hi) hr]

end Fit

theorem perturb_rate (hd : 0 < d) (hd' : d ≤ 0.0002)
    (ht : |t-1| ≤ 0.0001*d) : |t^2-1| ≤ 0.0003*d := by
  rw [show t^2-1=(t-1)*(t+1) by ring,abs_mul]
  exact (mul_le_mul ht (show |t+1| ≤ 3 from abs_le.mpr
    ⟨by linarith only [(abs_le.mp ht).1,hd'],by linarith only [(abs_le.mp ht).2,hd']⟩)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem Fit.tight (F : Fit u x) (ht : t ∈ patch k x) (hy : y ∈ patch k x)
    (h : |t-y| ≤ margin k) (hc : u.Contribution y a)
    (hw : 0.03 ≤ |cosine (F.phase t)|) (he : t ∉ exceptional u 113) :
    |a| ≤ 0.126 := by
  have hh : 100 ≤ |potential k (u.phase t)| := by
    have hf := F.near_wave ht ht (by rw [sub_self,abs_zero]; exact (margin_pos u.hi).le)
    have hb : 0.029 ≤ |u.wave t| := by
      linarith only [hf,hw,eps_max u.hi,abs_sub_abs_le_abs_sub (cosine (F.phase t)) (u.wave t)]
    change 100 ≤ |2+K k*u.wave t|
    have hl := abs_sub_abs_le_abs_sub (K k*u.wave t) (2+K k*u.wave t)
    rw [show K k*u.wave t - (2+K k*u.wave t) = -2 by ring,abs_neg,
      abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,
      abs_of_pos (by linarith only [u.hi] : 0 < K k)] at hl
    linarith only [hl,mul_le_mul u.hi hb (by norm_num) (by linarith only [u.hi])]
  have hg : 113 < |u.future t| := lt_of_not_ge fun hg => he ⟨hh,hg⟩
  exact (hc.tight 8 (by norm_num) (by
    linarith only [future_diff u F.center hy ht h,hg,u.maxρ,
      abs_sub_abs_le_abs_sub (u.future t) (u.future y)])).trans (by norm_num)

def Fit.noise (F : Fit u x) (t y a : ℝ) :=
  u.term y a / F.speed t ^ 2 - cosine (F.phase t)

theorem Fit.noise_bound (F : Fit u x) (ht : t ∈ patch k x) (hy : y ∈ patch k x)
    (h : |t-y| ≤ margin k) (hc : u.Contribution y a) :
    |F.noise t y a - eps k| ≤ 0.011*eps k + |a| *(eps k/2) := by
  have hp : 0 < K k := by linarith only [u.hi]
  have hw : |u.wave y| ≤ 1 := abs_cos_le_one _
  have hd : |a/K k| = |a| *(eps k/2) := by
    rw [abs_div,abs_of_pos hp,eps,div_right_comm (2:ℝ),div_self (by norm_num : (2:ℝ) ≠ 0)]
    ring
  have hn : |u.wave y + eps k + a/K k| ≤ 2 := by
    have ht' := mul_le_mul hc.coarse (eps_max u.hi) (eps_pos u.hi).le (by norm_num : (0:ℝ) ≤ 2.001)
    rw [abs_le] at hw
    have hh := abs_le.mp hd.le
    exact abs_le.mpr ⟨by linarith only [hw.1,hh.1,ht',eps_pos u.hi],
      by linarith only [hw.2,hh.2,ht',eps_max u.hi]⟩
  have hi := mul_le_mul (perturb_rate (eps_pos u.hi) (eps_max u.hi) (F.near_rate ht hy h))
    hn (abs_nonneg _) (by have := eps_pos u.hi; positivity)
  rw [← abs_mul] at hi
  have he : F.noise t y a - eps k =
      ((u.rate y/F.speed t)^2 - 1)*(u.wave y + eps k + a/K k) -
        (cosine (F.phase t)-u.wave y) + a/K k := by
    rw [noise,Arm.term,div_pow,eps]; ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ hd.le)
  apply (abs_sub _ _).trans
  linarith only [hi,F.near_wave ht hy h,eps_pos u.hi]

end StandardMapModerateThreshold.Comparable

/-!
## Sign and size restrictions for a pair of waves
-/

namespace StandardMapModerateThreshold.Comparable

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter Motion Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {s t a b r w d : ℝ} {n : ℕ}

/-- `s` and `t` are the two signed denominators, `w` the shifted residual error. -/
structure Balance (d r a b s t w : ℝ) : Prop where
  dp : 0 < d
  dm : d ≤ 0.0002
  rp : 0 < r
  rm : r ≤ 1
  lo : 0.03 ≤ a
  hi : a ≤ 1
  ds : |s-a| ≤ 2.02*d
  dt : |t-b| ≤ 2.02*d
  dw : |w| ≤ 4.008*d
  nz : t ≠ 0
  sign : 1/s - r^2/t + w ≤ 0

namespace Balance

variable (h : Balance d r a b s t w)
include h

theorem left : 0 < s := by
  linarith only [(abs_le.mp h.ds).1,h.lo,h.dm]

theorem cap : s ≤ 1.001 := by
  linarith only [(abs_le.mp h.ds).2,h.hi,h.dm]

theorem small : |w*s| ≤ 4.013*d := by
  rw [abs_mul,abs_of_pos h.left]
  apply (mul_le_mul h.dw h.cap h.left.le (by have := h.dp; positivity)).trans
  linarith only [h.dp]

theorem right : 0 < t := by
  by_contra! he
  have hm := mul_le_mul_of_nonneg_right h.sign h.left.le
  rw [add_mul,sub_mul,one_div_mul_cancel h.left.ne'] at hm
  have hn := mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonneg_of_nonpos (sq_nonneg r) he) h.left.le
  linarith only [hn,hm,(abs_le.mp h.small).1,h.dm]

theorem cross : t * (1+w*s) ≤ r^2 * s := by
  have hp := h.left
  have hq := h.right
  have hm := h.sign
  field_simp at hm
  linarith only [hm]

theorem coarse : -0.0005 ≤ b ∧ b ≤ r^2 * a + 0.0019 := by
  have hr := pow_le_one₀ h.rp.le h.rm (n:=2)
  have hl : r^2 * s ≤ r^2 * a + 2.02*d := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h.ds).2 (sq_nonneg r),
      mul_le_mul_of_nonneg_right hr h.dp.le]
  have he : t ≤ 1.003 := by
    have hh := mul_le_mul_of_nonneg_left
      (show 0.999 ≤ 1+w*s by linarith only [(abs_le.mp h.small).1,h.dm]) h.right.le
    linarith only [h.cross,hh,mul_le_mul hr h.cap h.left.le zero_le_one]
  have hw : -(t*(w*s)) ≤ 4.03*d := by
    apply (neg_le_abs _).trans
    rw [abs_mul,abs_of_pos h.right]
    apply (mul_le_mul he h.small (abs_nonneg _) (by norm_num)).trans
    linarith only [h.dp]
  constructor
  · linarith only [h.right,(abs_le.mp h.dt).2,h.dm]
  linarith only [h.cross,hw,hl,(abs_le.mp h.dt).1,h.dm]

end Balance

namespace Balance

variable (h : Balance d r a b s t w)
include h

theorem down (ha : a ≤ 0.667) (hs : s ≤ a-0.92*d) (ht : b+0.92*d ≤ t) : b < a := by
  by_contra! hb
  have hn := mul_le_mul h.dw (show s ≤ 0.667 by linarith only [ha,hs,h.dp])
    h.left.le (by have := h.dp; positivity)
  have hw : 1 - 2.674*d ≤ 1+w*s := by
    linarith only [hn,mul_le_mul_of_nonneg_right (neg_le_abs w) h.left.le,h.dp]
  have hi := mul_le_mul (show a+0.92*d ≤ t by linarith only [hb,ht]) hw
    (by linarith only [h.dm]) h.right.le
  have hh := mul_le_mul_of_nonneg_right (show a+0.92*d ≤ 0.668 by linarith only [ha,h.dm]) h.dp.le
  linarith only [hi,hh,h.cross,hs,h.dp,mul_le_of_le_one_left h.left.le (pow_le_one₀ h.rp.le h.rm (n:=2))]

theorem up (ha : 0.742 ≤ a) (hb : b ≤ 1)
    (hs : s ≤ a+1.08*d) (ht : b-1.08*d ≤ t) (hw : 4*d*r-0.008*d ≤ w) : b < a := by
  by_contra! hh
  have hm : 0.549 ≤ t*s := by
    have hm := mul_le_mul (show 0.741 ≤ t by linarith only [ha,hh,ht,h.dm])
      (show 0.741 ≤ s by linarith only [ha,(abs_le.mp h.ds).1,h.dm]) (by norm_num) h.right.le
    linarith only [hm]
  have hn := mul_le_mul (show t ≤ 1.001 by linarith only [hb,(abs_le.mp h.dt).2,h.dm])
    h.cap h.left.le (by norm_num)
  have he : 2.196*d*r - 0.009*d ≤ t*(w*s) := by
    linarith only [mul_le_mul_of_nonneg_left hm (mul_pos h.dp h.rp).le,
      mul_le_mul_of_nonneg_left hn h.dp.le,
      mul_le_mul_of_nonneg_right hw (mul_pos h.right h.left).le,h.dp]
  have hg : r^2*s ≤ r*s := by
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right h.rp.le h.rm) h.left.le]
  have hs' : 2.196*d ≤ s := by linarith only [ha,h.dm,(abs_le.mp h.ds).1]
  linarith only [he,hg,h.cross,hs,ht,hh,h.dp,
    mul_le_mul_of_nonneg_right hs' (sub_nonneg.mpr h.rm)]

end Balance

end StandardMapModerateThreshold.Comparable
