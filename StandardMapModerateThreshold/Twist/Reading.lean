module

public import StandardMapModerateThreshold.Swing.Bound

/-!
# Polynomial velocities of the second phase
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Twist

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t r B : ℝ} {n : ℕ}

open Beam Ripple Swing

variable {u : Arm k B} {P : Polynomial ℝ}

def degree (r : ℝ) := (Arm.power r + 33)/0.908

structure Fit (u : Arm k B) (x : ℝ) where
  center : Centered x
  upper : K k ≤ 10000
  poly : Polynomial ℝ
  deg : (poly.natDegree:ℝ) ≤ degree u.ρ
  proxy : ℝ → ℝ
  continuous : Continuous proxy
  error : ∀ t ∈ patch x, |proxy t-u.flux t| ≤ 2e-13

private theorem growth : 0.908 ≤ log 2.48 := by
  have hh := log_le_sub_one_of_pos (show (0:ℝ)<6/2.48^2 by norm_num)
  rw [log_div (by norm_num) (by norm_num),show (6:ℝ)=2*3 by norm_num,
    log_mul (by norm_num) (by norm_num),log_pow] at hh
  push_cast at hh
  linarith only [hh,log_three_gt_d9,log_two_gt_d9]

private theorem power_bound (hn : t+33 ≤ 0.908*n) :
    2e14*exp t ≤ 2.48^n := by
  have he : 2e14 ≤ exp 33 := by
    rw [show (33:ℝ) = ↑(33:ℕ)*1 by norm_num,exp_natCast_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 33)
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
  rw [← exp_add,← exp_log (show (0:ℝ) < 2.48 by norm_num),← exp_natCast_mul]
  apply exp_le_exp.mpr
  linarith only [hn,mul_le_mul_of_nonneg_left growth (Nat.cast_nonneg (α:=ℝ) n)]

theorem has_fit (u : Arm k B) (hx : Centered x) (hK : K k ≤ 10000) : ∃ F : Fit u x, F.proxy = F.poly.eval := by
  let n := ⌈degree u.ρ⌉₊
  have hh : Arm.power u.ρ + 33 ≤ 0.908*(n:ℝ) := by
    rw [mul_comm,← div_le_iff₀ (by norm_num)]
    exact Nat.le_ceil _
  have hn : 0 < n := by
    by_contra! h
    rw [show n=0 by omega,Nat.cast_zero] at hh
    linarith only [hh,u.power_pos]
  have hf : Expansion.Disk u.fluxZ x 13 (6*exp (Arm.power u.ρ)) :=
    ⟨by norm_num,by positivity,fun z _ => u.flux_diff z,fun _ hz => u.norm_flux hx hz⟩
  obtain ⟨P,hp,he⟩ := hf.chebyshev (by norm_num : (0:ℝ)<9) (by norm_num)
    (by norm_num : (1:ℝ)≤2.48) (by norm_num) n
  have hd : 0 ≤ degree u.ρ := by unfold degree; have := u.power_pos; positivity
  refine ⟨⟨hx,hK,P,(Nat.cast_le.mpr hp).trans ?_,P.eval,P.continuous,?_⟩,rfl⟩
  · rw [Nat.cast_sub hn,Nat.cast_one]
    exact le_of_lt (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hd))
  intro t ht
  have hi := he t ht
  simp only [Arm.flux_real,Complex.ofReal_re] at hi
  apply hi.trans
  have hc := power_bound hh
  field_simp
  linarith only [hc,exp_pos (Arm.power u.ρ)]

namespace Fit
variable (F : Fit u x)

def direct (u : Arm k B) (hx : Centered x) (hK : K k ≤ 10000) : Fit u x :=
  ⟨hx,hK,0,by simp only [Polynomial.natDegree_zero,Nat.cast_zero,degree]; have := u.power_pos; positivity,
    u.flux,u.flux_cont,by intro t _; rw [sub_self,abs_zero]; norm_num⟩

def vel (t : ℝ) := K k * F.proxy t
def phase (t : ℝ) := (∫ z in x..t, F.vel z) + u.F x

theorem cont : Continuous F.vel := continuous_const.mul F.continuous

theorem der (t : ℝ) : HasDerivAt F.phase (F.vel t) t :=
  (intervalIntegral.integral_hasDerivAt_right (F.cont.intervalIntegrable x t)
    F.cont.stronglyMeasurable.stronglyMeasurableAtFilter F.cont.continuousAt).add_const _

theorem vel_err (ht : t ∈ patch x) : |F.vel t-K k*u.flux t| ≤ 2e-9 := by
  rw [vel,← mul_sub,abs_mul,abs_of_pos u.kp]
  exact (mul_le_mul F.upper (F.error t ht) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem phase_err (ht : t ∈ patch x) : |F.phase t-u.F t| ≤ 2e-8 := by
  have hh : x ∈ patch x := by rw [patch,mem_ofPred_eq,sub_self,abs_zero]; norm_num
  have he := (patch_convex x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => ((F.der z).sub (u.F_deriv z).hasDerivAt).hasDerivWithinAt)
    (fun z hz => show ‖F.vel z-K k*u.flux z‖ ≤ _ by rw [Real.norm_eq_abs]; exact F.vel_err hz)
    hh ht
  have h0 : F.phase x = u.F x := by simp [phase]
  simp only [Pi.sub_apply,Real.norm_eq_abs,h0,sub_self,sub_zero] at he
  linarith only [he,show |t-x| ≤ 9 from ht]

end Fit

end StandardMapModerateThreshold.Twist

/-!
## Transport from the exact hit to a point of the test interval
-/

namespace StandardMapModerateThreshold.Twist

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x t r s B : ℝ} {hk : 1550 ≤ K k}

open Beam Ripple Swing
open Oscillation (cosine trig_lip)

variable {m : ℝ}
variable {u : Arm k B}

theorem pot_bound (hk : 0 < K k) (t : ℝ) : |potential k t| ≤ K k+2 := by
  change |2+K k*cosine t| ≤ _
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hk,add_comm,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact add_le_add_left (mul_le_of_le_one_right hk.le (abs_cos_le_one _)) _

theorem g_speed (u : Arm k B) (ht : |t| ≤ 18.02) :
    |potential k (u.F t)*(K k*u.flux t)-u.rate t| ≤ 6.4*K k^2 := by
  apply (abs_sub _ _).trans
  have hk := u.kp
  rw [abs_mul,abs_mul,abs_of_pos hk,abs_of_pos (u.rate_pos ht)]
  have hf : |u.flux t| ≤ 6.36 := by linarith only [u.flux_bound ht,u.maxρ]
  have he := mul_le_mul (pot_bound hk (u.F t)) (mul_le_mul_of_nonneg_left hf hk.le)
    (mul_nonneg hk.le (abs_nonneg _)) (by positivity)
  linarith only [he,(u.rate_range ht).2,u.maxρ,u.hi,mul_le_mul_of_nonneg_right u.hi hk.le]

theorem g_near (u : Arm k B) (hs : |s| ≤ 18.02) (ht : |t| ≤ 18.02) (hd : |t-s| ≤ margin k) :
    |u.Gwave t-u.Gwave s| ≤ 0.00113 := by
  have he := (convex_Icc (𝕜 := ℝ) (-(18.02)) (18.02)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (u.G_deriv r).hasDerivAt.hasDerivWithinAt)
    (fun r hr => show ‖potential k (u.F r)*(K k*u.flux r)-u.rate r‖ ≤ _ by
      rw [Real.norm_eq_abs]; exact g_speed u (abs_le.mpr hr)) (abs_le.mp hs) (abs_le.mp ht)
  simp only [Real.norm_eq_abs] at he
  apply (trig_lip _ _).trans
  linarith only [he,(mul_le_mul_of_nonneg_left hd (sq_nonneg (K k))).trans (margin_scaled u.hi)]

theorem f_near (u : Arm k B) (hs : |s| ≤ 18.02) (ht : |t| ≤ 18.02) (hd : |t-s| ≤ margin k) :
    |u.Fwave t-u.Fwave s| ≤ 0.00113/K k := by
  apply (trig_lip _ _).trans
  apply (mul_le_mul_of_nonneg_left (u.F_lip hs ht) (by norm_num : (0:ℝ) ≤ 6.284)).trans
  rw [le_div_iff₀ u.kp]
  have he := (mul_le_mul_of_nonneg_left hd (sq_nonneg (K k))).trans (margin_scaled u.hi)
  linarith only [mul_le_mul_of_nonneg_left he u.posρ.le,u.maxρ]

theorem flux_near (u : Arm k B) (hs : |s| ≤ 18.02) (ht : |t| ≤ 18.02) (hd : |t-s| ≤ margin k) :
    |u.flux t-u.flux s| *K k ≤ 0.000002*u.ρ := by
  have hm : |t-s| *K k ≤ 1.81e-8 := by
    linarith only [(mul_le_mul_of_nonneg_left hd (sq_nonneg (K k))).trans (margin_scaled u.hi),
      mul_le_mul_of_nonneg_right u.hi (mul_nonneg (abs_nonneg (t-s)) u.kp.le)]
  have hw := (trig_lip _ _).trans (mul_le_mul_of_nonneg_left (u.phase_lip hs ht)
    (by norm_num : (0:ℝ) ≤ 6.284))
  have hv := mul_le_mul (hw : |u.wave t-u.wave s| ≤ _) (u.rate_range ht).2
    (u.rate_pos ht).le (le_trans (abs_nonneg _) hw)
  apply (mul_le_mul_of_nonneg_right ((u.flux_step hs ht).trans (add_le_add_left hv _)) u.kp.le).trans
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg u.ρ),u.posρ,
    mul_le_mul_of_nonneg_left u.maxρ u.posρ.le]

theorem xi_small (u : Arm k B) (ht : |t| ≤ 18.02) (hw : 0.119 ≤ |u.wave t|) :
    |u.ξ t| ≤ 0.0055 := by
  have hm := u.rate_pos ht
  have hh : 0.1176*u.rate t ≤ |u.flux t| :=
    (mul_le_mul_of_nonneg_right (by linarith only [hw] : 0.1176 ≤ |u.wave t|-0.00131)
      hm.le).trans (flux_lo ht)
  have hp : 0 < |u.flux t| := (mul_pos (by norm_num) hm).trans_le hh
  have he : u.ξ t = u.rate t / (K k*u.flux t) := by
    have hp := u.bp
    have hk := u.kp
    have hs := abs_pos.mp (by rw [u.slopeSign_abs]; norm_num : 0 < |u.slopeSign|)
    rw [Arm.ξ,Decay.old_succ,Arm.rate,Arm.flux]
    have hne : Decay.speed (u.tapeAt t) (u.m+1+1) ≠ 0 := by
      intro h
      rw [Arm.flux,h,mul_zero,zero_div,abs_zero] at hh
      linarith only [hh,hm]
    field_simp
  rw [he,abs_div,abs_mul,abs_of_pos u.kp,abs_of_pos hm,div_le_iff₀ (mul_pos u.kp hp)]
  linarith only [mul_le_mul_of_nonneg_right u.hi hp.le,hh,hm]

theorem beta_small (u : Arm k B) (h : u.regular t r) (hw : 0.01687 ≤ |u.Gwave t|) :
    |u.beta t r| ≤ 0.0665 := by
  have hc : 24.1 ≤ |u.tapeAt t (u.m+1+1+1)| := by
    rw [u.later]
    change 24.1 ≤ |2+K k*u.Gwave t|
    have ha := abs_sub_abs_le_abs_sub (K k*u.Gwave t) (-2)
    rw [abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),sub_neg_eq_add,add_comm (K k*_),
      abs_mul,abs_of_pos u.kp] at ha
    linarith only [ha,mul_le_mul u.hi hw (by norm_num) u.kp.le]
  apply (End.beyond h).trans
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hc)]
  linarith only [hc]

namespace Fit
variable (F : Fit u x)

theorem close (ht : t ∈ patch x) :
    |cosine (F.phase t)-u.Fwave t| ≤ 1.26e-7 := by
  apply (trig_lip _ _).trans
  linarith only [F.phase_err ht]

theorem hit (hs : s ∈ patch x) (ht : t ∈ patch x) (hd : |t-s| ≤ margin k) :
    |cosine (F.phase t)-u.Fwave s| ≤ 0.0024/K k := by
  apply (abs_sub_le _ (u.Fwave t) _).trans
  apply (add_le_add (F.close ht) (f_near u (F.center.bound hs) (F.center.bound ht) hd)).trans
  have := u.kp
  field_simp
  linarith only [F.upper]

theorem term_err (hs : s ∈ patch x) (ht : t ∈ patch x) (hd : |t-s| ≤ margin k)
    (hw : 0.12 ≤ |u.wave t|) (h : u.regular s r) (hg : 0.018 ≤ |u.Gwave t|) :
    |u.term s r - (cosine (F.phase t)+2/K k)| ≤ 0.075/K k := by
  have ha := F.center.bound hs
  have hb := F.center.bound ht
  have hw' : 0.119 ≤ |u.wave s| := by
    linarith only [hw,abs_sub_abs_le_abs_sub (u.wave t) (u.wave s),u.wave_near ha hb hd]
  have hg' : 0.01687 ≤ |u.Gwave s| := by
    linarith only [hg,abs_sub_abs_le_abs_sub (u.Gwave t) (u.Gwave s),g_near u ha hb hd]
  have hm : |u.adjust s r| ≤ 0.072 :=
    (u.adjusted s r).trans ((add_le_add (xi_small u ha hw') (beta_small _ h hg')).trans (by norm_num))
  rw [u.realized]
  rw [show u.Fwave s + 2/K k + u.adjust s r/K k - (cosine (F.phase t)+2/K k) =
    u.Fwave s - cosine (F.phase t) + u.adjust s r/K k by abel]
  apply (abs_add_le _ _).trans
  rw [abs_sub_comm,abs_div,abs_of_pos u.kp]
  apply (add_le_add (F.hit hs ht hd) (div_le_div_of_nonneg_right hm u.kp.le)).trans
  rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) u.kp.le

end Fit

end StandardMapModerateThreshold.Twist

/-!
## Positive orientations on regular pieces
-/

namespace StandardMapModerateThreshold.Twist

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b s B : ℝ}

open Beam Ripple Swing
open Oscillation (Curve cosine)

variable {d q : ℝ}
variable {u v : Arm k B}

structure Track (u : Arm k B) (x : ℝ) extends Fit u x where
  dir : ℝ
  unit : |dir| = 1

namespace Track
variable (F : Track u x)

def f (t : ℝ) := F.dir*F.phase t
def g (t : ℝ) := F.dir*F.vel t

theorem flip (t : ℝ) : cosine (F.f t) = cosine (F.phase t) := by
  rw [f]
  rcases eq_or_eq_neg_of_abs_eq F.unit with he|he
  · rw [he,one_mul]
  rw [he,neg_one_mul,cosine,mul_neg,cos_neg]; rfl

theorem der (t : ℝ) : HasDerivAt F.f (F.g t) t := (F.toFit.der t).const_mul _
theorem cont : Continuous F.g := continuous_const.mul F.toFit.cont
theorem abs_g (h : F.proxy = F.poly.eval) (t : ℝ) : |F.g t| = K k * |F.poly.eval t| := by
  rw [g,abs_mul,F.unit,one_mul,Fit.vel,h,abs_mul,abs_of_pos u.kp]

structure Active (t : ℝ) : Prop where
  point : t ∈ patch x
  wave : 0.12 ≤ |u.wave t|
  forward : F.dir*u.flux t = |u.flux t|

def On (a b : ℝ) := ∀ z ∈ Icc a b, F.Active z
end Track

variable {F : Track u x} {G : Track v x}

namespace Track.Active
variable (h : F.Active t)
include h

theorem bound : |t| ≤ 18.02 := F.center.bound h.point

theorem low : 0.0179*u.ρ ≤ |u.flux t| := by
  have hw : 0.11869*u.rate t ≤ |u.flux t| := by
    linarith only [flux_lo (u:=u) h.bound,
      mul_le_mul_of_nonneg_right h.wave (u.rate_pos h.bound).le]
  linarith only [hw,(u.rate_range h.bound).1,u.posρ]

theorem guarded : 0.0021*u.ρ ≤ |u.flux t| := by linarith only [h.low,u.posρ]

theorem sign : 0 < F.dir*u.flux t := by
  rw [h.forward]
  exact lt_of_lt_of_le (mul_pos (by norm_num) u.posρ) h.low

theorem g_error : |F.g t - K k * (|u.flux t|)| ≤ 2e-9 := by
  rw [← h.forward,Track.g,mul_left_comm (K k),← mul_sub,abs_mul,F.unit,one_mul]
  exact F.vel_err h.point

theorem min_speed : 0.46 ≤ F.g t := by
  have he : 0.0003043 ≤ |u.flux t| := by linarith only [u.small_lower F.upper,h.low]
  linarith only [mul_le_mul u.hi he (by norm_num) u.kp.le,(abs_le.mp h.g_error).1]

theorem pos : 0 < F.g t := lt_of_lt_of_le (by norm_num) h.min_speed

theorem forward_near (hs : s ∈ patch x) (hd : |t-s| ≤ margin k) :
    F.dir*u.flux s = |u.flux s| := by
  have he := nearby_flux F.center h.point hs hd h.guarded
  have hp := mul_pos h.sign he
  rw [show F.dir*u.flux t*(u.flux t*u.flux s) = (u.flux t)^2*(F.dir*u.flux s) by ring] at hp
  have hf := pos_of_mul_pos_right hp (sq_nonneg _)
  exact (abs_of_pos hf).symm.trans (by rw [abs_mul,F.unit,one_mul])

theorem guard_near (hs : s ∈ patch x) (hd : |t-s| ≤ margin k) : u.Guard s := by
  unfold Arm.Guard
  linarith only [Swing.nearby_flux F.center h.point hs hd h.guarded,
    Beam.guarded F.center h.point hs hd h.guarded,u.small_lower F.upper]

theorem relative (hs : s ∈ patch x) (hd : |t-s| ≤ margin k) :
    |F.g t - K k* (|u.flux s|)| ≤ 0.00012* |u.flux s| := by
  have hh : 0.01789*u.ρ ≤ |u.flux s| := by
    linarith only [h.low,u.flux_near (F.center.bound hs) h.bound hd,
      abs_sub_abs_le_abs_sub (u.flux t) (u.flux s),u.posρ]
  apply (abs_sub_le _ (K k* |u.flux t|) _).trans
  rw [← mul_sub,abs_mul,abs_of_pos u.kp]
  have hf := mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub (u.flux t) (u.flux s)) u.kp.le
  linarith only [h.g_error,hh,hf,flux_near u (F.center.bound hs) h.bound hd,u.small_lower F.upper]

end Track.Active

theorem Track.On.curve (h : F.On a b) (hab : a ≤ b) : Curve F.f F.g a b :=
  ⟨hab,fun z _ => F.der z,F.cont.continuousOn,fun z hz => (h z hz).pos⟩

theorem Track.On.sub (h : F.On a b) (ha : a ≤ s) (hb : t ≤ b) : F.On s t :=
  fun _ hz => h _ (Icc_subset_Icc ha hb hz)

theorem picked (J : Span x a b) (h : Live u a b 0.12) (F : Fit u x) :
    ∃ d : ℝ, ∃ hd : |d| = 1, (Track.mk F d hd).On a b := by
  have hn := h.ne J (by norm_num)
  have ht := left_mem_Icc.mpr J.ab
  have hh (z : ℝ) (hz : z ∈ Icc a b) := same_sign u.flux_cont ht hz hn
  rcases (hn _ ht).lt_or_gt with hl|hl
  · refine ⟨-1,by norm_num,fun z hz => ⟨J.part hz,h z hz,?_⟩⟩
    have he : u.flux z < 0 := lt_of_not_ge fun he =>
      (hh _ hz).not_ge (mul_nonpos_of_nonpos_of_nonneg hl.le he)
    exact (neg_one_mul _).trans (abs_of_neg he).symm
  refine ⟨1,by norm_num,fun z hz => ⟨J.part hz,h z hz,?_⟩⟩
  have he : 0 < u.flux z := lt_of_not_ge fun he =>
    (hh _ hz).not_ge (mul_nonpos_of_nonneg_of_nonpos hl.le he)
  exact (one_mul _).trans (abs_of_pos he).symm

theorem Track.Active.orient_eq (h : F.Active t) (e : G.Active t) (hs : s ∈ patch x)
    (hd : |t-s| ≤ margin k) : F.dir*G.dir*orient u v s = 1 := by
  rw [orient,← mul_div_assoc,mul_mul_mul_comm,h.forward_near hs hd,e.forward_near hs hd,
    ← abs_mul,div_self (abs_ne_zero.mpr (mul_ne_zero (h.guard_near hs hd).ne
      (e.guard_near hs hd).ne))]

theorem Track.Active.comp (h : F.Active t) (e : G.Active t) (hs : s ∈ patch x)
    (hd : |t-s| ≤ margin k) (hq : F.g t ≤ q*G.g t) (hp : 0 ≤ q) (hu : q ≤ 1) :
    ratio v u s ≤ q + 0.0003/K k := by
  have hr := (abs_le.mp (h.relative hs hd)).1
  have he := (abs_le.mp (e.relative hs hd)).2
  have hv := abs_pos.mpr (e.guard_near hs hd).ne
  have hh : (K k-0.00012)*|u.flux s| ≤ q*((K k+0.00012)*|v.flux s|) := by
    linarith only [hr,hq,mul_le_mul_of_nonneg_left he hp]
  rw [Beam.ratio,div_le_iff₀ hv]
  apply le_of_mul_le_mul_left (hh.trans _) (show 0 < K k-0.00012 by linarith only [u.hi])
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hv.le
  have := u.kp
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hu this.le,u.hi]

end StandardMapModerateThreshold.Twist

/-!
## A directed comparison of the two denominators
-/

namespace StandardMapModerateThreshold.Twist

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {y z R : ℝ}

open Beam Ripple Swing

variable {S T : Set ℝ} {p q σ : ℝ}
variable {c A : ℝ}

/-- Normalized inequality read at an exact hit. -/
structure Reading (K R c σ S T : ℝ) : Prop where
  base : 1550 ≤ K
  top : K ≤ 10000
  dir : |σ| = 1
  limit : 0 ≤ c
  cap : c ≤ 32
  rp : 0 < R
  bound : R ≤ 1+0.002/K
  sp : 0 < S
  sc : S ≤ 1.126
  tn : T ≠ 0
  test : -2e-7*R ≤ R^2/T-1/S+σ*c/K*R

namespace Reading

variable {h S T : ℝ} (e : Reading h R c σ S T)
include e

theorem hp : 0 < h := lt_of_lt_of_le (by norm_num) e.base

theorem rc : R ≤ 1.000002 := by
  apply e.bound.trans
  rw [← le_sub_iff_add_le',div_le_iff₀ e.hp]
  linarith only [e.base]

theorem coeff : σ*c/h*R + 2e-7*R ≤ 0.021 := by
  have hu : σ*c ≤ 32 := (mul_le_of_le_one_left e.limit (le_of_abs_le e.dir.le)).trans e.cap
  rw [div_mul_eq_mul_div,← le_sub_iff_add_le,div_le_iff₀ e.hp]
  linarith only [mul_le_mul hu e.rc e.rp.le (by norm_num),
    mul_le_mul_of_nonneg_right e.rc e.hp.le,e.base]

theorem lower : 1/S - (σ*c/h*R+2e-7*R) ≤ R^2/T := by linarith only [e.test]

theorem pos : 0 < T := by
  have hh : 0.8 ≤ 1/S := (le_div_iff₀ e.sp).mpr (by linarith only [e.sc])
  by_contra! he
  linarith only [e.lower,e.coeff,hh,div_nonpos_of_nonneg_of_nonpos (sq_nonneg R) he]

theorem mul : T ≤ R^2*S + (σ*c/h*R+2e-7*R)*T*S := by
  have he := mul_le_mul_of_nonneg_right ((le_div_iff₀ e.pos).mp e.lower) e.sp.le
  rw [sub_mul,sub_mul,mul_right_comm (1/S),one_div,inv_mul_cancel₀ e.sp.ne',one_mul] at he
  linarith only [he]

theorem upper (hy : 0 < y) (hy' : y ≤ T) (hz : S ≤ z) :
    y ≤ (R^2 + (σ*c/h*R+2e-7*R)*y)*z := by
  have hh : (1/S - (σ*c/h*R+2e-7*R))*y ≤ R^2 :=
    (le_div_iff₀ hy).mp (e.lower.trans (div_le_div_of_nonneg_left (sq_nonneg _) hy hy'))
  have hr : 1/S*y ≤ R^2+(σ*c/h*R+2e-7*R)*y := by linarith only [hh]
  rw [div_mul_eq_mul_div,one_mul] at hr
  exact ((div_le_iff₀ e.sp).mp hr).trans
    (mul_le_mul_of_nonneg_left hz ((div_pos hy e.sp).le.trans hr))

theorem rate_sq : R^2*h ≤ (h+0.002)*R := by
  have he := mul_le_mul_of_nonneg_right e.bound e.hp.le
  rw [add_mul,div_mul_cancel₀ _ e.hp.ne',one_mul] at he
  linarith only [mul_le_mul_of_nonneg_right he e.rp.le]

theorem rate_gap (hy : 0 < y) (hy' : y ≤ T) (hz : S ≤ z)
    (hu : y ≤ 1.002) (hv : z ≤ 1.002) : h*(y-z) ≤ 0.008 + σ*c*(y*z) := by
  have ha : |σ*c*y| ≤ 33 := by
    rw [abs_mul,abs_mul,e.dir,abs_of_nonneg e.limit,abs_of_pos hy,one_mul]
    exact (mul_le_mul e.cap hu hy.le (by norm_num)).trans (by norm_num)
  have hf : 0 ≤ h+0.002+σ*c*y := by linarith only [e.base,(abs_le.mp ha).1]
  have hh : (h+0.002+σ*c*y)*R ≤ h+0.005+σ*c*y := by
    apply (mul_le_mul_of_nonneg_left e.bound hf).trans
    rw [mul_add,mul_one,← mul_div_assoc,← le_sub_iff_add_le',div_le_iff₀ e.hp]
    linarith only [(abs_le.mp ha).2,e.base]
  have he : (R^2 + (σ*c/h*R+2e-7*R)*y)*h ≤ h+0.0072+σ*c*y := by
    have hc := mul_le_mul (mul_le_mul e.rc hu hy.le (by norm_num)) e.top e.hp.le (by norm_num)
    rw [add_mul,add_mul,add_mul,
      show σ*c/h*R*y*h = σ*c*y*R by have := e.hp; field_simp]
    linarith only [e.rate_sq,hh,hc]
  have h₁ := mul_le_mul_of_nonneg_right he (e.sp.le.trans hz)
  have h₂ := mul_le_mul_of_nonneg_right (e.upper hy hy' hz) e.hp.le
  linarith only [h₁,h₂,hv]

theorem small : 0 < 1/h ∧ 1/h ≤ 0.000646 :=
  ⟨one_div_pos.mpr e.hp,(div_le_iff₀ e.hp).mpr (by linarith only [e.base])⟩

theorem strict (ha : 0.002 ≤ A) (ha' : A ≤ 1)
    (hs : S ≤ A+(0.075-σ*2)/h) (ht : y+(σ*2-0.075)/h ≤ T)
    (hc : (σ = 1 ∧ c*A^2 ≤ 3.83) ∨ (σ = -1 ∧ 4.17 ≤ c*A^2)) : y < A := by
  by_contra! hh
  let p := (σ*2-0.075)/h
  have hp : |p| ≤ 0.00135 := by
    rw [show p = (σ*2-0.075)*(1/h) by unfold p; ring,abs_mul,abs_of_pos e.small.1]
    have hi : |σ*2-0.075| ≤ 2.075 := by
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp e.dir.le).1,(abs_le.mp e.dir.le).2]
    exact (mul_le_mul hi e.small.2 e.small.1.le (by norm_num)).trans (by norm_num)
  have hq : S ≤ A-p := by
    rw [show A-p = A+(0.075-σ*2)/h by unfold p; ring]
    exact hs
  have he := e.rate_gap (y:=A+p) (by linarith only [ha,(abs_le.mp hp).1])
    ((add_le_add_left hh p).trans ht) hq
    (by linarith only [ha',(abs_le.mp hp).2]) (by linarith only [ha',(abs_le.mp hp).1])
  have hn : p*h = σ*2-0.075 := div_mul_cancel₀ _ e.hp.ne'
  rw [show (A+p)*(A-p) = A^2-p^2 by ring,show A+p-(A-p) = 2*p by ring,
    show h*(2*p) = 2*(p*h) by ring,hn] at he
  rcases hc with ⟨hσ,hc⟩|⟨hσ,hc⟩
  · rw [hσ] at he
    linarith only [he,hc,mul_nonneg e.limit (sq_nonneg p)]
  have hpp : p^2 ≤ 0.00135^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp _
  rw [hσ] at he
  linarith only [he,hc,mul_le_mul e.cap hpp (sq_nonneg _) (by norm_num)]

theorem weak (hs : S ≤ 1.0014) (ht : y-0.0014 ≤ T)
    (hc : R ≤ q + 0.000002) (hq : q ∈ Icc (0:ℝ) 1) :
    y ≤ 1.026*q^2+0.0015 := by
  have he := e.mul.trans (add_le_add (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e.coeff e.pos.le) e.sp.le))
  linarith only [he,ht,mul_le_mul_of_nonneg_left hs e.pos.le,
    pow_le_pow_left₀ e.rp.le hc 2,hq.2,sq_nonneg q]

end Reading

end StandardMapModerateThreshold.Twist
