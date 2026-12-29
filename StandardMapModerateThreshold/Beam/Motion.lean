module

public import StandardMapModerateThreshold.Beam.Reduction
public import StandardMapModerateThreshold.Oscillation.Previous

/-!
# The set omitted by the enlarged hits
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z t a s B : ℝ} {hk : 1550 ≤ K k}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Steer (base_rule)

variable {h : ℕ} {v : ℝ}

open Oscillation (cosine len)
open OAI.StandardMapEntropy hiding cosine

def margin (k : ℝ) := 2541 * pw (base k) (-4.5)
theorem margin_pos (k : ℝ) : 0 < margin k := mul_pos (by norm_num) (pw_pos _ _)
theorem margin_small (hk : 1550 ≤ K k) : margin k ≤ 6.2e-9 := by
  have h := spacing_small (base_rule hk)
  rw [spacing] at h
  rw [margin]
  linarith only [h]

theorem margin_scaled (hk : 1550 ≤ K k) : K k^2 * margin k ≤ 0.000028 := by
  have he : pw (base k) (-2.5) ≤ 1/94000000 := (base_rule hk).cert 5 2 1 94000000
    (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)
  have hp : 0 < K k := by linarith only [hk]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le
    (by rw [M_eq]; linarith only : K k ≤ M k) 2) (margin_pos k).le).trans
  rw [← Rhythm.pw_one hk,pw_sq,margin,mul_left_comm,← pw_add,show (2:ℝ)*1+ -4.5 = -2.5 by norm_num]
  linarith only [he]

variable {u v : Arm k B}

def vacant (u v : Arm k B) (a x : ℝ) :=
  {t | ∀ y ∈ patch x, Hit u v a y → margin k ≤ |t-y|}

theorem vacant_meas (u v : Arm k B) (a x : ℝ) : MeasurableSet (vacant u v a x) := by
  have he : vacant u v a x = ⋂ y, ⋂ (_ : y ∈ patch x), ⋂ (_ : Hit u v a y),
      {t | margin k ≤ |t-y|} := by
    ext t; simp [vacant]
  rw [he]
  exact (isClosed_iInter (fun _ => isClosed_iInter (fun _ => isClosed_iInter
    (fun _ => isClosed_le continuous_const (by fun_prop))))).measurableSet

theorem near_hit (ht : t ∉ vacant u v a x) :
    ∃ y ∈ patch x, Hit u v a y ∧ |t-y| ≤ margin k := by
  simp only [vacant,mem_ofPred_eq,not_forall,exists_prop,not_le] at ht
  obtain ⟨y,hy,h,h'⟩ := ht
  exact ⟨y,hy,h,h'.le⟩

theorem gap_of_len (u v : Arm k B) (a x : ℝ) {s t : ℝ}
    (hs : Ioo s t ⊆ patch x)
    (h : 0.65 ≤ len (vacant u v a x) s t) :
    Gap u v a x := by
  refine ⟨Ioo s t ∩ vacant u v a x,measurableSet_Ioo.inter (vacant_meas _ _ _ _),
    inter_subset_left.trans hs,h,?_⟩
  intro z hz y hy hm
  apply lt_of_lt_of_le _ (hz.2 y hy hm)
  rw [margin,fuzz]
  exact mul_lt_mul_of_pos_right (by norm_num) (pw_pos _ _)

theorem patch_convex (x : ℝ) : Convex ℝ (patch x) := by
  rw [patch_eq]; exact convex_Icc _ _

theorem patch_endpoints (x : ℝ) :
    x-9 ∈ patch x ∧ x+9 ∈ patch x := by
  rw [patch_eq]
  have ht : x-9 ≤ x+9 := by linarith
  exact ⟨left_mem_Icc.mpr ht,right_mem_Icc.mpr ht⟩

theorem between (hs : s ∈ patch x) (ht : t ∈ patch x) : Icc s t ⊆ patch x := by
  rw [patch_eq] at hs ht ⊢
  exact Icc_subset_Icc hs.1 ht.2

end StandardMapModerateThreshold.Beam

/-!
## Evolution of the phase on the next two steps
-/

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x t a B : ℝ} {m : ℕ}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Zoom (qn)

variable {h : ℕ}
open Expansion (change)
open Zoom (coeff_eq qn_succ last_succ)
open Oscillation (cosine)
open OAI.StandardMapEntropy hiding cosine
variable {p q : ℝ}

namespace Arm

variable (u : Arm k B)
def wave (t : ℝ) := Oscillation.cosine (u.phase t)
def F (t : ℝ) := phi k (u.phase t) - u.previous t
def G (t : ℝ) := phi k (u.F t) - u.phase t
def Fwave (t : ℝ) := Oscillation.cosine (u.F t)
def Gwave (t : ℝ) := Oscillation.cosine (u.G t)

omit u in
private theorem conjugate (k : ℝ) (he : |a| = 1) (p q : ℝ) :
    phi k (a*p) - a*q = a*(phi k p-q) := by
  rcases eq_or_eq_neg_of_abs_eq he with h|h
  · simp [h]
  simp only [h,neg_one_mul,phi,mul_neg,sin_neg]
  ring

omit u in
private theorem potential_turn (k : ℝ) (he : |a| = 1) (p : ℝ) :
    potential k (a*p) = potential k p := by
  rcases eq_or_eq_neg_of_abs_eq he with h|h
  · simp [h]
  simp only [h,neg_one_mul,potential,mul_neg,cos_neg]

theorem F_eq (t : ℝ) : u.F t =
    u.orientation * qn k u.x (u.realArg t) (u.m+1+1) := by
  rw [F,phase,previous,conjugate k u.orient_abs,qn_succ _ _ _ (u.m+1),last_succ]

theorem G_eq (t : ℝ) : u.G t =
    u.orientation * qn k u.x (u.realArg t) (u.m+1+1+1) := by
  rw [G,F_eq,phase,conjugate k u.orient_abs,qn_succ _ _ _ (u.m+1+1),last_succ]

theorem now (t : ℝ) : u.tapeAt t (u.m+1) = potential k (u.phase t) := by
  rw [tapeAt,coeff_eq,phase,potential_turn _ u.orient_abs]

theorem after (t : ℝ) : u.tapeAt t (u.m+1+1) = potential k (u.F t) := by
  rw [tapeAt,coeff_eq,F_eq,potential_turn _ u.orient_abs]

theorem later (t : ℝ) : u.tapeAt t (u.m+1+1+1) = potential k (u.G t) := by
  rw [tapeAt,coeff_eq,G_eq,potential_turn _ u.orient_abs]

theorem cu_eq (t : ℝ) : u.cu t = u.wave t + 2/K k := by
  rw [cu,now]
  change (2+K k*u.wave t)/K k = _
  rw [add_div,mul_div_cancel_left₀ _ u.kp.ne',add_comm]

theorem F_deriv (t : ℝ) : HasStrictDerivAt u.F (K k*u.flux t) t := by
  have hp : ContDiff ℝ 1 (phi k) := by unfold phi; fun_prop
  have hd := hp.contDiffAt.hasStrictDerivAt (hasDerivAt_phi k (u.phase t)) one_ne_zero
  rw [flux_eq,mul_sub,← mul_assoc,cu,mul_div_cancel₀ _ u.kp.ne',mul_div_cancel₀ _ u.kp.ne',now]
  exact (hd.comp t (u.phase_deriv t)).sub (u.previous_deriv t)

theorem G_deriv (t : ℝ) : HasStrictDerivAt u.G
    (potential k (u.F t) * (K k*u.flux t)-u.rate t) t := by
  have hp : ContDiff ℝ 1 (phi k) := by unfold phi; fun_prop
  have hd := hp.contDiffAt.hasStrictDerivAt (hasDerivAt_phi k (u.F t)) one_ne_zero
  exact (hd.comp t (u.F_deriv t)).sub (u.phase_deriv t)

theorem flux_cont : Continuous u.flux := by
  have he : u.flux = fun t : ℝ => (u.fluxZ t).re := by ext1; simp
  rw [he]
  exact Complex.continuous_re.comp (u.flux_diff.continuous.comp Complex.continuous_ofReal)

theorem head_cont : Continuous u.head := by
  have he : u.head = fun t : ℝ => (u.headZ t).re := by ext1; simp
  rw [he]
  exact Complex.continuous_re.comp (u.head_diff.continuous.comp Complex.continuous_ofReal)

end Arm

end StandardMapModerateThreshold.Beam

/-!
## Local Lipschitz bounds for the selected velocities
-/

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z t r s B : ℝ} {i m : ℕ} {hk : 1550 ≤ K k}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Zoom (coeff qn)
open Expansion (tapeC vel pos tapeC_real vel_real tracks_real pos_deriv err scale0)

variable {Z : ℂ}
open Expansion (change)
open Expansion (rapid)
open Decay (speed)
open Zoom (coeff_eq)
open Oscillation (cosine trig_lip)
open OAI.StandardMapEntropy hiding cosine
variable {p q : ℝ}

open Metric

variable {Y Z : ℂ}
variable (H : Entry k x y m)
include H

theorem pair_bound (hY : scale0 k x y m*‖Y-(y:ℂ)‖ ≤ 0.035)
    (hZ : scale0 k x y m*‖Z-(y:ℂ)‖ ≤ 0.035) :
    err (tapeC k x Z) (tapeC k x Y) m ≤ 1.72*(scale0 k x y m)^2 * ‖Z-Y‖ :=
  close_pair H (hY.trans (by norm_num)) (hZ.trans (by norm_num))

theorem vel_short (hZ : scale0 k x y m*‖Z-(y:ℂ)‖ ≤ 0.035) :
    ‖vel (tapeC k x Z) m‖ ≤ 1.061 * scale0 k x y m :=
  (prior_upper H hZ (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Entry_base H).le)

theorem pair_disp (hY : scale0 k x y m*‖Y-(y:ℂ)‖ ≤ 0.035)
    (hZ : scale0 k x y m*‖Z-(y:ℂ)‖ ≤ 0.035) :
    ‖pos k x Z m - pos k x Y m‖ ≤ 1.061 * scale0 k x y m * ‖Z-Y‖ := by
  have hs := Entry_base H
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (pos_deriv k x z m).1.hasDerivWithinAt) _
    (convex_closedBall (y:ℂ) (0.035/scale0 k x y m))
  · rwa [mem_closedBall_iff_norm,le_div_iff₀' hs]
  · rwa [mem_closedBall_iff_norm,le_div_iff₀' hs]
  intro z hz
  rw [mem_closedBall_iff_norm,le_div_iff₀' hs] at hz
  exact vel_short H hz

theorem point_bound (hs : scale0 k x y m*|s-y| ≤ 0.035)
    (ht : scale0 k x y m*|t-y| ≤ 0.035) :
    |qn k x t m - qn k x s m| ≤ 1.061 * scale0 k x y m * |t-s| := by
  have h₁ : scale0 k x y m * ‖(s:ℂ)-(y:ℂ)‖ ≤ 0.035 := by
    rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have h₂ : scale0 k x y m * ‖(t:ℂ)-(y:ℂ)‖ ≤ 0.035 := by
    rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have he := pair_disp H h₁ h₂
  rw [(tracks_real _ _ _ _).1,(tracks_real _ _ _ _).1,← Complex.ofReal_sub,
    ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at he
  exact he

omit H in
theorem second' (hk : 1550 ≤ K k) (p q : ℝ) :
    |potential k p - potential k q| ≤ 6.284*M k*|p-q| := by
  change |2+K k*cos (2*π*p)-(2+K k*cos (2*π*q))| ≤ _
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos (by linarith only [hk] : 0 < K k)]
  apply (mul_le_mul_of_nonneg_left (trig_lip q p) (by linarith only [hk] : 0 ≤ K k)).trans
  rw [← mul_assoc,mul_comm (K k)]
  gcongr; rw [M_eq]; linarith only

theorem speed_pair (hs : scale0 k x y m*|s-y| ≤ 0.035)
    (ht : scale0 k x y m*|t-y| ≤ 0.035) :
    |speed (coeff k x t) (m+1) - speed (coeff k x s) (m+1)| ≤
      73 * rapid k x y m ^ 2 / M k * |t-s| := by
  have h₁ : scale0 k x y m * ‖(s:ℂ)-(y:ℂ)‖ ≤ 0.035 := by
    rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have h₂ : scale0 k x y m * ‖(t:ℂ)-(y:ℂ)‖ ≤ 0.035 := by
    rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hm := sizeP H.hi
  have hv := Entry_base H
  have hp := pair_bound H h₁ h₂
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hp
  have hD : (‖tapeC k x (s:ℂ) m‖ + 1)*scale0 k x y m ≤ 1.74 * rapid k x y m := by
    have h₁ := base_freq H
    rw [tapeC_real,Complex.norm_real,Real.norm_eq_abs,le_div_iff₀ hv] at h₁
    rw [tapeC_real,Complex.norm_real,Real.norm_eq_abs]
    linarith only [h₁,(rapid_ratio H).2,mul_le_mul_of_nonneg_right
      ((abs_sub_abs_le_abs_sub _ _).trans (tape_drift H hs)) hv.le,rapid_pos H]
  have hc : ‖tapeC k x (t:ℂ) m - tapeC k x (s:ℂ) m‖ ≤
      6.284*M k * (1.061 * scale0 k x y m * |t-s|) := by
    rw [tapeC_real,tapeC_real,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      coeff_eq,coeff_eq]
    exact (second' H.hi _ _).trans (mul_le_mul_of_nonneg_left (point_bound H hs ht) (by positivity))
  have he := Expansion.advance (i:=m) (tapeC k x (t:ℂ)) (tapeC k x (s:ℂ)) (le_refl _)
  have hb : |speed (coeff k x t) (m+1)-speed (coeff k x s) (m+1)| ≤
      err (tapeC k x (t:ℂ)) (tapeC k x (s:ℂ)) (m+1) := by
    rw [err,(vel_real _ _ _ _).1,(vel_real _ _ _ _).1,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact le_max_left _ _
  apply (hb.trans he).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
    (mul_le_mul hc (vel_short H h₂) (norm_nonneg _) (by positivity))).trans
  have hq := pow_le_pow_left₀ (mul_nonneg hm.le hv.le) (rapid_ratio H).2 2
  rw [div_mul_eq_mul_div,le_div_iff₀ hm]
  have h₁' := mul_le_mul_of_nonneg_right (mul_le_mul hD (rapid_ratio H).2 (by positivity)
    (by have := rapid_pos H; positivity)) (abs_nonneg (t-s))
  linarith only [h₁',mul_le_mul_of_nonneg_right hq (abs_nonneg (t-s)),
    mul_nonneg (sq_nonneg (rapid k x y m)) (abs_nonneg (t-s))]

namespace Arm
section
omit H

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow

variable {k s t B : ℝ} (u : Arm k B)
theorem arg_sub (s t : ℝ) : |u.realArg t - u.realArg s| = |t-s|/B := by
  rw [realArg,realArg,add_sub_add_left_eq_sub,← sub_div,← mul_sub,
    abs_div,abs_mul,u.unit,one_mul,abs_of_pos u.bp]

theorem rate_lip (hs : |s| ≤ 18.02) (ht : |t| ≤ 18.02) :
    |u.rate t-u.rate s| ≤ 73*u.ρ^2/M k * |t-s| := by
  have he := speed_pair u.entry (u.prior_step_size hs) (u.prior_step_size ht)
  rw [u.arg_sub] at he
  rw [rate,rate,← sub_div,← mul_sub,abs_div,abs_mul,u.slopeSign_abs,one_mul,abs_of_pos u.bp]
  apply (div_le_div_of_nonneg_right he u.bp.le).trans
  rw [ρ,V]
  exact le_of_eq (by ring)

theorem phase_lip (hs : |s| ≤ 18.02) (ht : |t| ≤ 18.02) :
    |u.phase t-u.phase s| ≤ 2.11*u.ρ * |t-s| := by
  have he := (convex_Icc (𝕜 := ℝ) (-(18.02)) (18.02)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (u.phase_deriv r).hasDerivAt.hasDerivWithinAt)
      (fun r hr => (show ‖u.rate r‖ ≤ 2.11*u.ρ by
        rw [Real.norm_eq_abs,abs_of_pos (u.rate_pos (abs_le.mpr hr))]
        exact (u.rate_range (abs_le.mpr hr)).2))
      (abs_le.mp hs) (abs_le.mp ht)
  simpa only [Real.norm_eq_abs] using he

theorem rate_step (hs : |s| ≤ 18.02) (ht : |t| ≤ 18.02) :
    |u.rate t-u.rate s| ≤ 0.047*u.ρ^2 * |t-s| := by
  apply (u.rate_lip hs ht).trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [div_le_iff₀ (sizeP u.hi)]
  linarith only [mul_le_mul_of_nonneg_right (size_min u.hi) (sq_nonneg u.ρ),sq_nonneg u.ρ]

end
end Arm

end StandardMapModerateThreshold.Beam

/-!
## Errors in the two cosines on a small interval
-/

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z t r s B : ℝ}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Expansion (vel_real)

variable {h : ℕ}
open Expansion (prev_step change)
open Oscillation (cosine trig_lip Curve)
open OAI.StandardMapEntropy hiding cosine

namespace Arm
variable (u : Arm k B)

theorem curve (hx : Centered x) (hs : s ∈ patch x) (ht : t ∈ patch x) (hb : s ≤ t) :
    Curve u.phase u.rate s t :=
  ⟨hb,fun _ _ => (u.phase_deriv _).hasDerivAt,u.rate_cont.continuousOn,
    fun _ h => u.rate_pos (hx.bound (between hs ht h))⟩

theorem F_lip (hs : |s| ≤ 18.02) (ht : |t| ≤ 18.02) :
    |u.F t - u.F s| ≤ K k*(2.12*u.ρ) * |t-s| := by
  have he := (convex_Icc (𝕜 := ℝ) (-(18.02)) (18.02)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (u.F_deriv r).hasDerivAt.hasDerivWithinAt)
      (fun r hr => (show ‖K k * u.flux r‖ ≤ K k*(2.12*u.ρ) by
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos u.kp]
        exact mul_le_mul_of_nonneg_left (u.flux_bound (abs_le.mpr hr)) u.kp.le))
      (abs_le.mp hs) (abs_le.mp ht)
  simpa only [Real.norm_eq_abs] using he

theorem wave_near (hs : |s| ≤ 18.02) (ht : |t| ≤ 18.02) (hd : |t-s| ≤ margin k) :
    |u.wave t-u.wave s| ≤ 0.00000025 := by
  apply (trig_lip _ _).trans
  apply (mul_le_mul_of_nonneg_left (u.phase_lip hs ht) (by norm_num : (0:ℝ) ≤ 6.284)).trans
  linarith only [mul_le_mul u.maxρ (hd.trans (margin_small u.hi)) (abs_nonneg _) (by norm_num)]

theorem F_near (hs : |s| ≤ 18.02) (ht : |t| ≤ 18.02) (hd : |t-s| ≤ margin k) :
    |u.Fwave t-u.Fwave s| ≤ 0.187*u.ρ/K k := by
  apply (trig_lip _ _).trans
  apply (mul_le_mul_of_nonneg_left (u.F_lip hs ht) (by norm_num : (0:ℝ) ≤ 6.284)).trans
  rw [le_div_iff₀ u.kp]
  have he := (mul_le_mul_of_nonneg_left hd (sq_nonneg (K k))).trans (margin_scaled u.hi)
  linarith only [mul_le_mul_of_nonneg_left he u.posρ.le,u.posρ]

theorem F_near_small (hs : |s| ≤ 18.02) (ht : |t| ≤ 18.02) (hd : |t-s| ≤ margin k) :
    |u.Fwave t-u.Fwave s| ≤ 0.00037 :=
  (u.F_near hs ht hd).trans ((div_le_iff₀ u.kp).mpr (by linarith only [u.hi,u.maxρ]))

theorem prev_error (ht : |t| ≤ 18.02) : |u.prevRate t/K k| ≤ 0.000002*u.ρ := by
  rw [abs_div,abs_of_pos u.kp,div_le_iff₀ u.kp]
  linarith only [u.prev_bound ht,mul_le_mul_of_nonneg_right u.hi u.posρ.le,u.posρ]

theorem tilt_flux (ht : |t| ≤ 18.02) :
    |u.flux t - u.wave t*u.rate t| ≤ 0.00131*u.rate t := by
  rw [flux_eq,cu_eq,add_mul,sub_right_comm,add_sub_cancel_left]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_div,abs_of_pos u.kp,abs_of_pos (u.rate_pos ht),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he : 2/K k ≤ 0.0013 := (div_le_iff₀ u.kp).mpr (by linarith only [u.hi])
  linarith only [mul_le_mul_of_nonneg_right he (u.rate_pos ht).le,(u.rate_range ht).1,u.prev_error ht]

theorem prev_step (hs : |s| ≤ 18.02) (ht : |t| ≤ 18.02) :
    |u.prevRate t - u.prevRate s| ≤ 0.00005*u.ρ^2*|t-s| := by
  have ha (z : ℝ) (hz : |z| ≤ 18.02) :
      u.S * ‖(u.realArg z:ℂ)-(u.y:ℂ)‖ ≤ 0.035 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact u.prior_step_size hz
  have he := (le_max_left _ _).trans (pair_bound u.entry (ha s hs) (ha t ht))
  rw [(vel_real _ _ _ _).1,(vel_real _ _ _ _).1,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,u.arg_sub] at he
  rw [prevRate,prevRate,← sub_div,← mul_sub,abs_div,abs_mul,u.slopeSign_abs,one_mul,abs_of_pos u.bp]
  apply (div_le_div_of_nonneg_right he u.bp.le).trans
  have h : u.S ≤ 0.002*u.V := by
    linarith only [show M k*u.S ≤ 3*u.V from u.entry.fast,
      mul_le_mul_of_nonneg_right (size_min u.hi) u.sp.le,u.sp]
  change 1.72*u.S^2*(|t-s|/B)/B ≤ _
  rw [ρ,div_pow,← mul_div_assoc,div_div,← sq B,← mul_div_assoc,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ u.sp.le h 2) (abs_nonneg (t-s)),
    mul_nonneg (sq_nonneg u.V) (abs_nonneg (t-s))]

theorem flux_residual (hs : |s| ≤ 18.02) (ht : |t| ≤ 18.02) :
    |u.flux t - u.flux s - (u.wave t-u.wave s)*u.rate t| ≤ 0.0472*u.ρ^2*|t-s| := by
  rw [flux_eq,flux_eq,sub_sub_sub_comm,← sub_div,
    show u.cu t*u.rate t-u.cu s*u.rate s =
      (u.wave t-u.wave s)*u.rate t + u.cu s*(u.rate t-u.rate s) by rw [cu_eq,cu_eq]; ring,sub_right_comm,add_sub_cancel_left]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_div,abs_of_pos u.kp]
  have he := (div_le_self (abs_nonneg _) (show 1 ≤ K k by linarith only [u.hi])).trans (u.prev_step hs ht)
  linarith only [he,mul_le_mul (u.cu_cap s) (u.rate_step hs ht) (abs_nonneg _) (by norm_num),
    mul_nonneg (sq_nonneg u.ρ) (abs_nonneg (t-s))]

theorem flux_step (hs : |s| ≤ 18.02) (ht : |t| ≤ 18.02) :
    |u.flux t - u.flux s| ≤ |u.wave t-u.wave s| * u.rate t + 0.0472*u.ρ^2*|t-s| := by
  have hh := abs_sub_abs_le_abs_sub (u.flux t-u.flux s) ((u.wave t-u.wave s)*u.rate t)
  rw [abs_mul,abs_of_pos (u.rate_pos ht)] at hh
  linarith only [hh,u.flux_residual hs ht]

theorem flux_near (hs : |s| ≤ 18.02) (ht : |t| ≤ 18.02) (hd : |t-s| ≤ margin k) :
    |u.flux t - u.flux s| ≤ 0.00000054*u.ρ := by
  apply (u.flux_step hs ht).trans
  have hh := mul_le_mul u.maxρ (hd.trans (margin_small u.hi)) (abs_nonneg _) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hh u.posρ.le,u.posρ,
    mul_le_mul (u.wave_near hs ht hd) (u.rate_range ht).2 (u.rate_pos ht).le (by norm_num)]

end Arm

end StandardMapModerateThreshold.Beam
