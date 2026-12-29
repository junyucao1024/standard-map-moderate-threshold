module

public import StandardMapModerateThreshold.Beam.Motion

/-!
# Separating the two boundary corrections
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k t a r s B : ℝ} {m : ℕ} {hk : 1550 ≤ K k}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt

variable {h : ℕ}
open Expansion (change)
open Decay (speed)
open Decay (old old_succ)
open Expansion (deviation)
open Motion (line)
open Oscillation (cosine)
open OAI.StandardMapEntropy hiding cosine
variable {d : ℝ}

namespace Arm
variable (u : Arm k B)

def adjust (t r : ℝ) := deviation (u.tapeAt t) (u.m+1+1) r
def ξ (t : ℝ) := old (u.tapeAt t) (u.m+1+1) / speed (u.tapeAt t) (u.m+1+1)
def beta (t r : ℝ) := line (u.tapeAt t) r (u.m+1+1+1) / line (u.tapeAt t) r (u.m+1+1)

theorem realized (t r : ℝ) :
    u.term t r = u.Fwave t + 2/K k + u.adjust t r/K k := by
  rw [term,after]
  change (2 + K k*u.Fwave t + u.adjust t r)/K k = _
  rw [add_div,add_div,mul_div_cancel_left₀ _ u.kp.ne',add_comm (2/K k)]

theorem adjusted (t r : ℝ) : |u.adjust t r| ≤ |u.ξ t| + |u.beta t r| := by
  rw [adjust,deviation,add_comm |u.ξ t|]
  apply (abs_sub _ _).trans
  rw [abs_neg,ξ,beta]

theorem ξ_bound (ht : |t| ≤ 18.02) (hv : d*u.ρ ≤ |u.flux t|) (hd : 0 < d)
    (ha : 2.11 ≤ a*(1550*d)) : |u.ξ t| ≤ a := by
  have hh : 0 < |u.flux t| := lt_of_lt_of_le (mul_pos hd u.posρ) hv
  have he : u.ξ t = u.rate t / (K k*u.flux t) := by
    have hp := u.bp
    have hk := u.kp
    have hs := abs_pos.mp (by rw [u.slopeSign_abs]; norm_num : 0 < |u.slopeSign|)
    rw [ξ,old_succ,rate,flux]
    have hne : speed (u.tapeAt t) (u.m+1+1) ≠ 0 := by
      intro h
      rw [flux,h,mul_zero,zero_div,abs_zero] at hh
      exact lt_irrefl _ hh
    field_simp
  have hz : 0 ≤ a := nonneg_of_mul_nonneg_left ((by norm_num : (0:ℝ)≤2.11).trans ha) (by positivity)
  rw [he,abs_div,abs_mul,abs_of_pos u.kp,abs_of_pos (u.rate_pos ht),div_le_iff₀ (mul_pos u.kp hh)]
  linarith only [(u.rate_range ht).2,mul_le_mul_of_nonneg_right ha u.posρ.le,
    mul_le_mul_of_nonneg_left (mul_le_mul u.hi hv (mul_pos hd u.posρ).le u.kp.le) hz]

theorem beta_bound (he : u.regular t r) : |u.beta t r| ≤ 191 :=
  (End.beyond he).trans ((div_le_iff₀ (lt_trans (by norm_num) (End.more he))).mpr
    (by linarith only [End.more he]))

theorem cap (ht : |t| ≤ 18.02) (hv : 0.002*u.ρ ≤ |u.flux t|) (h : u.regular t r) :
    |u.term t r| ≤ 1.126 := by
  have he := u.ξ_bound (a:=0.7) ht hv (by norm_num) (by norm_num)
  have hg : |u.tapeAt t (u.m+1+1)| ≤ K k+2 := v_le (kick_pos u.hi).le _ _
  rw [term,abs_div,abs_of_pos u.kp,div_le_iff₀ u.kp]
  apply (abs_add_le _ _).trans
  change _ + |u.adjust t r| ≤ _
  linarith only [he,hg,u.adjusted t r,u.beta_bound h,u.hi]

theorem cosine_error (hs : |s| ≤ 18.02) (ht : |t| ≤ 18.02) (hd : |t-s| ≤ margin k) :
    |u.tapeAt s (u.m+1+1)/K k-u.Fwave t| ≤ 0.00167 := by
  rw [after]
  change |(2 + K k*u.Fwave s)/K k - u.Fwave t| ≤ _
  rw [add_div,mul_div_cancel_left₀ _ u.kp.ne',add_sub_assoc]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos u.kp,abs_of_pos (by norm_num : (0:ℝ)<2),abs_sub_comm]
  linarith only [u.F_near_small hs ht hd,show 2/K k ≤ 0.0013 from
    (div_le_iff₀ u.kp).mpr (by linarith only [u.hi])]

theorem same (hs : |s| ≤ 18.02) (ht : |t| ≤ 18.02) (hd : |t-s| ≤ margin k)
    (he : u.regular s r) (hw : 0.0017 ≤ |u.Fwave t|) :
    0 < u.term s r * u.Fwave t := by
  have ha := abs_le.mp (u.cosine_error hs ht hd)
  have hb := abs_le.mp (End.relative he)
  have h := u.kp
  rw [term,div_mul_eq_mul_div]
  apply div_pos _ h
  rcases le_or_gt 0 (u.Fwave t) with hf|hf
  · rw [abs_of_nonneg hf] at hw
    have hc : 0 < u.tapeAt s (u.m+1+1)/K k := by linarith only [ha,hw]
    have hp := (lt_div_iff₀ h).mp hc; rw [zero_mul] at hp
    rw [abs_of_pos hp] at hb
    exact mul_pos (by linarith only [hb,hp]) (by linarith only [hw])
  have hc : u.tapeAt s (u.m+1+1)/K k < 0 := by
    rw [abs_of_neg hf] at hw
    linarith only [ha,hw]
  have hp := (div_lt_iff₀ h).mp hc; rw [zero_mul] at hp
  rw [abs_of_neg hp] at hb
  exact mul_pos_of_neg_of_neg (by linarith only [hb,hp]) hf

theorem visible (hs : |s| ≤ 18.02) (ht : |t| ≤ 18.02) (hd : |t-s| ≤ margin k)
    (hv : 0.002*u.ρ ≤ |u.flux s|) (he : u.regular s r) :
    0.75*|u.Fwave t| ≤ |u.term s r| + 0.00172 := by
  have hf := abs_sub_abs_le_abs_sub (u.Fwave t) (u.tapeAt s (u.m+1+1) / K k)
  rw [abs_sub_comm,abs_div,abs_of_pos u.kp] at hf
  have hc : |u.Fwave t| - |u.tapeAt s (u.m+1+1)|/K k ≤ 0.00167 :=
    hf.trans (u.cosine_error hs ht hd)
  have ha := u.ξ_bound (a:=0.7) hs hv (by norm_num) (by norm_num)
  have hb : |u.beta s r| ≤ 0.25*|u.tapeAt s (u.m+1+1)| := End.next he
  have hg := abs_sub_abs_le_abs_sub (u.tapeAt s (u.m+1+1)) (-u.adjust s r)
  rw [abs_neg,sub_neg_eq_add] at hg
  have hm := mul_le_mul_of_nonneg_right hc u.kp.le
  rw [sub_mul,div_mul_cancel₀ _ u.kp.ne'] at hm
  rw [term,abs_div,abs_of_pos u.kp]
  change 0.75*|u.Fwave t| ≤ |u.tapeAt s (u.m+1+1) + u.adjust s r|/K k + _
  apply le_of_mul_le_mul_right _ u.kp
  rw [add_mul,div_mul_cancel₀ _ u.kp.ne']
  linarith only [hm,hg,u.adjusted s r,ha,hb,u.hi]

end Arm

end StandardMapModerateThreshold.Beam

/-!
## Reading the normalized test at an exact hit
-/

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y t a b r s B : ℝ} {hk : 1550 ≤ K k}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt

variable {h : ℕ} {v : ℝ}
variable {c : ℕ → ℝ}
variable {p : ℝ}
variable {w f e : ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ} {σ c₀ : ℝ}

def TrialSign (u v : Arm k B) (a x c₀ : ℝ) (P : Polynomial ℝ) :=
  ∀ t ∈ patch x, u.Guard t → v.Guard t → Hit u v a t →
    |P.eval t - signal u v a c₀ t| ≤ 2e-19

theorem TrialSign.swap (hp : TrialSign u v a x c₀ P) : TrialSign v u a x c₀ P := by
  intro t ht hv hu hh
  obtain ⟨r,s,he,hr,hs⟩ := hh
  have h := hp _ ht hu hv ⟨s,r,(add_comm ..).trans he,hs,hr⟩
  rw [signal,weight,free,initial,mul_comm (v.head _),mul_comm (v.joint _),
    add_comm (v.cu _ * _),sub_right_comm]
  exact h

def ratio (u v : Arm k B) (t : ℝ) := |v.flux t|/|u.flux t|
def orient (u v : Arm k B) (t : ℝ) := u.flux t*v.flux t / |u.flux t*v.flux t|

theorem ratio_pos (hu : u.Guard t) (hv : v.Guard t) :
    0 < ratio u v t := div_pos (abs_pos.mpr hv.ne) (abs_pos.mpr hu.ne)

def Signed (P : Polynomial ℝ) (u v : Arm k B) (t σ : ℝ) :=
  |σ| = 1 ∧ 0 ≤ σ * (P.eval t / weight u v t)

private theorem reading {X Y H G A Q c e f k : ℝ} (hx : X ≠ 0) (hy : Y ≠ 0) (he : e ≠ 0)
    (hf : f ≠ 0) (hh : 0.012 ≤ |H|) (hg : 0.012 ≤ |G|)
    (hk : 0 < k) (hK : k ≤ 10000) (hw : A = H*X*(G*Y))
    (hu : |σ| = 1) (hs : 0 ≤ σ*(Q/A))
    (ha : |Q - A/k^2 * (1/(X^2*e) + 1/(Y^2*f) + c/(k*X*Y))| ≤ 2e-19) :
    -2e-7*(|Y|/|X|) ≤ σ*((|Y|/|X|)^2/e + 1/f + c*(X*Y/|X*Y|)/k*(|Y|/|X|)) := by
  have hn := abs_pos.mp (lt_of_lt_of_le (by norm_num) hh)
  have hm := abs_pos.mp (lt_of_lt_of_le (by norm_num) hg)
  have hw' : A ≠ 0 := hw.symm ▸ mul_ne_zero (mul_ne_zero hn hx) (mul_ne_zero hm hy)
  have ha' : |Q/A*k^2 - (1/(X^2*e) + 1/(Y^2*f) + c/(k*X*Y))| * (|X| *|Y|) ≤ 2e-7 := by
    have hc : 0.000144 ≤ |H| * |G| :=
      le_trans (by norm_num) (mul_le_mul hh hg (by norm_num) (abs_nonneg _))
    apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by norm_num) hc)
    rw [← mul_assoc,mul_comm (|H| *|G|),mul_assoc,
      show |H| *|G| *(|X| *|Y|) = |A| by rw [hw,abs_mul,abs_mul,abs_mul,mul_mul_mul_comm]]
    rw [← abs_mul,show ∀ p : ℝ, (Q/A*k^2-p)*A=(Q-A/k^2*p)*k^2 by intro p; field_simp]
    rw [abs_mul,abs_of_pos (sq_pos_of_pos hk)]
    linarith only [hc,mul_le_mul ha (pow_le_pow_left₀ hk.le hK 2) (sq_nonneg _) (by norm_num)]
  let p := 1/(X^2*e) + 1/(Y^2*f) + c/(k*X*Y)
  have hb : -2e-7 ≤ σ*p*(|X| *|Y|) := by
    have h := mul_le_mul_of_nonneg_right (le_abs_self (σ*(Q/A*k^2-p)))
      (mul_nonneg (abs_nonneg X) (abs_nonneg Y))
    rw [abs_mul,hu,one_mul] at h
    linarith only [h.trans ha',mul_nonneg (mul_nonneg hs (sq_nonneg k))
      (mul_nonneg (abs_nonneg X) (abs_nonneg Y))]
  apply (mul_le_mul_of_nonneg_right hb (div_nonneg (abs_nonneg Y) (abs_nonneg X))).trans_eq
  have hx' := abs_ne_zero.mpr hx
  have hy' := abs_ne_zero.mpr hy
  rw [mul_assoc (σ*p),show |X| *|Y| *(|Y|/|X|) = Y^2 by rw [← sq_abs Y]; field_simp,
    mul_assoc,abs_mul]
  congr 1
  unfold p
  rw [div_pow,sq_abs,sq_abs,add_mul,add_mul]
  congr 1
  · field_simp
  rw [show ∀ a b : ℝ, a*b/k*(|Y|/|X|) = a/k*(b*(|Y|/|X|)) by intros; ring]
  field_simp
  rw [sq_abs]

theorem Signed.at_hit (hK : K k ≤ 10000) (hx : Centered x) (ht : t ∈ patch x)
    (hp : TrialSign u v (r+s) x c₀ P) (h : Signed P u v t σ) (hu : u.Guard t) (hv : v.Guard t)
    (hr : u.regular t r) (hs : v.regular t s) :
    -2e-7 * ratio u v t ≤ σ*(ratio u v t^2 / u.term t r + 1/v.term t s +
      c₀*orient u v t/K k*ratio u v t) := by
  have hl (w : Arm k B) : 0.012 ≤ |w.head t| := by
    linarith only [w.small_lower hK,(w.head_bounds (hx.bound ht)).1]
  have hh := hp _ ht hu hv ⟨r,s,rfl,hr,hs⟩
  rw [signal_eq u v (hx.bound ht) hu hv hr hs] at hh
  exact reading hu.ne hv.ne (u.term_ne hr) (v.term_ne hs) (hl u) (hl v)
    u.kp hK rfl h.1 h.2 hh

theorem Signed.symm (h : Signed P u v t σ) : Signed P v u t σ := by
  rw [Signed,weight,mul_comm (v.joint _)]
  exact h

theorem sign_read {y e f : ℝ} (hf : |f| ≤ 1.126) (he : |e| ≤ 1.126)
    (hh : -2e-7*y ≤ σ*(y^2/e + 1/f)) (hs : |σ| = 1)
    (h : σ*f < 0) : |e| ≤ 1.13*y^2 := by
  by_contra! hl
  have hy : y ≤ 1 := by
    by_contra! ht
    linarith only [hl,he,pow_le_pow_left₀ (by norm_num) ht.le 2]
  have h1 : σ*(1/f) ≤ -0.888 := by
    have hf' : |f| = -(σ*f) := by
      rw [← abs_of_neg h,abs_mul,hs,one_mul]
    have hn : σ ≠ 0 := by intro hn; rw [hn,zero_mul] at h; exact lt_irrefl _ h
    have hw : σ*(1/f) = -1/|f| := by
      rw [hf']
      have hs' : σ^2 = 1 := by rw [← sq_abs,hs,one_pow]
      rw [show σ*(1/f) = σ^2/(σ*f) by rw [sq,mul_div_mul_left _ _ hn,mul_one_div],hs']
      ring
    rw [hw,div_le_iff₀ (by rw [hf']; linarith only [h] : 0 < |f|)]
    linarith only [hf]
  have h2 : σ*(y^2/e) ≤ 0.886 := by
    apply (le_abs_self _).trans
    rw [abs_mul,hs,one_mul,abs_div,abs_of_nonneg (sq_nonneg _),
      div_le_iff₀ (by linarith only [sq_nonneg y,hl] : 0 < |e|)]
    linarith only [hl,sq_nonneg y]
  linarith only [hh,h1,h2,hy]

theorem sign_oppose (hs : |σ| = 1) (h : σ*x ≤ -0.0017)
    (he : 0.0017 ≤ |x| → 0 < y*x) : σ*y < 0 := by
  have hx : 0.0017 ≤ |x| := by
    have hv := neg_le_abs (σ*x)
    rw [abs_mul,hs,one_mul] at hv
    linarith only [hv,h]
  have hy := he hx
  have hn := mul_neg_of_neg_of_pos (show σ*x < 0 by linarith only [h]) hy
  by_contra! hh
  linarith only [hn,mul_nonneg hh (sq_nonneg x)]

theorem read_slow (hK : K k ≤ 10000) (hx : Centered x)
    (ht : t ∈ patch x) (hy : y ∈ patch x) (hd : |t-y| ≤ margin k)
    (hp : TrialSign u v (r+s) x 0 P) (h : Signed P u v y σ)
    (hu : 0.002*u.ρ ≤ |u.flux y|) (hv : 0.002*v.ρ ≤ |v.flux y|)
    (hr : u.regular y r) (hs : v.regular y s) (hw : σ*v.Fwave t ≤ -0.0017) :
    |u.Fwave t| ≤ 1.51*ratio u v y^2+0.0023 := by
  have gu : u.Guard y := le_trans (by linarith only [u.small_lower hK]) hu
  have gv : v.Guard y := le_trans (by linarith only [v.small_lower hK]) hv
  have he := h.at_hit hK hx hy hp gu gv hr hs
  rw [zero_mul,zero_div,zero_mul,add_zero] at he
  have hh := sign_oppose h.1 hw (v.same (hx.bound hy) (hx.bound ht) hd hs)
  have hf := sign_read (v.cap (hx.bound hy) hv hs) (u.cap (hx.bound hy) hu hr) he h.1 hh
  linarith only [hf,u.visible (hx.bound hy) (hx.bound ht) hd hu hr,sq_nonneg (ratio u v y)]

theorem guarded (hx : Centered x) (ht : t ∈ patch x) (hy : y ∈ patch x)
    (hd : |t-y| ≤ margin k) (hu : 0.0021*u.ρ ≤ |u.flux t|) :
    0.002*u.ρ ≤ |u.flux y| := by
  linarith only [u.flux_near (hx.bound hy) (hx.bound ht) hd,hu,u.posρ,
    abs_sub_abs_le_abs_sub (u.flux t) (u.flux y)]

theorem Signed.test (hK : K k ≤ 10000) (hx : Centered x)
    (ht : t ∈ patch x) (hy : y ∈ patch x) (hd : |t-y| ≤ margin k)
    (hp : TrialSign u v a x 0 P) (h : Signed P u v y σ)
    (hu : 0.0021*u.ρ ≤ |u.flux t|) (hv : 0.0021*v.ρ ≤ |v.flux t|)
    (he : Hit u v a y) (hw : σ*v.Fwave t ≤ -0.0017) :
    |u.Fwave t| ≤ 1.52*ratio u v t^2+0.0023 := by
  obtain ⟨r,s,rfl,hr,hs⟩ := he
  apply (read_slow hK hx ht hy hd hp h (guarded hx ht hy hd hu) (guarded hx ht hy hd hv)
    hr hs hw).trans
  have hh : |u.flux t| ≤ 1.001*|u.flux y| := by
    linarith only [u.flux_near (hx.bound hy) (hx.bound ht) hd,hu,u.posρ,
      abs_sub_abs_le_abs_sub (u.flux t) (u.flux y)]
  have hf : |v.flux y| ≤ 1.001*|v.flux t| := by
    linarith only [v.flux_near (hx.bound hy) (hx.bound ht) hd,hv,v.posρ,
      abs_sub_abs_le_abs_sub (v.flux y) (v.flux t),abs_sub_comm (v.flux t) (v.flux y)]
  have hy' := lt_of_lt_of_le (mul_pos (by norm_num) u.posρ) (guarded hx ht hy hd hu)
  have ht' := lt_of_lt_of_le (mul_pos (by norm_num) u.posρ) hu
  have hb : ratio u v y ≤ 1.003 * ratio u v t := by
    rw [ratio,ratio,← mul_div_assoc,div_le_div_iff₀ hy' ht']
    linarith only [mul_le_mul hf hh (abs_nonneg _) (by positivity),
      mul_nonneg (abs_nonneg (v.flux t)) hy'.le]
  have hn : 0 ≤ ratio u v y := div_nonneg (abs_nonneg _) hy'.le
  linarith only [pow_le_pow_left₀ hn hb 2,sq_nonneg (ratio u v t)]

end StandardMapModerateThreshold.Beam
