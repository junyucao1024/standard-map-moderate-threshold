module

public import StandardMapModerateThreshold.Vault.Layer

/-!
# Affine threshold tests for a single crossing
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Traverse

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {y z t a b r s C : ℝ}

open Beam Ripple Swing Twist

variable {f : ℝ → ℝ}
variable {P : Polynomial ℝ}

open Turn
open Vault

def Up (f : ℝ → ℝ) (a b : ℝ) := ∀ z ∈ Icc a b, f z = 0 →
  ∀ᶠ t in 𝓝[≠] z, t ∈ Icc a b → (t < z → f t < 0) ∧ (z < t → 0 < f t)

theorem Up.after (h : Up f a b) (hf : Continuous f) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hst : s < t) (hh : 0 ≤ f s) : 0 < f t := by
  by_contra! hn
  have h₁ : ∃ y ∈ Ioc s t, f y < 0 := by
    rcases hn.lt_or_eq with he|he
    · exact ⟨t,right_mem_Ioc.mpr hst,he⟩
    obtain ⟨y,hy,hy'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hst)).and
      ((h t ht he).filter_mono (nhdsLT_le_nhdsNE _))).exists
    exact ⟨y,⟨hy.1,hy.2.le⟩,(hy' (Icc_subset_Icc hs.1 ht.2 (Ioo_subset_Icc_self hy))).1 hy.2⟩
  obtain ⟨y,hy,hy'⟩ := h₁
  obtain ⟨z,hz⟩ := (isCompact_Icc.inter_right (isClosed_le continuous_const hf)
    (s:=Icc s y)).exists_isGreatest
    ⟨s,left_mem_Icc.mpr hy.1.le,hh⟩
  obtain ⟨⟨hz₁,hz₂⟩,hz₃⟩ := hz.1
  have hzy : z < y := lt_of_le_of_ne hz₂ (by rintro rfl; exact hy'.not_ge hz₃)
  have hz' : z ∈ Icc a b := ⟨hs.1.trans hz₁,hz₂.trans (hy.2.trans ht.2)⟩
  have hp : ∀ᶠ r in 𝓝[>] z, r ∈ Ioo z y → 0 ≤ f r := by
    rcases (show 0 ≤ f z from hz₃).lt_or_eq with he|he
    · filter_upwards [((hf.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds he)] with r hr using fun _ => le_of_lt hr
    filter_upwards [(h z hz' he.symm).filter_mono (nhdsGT_le_nhdsNE _)] with r hr
    exact fun h => ((hr ⟨hz'.1.trans h.1.le,h.2.le.trans (hy.2.trans ht.2)⟩).2 h.1).le
  obtain ⟨r,hr,hr'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hzy)).and hp).exists
  exact hr.1.not_ge (hz.2 ⟨⟨hz₁.trans hr.1.le,hr.2.le⟩,hr' hr⟩)

def Line (f : ℝ → ℝ) (a b : ℝ) :=
  ∃ P : Polynomial ℝ, P.natDegree ≤ 1 ∧ ∀ z ∈ Icc a b,
    (0 < P.eval z ↔ 0 < f z) ∧ (P.eval z < 0 ↔ f z < 0)

theorem Line.neg (h : Line f a b) : Line (fun z => -f z) a b := by
  obtain ⟨P,hp,he⟩ := h
  refine ⟨-P,by rwa [Polynomial.natDegree_neg],fun z hz => ?_⟩
  simp only [Polynomial.eval_neg,neg_pos,neg_neg_iff_pos]
  exact (he _ hz).symm

theorem Up.affine (h : Up f a b) (hf : Continuous f) : Line f a b := by
  by_cases he : ∃ z ∈ Icc a b, f z = 0
  · obtain ⟨z,hz,he⟩ := he
    refine ⟨Polynomial.X - Polynomial.C z,(Polynomial.natDegree_X_sub_C _).le,?_⟩
    intro t ht
    rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_pos,sub_neg]
    rcases lt_trichotomy t z with h₁|rfl|h₁
    · have ht' := lt_of_not_ge fun hh => he.not_gt (h.after hf ht hz h₁ hh)
      exact ⟨iff_of_false h₁.not_gt ht'.not_gt,iff_of_true h₁ ht'⟩
    · simp [he]
    have ht' := h.after hf hz ht h₁ he.ge
    exact ⟨iff_of_true h₁ ht',iff_of_false h₁.not_gt ht'.not_gt⟩
  by_cases hp : ∃ z ∈ Icc a b, 0 < f z
  · obtain ⟨z,hz,hp⟩ := hp
    refine ⟨1,by simp,fun t ht => ?_⟩
    have ha : 0 < f t := lt_of_not_ge fun hn => he
      (isPreconnected_Icc.intermediate_value ht hz hf.continuousOn ⟨hn,hp.le⟩)
    simp [ha,ha.not_gt]
  refine ⟨-1,by simp,fun z hz => ?_⟩
  have hh : f z < 0 := lt_of_le_of_ne (le_of_not_gt fun h => hp ⟨z,hz,h⟩)
    (fun h => he ⟨z,hz,h⟩)
  simp [hh,hh.not_gt]

end StandardMapModerateThreshold.Traverse

/-!
## Velocity separation at a crossing of absolute fluxes
-/

namespace StandardMapModerateThreshold.Traverse

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b s B : ℝ}

open Beam Ripple Swing Twist

variable {u v : Arm k B}
variable {F : Track u x}
open Turn
open Vault

structure Lead (u v : Arm k B) (a b : ℝ) : Prop where
  one : u.ρ = 0.5
  two : v.ρ ≤ 0.28
  gap : ∀ z ∈ Icc a b, 1.16*v.rate z ≤ u.rate z

theorem Lead.sub (h : Lead u v a b) (hs : a ≤ s) (ht : t ≤ b) : Lead u v s t :=
  ⟨h.one,h.two,fun _ hz => h.gap _ (Icc_subset_Icc hs ht hz)⟩

def rise (u : Arm k B) (t : ℝ) := |sin (2*π*u.phase t)|

theorem norm (u : Arm k B) (t : ℝ) : rise u t ^2 + |u.wave t|^2 = 1 := by
  rw [rise,sq_abs,sq_abs]; exact Real.sin_sq_add_cos_sq _

theorem wave_size (J : Window F a b) (h : Lead u v a b) (ht : t ∈ Icc a b)
    (he : |u.flux t| ≤ 1.124*|v.flux t|) :
    |u.wave t| ≤ 0.97*|v.wave t|+0.003 := by
  have hr := (J.onTrack t ht).bound
  have hh := mul_le_mul_of_nonneg_left (h.gap t ht)
    (show 0 ≤ |u.wave t|-0.00131 by linarith only [J.wave _ ht])
  have hu := he.trans (mul_le_mul_of_nonneg_left (flux_up (v:=v) hr) (by norm_num))
  apply le_of_mul_le_mul_right _ (v.rate_pos hr)
  linarith only [hu,hh,flux_lo (u:=u) hr,v.rate_pos hr,
    mul_nonneg (abs_nonneg (v.wave t)) (v.rate_pos hr).le]

theorem separation (J : Window F a b) (h : Lead u v a b) (ht : t ∈ Icc a b)
    (he : |u.flux t| ≤ 1.124*|v.flux t|) :
    0.22 ≤ rise u t ∧ 0.995*rise v t ≤ rise u t := by
  have hv : |v.wave t| ≤ 1 := abs_cos_le_one _
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (wave_size J h ht he) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hv 2
  have hp : 0 ≤ rise u t := abs_nonneg _
  constructor
  · rw [← sq_le_sq₀ (by norm_num) hp]
    linarith only [h₁,h₂,hv,norm u t]
  rw [← sq_le_sq₀ (show 0 ≤ 0.995*rise v t from mul_nonneg (by norm_num) (abs_nonneg _)) hp]
  linarith only [h₁,hv,norm u t,norm v t,sq_nonneg |v.wave t|]

def amp (u : Arm k B) (t : ℝ) := rise u t * (2*π*u.rate t^2)
def err (u : Arm k B) := 0.0472*u.ρ^2

theorem outruns (J : Window F a b) (h : Lead u v a b) (ht : t ∈ Icc a b)
    (he : |u.flux t| ≤ 1.124*|v.flux t|) :
    err u + 1.124*(amp v t+err v) < amp u t := by
  obtain ⟨ha,hb⟩ := separation J h ht he
  have h₀ : 0 ≤ rise u t := abs_nonneg _
  have hh := v.rate_pos (J.onTrack t ht).bound
  have hf : 0.288 ≤ u.rate t := by linarith only [J.rates ht,h.one]
  have hw : 0.018 < 0.158*amp u t := by
    unfold amp
    have hi : 6.28 ≤ 2*π := by linarith only [pi_gt_d4]
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left
      (mul_le_mul ha (mul_le_mul hi (pow_le_pow_left₀ (by norm_num) hf 2)
        (sq_nonneg _) (by positivity)) (by positivity) h₀) (by norm_num))
  have he : 1.124*amp v t ≤ 0.842*amp u t := by
    unfold amp
    have hh' : 0 ≤ rise v t := abs_nonneg _
    have hi := mul_le_mul hb (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (h.gap t ht) 2) (show 0 ≤ 2*π by positivity))
      (by positivity) (by positivity)
    linarith only [hi,mul_nonneg hh' (show 0 ≤ 2*π*v.rate t^2 by positivity)]
  unfold err
  rw [h.one]
  linarith only [hw,he,pow_le_pow_left₀ v.posρ.le h.two 2]

end StandardMapModerateThreshold.Traverse

/-!
## Signs to the left and right of a level of the speed ratio
-/

namespace StandardMapModerateThreshold.Traverse

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b s B : ℝ}

open Beam Ripple Swing Twist
open Oscillation (zeros)

variable {g : ℝ → ℝ} {q m : ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}
variable {F : Track u x} {G : Track v x}
open Turn
open Vault

def sec (u : Arm k B) (s t : ℝ) := |_root_.slope u.wave s t| *u.rate t

theorem sec_lim (u : Arm k B) (h : |s| ≤ 18.02) :
    Tendsto (sec u s) (𝓝[≠] s) (𝓝 (amp u s)) := by
  have he : HasDerivAt u.wave (-sin (2*π*u.phase s)*(2*π*u.rate s)) s :=
    ((u.phase_deriv s).hasDerivAt.const_mul (2*π)).cos
  have hi := he.tendsto_slope.abs.mul (u.rate_cont.continuousAt.continuousWithinAt (s:={s}ᶜ))
  rw [abs_mul,abs_neg,abs_of_pos (mul_pos (by positivity) (u.rate_pos h))] at hi
  rw [amp,rise,sq,← mul_assoc (2*π),← mul_assoc]
  exact hi

theorem sec_eq (u : Arm k B) (hn : t ≠ s) :
    sec u s t * |t-s| = |u.wave t-u.wave s| *u.rate t := by
  rw [sec,slope_def_field,abs_div,mul_right_comm,div_mul_cancel₀ _ (abs_ne_zero.mpr
    (sub_ne_zero.mpr hn))]

theorem nearby (J : Window F a b) (h : Lead u v a b) (hs : s ∈ Icc a b)
    (he : |u.flux s| ≤ 1.124*|v.flux s|) :
    ∀ᶠ t in 𝓝[≠] s, t ∈ Icc a b →
      err u * |t-s| + 1.124*|v.flux t-v.flux s| < |u.wave t-u.wave s| *u.rate t := by
  have hh := (J.onTrack s hs).bound
  have he := outruns J h hs he
  have ht := (sec_lim v hh).add_const (err v)
  have hi := tendsto_const_nhds (x:=err u) |>.add (ht.const_mul 1.124)
  obtain ⟨m,hl,hr⟩ := exists_between he
  filter_upwards [hi.eventually (gt_mem_nhds hl),(sec_lim u hh).eventually (lt_mem_nhds hr),
    self_mem_nhdsWithin] with t ht ht' hn
  intro hz
  have hn' : t ≠ s := hn
  have hw := mul_lt_mul_of_pos_right (lt_trans ht ht') (abs_pos.mpr (sub_ne_zero.mpr hn'))
  change (err u + 1.124*(sec v s t+err v))*_ < sec u s t * _ at hw
  rw [add_mul,mul_assoc 1.124,add_mul,sec_eq v hn',sec_eq u hn'] at hw
  unfold err at *
  linarith only [hw,v.flux_step hh (J.onTrack _ hz).bound]

theorem motion (hs : F.Active s) (ht : F.Active t) :
    |(|u.flux t|-|u.flux s|) - (|u.wave t|-|u.wave s|)*u.rate t| ≤ err u*|t-s| := by
  have eq {z : ℝ} (h : F.Active z) : F.dir*u.wave z = |u.wave z| :=
    (abs_of_pos (direction h)).symm.trans (by rw [abs_mul,F.unit,one_mul])
  rw [← eq ht,← eq hs,← ht.forward,← hs.forward,← mul_sub,← mul_sub,mul_assoc,
    ← mul_sub,abs_mul,F.unit,one_mul]
  exact u.flux_residual hs.bound ht.bound

def rel (u v : Arm k B) (q t : ℝ) := |u.flux t|-q*|v.flux t|

theorem near_signs (J : Window F a b) (h : Lead u v a b) (hs : s ∈ Icc a b)
    (hq : q ∈ Icc 0 1.124) (he : rel u v q s = 0) :
    ∀ᶠ t in 𝓝[≠] s, t ∈ Icc a b →
      (|u.wave t| ≤ |u.wave s| → rel u v q t < 0) ∧
      (|u.wave s| ≤ |u.wave t| → 0 < rel u v q t) := by
  have hu : |u.flux s| ≤ 1.124*|v.flux s| :=
    (sub_eq_zero.mp he).trans_le (mul_le_mul_of_nonneg_right hq.2 (abs_nonneg _))
  filter_upwards [nearby J h hs hu] with t hh
  intro ht
  have hm := abs_le.mp (motion (J.onTrack _ hs) (J.onTrack _ ht))
  have hw : |u.wave t-u.wave s| = |(|u.wave t|-|u.wave s|)| := by
    have eq {z : ℝ} (h : F.Active z) : F.dir*u.wave z = |u.wave z| :=
      (abs_of_pos (direction h)).symm.trans (by rw [abs_mul,F.unit,one_mul])
    rw [← eq (J.onTrack _ ht),← eq (J.onTrack _ hs),← mul_sub,abs_mul,F.unit,one_mul]
  specialize hh ht
  rw [hw] at hh
  have hp := mul_le_mul hq.2 (abs_abs_sub_abs_le_abs_sub (v.flux t) (v.flux s))
    (abs_nonneg _) (by norm_num)
  rw [← abs_of_nonneg hq.1,← abs_mul] at hp
  unfold rel at *
  constructor
  · intro hw; rw [abs_of_nonpos (sub_nonpos.mpr hw)] at hh
    linarith only [he,hm.2,hh,(abs_le.mp hp).1]
  intro hw; rw [abs_of_nonneg (sub_nonneg.mpr hw)] at hh
  linarith only [he,hm.1,hh,(abs_le.mp hp).2]

theorem test (J : Window F a b) (h : Lead u v a b) (hp : Quarter u.phase a b)
    (hq : q ∈ Icc 0 1.124) : Line (rel u v q) a b := by
  have hc : Continuous (rel u v q) :=
    u.flux_cont.abs.sub (continuous_const.mul v.flux_cont.abs)
  rcases hp with hm|hm
  · apply Up.affine _ hc
    intro z hz he
    filter_upwards [near_signs J h hz hq he] with t ht
    exact fun h => ⟨fun ha => (ht h).1 (hm h hz ha.le),fun ha => (ht h).2 (hm hz h ha.le)⟩
  have hu : Up (fun z => -rel u v q z) a b := by
    intro z hz he
    filter_upwards [near_signs J h hz hq (neg_eq_zero.mp he)] with t ht
    exact fun h => ⟨fun ha => neg_neg_of_pos ((ht h).2 (hm h hz ha.le)),
      fun ha => neg_pos.mpr ((ht h).1 (hm hz h ha.le))⟩
  simpa only [neg_neg] using (hu.affine hc.neg).neg

def Accurate (F : Track u x) := F.proxy = u.flux

theorem speed_eq (h : Accurate F) (ht : F.Active t) : F.g t = K k * |u.flux t| := by
  rw [Track.g,Fit.vel,h,mul_left_comm,ht.forward]

theorem order (J : Window F a b) (J' : Window G a b) (h : Lead u v a b)
    (hp : Quarter u.phase a b) (hF : Accurate F) (hG : Accurate G) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 1 ∧ ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b →
      (∀ z ∈ Ioo s t, z ∉ zeros P) → Pair F G s t ∨ Pair G F s t := by
  obtain ⟨P,hP,he⟩ := test J h hp (q:=1) (by constructor <;> norm_num)
  refine ⟨P,hP,?_⟩
  intro s t hs hst ht hn
  have hm (z : ℝ) (hz : z ∈ Icc s t) : (0 < P.eval z ↔ G.g z < F.g z) ∧
      (P.eval z < 0 ↔ F.g z < G.g z) := by
    have hz' := Icc_subset_Icc hs ht hz
    rw [speed_eq hF (J.onTrack _ hz'),speed_eq hG (J'.onTrack _ hz'),
      mul_lt_mul_iff_right₀ u.kp,mul_lt_mul_iff_right₀ u.kp]
    simpa only [rel,one_mul,sub_pos,sub_neg] using he _ hz'
  rcases polarity _ hn with h₁|h₂
  · exact Or.inl ⟨J.sub hs hst ht,J'.sub hs hst ht,fun z hz => le_of_not_gt
      fun he => (h₁ _ hz).not_gt ((hm _ hz).1.mpr he)⟩
  exact Or.inr ⟨J'.sub hs hst ht,J.sub hs hst ht,fun z hz => le_of_not_gt
    fun he => (h₂ _ hz).not_gt ((hm _ hz).2.mpr he)⟩

end StandardMapModerateThreshold.Traverse
