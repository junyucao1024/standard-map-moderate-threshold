module

public import StandardMapModerateThreshold.Swing.Bound

/-!
# A sharper bound when only a few half periods are visited
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Swing

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z t a b r s C R B : ℝ} {n : ℕ}

open Beam Ripple
open Oscillation (Curve)

variable {g f : ℝ → ℝ} {p q m M w μ E H : ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}

theorem short_time {F : ℝ → ℝ} (hF : Pay F) (hp : Function.Periodic F 0.5)
    (hm : (∫ z in Ioo 0 0.5, F z) ≤ μ*0.5)
    (H : Curve f g a b) (hg : ∀ z ∈ Icc a b, m ≤ g z)
    (he : f b - f a ≤ n*0.5) :
    m * (∫ z in Ioo a b, F (f z)) ≤ n*(μ*0.5) := by
  let t := f a + (n:ℤ) • (0.5:ℝ)
  have hh : f b ≤ t := by
    unfold t; rw [zsmul_eq_mul,Int.cast_natCast]; linarith only [he]
  have hy : AEMeasurable (fun z => F (f z)) (volume.restrict (Ioo a b)) :=
    hF.meas.comp_aemeasurable ((H.continuous.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo)
  have hi : IntegrableOn (fun z => F (f z)) (Ioo a b) := by
    obtain ⟨c,_,hc⟩ := hF.bd
    apply Integrable.mono' (integrableOn_const (C:=c) measure_Ioo_lt_top.ne) hy.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (hF.nn _)]
    exact hc _
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ z in Ioo a b, g z * F (f z) := setIntegral_mono_on (hi.const_mul _)
      (H.int_weight hF) measurableSet_Ioo (fun z hz =>
        mul_le_mul_of_nonneg_right (hg z (Ioo_subset_Icc_self hz)) (hF.nn _))
    _ = ∫ z in Ioo (f a) (f b), F z := H.coord _
    _ ≤ ∫ z in Ioo (f a) t, F z := setIntegral_mono_set (hF.int_on measure_Ioo_lt_top.ne)
      (Eventually.of_forall hF.nn) (Eventually.of_forall (Ioo_subset_Ioo le_rfl hh))
    _ ≤ _ := by
      rw [oo_eq (H.ends.trans hh),show t = f a + (n:ℤ) • (0.5:ℝ) from rfl,
        hp.intervalIntegral_add_zsmul_eq _ _ hF.interval,
        hp.intervalIntegral_add_eq (f a) 0,zero_add,← oo_eq (by norm_num),zsmul_eq_mul,Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)

theorem shade_short (J : Span x a b) (hc : 0 < C) (hm : 0 < m)
    (hf : ∀ z ∈ Icc a b, m ≤ v.rate z) (hy : C ≤ m*y)
    (hp : Width (0.00131+y*0.5) p) (hq : Width (0.00131+y) q)
    (hh : (0.00084+2*p+q)/4 ≤ μ)
    (he : v.phase b-v.phase a ≤ n*0.5) :
    b-a-n*(μ*0.5)/m ≤ ∫ z in Ioo a b, shade v C z := by
  have ht := pos_of_mul_pos_right (hc.trans_le hy) hm.le
  have hl := short_time (drop_pay ht) (drop_period y) (drop_mean ht hp hq hh)
    (J.curve v) hf he
  rw [mul_comm m] at hl
  exact (sub_le_sub_left ((le_div_iff₀ hm).mpr hl) _).trans (shade_floor_basic J hc hm hf hy)

theorem shells (J : Span x a b) (hK : K k ≤ 10000) (hp : TrialSign u v w x 0 P)
    (hc : 0 < C) (hv : ∀ z ∈ Icc a b, v.rate z ≤ M) (hM : 0 ≤ M)
    (hh : 0.00665*M ≤ q*C)
    (he : ∃ r, 0.012 ≤ r ∧ price u v r a b ≤ E) :
    toll u v P x w q C a b ≤ E + 0.75/(K k*C) := by
  obtain ⟨r,hr,hl⟩ := he
  exact (bill J hK hp hr hc hv hM hh).trans (add_le_add_left hl _)

theorem bound_rate (u : Arm k B) (ht : |t| ≤ 18.02) :
    u.rate t ≤ u.ρ+(0.0453+0.0034*u.ρ)*|t| := by
  have he := u.disk_rate (Z:=(t:ℂ)) (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith only [ht])
  rw [Arm.changeBound,Arm.rate_real,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_eq_abs] at he
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans (he.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)))))

theorem cap_rate (u : Arm k B) (ht : |t| ≤ 18.02) (hs : |t| ≤ s)
    (hr : u.ρ ≤ R) :
    u.rate t ≤ R + (0.0453+0.0034*R)*s := by
  have := u.posρ
  have hR := u.posρ.trans_le hr
  exact (bound_rate u ht).trans (by gcongr)

theorem min_rate (u : Arm k B) (ht : |t| ≤ 18.02) (hs : |t| ≤ s)
    (hr : 1 ≤ R) (h : R ≤ u.ρ) (he : s ≤ 18.02) :
    R-(0.03642+0.00333*R)*s ≤ u.rate t := by
  apply le_trans _ (u.floor ht (hr.trans h))
  have := u.posρ
  linarith only [h,mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 0.03642+0.00333*u.ρ by positivity),
    mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h)]

theorem slow_range (v : Arm k B) (ht : |t| ≤ 18.02) (hs : |t| ≤ s) (hr : v.ρ ≤ R) :
    (1-0.0487*R*s)*v.ρ ≤ v.rate t ∧ v.rate t ≤ (1+0.0487*R*s)*v.ρ := by
  have := v.posρ
  have hR := v.posρ.trans_le hr
  have hx : 0.0487*v.ρ^2*|t| ≤ 0.0487*v.ρ*R*s := by
    rw [sq,← mul_assoc]
    gcongr
  constructor <;> linarith only [abs_le.mp (v.real_rate ht),hx]

theorem flux_max (v : Arm k B) (ht : |t| ≤ 18.02) (hs : |t| ≤ s) (hr : v.ρ ≤ R) :
    |v.flux t| ≤ 1.00131*((1+0.0487*R*s)*R) := by
  have := v.posρ
  have := (abs_nonneg _).trans hs
  have := v.posρ.trans_le hr
  apply (flux_up ht).trans
  exact mul_le_mul (by linarith only [show |v.wave t| ≤ 1 from abs_cos_le_one _])
    ((slow_range _ ht hs hr).2.trans (by gcongr)) (v.rate_pos ht).le (by norm_num)

end StandardMapModerateThreshold.Swing
