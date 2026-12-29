module

public import StandardMapModerateThreshold.Motion.AtLevel

/-!
# Injective planar sections of the paired graph map
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy
open MeasureTheory

def span := Set.Icc (-0.497:ℝ) 0.497
def square : Set Plane := span ×ˢ span

def slice (k : ℝ) (p q : Params) (e : Plane) :=
  square ∩ {d : Plane | liftProjection (e-d) ∈ both k p q}

def sweep (k : ℝ) (p q : Params) (e d : Plane) : Plane :=
  (out k p e.2 (e-d),out k q e.1 (e-d).swap)

def jac (k : ℝ) (p q : Params) (e d : Plane) :=
  planeMatrix (-factor k p e.2 (e-d)) (-cross k p e.2 (e-d))
    (-cross k q e.1 (e-d).swap) (-factor k q e.1 (e-d).swap)

variable {k : ℝ} {e d f : Plane} {p q : Params}

theorem square_meas : MeasurableSet square := measurableSet_Icc.prod measurableSet_Icc

theorem slice_meas (hk : 10000 ≤ K k) (p q : Params) (e : Plane) :
    MeasurableSet (slice k p q e) :=
  square_meas.inter ((both_meas hk p q).preimage
    (continuous_liftProjection.comp (continuous_const.sub continuous_id)).measurable)

theorem small_span {x : ℝ} (h : x ∈ span) : |x| ≤ 0.497 := abs_le.mpr h

theorem valid₁ (hd : d ∈ slice k p q e) : liftProjection (e-d) ∈ valid k p := hd.2.1
theorem valid₂ (hd : d ∈ slice k p q e) : liftProjection (e-d).swap ∈ valid k q := hd.2.2

theorem side₁ (hd : d ∈ slice k p q e) : |e.2-(e-d).2| ≤ 0.5 := by
  rw [Prod.snd_sub,sub_sub_cancel]
  exact (small_span hd.1.2).trans (by norm_num)

theorem side₂ (hd : d ∈ slice k p q e) : |e.1-(e-d).swap.2| ≤ 0.5 := by
  rw [Prod.snd_swap,Prod.fst_sub,sub_sub_cancel]
  exact (small_span hd.1.1).trans (by norm_num)

private theorem close {a b w : ℝ} (ha : |w-a| ≤ 0.0025) (hb : |w-b| ≤ 0.0025) :
    |b-a| ≤ 0.5 := by
  rw [abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp ha
  obtain ⟨h₃,h₄⟩ := abs_le.mp hb
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem injective (hk : 10000 ≤ K k) (p q : Params) (e : Plane) :
    Set.InjOn (sweep k p q e) (slice k p q e) := by
  intro d hd f hf he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hx := out_close hk (valid₁ hf) (side₁ hf)
  have hy := out_close hk (valid₂ hf) (side₂ hf)
  rw [← h₁] at hx
  rw [← h₂] at hy
  have h₃ := close (out_close hk (valid₁ hd) (side₁ hd)) hx
  have h₄ := close (out_close hk (valid₂ hd) (side₂ hd)) hy
  have ha := intersection hk (valid₁ hd) (valid₁ hf) (side₁ hd) (side₁ hf) h₁ h₄
  have hb := intersection hk (valid₂ hd) (valid₂ hf) (side₂ hd) (side₂ hf) h₂ h₃
  rw [Prod.fst_swap,Prod.fst_swap,Prod.snd_swap,Prod.snd_swap] at hb
  have hu : e-f = e-d := Prod.ext
    (sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [ha,hb])))
    (sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [ha,hb])))
  exact (sub_right_injective hu).symm

theorem jac_deriv (hk : 10000 ≤ K k) (hd : d ∈ slice k p q e) :
    HasFDerivWithinAt (sweep k p q e) (jac k p q e d) (slice k p q e) d := by
  have hd₁ := ((hasFDerivAt_id (𝕜 := ℝ) d).const_sub e)
  have hd₂ := hd₁.snd.prodMk hd₁.fst
  have h₁ := out_deriv (D := {z | liftProjection z ∈ valid k p ∧ |e.2-z.2| ≤ 0.5})
    hk (fun _ hz => hz.1) (fun _ hz => hz.2) ⟨valid₁ hd,side₁ hd⟩
  have h₂ := out_deriv (D := {z | liftProjection z ∈ valid k q ∧ |e.1-z.2| ≤ 0.5})
    hk (fun _ hz => hz.1) (fun _ hz => hz.2) ⟨valid₂ hd,side₂ hd⟩
  have ha := h₁.comp d hd₁.hasFDerivWithinAt
    (s := slice k p q e) (fun _ h => ⟨valid₁ h,side₁ h⟩)
  have hb := h₂.comp (t := {z | liftProjection z ∈ valid k q ∧ |e.1-z.2| ≤ 0.5}) d hd₂.hasFDerivWithinAt
    (s := slice k p q e) (fun _ h => ⟨valid₂ h,side₂ h⟩)
  refine (ha.prodMk hb).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro x
  change (planeDual _ _ (-x),planeDual _ _ (-x).swap) = _
  simp only [planeDual_apply,jac,planeMatrix_apply,Prod.fst_swap,Prod.snd_swap,Prod.fst_neg,
    Prod.snd_neg,mul_neg,neg_mul]
  rw [add_comm (-(factor k q _ _ * x.2))]

def density (k : ℝ) (p q : Params) (u : Torus) (d : Plane) :=
  0.9999 * (adjust (angle k p u) d.2 * adjust (angle k q u.swap) d.1)

private theorem det_bound {a b c d x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : x ≤ a) (hd : y ≤ d) (hb : |b| ≤ 0.003*a) (hc : |c| ≤ 0.003*d) :
    0.9999*(x*y) ≤ |(-a)*(-d) - (-b)*(-c)| := by
  have ha₀ := hx.trans ha
  have hd₀ := hy.trans hd
  have ht := mul_le_mul hb hc (abs_nonneg _) (by positivity)
  rw [← abs_mul] at ht
  apply le_trans _ (le_abs_self _)
  linarith only [le_abs_self (b*c),ht,mul_le_mul ha hd hy ha₀,mul_nonneg ha₀ hd₀]

theorem jac_lower (hk : 10000 ≤ K k) (hd : d ∈ slice k p q e) :
    density k p q (liftProjection (e-d)) d ≤ |(jac k p q e d).det| := by
  rw [jac,planeMatrix_det,density]
  have h₁ := factor_lower hk (valid₁ hd) (side₁ hd)
  have h₂ := factor_lower hk (valid₂ hd) (side₂ hd)
  rw [Prod.snd_sub,sub_sub_cancel] at h₁
  rw [Prod.snd_swap,Prod.fst_sub,sub_sub_cancel] at h₂
  exact det_bound
    (adjust_bound (angle_bound hk (valid₁ hd)) ((small_span hd.1.2).trans (by norm_num))).1
    (adjust_bound (angle_bound hk (valid₂ hd)) ((small_span hd.1.1).trans (by norm_num))).1
    h₁ h₂ (cross_bound hk (valid₁ hd) (side₁ hd)) (cross_bound hk (valid₂ hd) (side₂ hd))

end StandardMapModerateThreshold.Motion

/-!
## Area bound for each fixed section of the two graphs
-/

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy
open MeasureTheory
open scoped ENNReal
local notation "μ₀" => OAI.StandardMapEntropy.area

def fiber (S : Set Torus) (y : Circle) := (fun x : Circle => (x,y)) ⁻¹' S

def bundle (k : ℝ) (p q : Params) (u : Torus) :=
  fiber (target k p.j) u.2 ×ˢ fiber (target k q.j) u.1

def cell (e : Plane) :=
  Set.Ioc (e.1-0.5) (e.1-0.5+1) ×ˢ Set.Ioc (e.2-0.5) (e.2-0.5+1)

def weight (k : ℝ) (p q : Params) (u : Torus) (d : Plane) :=
  (both k p q).indicator (fun v => ENNReal.ofReal (density k p q v d)) u

variable {k : ℝ} {p q : Params} {d e : Plane}

theorem cell_projection (e : Plane) :
    MeasurePreserving liftProjection (volume.restrict (cell e)) μ₀ := by
  have h := (AddCircle.measurePreserving_mk 1 (e.1-0.5)).prod
    (AddCircle.measurePreserving_mk 1 (e.2-0.5))
  rw [Measure.prod_restrict] at h
  exact h

theorem fiber_meas {S : Set Torus} (hS : MeasurableSet S) (y : Circle) :
    MeasurableSet (fiber S y) :=
  hS.preimage (measurable_id.prodMk measurable_const)

theorem bundle_meas (hk : 10000 ≤ K k) (p q : Params) (u : Torus) :
    MeasurableSet (bundle k p q u) :=
  (fiber_meas (target_meas hk _) _).prod (fiber_meas (target_meas hk _) _)

private theorem stays {x y s : ℝ} (he : |y-(x-s)| ≤ 0.0025) (hs : s ∈ span) :
    y ∈ Set.Ioc (x-0.5) (x-0.5+1) := by
  obtain ⟨ha,hb⟩ := abs_le.mp he
  obtain ⟨hc,hd⟩ := abs_le.mp (small_span hs)
  constructor <;> linarith only [ha,hb,hc,hd]

theorem sweep_image (hk : 10000 ≤ K k) (p q : Params) (e : Plane) :
    sweep k p q e '' slice k p q e ⊆
      liftProjection ⁻¹' bundle k p q (liftProjection e) ∩ cell e := by
  rintro _ ⟨d,hd,rfl⟩
  exact ⟨⟨endpt_target hk (valid₁ hd) (side₁ hd),endpt_target hk (valid₂ hd) (side₂ hd)⟩,
    stays (out_close hk (valid₁ hd) (side₁ hd)) hd.1.1,
    stays (out_close hk (valid₂ hd) (side₂ hd)) hd.1.2⟩

theorem sweep_le (hk : 10000 ≤ K k) (p q : Params) (e : Plane) :
    ∫⁻ d in slice k p q e, ENNReal.ofReal (density k p q (liftProjection (e-d)) d) ≤
      μ₀ (bundle k p q (liftProjection e)) := by
  have hb := bundle_meas hk p q (liftProjection e)
  rw [← (cell_projection e).measure_preimage hb.nullMeasurableSet,
    Measure.restrict_apply ((cell_projection e).measurable hb)]
  refine le_trans ?_ (measure_mono (sweep_image hk p q e))
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume (slice_meas hk p q e)
    (fun _ hd => jac_deriv hk hd) (injective hk p q e)]
  exact setLIntegral_mono' (slice_meas hk p q e) (fun _ hd => ENNReal.ofReal_le_ofReal
    (jac_lower hk hd))

theorem section_bound (hk : 10000 ≤ K k) (p q : Params) (e : Plane) :
    ∫⁻ d in square, weight k p q (liftProjection (e-d)) d ≤
      μ₀ (bundle k p q (liftProjection e)) := by
  let S := (fun d => liftProjection (e-d)) ⁻¹' both k p q
  have hs : MeasurableSet S := (both_meas hk p q).preimage
    (continuous_liftProjection.comp (continuous_const.sub continuous_id)).measurable
  have he (d : Plane) : weight k p q (liftProjection (e-d)) d =
      S.indicator (fun d => ENNReal.ofReal (density k p q (liftProjection (e-d)) d)) d := by
    by_cases hd : d ∈ S
    · rw [weight,Set.indicator_of_mem hd,Set.indicator_of_mem (show liftProjection (e-d) ∈ both k p q from hd)]
    rw [weight,Set.indicator_of_notMem hd,Set.indicator_of_notMem (show liftProjection (e-d) ∉ both k p q from hd)]
  simp_rw [he]
  rw [setLIntegral_indicator hs,Set.inter_comm]
  exact sweep_le hk p q e

theorem bundle_value (k : ℝ) (p q : Params) (u : Torus) :
    μ₀ (bundle k p q u) = volume (fiber (target k q.j) u.1) * volume (fiber (target k p.j) u.2) := by
  rw [OAI.StandardMapEntropy.area,bundle,Measure.prod_prod,mul_comm]

theorem bundle_int (hk : 10000 ≤ K k) (p q : Params) :
    ∫⁻ u, μ₀ (bundle k p q u) ∂μ₀ = μ₀ (target k q.j) * μ₀ (target k p.j) := by
  have hm (j : ℕ) : Measurable (fun y => volume (fiber (target k j) y)) :=
    measurable_measure_prodMk_right (target_meas hk j)
  simp_rw [bundle_value]
  rw [OAI.StandardMapEntropy.area,lintegral_prod_mul (hm q.j).aemeasurable (hm p.j).aemeasurable,
    Measure.prod_apply_symm (target_meas hk q.j),Measure.prod_apply_symm (target_meas hk p.j)]
  rfl

theorem bundle_fn_meas (hk : 10000 ≤ K k) (p q : Params) :
    Measurable (fun u => μ₀ (bundle k p q u)) := by
  have hm (j : ℕ) : Measurable (fun y => volume (fiber (target k j) y)) :=
    measurable_measure_prodMk_right (target_meas hk j)
  simp_rw [bundle_value]
  exact ((hm _).comp measurable_fst).mul ((hm _).comp measurable_snd)

end StandardMapModerateThreshold.Motion

/-!
## Symmetric integration of the two first-order terms
-/

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy
open MeasureTheory
open scoped ENNReal
local notation "μ₀" => OAI.StandardMapEntropy.area

theorem abs_int (a : ℝ) (ha : 0 ≤ a) : (∫ s in -a..a, |s|) = a^2 := by
  have hc := continuous_id' (X := ℝ) |>.abs
  have h₁ : ∫ s in -a..(0:ℝ), |s| = ∫ s in -a..(0:ℝ), -s := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (neg_nonpos.mpr ha)]
    exact fun _ hs => abs_of_nonpos hs.2
  have h₂ : ∫ s in (0:ℝ)..a, |s| = ∫ s in (0:ℝ)..a, s := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ha]
    exact fun _ hs => abs_of_nonneg hs.1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-a) 0)
    (hc.intervalIntegrable 0 a),h₁,h₂,intervalIntegral.integral_neg,integral_id,integral_id]
  ring

theorem adjust_cont (a : ℝ) : Continuous (adjust a) := by unfold adjust; fun_prop

def mean : ℝ := 2*0.497-0.028*0.497^2

theorem adjust_int (a : ℝ) : (∫ s in span, adjust a s) = mean := by
  rw [span,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num)]
  have hf : Continuous (fun x : ℝ => 1-a*x) := by fun_prop
  have hg : Continuous (fun x : ℝ => 0.028*|x|) := by fun_prop
  unfold adjust
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => a*x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_id,abs_int _ (by norm_num),smul_eq_mul]
  unfold mean
  ring

theorem adjust_lint {a : ℝ} (ha : |a| ≤ 0.6) :
    (∫⁻ s in span, ENNReal.ofReal (adjust a s)) = ENNReal.ofReal mean := by
  rw [← adjust_int a,span,ofReal_integral_eq_lintegral_ofReal ((adjust_cont a).integrableOn_Icc)]
  filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (-0.497:ℝ)) (b := 0.497))]
    with s hs
  exact (adjust_bound ha ((small_span hs).trans (by norm_num))).1

def combinedMean : ℝ := 0.9999*(mean*mean)

theorem mean_pos : 0.974 < combinedMean := by norm_num [combinedMean,mean]

theorem density_int {k : ℝ} (hk : 10000 ≤ K k) {p q : Params} {u : Torus}
    (hu : u ∈ both k p q) :
    (∫⁻ d in square, weight k p q u d) = ENNReal.ofReal combinedMean := by
  have ha := angle_bound hk hu.1
  have hb := angle_bound hk (show u.swap ∈ valid k q from hu.2)
  let f := fun a x => ENNReal.ofReal (adjust a x)
  have hf (a : ℝ) : Measurable (f a) := (adjust_cont a).measurable.ennreal_ofReal
  have he : ∀ᵐ d ∂volume.restrict square, weight k p q u d =
      ENNReal.ofReal 0.9999 * (f (angle k q u.swap) d.1 * f (angle k p u) d.2) := by
    filter_upwards [ae_restrict_mem square_meas] with d hd
    have h₁ := (adjust_bound ha ((small_span hd.2).trans (by norm_num))).1
    rw [weight,Set.indicator_of_mem hu,density,ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul h₁,mul_comm (ENNReal.ofReal (adjust _ _))]
  rw [lintegral_congr_ae he,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,square,
    Measure.volume_eq_prod,← Measure.prod_restrict,lintegral_prod_mul (hf _).aemeasurable
    (hf _).aemeasurable]
  unfold f combinedMean
  rw [adjust_lint ha,adjust_lint hb,ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num [mean])]

end StandardMapModerateThreshold.Motion

/-!
## The joint stopping bound for all pairs of finite cutoffs
-/

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy
open High MeasureTheory
open scoped ENNReal
local notation "μ₀" => OAI.StandardMapEntropy.area

variable {k : ℝ}

theorem weight_meas (hk : 10000 ≤ K k) (p q : Params) :
    Measurable (Function.uncurry (weight k p q)) := by
  let f := fun x : Torus × Plane => ENNReal.ofReal (density k p q x.1 x.2)
  have hf : Measurable f := by
    unfold f density adjust
    have ha := angle_meas k p
    have hb := angle_meas k q
    fun_prop
  have he : Function.uncurry (weight k p q) =
      (Prod.fst ⁻¹' both k p q).indicator f := by
    funext x
    by_cases hx : x.1 ∈ both k p q
    · rw [Function.uncurry_apply_pair,weight,Set.indicator_of_mem hx,
        Set.indicator_of_mem (Set.mem_preimage.mpr hx)]
    rw [Function.uncurry_apply_pair,weight,Set.indicator_of_notMem hx,
      Set.indicator_of_notMem (show x ∉ Prod.fst ⁻¹' both k p q from hx)]
  rw [he]
  exact hf.indicator ((both_meas hk p q).preimage measurable_fst)

theorem translated (d : Plane) :
    MeasurePreserving (fun e : Plane => liftProjection (e-d))
      (volume.restrict (cell 0)) μ₀ := by
  let u := liftProjection d
  have hm := (measurePreserving_add_right volume (-u.1)).prod
    (measurePreserving_add_right volume (-u.2))
  have ht := hm.comp (cell_projection 0)
  have he : (fun e : Plane => liftProjection (e-d)) =
      Prod.map (fun x => x + -u.1) (fun x => x + -u.2) ∘ liftProjection := by
    funext e
    simp [liftProjection,Prod.map,u,sub_eq_add_neg]
  rw [he]
  exact ht

theorem transport (g : Torus → Plane → ℝ≥0∞) (hm : Measurable (Function.uncurry g)) :
    (∫⁻ e in cell 0, ∫⁻ d in square, g (liftProjection (e-d)) d) =
      ∫⁻ u, ∫⁻ d in square, g u d ∂volume ∂μ₀ := by
  have := areaProbability
  have hj : Measurable (Function.uncurry
      (fun e d => g (liftProjection (e-d)) d)) :=
    hm.comp ((continuous_liftProjection.comp (continuous_fst.sub continuous_snd)).measurable.prodMk
      measurable_snd)
  rw [lintegral_lintegral_swap hj.aemeasurable]
  have ht (d : Plane) : ∫⁻ e in cell 0, g (liftProjection (e-d)) d =
      ∫⁻ u, g u d ∂μ₀ :=
    (translated d).lintegral_comp (hm.comp (measurable_id.prodMk (measurable_const (a := d))))
  simp_rw [ht]
  rw [← lintegral_lintegral_swap hm.aemeasurable]

theorem integrated (hk : 10000 ≤ K k) (p q : Params) :
    ENNReal.ofReal combinedMean * μ₀ (both k p q) ≤ μ₀ (target k q.j) * μ₀ (target k p.j) := by
  have := areaProbability
  have hm := weight_meas hk p q
  have he : ∀ u, (∫⁻ d in square, weight k p q u d) =
      (both k p q).indicator (fun _ => ENNReal.ofReal combinedMean) u := by
    intro u
    by_cases hu : u ∈ both k p q
    · rw [density_int hk hu,Set.indicator_of_mem hu]
    simp only [weight,Set.indicator_of_notMem hu,lintegral_zero]
  have hh : ∫⁻ e in cell 0, ∫⁻ d in square, weight k p q (liftProjection (e-d)) d ≤
      μ₀ (target k q.j)*μ₀ (target k p.j) := by
    refine (lintegral_mono (section_bound hk p q)).trans_eq ?_
    rw [(cell_projection 0).lintegral_comp (bundle_fn_meas hk p q),bundle_int hk]
  rw [transport _ hm] at hh
  simp_rw [he] at hh
  rw [lintegral_indicator_const (both_meas hk p q)] at hh
  exact hh

theorem product_bound (hk : 10000 ≤ K k) (p q : Params) :
    0.974 * (μ₀).real (both k p q) ≤
      (μ₀).real (target k q.j) * (μ₀).real (target k p.j) := by
  have := areaProbability
  have he := ENNReal.toReal_mono (by finiteness) (integrated hk p q)
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (by linarith only [mean_pos] : 0 ≤ combinedMean)] at he
  exact (mul_le_mul_of_nonneg_right mean_pos.le measureReal_nonneg).trans he

theorem coupling (hk : 10000 ≤ K k) : Coupling k := by
  intro i j
  obtain ⟨p,q,hp,hq,hh⟩ := select_both hk i j
  have he := product_bound hk p q
  rw [hp,hq] at he
  rw [target_reverse hk]
  change _ ≤ 1.04 * (μ₀).real (target k j) * (μ₀).real (target k i)
  linarith only [he,hh,measureReal_nonneg (μ := μ₀) (s := joint k i j)]

end StandardMapModerateThreshold.Motion
