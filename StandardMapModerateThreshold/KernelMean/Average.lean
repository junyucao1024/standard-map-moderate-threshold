module

public import StandardMapModerateThreshold.KernelMean.Integral

/-!
# A positive linear bound and sign symmetrization
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.KernelMean

open Real Det Bond Large MeasureTheory intervalIntegral Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x y r L g : ℝ} {l : ℕ}
variable {f g : ℝ → ℝ}

def price (L : ℝ) (f : ℝ → ℝ) :=
  2*0.31875*0.442 * total L f + 0.31875^2 * pair L f

theorem mono (hL : 0 ≤ L) (hf : Continuous f) (hg : Continuous g) (he : ∀ x, f x ≤ g x) :
    price L f ≤ price L g := by
  have h₁ := intervalIntegral.integral_mono (neg_le_self (sq_nonneg L))
    (hf.intervalIntegrable _ _ (μ := volume)) (hg.intervalIntegrable _ _) he
  have h₂ : pair L f ≤ pair L g := by
    apply intervalIntegral.integral_mono (neg_le_self hL) ((flat_cont hL hf).intervalIntegrable _ _)
      ((flat_cont hL hg).intervalIntegrable _ _)
    intro x
    apply intervalIntegral.integral_mono (neg_le_self hL)
      ((show Continuous (fun y => f (x*y)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun y => g (x*y)) by fun_prop).intervalIntegrable _ _)
    exact fun _ => he _
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    (mul_le_mul_of_nonneg_left h₂ (by norm_num))

theorem add (hL : 0 ≤ L) (hf : Continuous f) (hg : Continuous g) :
    price L (fun x => f x + g x) = price L f + price L g := by
  have hs (x : ℝ) : flat L (fun x => f x + g x) x = flat L f x + flat L g x :=
    intervalIntegral.integral_add
      ((show Continuous (fun y => f (x*y)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun y => g (x*y)) by fun_prop).intervalIntegrable _ _)
  unfold price total pair
  simp only [hs]
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_add ((flat_cont hL hf).intervalIntegrable _ _)
      ((flat_cont hL hg).intervalIntegrable _ _)]
  ring

theorem cmul (L c : ℝ) (f : ℝ → ℝ) :
    price L (fun x => c * f x) = c * price L f := by
  unfold price total pair flat
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem opp (L : ℝ) (f : ℝ → ℝ) :
    price L (fun x => f (-x)) = price L f := by
  have he (x : ℝ) : flat L (fun x => f (-x)) x = flat L f x := by
    simpa only [flat,neg_mul] using flat_neg (L := L) (f := f) x
  simp only [price,pair,total,he,reflect]

theorem half (hL : 0 ≤ L) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x, f x + f (-x) ≤ g x) :
    2*price L f ≤ price L g := by
  have hn : Continuous (fun x => f (-x)) := by fun_prop
  have h := mono hL (hf.add hn) hg he
  change price L (fun x => f x + f (-x)) ≤ price L g at h
  rwa [add hL hf hn,opp,← two_mul] at h

def poly (l : ℝ) := 2*0.31875*0.442 * (2*(1+l)) + 0.31875^2 * (2*(2+2*l+l^2))

theorem reciprocal (hL : 0 < L) (hr : 0 < r) (hm : r ≤ L^2) :
    price L (R r) = poly (2*log L - log r) := by
  rw [price,total,R_range hr hm,pair_R hL hr hm,log_div (by positivity) hr.ne',log_pow]
  norm_num [poly]

end StandardMapModerateThreshold.KernelMean

/-!
## A continuous majorant for the signed bond tariff
-/

namespace StandardMapModerateThreshold.KernelMean

open Real Det Bond Large MeasureTheory intervalIntegral Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x y t r p : ℝ}

def profile (p : ℝ) :=
  4.995 * R 1.725 p + ((-4.5) * R 6.25 p + (-0.3) * R 16 p)

def edge (p : ℝ) := min 1 (max 0 (1+100000*p))

def smooth (p : ℝ) := edge p * profile p

def extra (p : ℝ) := 0.000022 * R 0.00001 p

theorem profile_cont : Continuous profile :=
  (continuous_const.mul (R_cont (by norm_num))).add
    ((continuous_const.mul (R_cont (by norm_num))).add (continuous_const.mul (R_cont (by norm_num))))

theorem edge_nn (p : ℝ) : 0 ≤ edge p := le_min zero_le_one (le_max_left ..)
theorem edge_le (p : ℝ) : edge p ≤ 1 := min_le_left ..

theorem smooth_cont : Continuous smooth :=
  (show Continuous edge by unfold edge; fun_prop).mul profile_cont

theorem profile_neg (p : ℝ) : profile (-p) = profile p := by simp [profile,R]

theorem profile_nn (p : ℝ) : 0 ≤ profile p := by
  have h : R 16 p ≤ R 1.725 p := one_div_le_one_div_of_le
    (by positivity : 0 < max (1.725:ℝ) |p|) (max_le_max_right _ (by norm_num))
  have t : R 6.25 p ≤ R 1.725 p := one_div_le_one_div_of_le
    (by positivity : 0 < max (1.725:ℝ) |p|) (max_le_max_right _ (by norm_num))
  unfold profile
  linarith only [h,t,R_pos (by norm_num : (0:ℝ)<1.725) p]

theorem smooth_nn (p : ℝ) : 0 ≤ smooth p := mul_nonneg (edge_nn _) (profile_nn _)
theorem smooth_le (p : ℝ) : smooth p ≤ profile p :=
  mul_le_of_le_one_left (profile_nn _) (edge_le _)

theorem small (h : |p| ≤ 1.725) : profile p = 4.995/1.725 - 0.73875 := by
  rw [profile,R,R,R,max_eq_left h,max_eq_left (show |p| ≤ 6.25 by linarith only [h]),
    max_eq_left (show |p| ≤ 16 by linarith only [h])]
  norm_num

theorem symm_price (p : ℝ) : smooth p + smooth (-p) ≤ profile p + extra p := by
  have hz : 0 ≤ extra p := mul_nonneg (by norm_num) (R_pos (by norm_num) _).le
  by_cases h : |p| ≤ 0.00001
  · have he : extra p = 2.2 := by rw [extra,R,max_eq_left h]; norm_num
    have ht := small (show |p| ≤ 1.725 by linarith only [h])
    linarith only [ht,he,smooth_le p,smooth_le (-p),profile_neg p]
  have h' : p < -0.00001 ∨ 0.00001 < p := by
    by_contra! ht
    exact h (abs_le.mpr ht)
  rcases h' with h'|h'
  · rw [smooth,edge,max_eq_left (by linarith only [h']),min_eq_right zero_le_one,
      zero_mul,zero_add,← profile_neg p]
    exact (smooth_le _).trans (le_add_of_nonneg_right hz)
  rw [show smooth (-p) = 0 by
    rw [smooth,edge,max_eq_left (by linarith only [h']),min_eq_right zero_le_one,zero_mul],add_zero]
  exact (smooth_le _).trans (le_add_of_nonneg_right hz)

theorem profile_cap (p : ℝ) : profile p * |p| ≤ 3.73 := by
  rcases le_or_gt |p| 1.725 with h|h
  · exact (mul_le_mul_of_nonneg_left h (profile_nn _)).trans (by rw [small h]; norm_num)
  have ht (r : ℝ) (hr : 1.725 ≤ r) : 1.725/r ≤ R r p * |p| := by
    have hp : 0 < r := by linarith only [hr]
    rw [R,div_mul_eq_mul_div,one_mul,div_le_div_iff₀ hp (by positivity)]
    rcases max_choice r |p| with he|he
    · rw [he]; exact mul_le_mul_of_nonneg_right h.le hp.le
    rw [he,mul_comm]; exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  unfold profile
  linarith only [R_mul (by norm_num : (0:ℝ)<1.725) p,
    ht 6.25 (by norm_num), ht 16 (by norm_num)]

theorem smooth_cap (p : ℝ) : smooth p * |p| ≤ 3.73 :=
  (mul_le_mul_of_nonneg_right (smooth_le _) (abs_nonneg _)).trans (profile_cap _)

private theorem middle (hp : 1.725 < p) (ht : p ≤ 6.25) : tariff p⁻¹ ≤ profile p := by
  have hp' : 0 < p := by linarith only [hp]
  have h : 0.16 ≤ p⁻¹ := by rw [← one_div,le_div_iff₀ hp']; linarith only [ht]
  have hn : 0.125 < p⁻¹ := by linarith only [h]
  rw [tariff,ite_eq_right hn.not_ge,Bond.slope,max_eq_right (div_nonneg (sub_nonneg.mpr h)
    (by norm_num)),profile,R,R,R,abs_of_pos hp',max_eq_right hp.le,max_eq_left ht,
    max_eq_left (show p ≤ 16 by linarith only [ht]),one_div p]
  refine (min_le_right _ _).trans ?_
  rw [div_eq_mul_one_div,show (1:ℝ)/0.48 = 25/12 by norm_num]
  linarith only [h]

private theorem tail (hp : 6.25 < p) : tariff p⁻¹ ≤ profile p := by
  have hp' : 0 < p := by linarith only [hp]
  have h : p⁻¹ ≤ 0.16 := by rw [← one_div,div_le_iff₀ hp']; linarith only [hp]
  rw [tariff,Bond.slope,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by norm_num)),
    mul_zero,zero_add,profile,R,R,abs_of_pos hp',max_eq_right (show 1.725 ≤ p by linarith only [hp]),
    max_eq_right hp.le,one_div p]
  apply (min_le_right _ _).trans
  split
  · have he : R 16 p ≤ p⁻¹ := by
      rw [R,abs_of_pos hp',← one_div]
      exact one_div_le_one_div_of_le hp' (le_max_right ..)
    linarith only [he]
  next h' =>
    have ht : R 16 p ≤ 1/16 := one_div_le_one_div_of_le (by norm_num) (le_max_left ..)
    linarith only [ht,h']

theorem fee_smooth (x y : ℝ) : Bond.fee x y ≤ smooth (x*y) := by
  unfold Bond.fee
  generalize x*y = p
  rcases le_or_gt p 0 with h|h
  · rw [max_eq_left (inv_nonpos.mpr h),show tariff 0 = 0 by norm_num [tariff,Bond.slope]]
    exact smooth_nn _
  rw [max_eq_right (inv_pos.mpr h).le,smooth,edge,min_eq_left
    (le_max_of_le_right (by linarith only [h])),one_mul]
  rcases le_or_gt p 1.725 with h₁|h₁
  · rw [small (by rwa [abs_of_pos h])]
    exact (min_le_left _ _).trans (by norm_num)
  rcases le_or_gt p 6.25 with h₂|h₂
  · exact middle h₁ h₂
  exact tail h₂

end StandardMapModerateThreshold.KernelMean

/-!
## Rational logarithmic bounds for the integrated tariff
-/

namespace StandardMapModerateThreshold.KernelMean

open Real Det Bond Large MeasureTheory intervalIntegral Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y L : ℝ}

theorem log_start : log (1550+4) ≤ 7.35 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (1550+4)/(2^9*3))
  rw [log_div (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num),log_pow] at h
  push_cast at h
  linarith only [h,log_two_lt_d9,log_three_lt_d9]

theorem log_end (hk : 1550 ≤ K k) (hu : K k ≤ 10000) : log (M k) ≤ 9.22 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(10000+4)/(3^9/2))
  rw [log_div (by norm_num) (by norm_num),log_div (by norm_num) (by norm_num),log_pow] at h
  push_cast at h
  have ht := log_le_log (zero_lt_one.trans (base_one hk))
    (show M k ≤ 10000+4 by rw [M_eq]; linarith only [hu])
  exact ht.trans (by linarith only [h,log_three_lt_d9,log_two_gt_d9])

theorem near_log : 0.5452 ≤ log 1.725 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2*3/5)^3/1.725)
  rw [log_div (by norm_num) (by norm_num),log_pow,log_div (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num)] at h
  push_cast at h
  linarith only [h,log_two_gt_d9,log_three_gt_d9,log_five_lt_d9]

theorem mid_log : log 6.25 ≤ 1.8326 := by
  rw [show (6.25:ℝ) = (5/2)^2 by norm_num,log_pow,log_div (by norm_num) (by norm_num)]
  push_cast
  linarith only [log_five_lt_d9,log_two_gt_d9]

theorem far_log : log 16 ≤ 2.7726 := by
  rw [show (16:ℝ) = 2^4 by norm_num,log_pow]
  push_cast
  linarith only [log_two_lt_d9]

theorem tiny_log : -11.52 ≤ log 0.00001 := by
  rw [show (0.00001:ℝ) = ((2*5)^5)⁻¹ by norm_num,log_inv,log_pow,
    log_mul (by norm_num) (by norm_num)]
  push_cast
  linarith only [log_two_lt_d9,log_five_lt_d9]

theorem polyle (hx : 0 ≤ x) (h : x ≤ y) : poly x ≤ poly y := by
  unfold poly
  linarith only [h,pow_le_pow_left₀ hx h 2]

def rate (L : ℝ) := 4.995 * poly (2*L-0.5452) -
  4.5 * poly (2*L-1.8326) - 0.3 * poly (2*L-2.7726) + 0.000022 * poly (2*L+11.52)

theorem rate_bound (hl : 7.3485 ≤ L) (hu : L ≤ 9.22) :
    0.442^2 * 3.73 + rate L/2 ≤ 27 + 5*(L-7.35) := by
  unfold rate poly
  linarith only [hl,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem price_exact (hL : 1554 ≤ L) :
    price L (fun x => profile x + extra x) =
      4.995 * poly (2*log L-log 1.725) +
      ((-4.5) * poly (2*log L-log 6.25) + (-0.3) * poly (2*log L-log 16)) +
      0.000022 * poly (2*log L-log 0.00001) := by
  have hp : 0 < L := by linarith only [hL]
  have h₁ : Continuous (fun x => (4.995:ℝ)*R 1.725 x) := continuous_const.mul (R_cont (by norm_num))
  have h₂ : Continuous (fun x => (-4.5:ℝ)*R 6.25 x) := continuous_const.mul (R_cont (by norm_num))
  have h₃ : Continuous (fun x => (-0.3:ℝ)*R 16 x) := continuous_const.mul (R_cont (by norm_num))
  have h₄ : Continuous extra := continuous_const.mul (R_cont (by norm_num))
  have hu := hL.trans (le_self_pow₀ (show 1 ≤ L by linarith only [hL]) (by decide : 2 ≠ 0))
  have h₂₃ : Continuous (fun x => -4.5*R 6.25 x + -0.3*R 16 x) := h₂.add h₃
  rw [add hp.le profile_cont h₄]
  unfold profile extra
  rw [add hp.le h₁ h₂₃,add hp.le h₂ h₃,cmul,cmul,cmul,cmul,
    reciprocal hp (by norm_num) (by linarith only [hu]),
    reciprocal hp (by norm_num) (by linarith only [hu]),
    reciprocal hp (by norm_num) (by linarith only [hu]),
    reciprocal hp (by norm_num) (by linarith only [hu])]

theorem rate_price (hk : 1550 ≤ K k) :
    price (M k) smooth ≤ rate (log (M k))/2 := by
  have hp := zero_lt_one.trans (base_one hk)
  have he : Continuous extra := continuous_const.mul (R_cont (by norm_num))
  have h := half hp.le smooth_cont (profile_cont.add he) symm_price
  change 2*price (M k) smooth ≤ price (M k) (fun x => profile x + extra x) at h
  rw [price_exact (base_lower hk)] at h
  have hl := Sharp.log_lower hk
  have h₁ : log 1.725 ≤ 1.725-1 := log_le_sub_one_of_pos (by norm_num)
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<0.00001)
  have h₃ := polyle (by linarith only [hl,h₁] : 0 ≤ 2*log (M k)-log 1.725)
    (sub_le_sub_left near_log _)
  have h₄ := polyle (by linarith only [hl] : 0 ≤ 2*log (M k)-1.8326) (sub_le_sub_left mid_log _)
  have h₅ := polyle (by linarith only [hl] : 0 ≤ 2*log (M k)-2.7726) (sub_le_sub_left far_log _)
  have h₆ := polyle (by linarith only [hl,h₂] : 0 ≤ 2*log (M k)-log 0.00001)
    (show 2*log (M k)-log 0.00001 ≤ 2*log (M k)+11.52 by linarith only [tiny_log])
  unfold rate
  linarith only [h,h₃,h₄,h₅,h₆]

end StandardMapModerateThreshold.KernelMean

/-!
## The integrated price of adjacent pairs
-/

namespace StandardMapModerateThreshold.KernelMean

open Real Det Bond Large MeasureTheory intervalIntegral Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k z p q : ℝ}

local notation "μ₀" => OAI.StandardMapEntropy.area

theorem pointwise_scaled (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    1550 * K k * (∫ p : Circ, ∫ q : Circ, smooth (torusPotential k p * torusPotential k q)) ≤ 27 := by
  have ht := two hk smooth_cont smooth_nn (by norm_num) smooth_cap
  have h := rate_bound (Sharp.log_lower hk).le (log_end hk hu)
  have hs := rate_price hk
  have hh := log_transfer (by norm_num) hk log_start
  unfold price at hs
  apply le_of_mul_le_mul_left _ (show 0 < K k by linarith only [hk])
  linarith only [ht,h,hs,hh,hk]

theorem toll_eq (k : ℝ) (z : Torus) :
    toll k z = Bond.fee (torusPotential k z.1) (torusPotential k z.2) := by
  rw [toll,v,v,Charts.prev,q_zero,Bond.fee,mul_comm]
  rfl

def joint (k : ℝ) (z : Torus) := smooth (torusPotential k z.1 * torusPotential k z.2)

theorem joint_integrable (k : ℝ) : Integrable (joint k) μ₀ := by
  have hc : Continuous (joint k) := smooth_cont.comp
    (((continuous_torusPotential k).comp continuous_fst).mul
      ((continuous_torusPotential k).comp continuous_snd))
  rw [← integrableOn_univ]
  exact hc.continuousOn.integrableOn_compact isCompact_univ

theorem toll_joint (k : ℝ) (z : Torus) : toll k z ≤ joint k z := by
  rw [toll_eq]
  exact fee_smooth _ _

theorem toll_int (k : ℝ) : Integrable (toll k) μ₀ := by
  have hm : Measurable (toll k) := by
    have h₁ := (continuous_v k (-1)).measurable
    have h₂ := (continuous_v k 0).measurable
    unfold toll Bond.fee tariff Bond.slope
    exact measurable_const.min ((measurable_const.mul (measurable_const.max
      (((measurable_const.max (h₁.mul h₂).inv).sub measurable_const).div measurable_const))).add
      ((Measurable.ite (measurableSet_le (measurable_const.max (h₁.mul h₂).inv)
        measurable_const) measurable_const measurable_const).mul (measurable_const.max (h₁.mul h₂).inv)))
  exact (joint_integrable k).mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ toll k z from Bond.fee_nn)]
    exact toll_joint k z)

theorem toll_average (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    1550*K k * (∫ z, toll k z ∂μ₀) ≤ 27 := by
  have h := integral_mono (toll_int k) (joint_integrable k) (toll_joint k)
  apply (mul_le_mul_of_nonneg_left h (by linarith only [hk] : 0 ≤ 1550*K k)).trans
  unfold OAI.StandardMapEntropy.area
  rw [integral_prod _ (joint_integrable k)]
  exact pointwise_scaled hk hu

theorem int_bit {P : Set Torus} (h : MeasurableSet P) : Integrable (bit P) μ₀ :=
  (integrable_const (1:ℝ)).indicator h

theorem zero_set (k : ℝ) : MeasurableSet {z | v k z 0 = 0} :=
  (isClosed_eq (continuous_v k 0) continuous_const).measurableSet

theorem zero_null (hk : 1550 ≤ K k) :
    (∫ z, bit {z | v k z 0 = 0} z ∂μ₀) = 0 := by
  let P := {p : Circ | |torusPotential k p| ≤ 0}
  have he : bit {z | v k z 0 = 0} = fun z => P.indicator (1 : Circ → ℝ) z.1 := by
    ext z
    simp [bit,Set.indicator,v,q_zero,P]
  rw [he]
  unfold OAI.StandardMapEntropy.area
  rw [integral_fun_fst (P.indicator (1 : Circ → ℝ)),
    integral_indicator_one (isClosed_le (continuous_torusPotential k).abs continuous_const).measurableSet]
  simp only [Measure.real,measure_univ, ENNReal.toReal_one, one_smul]
  have hh := level hk (le_refl 0) (by norm_num)
  exact le_antisymm (le_of_mul_le_mul_left (by simpa [Measure.real] using! hh)
    (by linarith only [hk] : 0 < K k)) ENNReal.toReal_nonneg

theorem int_peak (k : ℝ) : Integrable (peakFee k) μ₀ :=
  (((int_bit (P := R3 k) (peak_measurable _ _ _ _)).const_mul _).add
    ((int_bit (P := R5 k) (peak_measurable _ _ _ _)).const_mul _)).sub
    ((int_bit (P := chi k) (peak_measurable _ _ _ _)).const_mul _)

theorem int_row (k : ℝ) : Integrable (rowFee k) μ₀ :=
  (int_peak k).add ((int_bit (zero_set k)).const_mul _)

theorem int_physical (k : ℝ) : Integrable (physical k) μ₀ :=
  (int_row k).add (toll_int k)

theorem peak_mean (k : ℝ) : (∫ z, peakFee k z ∂μ₀) =
    4.095*(μ₀).real (R3 k) + 7*(μ₀).real (R5 k) - 11.095*(μ₀).real (chi k) := by
  have h₁ := int_bit (P := R3 k) (peak_measurable _ _ _ _)
  have h₂ := int_bit (P := R5 k) (peak_measurable _ _ _ _)
  have h₃ := int_bit (P := chi k) (peak_measurable _ _ _ _)
  unfold peakFee
  have ha : Integrable (fun z => 4.095 * bit (R3 k) z + 7 * bit (R5 k) z) μ₀ :=
    (h₁.const_mul _).add (h₂.const_mul _)
  rw [MeasureTheory.integral_sub ha (h₃.const_mul _),
    MeasureTheory.integral_add (h₁.const_mul _) (h₂.const_mul _)]
  simp only [MeasureTheory.integral_const_mul,bit]
  unfold R3 R5 chi
  rw [integral_indicator_one (peak_measurable _ _ _ _),
    integral_indicator_one (peak_measurable _ _ _ _),
    integral_indicator_one (peak_measurable _ _ _ _)]

theorem price_bound (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    1550*K k * ((∫ z, physical k z ∂μ₀) + 11.095*(μ₀).real (chi k)) ≤
      27 + 4.095 * (1550*K k*(μ₀).real (R3 k)) + 7 * (1550*K k*(μ₀).real (R5 k)) := by
  unfold physical
  rw [MeasureTheory.integral_add (int_row k) (toll_int k)]
  unfold rowFee
  rw [MeasureTheory.integral_add (int_peak k) ((int_bit (zero_set k)).const_mul _),
    MeasureTheory.integral_const_mul,zero_null hk,peak_mean]
  linarith only [toll_average hk hu]

end StandardMapModerateThreshold.KernelMean
