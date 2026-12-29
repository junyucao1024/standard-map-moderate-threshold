module

public import StandardMapModerateThreshold.KernelMean.Average
public import StandardMapModerateThreshold.Trim.Price

/-!
# A continuous majorant for the signed bond tariff
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Trim.Mean

open KernelMean (edge_nn edge_le extra)
open Real Det Large MeasureTheory intervalIntegral Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x y t r p : ℝ}

def profile (p : ℝ) :=
  3.575 * R 1.725 p + ((-3.383) * R 6.55 p)

def smooth (p : ℝ) := KernelMean.edge p * profile p

theorem profile_cont : Continuous profile :=
  (continuous_const.mul (R_cont (by norm_num))).add
    (continuous_const.mul (R_cont (by norm_num)))

theorem smooth_cont : Continuous smooth :=
  (show Continuous KernelMean.edge by unfold KernelMean.edge; fun_prop).mul profile_cont

theorem profile_neg (p : ℝ) : profile (-p) = profile p := by simp [profile,R]

theorem profile_nn (p : ℝ) : 0 ≤ profile p := by
  have t : R 6.55 p ≤ R 1.725 p := one_div_le_one_div_of_le
    (by positivity : 0 < max (1.725:ℝ) |p|) (max_le_max_right _ (by norm_num))
  unfold profile
  linarith only [t,R_pos (by norm_num : (0:ℝ)<1.725) p]

theorem smooth_nn (p : ℝ) : 0 ≤ smooth p := mul_nonneg (edge_nn _) (profile_nn _)
theorem smooth_le (p : ℝ) : smooth p ≤ profile p :=
  mul_le_of_le_one_left (profile_nn _) (edge_le _)

theorem small (h : |p| ≤ 1.725) : profile p = 3.575/1.725 - 3.383/6.55 := by
  rw [profile,R,R,max_eq_left h,max_eq_left (show |p| ≤ 6.55 by linarith only [h])]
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
  · rw [smooth,KernelMean.edge,max_eq_left (by linarith only [h']),min_eq_right zero_le_one,
      zero_mul,zero_add,← profile_neg p]
    exact (smooth_le _).trans (le_add_of_nonneg_right hz)
  rw [show smooth (-p) = 0 by
    rw [smooth,KernelMean.edge,max_eq_left (by linarith only [h']),min_eq_right zero_le_one,zero_mul],add_zero]
  exact (smooth_le _).trans (le_add_of_nonneg_right hz)

theorem profile_cap (p : ℝ) : profile p * |p| ≤ 2.69 := by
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
    ht 6.55 (by norm_num)]

theorem smooth_cap (p : ℝ) : smooth p * |p| ≤ 2.69 :=
  (mul_le_mul_of_nonneg_right (smooth_le _) (abs_nonneg _)).trans (profile_cap _)

theorem fee_smooth (x y : ℝ) : fee x y ≤ smooth (x*y) := by
  unfold fee
  generalize x*y = p
  rcases le_or_gt p 0 with h|h
  · rw [max_eq_left (inv_nonpos.mpr h),show tariff 0 = 0 by norm_num [tariff]]
    exact smooth_nn _
  rw [max_eq_right (inv_pos.mpr h).le,smooth,KernelMean.edge,min_eq_left
    (le_max_of_le_right (by linarith only [h])),one_mul]
  rcases le_or_gt p 1.725 with h₁|h₁
  · rw [small (by rwa [abs_of_pos h])]
    exact (min_le_left _ _).trans (by norm_num)
  have ht : R 1.725 p = p⁻¹ := by rw [R,abs_of_pos h,max_eq_right h₁.le,one_div]
  refine le_trans (min_le_right ..) ?_
  rw [profile,ht]
  have hr : R 6.55 p ≤ p⁻¹ := by
    rw [R,abs_of_pos h,← one_div]
    exact one_div_le_one_div_of_le h (le_max_right ..)
  have hd : R 6.55 p ≤ 1/6.55 := one_div_le_one_div_of_le (by norm_num) (le_max_left ..)
  exact max_le (by linarith only [hr]) (by linarith only [hd])

end StandardMapModerateThreshold.Trim.Mean

/-!
## A small uniform deduction from the short bond fee
-/

namespace StandardMapModerateThreshold.Trim

open Real MeasureTheory Set Filter Det
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k p : ℝ} {z : Torus} {Z : Torus}

def deducted (k : ℝ) (z : Torus) := max 0 (toll k z - 0.005)

def effective (k : ℝ) (z : Torus) := rowFee k z + deducted k z

theorem effective_nn (hk : 1550 ≤ K k) : 0 ≤ effective k Z :=
  add_nonneg (row_nn hk) (le_max_left ..)

theorem physical_effective (k : ℝ) (z : Torus) :
    physical k z ≤ effective k z + 0.005 := by
  rw [physical,effective,add_assoc]
  exact add_le_add le_rfl (sub_le_iff_le_add.mp (le_max_right ..))

namespace Mean

open KernelMean (extra)

def reduced (p : ℝ) := max 0 (smooth p - 0.005)

theorem reduced_nn (p : ℝ) : 0 ≤ reduced p := le_max_left ..

theorem reduced_cont : Continuous reduced :=
  continuous_const.max (smooth_cont.sub continuous_const)

theorem reduced_cap (p : ℝ) : reduced p * |p| ≤ 2.69 :=
  (mul_le_mul_of_nonneg_right (max_le (smooth_nn p)
    (sub_le_self _ (by norm_num : (0:ℝ) ≤ 0.005))) (abs_nonneg p)).trans (smooth_cap p)

/-- The deduction removes the entire reciprocal tail above 40.
The estimate uses only one deduction even in the transition strip. -/
theorem reduced_pair (p : ℝ) :
    reduced p + reduced (-p) ≤ (profile p + extra p) + (-0.192)*R 40 p := by
  have hh : R 40 p ≤ R 6.55 p := one_div_le_one_div_of_le (by positivity)
    (max_le_max_right _ (by norm_num))
  have ht : R 6.55 p ≤ R 1.725 p := one_div_le_one_div_of_le (by positivity)
    (max_le_max_right _ (by norm_num))
  have hn : 0 ≤ extra p := mul_nonneg (by norm_num) (R_pos (by norm_num) _).le
  have hp : 0.192 * R 40 p ≤ profile p := by
    unfold profile
    linarith only [hh,ht]
  have hr : R 40 p ≤ 1/40 := one_div_le_one_div_of_le (by norm_num) (le_max_left ..)
  have hu := symm_price p
  rw [reduced,reduced,← max_add_add_right,← max_add_add_left,← max_add_add_left]
  exact max_le (max_le (by linarith only [hn,hp]) (by linarith only [hu,hr,smooth_nn p]))
    (max_le (by linarith only [hu,hr,smooth_nn (-p)]) (by linarith only [hu,hr]))

theorem upper_log_forty : log 40 ≤ 3.7 := by
  rw [show (40:ℝ) = (2*3)^2*(10/9) by norm_num,log_mul (by norm_num) (by norm_num),
    log_pow,log_mul (by norm_num) (by norm_num)]
  push_cast
  linarith only [log_two_lt_d9,log_three_lt_d9,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10/9)]

end Mean

end StandardMapModerateThreshold.Trim

/-!
## Rational logarithmic bounds for the integrated tariff
-/

namespace StandardMapModerateThreshold.Trim.Mean

open KernelMean (price poly extra cmul half reciprocal polyle near_log mid_log tiny_log log_end log_start two add)
open Real Det Large MeasureTheory intervalIntegral Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x z L p q : ℝ}

theorem upper_log : log 6.55 ≤ 1.8806 := by
  rw [show (6.55:ℝ) = 6.25*1.048 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith only [mid_log,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.048)]

def rate (L : ℝ) := 3.575 * poly (2*L-0.5452) -
  3.383 * poly (2*L-1.8806) + 0.000022 * poly (2*L+11.52) - 0.192 * poly (2*L-3.7)

theorem rate_bound (hl : 7.3485 ≤ L) (hu : L ≤ 9.22) :
    0.442^2 * 2.69 + rate L/2 ≤ 16.95 + 4*(L-7.35) := by
  unfold rate poly
  linarith only [hl,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem price_exact (hL : 1554 ≤ L) :
    price L (fun x => profile x + extra x) =
      3.575 * poly (2*log L-log 1.725) +
      ((-3.383) * poly (2*log L-log 6.55)) +
      0.000022 * poly (2*log L-log 0.00001) := by
  have hp : 0 < L := by linarith only [hL]
  have h₁ : Continuous (fun x => (3.575:ℝ)*R 1.725 x) := continuous_const.mul (R_cont (by norm_num))
  have h₂ : Continuous (fun x => (-3.383:ℝ)*R 6.55 x) := continuous_const.mul (R_cont (by norm_num))

  have h₄ : Continuous extra := continuous_const.mul (R_cont (by norm_num))
  have hu := hL.trans (le_self_pow₀ (show 1 ≤ L by linarith only [hL]) (by decide : 2 ≠ 0))

  rw [add hp.le profile_cont h₄]
  unfold profile extra
  rw [add hp.le h₁ h₂,cmul,cmul,cmul,
    reciprocal hp (by norm_num) (by linarith only [hu]),
    reciprocal hp (by norm_num) (by linarith only [hu]),
    reciprocal hp (by norm_num) (by linarith only [hu])]

theorem rate_price (hk : 1550 ≤ K k) :
    price (M k) reduced ≤ rate (log (M k))/2 := by
  have hp := zero_lt_one.trans (base_one hk)
  have he : Continuous extra := continuous_const.mul (R_cont (by norm_num))
  have h := half hp.le reduced_cont ((profile_cont.add he).add
    (continuous_const.mul (R_cont (by norm_num : (0:ℝ) < 40)))) reduced_pair
  change 2*price (M k) reduced ≤ price (M k) (fun x => profile x + extra x + (-0.192)*R 40 x) at h
  have hr : Continuous (fun x => (-0.192)*R 40 x) :=
    continuous_const.mul (R_cont (by norm_num))
  have hm := base_lower hk
  rw [add hp.le (show Continuous (fun x => profile x + extra x) from profile_cont.add he) hr,cmul,reciprocal hp (by norm_num)
    (by nlinarith only [hm] : 40 ≤ (M k)^2)] at h
  rw [price_exact (base_lower hk)] at h
  have hl := Sharp.log_lower hk
  have h₁ : log 1.725 ≤ 1.725-1 := log_le_sub_one_of_pos (by norm_num)
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<0.00001)
  have h₃ := polyle (by linarith only [hl,h₁] : 0 ≤ 2*log (M k)-log 1.725)
    (sub_le_sub_left near_log _)
  have h₄ := polyle (by linarith only [hl] : 0 ≤ 2*log (M k)-1.8806) (sub_le_sub_left upper_log _)

  have h₆ := polyle (by linarith only [hl,h₂] : 0 ≤ 2*log (M k)-log 0.00001)
    (show 2*log (M k)-log 0.00001 ≤ 2*log (M k)+11.52 by linarith only [tiny_log])
  have h₇ := polyle (by linarith only [hl] : 0 ≤ 2*log (M k)-3.7)
    (sub_le_sub_left upper_log_forty _)
  unfold rate
  linarith only [h,h₃,h₄,h₆,h₇]

local notation "μ₀" => OAI.StandardMapEntropy.area

theorem pointwise_scaled (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    1550 * K k * (∫ p : Circ, ∫ q : Circ, reduced (torusPotential k p * torusPotential k q)) ≤ 16.95 := by
  have ht := two hk reduced_cont reduced_nn (by norm_num) reduced_cap
  have h := rate_bound (Sharp.log_lower hk).le (log_end hk hu)
  have hs := rate_price hk
  have hh := log_transfer (by norm_num) hk log_start
  unfold price at hs
  apply le_of_mul_le_mul_left _ (show 0 < K k by linarith only [hk])
  linarith only [ht,h,hs,hh,hk]

theorem toll_eq (k : ℝ) (z : Torus) :
    toll k z = fee (torusPotential k z.1) (torusPotential k z.2) := by
  rw [toll,v,v,Charts.prev,q_zero,fee,mul_comm]
  rfl

def joint (k : ℝ) (z : Torus) := reduced (torusPotential k z.1 * torusPotential k z.2)

theorem joint_integrable (k : ℝ) : Integrable (joint k) μ₀ := by
  have hc : Continuous (joint k) := reduced_cont.comp
    (((continuous_torusPotential k).comp continuous_fst).mul
      ((continuous_torusPotential k).comp continuous_snd))
  rw [← integrableOn_univ]
  exact hc.continuousOn.integrableOn_compact isCompact_univ

theorem toll_joint (k : ℝ) (z : Torus) : deducted k z ≤ joint k z := by
  rw [deducted,toll_eq]
  exact max_le_max le_rfl (sub_le_sub_right (fee_smooth _ _) _)

theorem toll_int (k : ℝ) : Integrable (deducted k) μ₀ := by
  have hm : Measurable (toll k) := by
    have h₁ := (continuous_v k (-1)).measurable
    have h₂ := (continuous_v k 0).measurable
    have ht : Measurable (fun z => max 0 (v k z (-1)*v k z 0)⁻¹) := measurable_const.max (h₁.mul h₂).inv
    unfold toll fee tariff
    exact measurable_const.min ((measurable_const.mul ht).max ((measurable_const.mul ht).sub measurable_const))
  exact (joint_integrable k).mono' (show Measurable (deducted k) from
    measurable_const.max (hm.sub measurable_const)).aestronglyMeasurable (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ deducted k z from le_max_left ..)]
    exact toll_joint k z)

theorem toll_average (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    1550*K k * (∫ z, deducted k z ∂μ₀) ≤ 16.95 := by
  have h := integral_mono (toll_int k) (joint_integrable k) (toll_joint k)
  apply (mul_le_mul_of_nonneg_left h (by linarith only [hk] : 0 ≤ 1550*K k)).trans
  unfold OAI.StandardMapEntropy.area
  rw [integral_prod _ (joint_integrable k)]
  exact pointwise_scaled hk hu

end StandardMapModerateThreshold.Trim.Mean
