module

public import StandardMapModerateThreshold.KernelMean.Average

/-!
# Charging a logarithmic singularity by a family of reciprocals
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Bridge

open Real Det Bond Large MeasureTheory intervalIntegral Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x z t a b B d : ℝ}

local notation "μ₀" => OAI.StandardMapEntropy.area
local notation "ν" => volume.restrict (Ioc (0:ℝ) 1)

def weight (x : ℝ) := x^(-(0.12:ℝ))
def bonus (a x : ℝ) := log (1+a/|x|)
def kernel (a t x : ℝ) := a / (|x|+a*t)

theorem bonus_nn (ha : 0 ≤ a) (x : ℝ) : 0 ≤ bonus a x :=
  log_nonneg (le_add_of_nonneg_right (div_nonneg ha (abs_nonneg x)))

theorem kernel_nn (ha : 0 < a) (ht : 0 < t) (x : ℝ) : 0 ≤ kernel a t x := by
  unfold kernel; positivity

theorem kernel_cont (ha : 0 < a) (ht : 0 < t) : Continuous (kernel a t) :=
  continuous_const.div (continuous_id.abs.add continuous_const)
    (fun _ => by dsimp; positivity)

theorem kernel_le (ha : 0 < a) (ht : 0 < t) (x : ℝ) : kernel a t x ≤ a * R (a*t) x := by
  rw [kernel,R,mul_one_div]
  exact div_le_div_of_nonneg_left ha.le (by positivity) (max_le
    (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_right (by positivity)))

theorem weight_value : ∫ t, weight t ∂ν = 25/22 := by
  rw [← integral_of_le (a := (0:ℝ)) (b := 1) zero_le_one,weight_def,
    integral_rpow (.inl (by norm_num)),one_rpow,Real.zero_rpow (by norm_num)]
  norm_num
where weight_def : weight = fun x => x^(-(0.12:ℝ)) := rfl

theorem bonus_le (ha : 0 < a) (x : ℝ) :
    bonus a x ≤ ∫ t, kernel a t x ∂ν := by
  by_cases hx : x = 0
  · rw [hx,bonus,abs_zero,div_zero,add_zero,log_one]
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono
      fun t ht => kernel_nn ha ht.1 _)
  have hp := div_pos (abs_pos.mpr hx) ha
  rw [← integral_of_le zero_le_one]
  have he (t : ℝ) : kernel a t x = 1/(|x|/a+t) := by
    rw [kernel,show |x|/a+t = (|x|+a*t)/a by field_simp,one_div,inv_div]

  simp_rw [he]
  rw [integral_comp_add_left (fun z => 1/z),add_zero,integral_one_div (by
    rw [uIcc_of_le (le_add_of_nonneg_right zero_le_one)]
    exact fun h => hp.not_ge h.1),bonus]
  exact le_of_eq (congrArg log (by field_simp))

theorem weight_lower (ht : t ∈ Ioc (0:ℝ) 1) :
    1 + 0.12*(-log t) + (0.12*(-log t))^2/2 ≤ weight t := by
  have h := log_nonpos ht.1.le ht.2
  rw [weight,rpow_def_of_pos ht.1,show log t * (-0.12) = 0.12*(-log t) by ring]
  exact quadratic_le_exp_of_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr h))

theorem average (ha : 0 < a) {V : Torus → ℝ} (hv : Continuous V)
    (hd : 0 < d) (hh : ∀ t ∈ Ioc (0:ℝ) 1, d*(∫ u, kernel a t (V u) ∂μ₀) ≤ B*weight t) :
    Integrable (fun u => bonus a (V u)) μ₀ ∧ d * (∫ u, bonus a (V u) ∂μ₀) ≤ B*(25/22) := by
  let F := fun (t : ℝ) (u : Torus) => kernel a t (V u)
  have hm : AEStronglyMeasurable (Function.uncurry F) ((ν).prod μ₀) := by
    apply Measurable.aestronglyMeasurable
    exact measurable_const.div ((hv.measurable.comp measurable_snd).abs.add
      (measurable_const.mul measurable_fst))
  have hn (t : ℝ) (ht : 0 < t) : Integrable (F t) μ₀ :=
    ((kernel_cont ha ht).comp hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable weight ν :=
    Integrable.of_integral_ne_zero (by rw [weight_value]; norm_num)
  have hf : Integrable (Function.uncurry F) ((ν).prod μ₀) := by
    apply (integrable_prod_iff hm).mpr
    refine ⟨(ae_restrict_mem measurableSet_Ioc).mono (fun t ht => hn t ht.1),
      ((hi.const_mul B).div_const d).mono' hm.norm.integral_prod_right' ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have he (u : Torus) : ‖F t u‖ = F t u :=
      (Real.norm_eq_abs _).trans (abs_of_nonneg (kernel_nn ha ht.1 _))
    simp only [Function.uncurry_apply_pair,he,Real.norm_eq_abs]
    rw [abs_of_nonneg (MeasureTheory.integral_nonneg (fun _ => kernel_nn ha ht.1 _)),
      le_div_iff₀' hd]
    exact hh _ ht
  have hF : Integrable (fun u => ∫ t, F t u ∂ν) μ₀ := hf.integral_prod_right
  have hb : Integrable (fun u => bonus a (V u)) μ₀ := by
    exact hF.mono' ((measurable_const.add
      (measurable_const.div hv.measurable.abs)).log.aestronglyMeasurable)
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs,abs_of_nonneg (bonus_nn ha.le _)]
        exact bonus_le ha _)
  refine ⟨hb,(mul_le_mul_of_nonneg_left (MeasureTheory.integral_mono hb hF
    (fun u => bonus_le ha (V u))) hd.le).trans ?_⟩
  rw [← integral_integral_swap hf,← MeasureTheory.integral_const_mul,
    ← weight_value,← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_mono_ae (hf.integral_prod_left.const_mul _)
    (hi.const_mul _) ((ae_restrict_mem measurableSet_Ioc).mono hh)

end StandardMapModerateThreshold.Bridge

/-!
## Average of the internal two-row correction
-/

namespace StandardMapModerateThreshold.Bridge

open Real Det Bond Large MeasureTheory intervalIntegral Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x t L : ℝ}

open KernelMean
local notation "μ₀" => OAI.StandardMapEntropy.area

def line (L : ℝ) := 59.4+17*(L-7.35)

theorem poly_line (hl : 7.3485 ≤ L) (hu : L ≤ 9.22) (hx : 0 ≤ x) :
    0.442^2 + poly (2*L+x) ≤ line L * (1+0.12*x+(0.12*x)^2/2) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  have h₂ := mul_nonneg (sub_nonneg.mpr hl) hx
  have h₃ := mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg x)
  unfold line poly
  linarith only [hl,hu,hx,h₁,h₂,h₃,sq_nonneg x]

theorem poly_weight (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (ht : t ∈ Ioc (0:ℝ) 1) :
    1550*(0.442^2 + poly (2*log (M k)-log t)) ≤ (59.4 * K k)*weight t := by
  have hl := (Sharp.log_lower hk).le
  have hp : 0 ≤ line (log (M k)) := by unfold line; linarith only [hl]
  have hn := neg_nonneg.mpr (log_nonpos ht.1.le ht.2)
  have hb : 1550*line (log (M k)) ≤ 59.4 * K k := by
    unfold line
    linarith only [log_transfer (by norm_num) hk log_start,hk]
  rw [sub_eq_add_neg]
  refine (mul_le_mul_of_nonneg_left (poly_line hl (log_end hk hu) hn)
    (by norm_num : (0:ℝ) ≤ 1550)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul hb (weight_lower ht) (by positivity) (by linarith only [hk])

def product (k : ℝ) (u : Torus) := torusPotential k u.1 * torusPotential k u.2

theorem product_cont (k : ℝ) : Continuous (product k) :=
  ((continuous_torusPotential k).comp continuous_fst).mul
    ((continuous_torusPotential k).comp continuous_snd)

theorem pair_bound (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (ht : t ∈ Ioc (0:ℝ) 1) :
    1550*K k*(∫ u, kernel 1 t (product k u) ∂μ₀) ≤ 59.4 * weight t := by
  have hh : ∀ u, kernel 1 t (product k u) ≤ R t (product k u) := fun u => by
    simpa only [one_mul] using kernel_le zero_lt_one ht.1 (product k u)
  have h₁ : Integrable (fun u => kernel 1 t (product k u)) μ₀ :=
    ((kernel_cont zero_lt_one ht.1).comp (product_cont k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun u => R t (product k u)) μ₀ :=
    ((R_cont ht.1).comp (product_cont k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (mul_le_mul_of_nonneg_left (MeasureTheory.integral_mono h₁ h₂ hh)
    (by linarith only [hk] : 0 ≤ 1550*K k)).trans ?_
  have hm := zero_lt_one.trans (base_one hk)
  have h := KernelMean.two hk (R_cont ht.1) (fun u => (R_pos ht.1 u).le)
    zero_le_one (R_mul ht.1)
  have hg := reciprocal hm ht.1 (ht.2.trans (one_le_pow₀ (base_one hk).le))
  unfold price at hg
  unfold OAI.StandardMapEntropy.area
  rw [integral_prod _ h₂]
  unfold product
  apply le_of_mul_le_mul_left _ (by linarith only [hk] : 0 < K k)
  linarith only [h,hg,poly_weight hk hu ht]

def bond (k : ℝ) (u : Torus) := bonus 1 (product k u) / log (M k)

theorem bond_mean (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    Integrable (bond k) μ₀ ∧ 2000^2 * (∫ u, bond k u ∂μ₀) ≤ 15.3 := by
  obtain ⟨hi,hh⟩ := average zero_lt_one (product_cont k)
    (by linarith only [hk] : 0 < 1550*K k) (fun _ => pair_bound hk hu)
  have hl := Sharp.log_lower hk
  refine ⟨hi.div_const _,?_⟩
  unfold bond
  rw [MeasureTheory.integral_div,← mul_div_assoc,div_le_iff₀ (by linarith only [hl] : 0 < log (M k))]
  have hn : 0 ≤ ∫ u, bonus 1 (product k u) ∂μ₀ :=
    MeasureTheory.integral_nonneg (fun _ => bonus_nn zero_le_one _)
  linarith only [hh,hl,mul_le_mul_of_nonneg_right hk hn]

end StandardMapModerateThreshold.Bridge
