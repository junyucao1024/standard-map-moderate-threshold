module

public import StandardMapModerateThreshold.Bridge.Mean
public import StandardMapModerateThreshold.High.Weights
public import StandardMapModerateThreshold.Long.Clear

/-!
# Capping the one-row logarithmic excess at two units
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Bridge

open Real Det Bond Large MeasureTheory intervalIntegral Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k t a p : ℝ} {i : ℕ}

open KernelMean Long
local notation "μ₀" => OAI.StandardMapEntropy.area

def ε : ℝ := (5^9)⁻¹
theorem εpos : 0 < ε := by norm_num [ε]
theorem εlog : -14.49 ≤ log ε := by
  rw [ε,log_inv,log_pow]
  push_cast
  linarith only [log_five_lt_d9]

theorem small_price (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (ht : t ∈ Ioc (0:ℝ) 1) :
    K k * (∫ u, kernel ε t (v k u 0) ∂μ₀) ≤ 0.0000084 * weight t := by
  have hh := εpos
  have ht' := ht.1
  change K k * (∫ u, kernel ε t (torusPotential k u.1) ∂μ₀) ≤ _
  unfold OAI.StandardMapEntropy.area
  rw [integral_fun_fst (fun p => kernel ε t (torusPotential k p))]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  have hv := KernelMean.circle hk zero_le_one (R_cont (mul_pos εpos ht.1))
    (fun u => (R_pos (mul_pos εpos ht.1) _).le) (fun u _ => R_mul (mul_pos εpos ht.1) u)
  have hp := (mul_le_of_le_one_right hh.le ht.2).trans
    ((by norm_num [ε] : ε ≤ 1).trans (base_one hk).le)
  rw [R_range (mul_pos εpos ht.1) hp,log_div (zero_lt_one.trans (base_one hk)).ne'
    (by positivity),log_mul εpos.ne' ht.1.ne'] at hv
  have he := MeasureTheory.integral_mono (μ := (volume : Measure Circ))
    (((kernel_cont εpos ht.1).comp (continuous_torusPotential k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_const.mul ((R_cont (mul_pos εpos ht.1)).comp
      (continuous_torusPotential k))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (fun p => kernel_le εpos ht.1 (torusPotential k p))
  simp only [Pi.mul_apply,Function.comp_apply,MeasureTheory.integral_const_mul] at he
  refine (mul_le_mul_of_nonneg_left he (by linarith only [hk] : 0 ≤ K k)).trans ?_
  rw [mul_left_comm]
  have hz := εlog
  unfold ε at *
  linarith only [hz,hv,log_end hk hu,weight_lower ht,log_nonpos ht.1.le ht.2,sq_nonneg (log t)]

def tail (k : ℝ) (u : Torus) := bonus ε (v k u 0)/log (M k)

theorem tail_mean (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    Integrable (tail k) μ₀ ∧ 2000^2 * (∫ u, tail k u ∂μ₀) ≤ 0.0034 := by
  obtain ⟨hi,hh⟩ := average εpos (continuous_v k 0)
    (by linarith only [hk] : 0 < K k) (fun _ => small_price hk hu)
  have hl := Sharp.log_lower hk
  refine ⟨hi.div_const _,?_⟩
  unfold tail
  rw [MeasureTheory.integral_div,← mul_div_assoc,div_le_iff₀
    (by linarith only [hl] : 0 < log (M k))]
  have hn : 0 ≤ ∫ u, bonus ε (v k u 0) ∂μ₀ :=
    MeasureTheory.integral_nonneg (fun _ => bonus_nn εpos.le _)
  linarith only [hh,hl,mul_le_mul_of_nonneg_right hk hn]

def difference (k : ℝ) (u : Torus) (a : ℤ) := rowNorm k u a - plain k u a

theorem difference_nn (hk : 0 ≤ k) (u : Torus) (a : ℤ) : 0 ≤ difference k u a :=
  sub_nonneg.mpr (High.log_le_step hk u a)

theorem diff_cap (hk : 1550 ≤ K k) (u : Torus) (i : ℤ) :
    difference k u i ≤ 2 + observe k (tail k) u i := by
  have hm := base_lower hk
  have ht := log_pos (base_one hk)
  have hp := zero_lt_one.trans (base_one hk)
  have he : 0 ≤ tail k (torusIter k i u) := div_nonneg (bonus_nn εpos.le _) ht.le
  rw [difference,plain,observe,ell_shift,observe]
  rcases (abs_nonneg (v k u i)).eq_or_lt with hx|hx
  · rw [← hx,log_zero,zero_div]
    linarith only [he,(rowNorm_bounds (kick_pos hk).le u i).2]
  have hd := zero_lt_one.trans_le (transferStep_area (v k u i)).singular_pair.choose_spec.2.2.2.2
  rw [rowNorm_eq,tail,v_shift,zero_add,bonus,← sub_div,div_le_iff₀ ht,
    add_mul,div_mul_cancel₀ _ ht.ne',sub_le_iff_le_add,← show log (M k ^ 2) = 2*log (M k) by
      simp only [log_pow,Nat.cast_ofNat]]
  have hq := εpos
  have hs : 1 ≤ M k ^ 2 * ε := by
    unfold ε
    linarith only [pow_le_pow_left₀ (by norm_num) hm 2]
  have h₀ : 0 < 1 + ε/|v k u i| := by positivity
  rw [← log_mul (by positivity) h₀.ne',← log_mul (by positivity) hx.ne']
  refine log_le_log hd ((transferStep_norm _).trans ?_)
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ hx.ne',one_mul,mul_add]
  exact add_le_add (le_mul_of_one_le_left hx.le (one_le_pow₀ (base_one hk).le)) hs

end StandardMapModerateThreshold.Bridge
