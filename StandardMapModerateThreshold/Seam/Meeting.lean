module

public import StandardMapModerateThreshold.Seam.Windows
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Duality of the graph estimates under reversal
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Seam

open Real Flow Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x y s t a b p : ℝ} {f h : ℝ → ℝ} {F G : Point → ℝ}

local notation "ν" => (volume.restrict (Ioo (0:ℝ) 1))

def δ (n : ℕ) : ℝ := 1/(n+1)

theorem δ_pos (n : ℕ) : 0 < δ n := by unfold δ; positivity

theorem δ_tendsto : Tendsto δ atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall δ_pos⟩

theorem fiber_limit (hF : Pay F) (x : ℝ) :
    ∀ᵐ y ∂ν, Tendsto (fun n => smear F (δ n) (x,y)) atTop (𝓝 (F (y,x))) := by
  let f := fun y => F (y,x)
  have hp : Pay f := hF.comp (by fun_prop)
  have hi : LocallyIntegrable f := by
    intro u
    exact ⟨Ioo (u-1) (u+1),Ioo_mem_nhds (by linarith) (by linarith),hp.int_on measure_Ioo_lt_top.ne⟩
  apply ae_restrict_of_ae
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hi] with y hy
  apply ((hy y).tendsto_slope_zero_right.comp δ_tendsto).congr
  intro n
  simp only [Function.comp_apply,smear,smul_eq_mul,intervalIntegral.integral_same,sub_zero]
  rw [oo_eq (δ_pos n).le,intervalIntegral.integral_comp_add_left (fun t => F (t,x)) y,add_zero,
    div_eq_mul_inv,mul_comm]

def rev (F : Point → ℝ) (u : Point) := F (u.2,u.1)

theorem rev_pay (hF : Pay F) : Pay (rev F) := hF.comp (measurable_snd.prodMk measurable_fst)
theorem rev_cyclic (hF : Cyclic F) : Cyclic (rev F) := fun x y m n => hF y x n m

theorem plane_limit (hF : Pay F) :
    ∀ᵐ p ∂Measure.prod ν ν, Tendsto (fun n => smear F (δ n) p) atTop (𝓝 (rev F p)) := by
  apply (Measure.ae_prod_iff_ae_ae _).mpr
  · exact Eventually.of_forall (fiber_limit hF)
  simp_rw [← tendsto_sub_nhds_zero_iff (x := rev F _)]
  exact measurableSet_tendsto (𝓝 (0:ℝ))
    (fun n => (smear_pay hF (δ_pos n)).meas.sub (rev_pay hF).meas)

theorem plane (hF : Pay F) (hG : Pay G) (hf : Cyclic F) (hg : Cyclic G) :
    pair F G = ∫ p, F p * G p ∂Measure.prod ν ν := by
  have hi : Integrable (fun p => F p * G p) (Measure.prod ν ν) := (hF.mul hG).int aemeasurable_id
  rw [integral_prod_symm _ hi]
  exact transfer_integral (hF.mul hG) (fun x y i j => congrArg₂ (· * ·) (hf x y i j) (hg x y i j))

theorem pair_limit (hF : Pay F) (hG : Pay G) (hf : Cyclic F) (hg : Cyclic G) :
    Tendsto (fun n => pair F (smear G (δ n))) atTop (𝓝 (pair F (rev G))) := by
  obtain ⟨u,hu,hu'⟩ := hF.bd
  obtain ⟨v,hv,hv'⟩ := hG.bd
  have he (n : ℕ) := plane hF (smear_pay hG (δ_pos n)) hf (smear_periodic hg (δ n))
  simp_rw [he,plane hF (rev_pay hG) hf (rev_cyclic hg)]
  refine tendsto_integral_of_dominated_convergence (fun _ => u*v)
    (fun n => (hF.mul (smear_pay hG (δ_pos n))).meas.aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun p => ?_) ?_
  · rw [Real.norm_eq_abs,abs_of_nonneg ((hF.mul (smear_pay hG (δ_pos n))).nn p)]
    exact mul_le_mul (hu' p) (smear_le hG hv' (δ_pos n) p) ((smear_pay hG (δ_pos n)).nn p) hu
  filter_upwards [plane_limit hG] with p hp using tendsto_const_nhds.mul hp

theorem meeting (h : Bundle s a F) (j : Bundle s b G) (hs : 0 ≤ s) (hs' : s < 1) :
    pair F (rev G) ≤ a*(b*angle s 0) := by
  have ht : Tendsto (angle s) (𝓝 0) (𝓝 (angle s 0)) := by
    unfold angle overlap
    exact Continuous.continuousAt (by fun_prop)
  exact le_of_tendsto_of_tendsto (pair_limit h.pay j.pay h.period j.period)
    (tendsto_const_nhds.mul (tendsto_const_nhds.mul
      (ht.comp (tendsto_nhdsWithin_iff.mp δ_tendsto).1)))
    (Eventually.of_forall fun n => small_meeting h j hs hs' (δ_pos n))

end StandardMapModerateThreshold.Seam
