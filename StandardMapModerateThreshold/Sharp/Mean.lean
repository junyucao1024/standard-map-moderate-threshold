module

public import StandardMapModerateThreshold.Sharp.Variation
public import StandardMapModerateThreshold.Fields.Cost

/-!
# The logarithmic excess over a uniform phase
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Sharp

open Real MeasureTheory intervalIntegral Set OAI.StandardMapEntropy Large

variable {x k ε : ℝ}

open Filter
open scoped Topology
local notation "μ₀" => OAI.StandardMapEntropy.area

theorem log_lower (hk : 1550 ≤ K k) : 7.3485 < log (M k) := by
  have ht := log_le_log (by norm_num : (0:ℝ)<1554) (show 1554 ≤ M k by rw [M_eq]; linarith)
  have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2^9*3)/1554)
  rw [log_div (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num),log_pow] at hh
  push_cast at hh
  linarith only [hh,ht,log_two_gt_d9,log_three_gt_d9]

theorem smooth_torus (hk : 1550 ≤ K k) (he : 0 < ε) :
    K k * (∫ z, smoothGap ε (torusPotential k z.1) ∂μ₀) ≤ 1.2741 := by
  unfold OAI.StandardMapEntropy.area
  rw [integral_fun_fst (fun p => smoothGap ε (torusPotential k p))]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [← UnitAddCircle.intervalIntegral_preimage 0,zero_add]
  simp only [torusPotential,cosine_coe]
  exact smooth_period hk he

def δ (n : ℕ) := 1/((n:ℝ)+1)
theorem δ_pos (n : ℕ) : 0 < δ n := by unfold δ; positivity

theorem clipped_lim {u : ℝ} (hu : u ≤ gap |x|) :
    Tendsto (fun n => min u (smoothGap (δ n) x)) atTop (𝓝 u) := by
  rcases (abs_nonneg x).eq_or_lt with h|h
  · rw [← h,gap_zero] at hu
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (min_eq_left (hu.trans (smooth_nn (δ_pos n) x))).symm)
  have ht : Tendsto (fun n => δ n + |x|) atTop (𝓝 |x|) := by
    simpa only [zero_add,δ] using (tendsto_one_div_add_atTop_nhds_zero_nat.add
      (tendsto_const_nhds (x := |x|)))
  simpa only [min_eq_left hu,smoothGap,Function.comp_def] using
    (tendsto_const_nhds (x := u)).min ((cont_gap h).tendsto.comp ht)

theorem excess_average (hk : 1550 ≤ K k) {g : Torus → ℝ} (hi : Integrable g μ₀)
    (hg : ∀ z, g z ≤ gap |torusPotential k z.1|) :
    K k * (∫ z, g z ∂μ₀) ≤ 1.2741 := by
  let f (n : ℕ) (z : Torus) := smoothGap (δ n) (torusPotential k z.1)
  let F (n : ℕ) (z : Torus) := min (g z) (f n z)
  have hfi (n : ℕ) : Integrable (f n) μ₀ := by
    have hc : Continuous (f n) :=
      (smooth_cont (δ_pos n)).comp ((continuous_torusPotential _).comp continuous_fst)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) μ₀ :=
    (continuous_fst.min continuous_snd).comp_aestronglyMeasurable (hi.aestronglyMeasurable.prodMk (hfi n).aestronglyMeasurable)
  have hb (n : ℕ) : ∀ᵐ z ∂μ₀, ‖F n z‖ ≤ ‖g z‖ := by
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
    exact ⟨le_min (neg_abs_le _) ((neg_nonpos.mpr (abs_nonneg _)).trans
      (smooth_nn (δ_pos n) _)),(min_le_left _ _).trans (le_abs_self _)⟩
  have ht : Tendsto (fun n => K k * (∫ z, F n z ∂μ₀)) atTop (𝓝 (K k * ∫ z, g z ∂μ₀)) :=
    (tendsto_integral_of_dominated_convergence _ hm hi.norm hb
      (Eventually.of_forall fun z => clipped_lim (hg z))).const_mul _
  apply le_of_tendsto ht
  exact Eventually.of_forall fun n =>
    (mul_le_mul_of_nonneg_left (integral_mono (hi.mono (hm n) (hb n))
      (hfi n) (fun _ => min_le_right _ _)) (by linarith only [hk] : 0 ≤ K k)).trans
      (smooth_torus hk (δ_pos n))

theorem distance_gap (hk : 1550 ≤ K k) :
    K k * (log (M k) * (distanceMean k 1 - (∫ z, ell k z ∂μ₀))) ≤ 1.2741 := by
  have hi := integrable_productDistance k (kick_pos hk).le 0 1
  have hj := ell_integrable hk
  rw [distanceMean, Nat.cast_one, ← integral_sub hi hj, ← MeasureTheory.integral_const_mul]
  apply excess_average hk ((hi.sub hj).const_mul _)
  intro z
  change log (M k)*(productDistance k z 0 1 - ell k z) ≤ _
  have hp := (log_growthBase_pos k (kick_pos hk).le).ne'
  rw [show productDistance k z 0 1 = rowNorm k z 0 by rw [rowNorm,zero_add],
    rowNorm_eq, ell, mul_sub, mul_div_cancel₀ _ hp,mul_div_cancel₀ _ hp,gap_eq]
  refine sub_le_sub ?_ le_rfl
  exact log_le_log (zero_lt_one.trans_le
    (transferStep_area _).singular_pair.choose_spec.2.2.2.2) (norm_upper _)

theorem row_error (hk : 1550 ≤ K k) :
    2000^2 * (distanceMean k 1 - (∫ z, ell k z ∂μ₀)) ≤ 448 := by
  have h := distance_gap hk
  have hm : 1550 * 7.3485 ≤ K k * log (M k) :=
    mul_le_mul hk (log_lower hk).le (by norm_num) (by linarith)
  rw [← mul_assoc] at h
  generalize K k * log (M k) = q at h hm
  generalize distanceMean k 1 - (∫ z, ell k z ∂μ₀) = X at h ⊢
  rcases le_total X 0 with hx | hx
  · linarith only [hx]
  linarith only [h,mul_le_mul_of_nonneg_right hm hx]

end StandardMapModerateThreshold.Sharp
