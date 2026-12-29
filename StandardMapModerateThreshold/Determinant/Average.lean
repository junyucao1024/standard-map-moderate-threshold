module

public import StandardMapModerateThreshold.Determinant.Level

/-!
# Averaging the common price by consecutive-phase independence
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Det

open Matrix
open scoped ComplexConjugate
open Real MeasureTheory Set OAI.StandardMapEntropy Large Charts
local notation "μ₀" => OAI.StandardMapEntropy.area

variable {k c L : ℝ}

def bad (k : ℝ) (z : Torus) := mark (torusPotential k z.1) (torusPotential k z.2)

def bond (k : ℝ) (z : Torus) := U k (torusPotential k z.1) * U k (torusPotential k z.2)

theorem mark_one (k y : ℝ) :
    (fun p : Circ => mark (torusPotential k p) y) =
      {p | |torusPotential k p| ≤ 4*W y}.indicator 1 := by
  ext p
  simp [mark,indicator]

theorem bad_integrable (k : ℝ) : Integrable (bad k) μ₀ := by
  let H := {z : Torus | |torusPotential k z.1| ≤ 4 * W (torusPotential k z.2)}
  have hm : MeasurableSet H := (isClosed_le ((continuous_torusPotential k).comp
    continuous_fst).abs (continuous_const.mul (W_cont.comp
      ((continuous_torusPotential k).comp continuous_snd)))).measurableSet
  have he : bad k = H.indicator 1 := by ext z; simp [bad,mark,H,indicator]
  rw [he]
  exact (integrable_const _).indicator hm

theorem univariate {f : ℝ → ℝ} (hf : Continuous f) (k : ℝ) :
    Integrable (fun p : Circ => f (torusPotential k p)) := by
  rw [← integrableOn_univ]
  exact (hf.comp (continuous_torusPotential k)).continuousOn.integrableOn_compact isCompact_univ

theorem bond_integrable (hk : 1550 ≤ K k) : Integrable (bond k) μ₀ :=
  (univariate (U_cont hk) k).mul_prod (univariate (U_cont hk) k)

theorem fee_eq (k : ℝ) (z : Torus) :
    fee k z = 12*(bad k z+bad k (rev k z))+bond k z := by
  unfold fee bad bond v
  rw [q_zero,prev,rev_snd,mul_comm (U k (torusPotential k z.2))]
  rfl

theorem fee_integrable (hk : 1550 ≤ K k) : Integrable (fee k) μ₀ := by
  rw [show fee k = _ from funext (fee_eq k)]
  exact (((bad_integrable k).add
    ((rev_preserving k).integrable_comp_of_integrable (bad_integrable k))).const_mul _).add
    (bond_integrable hk)

theorem fee_integral (hk : 1550 ≤ K k) :
    (∫ z, fee k z ∂μ₀) = 24*(∫ z, bad k z ∂μ₀) + (∫ p : Circ, U k (torusPotential k p))^2 := by
  have h₁ := bad_integrable k
  have h₂ : Integrable (fun z => bad k (rev k z)) μ₀ :=
    (rev_preserving k).integrable_comp_of_integrable h₁
  have he : (∫ z, bad k (rev k z) ∂μ₀) = ∫ z, bad k z ∂μ₀ := by
    have hm : MeasurePreserving (rev k) μ₀ μ₀ := rev_preserving k
    have ha : AEStronglyMeasurable (bad k) (Measure.map (rev k) μ₀) :=
      hm.map_eq.symm ▸ h₁.aestronglyMeasurable
    rw [← integral_map hm.measurable.aemeasurable ha,hm.map_eq]
  have hb : (∫ z, bond k z ∂μ₀) = (∫ p : Circ, U k (torusPotential k p))^2 := by
    rw [sq]
    exact integral_prod_mul (μ := volume) (ν := volume)
      (fun p : Circ => U k (torusPotential k p)) (fun p : Circ => U k (torusPotential k p))
  have h₃ : Integrable (fun z => bad k z+bad k (rev k z)) μ₀ := h₁.add h₂
  simp_rw [fee_eq]
  rw [integral_add (h₃.const_mul _) (bond_integrable hk),integral_const_mul,
    integral_add h₁ h₂,he,hb]
  ring

theorem bad_section (hk : 1550 ≤ K k) (p : Circ) :
    K k * (∫ y : Circ, bad k (y,p)) ≤ 8/3 * W (torusPotential k p) := by
  let x := torusPotential k p
  change K k * (∫ y : Circ, mark (torusPotential k y) x) ≤ _
  have hw : W x ≤ 1 := by rw [W,div_le_one (by positivity)]; exact le_max_left _ _
  rw [mark_one,integral_indicator_one (isClosed_le (continuous_torusPotential k).abs
    continuous_const).measurableSet]
  apply (level hk (mul_nonneg (by norm_num) (W_pos _).le) (by linarith only [hw])).trans_eq
  change 2*(4*W x)/3 = 8/3*W x
  ring

theorem bad_price (hk : 1550 ≤ K k) :
    K k * (∫ z, bad k z ∂μ₀) ≤ 8/3 * (∫ p : Circ, W (torusPotential k p)) := by
  have hi : Integrable (bad k) (volume.prod volume) := bad_integrable k
  unfold OAI.StandardMapEntropy.area
  rw [integral_prod_symm _ hi,← integral_const_mul,← integral_const_mul]
  exact integral_mono (hi.integral_prod_right.const_mul _)
    ((univariate W_cont k).const_mul _) (bad_section hk)

theorem fee_uniform (hk : 1550 ≤ K k) (hc : 0 < c) (hc' : c ≤ K k)
    (hl : log (c+4) ≤ L) (hn : 0 ≤ L) :
    c^2 * (∫ z, fee k z ∂μ₀) ≤ 64*(1.654+0.644*L) + (1.654+1.288*L)^2 := by
  have hn₁ : 0 ≤ ∫ z, bad k z ∂μ₀ := integral_nonneg (fun _ => mark_nonneg _ _)
  have hn₂ : 0 ≤ ∫ p : Circ, U k (torusPotential k p) :=
    integral_nonneg fun _ => (U_pos hk _).le
  have ht := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hc' hn₁).trans (bad_price hk)) hc.le
  have hw := W_uniform hk hc hc' hl hn
  have hu := pow_le_pow_left₀ (mul_nonneg hc.le hn₂) (U_uniform hk hc hc' hl hn) 2
  rw [mul_pow] at hu
  rw [fee_integral hk,mul_add]
  exact add_le_add (by linarith only [ht,hw]) hu

theorem fee_low (hk : 1550 ≤ K k) : 2000^2 * (∫ z, fee k z ∂μ₀) ≤ 965 := by
  have he : log (1550+4) ≤ 8 := (log_le_log (by norm_num) (by norm_num : (1550:ℝ)+4 ≤ 1603)).trans log_cap
  have h := fee_uniform hk (by norm_num) hk he (by norm_num)
  norm_num at h ⊢
  linarith only [h]

theorem fee_high (hk : 10000 ≤ K k) : 10^8 * (∫ z, fee k z ∂μ₀) ≤ 730 := by
  have he : log (10000+4) ≤ 10 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have hh : 2.7^10 ≤ exp (10:ℝ) := by
      simpa using (show 2.7^10 ≤ exp (↑(10:ℕ) * 1) from by
        rw [exp_natCast_mul]
        exact pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
    norm_num at hh ⊢
    linarith only [hh]
  have h := fee_uniform (by linarith) (by norm_num) hk he (by norm_num)
  norm_num at h ⊢
  linarith only [h]

end StandardMapModerateThreshold.Det
