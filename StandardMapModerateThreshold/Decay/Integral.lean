module

public import StandardMapModerateThreshold.Decay.Cell
public import StandardMapModerateThreshold.Flow.Envelope
public import StandardMapModerateThreshold.High.Comparison

/-!
# From section estimates to the scalar input on the full torus
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Decay

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Set Flow Motion

variable {x a b k t r : ℝ} {u : Field} {z : Torus} {A B n : ℕ} {hk : 10000 ≤ K k}

local notation "μ₀" => OAI.StandardMapEntropy.area
local notation "ν₁" => (volume.restrict (Ico (0:ℝ) 1))

theorem cells {d : ℝ} (hd : 0 < d) (hab : d ≤ b-a) {f g : ℝ → ℝ}
    (hf : Pay f) (hg : Pay g)
    (h : ∀ u v, d ≤ v-u → v-u ≤ 2*d → (∫ t in Ico u v, f t) ≤ ∫ t in Ico u v, g t) :
    (∫ t in Ico a b, f t) ≤ ∫ t in Ico a b, g t := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/d)
  have ht := (div_lt_iff₀ hd).mp hn
  clear hn
  induction n generalizing a with
  | zero => rw [Nat.cast_zero,zero_mul] at ht; exact (ht.not_ge (hd.le.trans hab)).elim
  | succ n ih =>
    rcases le_or_gt (b-a) (2*d) with hu|hu
    · exact h _ _ hab hu
    rw [Nat.cast_succ,add_mul,one_mul] at ht
    have hl : a ≤ a+d := le_add_of_nonneg_right hd.le
    have hr : a+d ≤ b := by linarith only [hd,hu]
    rw [split_integral hl hr (hf.int_on measure_Ico_lt_top.ne),
      split_integral hl hr (hg.int_on measure_Ico_lt_top.ne)]
    exact add_le_add (h _ _ (by linarith only) (by linarith only [hd]))
      (ih (by linarith only [hu]) (by linarith only [ht]))

def deepBest (hk' : 0 ≤ k) (A B : ℕ) := (peak k 5 5 0).indicator (best hk' A B)
def bill (k : ℝ) := (R5 k).indicator (fun _ => (7850:ℝ))

theorem deep_pay (hk' : 0 ≤ k) (A B : ℕ) : Pay (deepBest hk' A B) :=
  (best_pay hk' A B).ind (peak_measurable _ _ _ _)

theorem bill_pay (k : ℝ) : Pay (bill k) :=
  (pay_const (by norm_num : (0:ℝ) ≤ 7850)).ind (peak_measurable _ _ _ _)

theorem cell_price (he : Early hk) (ht : Tests hk) (hk' : 0 ≤ k) (A B : ℕ)
    (x : ℝ) (hl : firstSize (base k) ≤ b-a) (hr : b-a ≤ 2*firstSize (base k)) :
    (∫ t in Ico a b, deepBest hk' A B (slice x t)) ≤ ∫ t in Ico a b, bill k (slice x t) := by
  by_cases hu : ∃ r ∈ Ico a b, deep k (slice x r)
  · obtain ⟨r,h₁,u,h₂⟩ := hu
    have hh (t) (hm : t ∈ Ico a b) : bill k (slice x t) = 7850 := by
      apply indicator_of_mem
      exact support hk h₂ (abs_le.mpr (by
        constructor <;> linarith only [hm.1,hm.2,h₁.1,h₁.2,hr]))
    rw [setIntegral_congr_fun measurableSet_Ico
      (g := fun _ => (7850:ℝ)) hh,setIntegral_const,volume_real_Ico,
      max_eq_left (by linarith only [h₁.1,h₁.2] : 0 ≤ b-a),smul_eq_mul,mul_comm]
    apply le_trans _ (on_cell he ht hk' A B x hl)
    apply setIntegral_mono_on (((deep_pay hk' A B).comp (slice_meas x)).int_on measure_Ico_lt_top.ne)
      (((best_pay hk' A B).comp (slice_meas x)).int_on measure_Ico_lt_top.ne) measurableSet_Ico
    intro t _
    change deepBest hk' A B (slice x t) ≤ best hk' A B (slice x t)
    by_cases h : slice x t ∈ peak k 5 5 0
    · rw [deepBest,indicator_of_mem h]
    rw [deepBest,indicator_of_notMem h]; apply best_nn
  have hh (t) (hm : t ∈ Ico a b) : deepBest hk' A B (slice x t) = 0 :=
    indicator_of_notMem (fun h => hu ⟨t,hm,h⟩) _
  rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ => (0:ℝ)) hh,integral_zero]
  exact integral_nonneg (fun _ => (bill_pay _).nn _)

theorem torus_integral {f g : Torus → ℝ} (hf : Pay f) (hg : Pay g)
    (h : ∀ x, (∫ t in Ico 0 1, f (slice x t)) ≤ ∫ t in Ico 0 1, g (slice x t)) :
    (∫ z, f z ∂μ₀) ≤ ∫ z, g z ∂μ₀ := by
  have ht : MeasurePreserving liftProjection (Measure.prod ν₁ ν₁) μ₀ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
    exact lift_measure
  let := isFiniteMeasure_restrict.mpr (measure_Ico_lt_top (a := (0:ℝ)) (b := 1) (μ := volume)).ne
  have hi : Integrable (fun p => f (liftProjection p)) (Measure.prod ν₁ ν₁) :=
    hf.int ht.measurable.aemeasurable
  have hj : Integrable (fun p => g (liftProjection p)) (Measure.prod ν₁ ν₁) :=
    hg.int ht.measurable.aemeasurable
  rw [← ht.map_eq,integral_map ht.measurable.aemeasurable hf.meas.aestronglyMeasurable,
    integral_map ht.measurable.aemeasurable hg.meas.aestronglyMeasurable,
    integral_prod _ hi,integral_prod _ hj]
  exact integral_mono hi.integral_prod_left hj.integral_prod_left h

theorem deep_price (he : Early hk) (ht : Tests hk) (hk' : 0 ≤ k) (A B : ℕ) :
    10^8*(∫ z, deepBest hk' A B z ∂μ₀) ≤ 7850*0.751 := by
  have hm : firstSize (base k) ≤ 1 - 0 := by
    rw [sub_zero,← pw_zero (base k)]
    exact (regime hk).mono (by norm_num)
  have hu := torus_integral (deep_pay hk' A B) (bill_pay k) fun x =>
    cells (pw_pos _ _) hm ((deep_pay hk' A B).comp (slice_meas x))
      ((bill_pay k).comp (slice_meas x)) (fun _ _ => cell_price he ht hk' A B x)
  rw [bill,integral_indicator_const _ (show MeasurableSet (R5 k) from peak_measurable _ _ _ _),smul_eq_mul] at hu
  linarith only [hu,High.five_mass_tight hk]

theorem scalar (he : Early hk) (ht : Tests hk) (hk' : 0 ≤ k) :
    High.Scalar hk' := by
  intro A B _ _
  have := areaProbability
  have ht' : Integrable (deepBest hk' A B) μ₀ := ((deep_pay hk' A B).int (μ := μ₀) aemeasurable_id)
  have hd := (Det.fee_integrable (low hk)).const_mul (1/3:ℝ)
  have hm : best hk' A B ≤ fun z => deepBest hk' A B z + (1/3)*Det.fee k z := by
    intro z
    change best hk' A B z ≤ deepBest hk' A B z + (1/3)*Det.fee k z
    by_cases h : z ∈ peak k 5 5 0
    · rw [deepBest,indicator_of_mem h]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (Det.fee_nonneg (low hk) z))
    rw [deepBest,indicator_of_notMem h,zero_add]
    exact shallow hk hk' h
  have hu := integral_mono (best_int hk' A B) (ht'.add hd) hm
  simp only [Pi.add_apply] at hu
  rw [integral_add ht' hd,integral_const_mul] at hu
  change 10^8*(∫ z, best hk' A B z ∂μ₀) ≤ 6200
  linarith only [hu,deep_price he ht hk' A B,Det.fee_high hk]

end StandardMapModerateThreshold.Decay
