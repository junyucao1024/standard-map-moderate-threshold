module

public import StandardMapModerateThreshold.Zoom.Nearby
public import StandardMapModerateThreshold.Cover.Ordered

/-!
# A common integral bound for local tests
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Zoom

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Decay
open scoped Topology ENNReal

variable {k x y z t a b : ℝ} {i j : ℕ} {hk : 10000 ≤ K k}

open Flow Cover

theorem coeff_cont (k x : ℝ) (i : ℕ) : Continuous (fun y => coeff k x y i) := by
  simp only [coeff_eq]
  exact (show Continuous (potential k) by unfold potential; fun_prop).comp (continuous_phase _ _ _)

theorem vel_cont (k x : ℝ) (j : ℕ) : Continuous (fun y => speed (coeff k x y) j) :=
  Complex.continuous_re.comp (rows_cont (c := coeff k x) (coeff_cont k x) j).1

theorem at_cont (k x : ℝ) (j : ℕ) : Continuous (fun y => speedAt k x y j) :=
  (vel_cont k x j).abs.max
    (Complex.continuous_re.comp (rows_cont (c := coeff k x) (coeff_cont k x) j).2).abs

theorem Patch.price_cap (h : Patch hk x t a b j) {F : Point → ℝ} {C R d : ℝ}
    (hf : Trace 0.15 F C R) (hd : 0 ≤ d) :
    ∃ J : ℝ → ℝ, Pay J ∧
      (∫ y in Ico a b, J y) ≤ d * (C*((1+11.25*(speedAt k x t j*(b-a)))*
        (speedAt k x t j*(b-a))) + R) ∧
      ∀ y, 1 ≤ d*|speed (coeff k x y) j| → 1 ≤ F (state k x y j) → 1 ≤ J y := by
  let p := fun y => |speed (coeff k x y) j| * F (state k x y j)
  have hm : Measurable p :=
    (vel_cont k x j).abs.measurable.mul (hf.pay.meas.comp (state_cont k x j).measurable)
  have hn (y : ℝ) : 0 ≤ p y := mul_nonneg (abs_nonneg _) (hf.pay.nn _)
  let J := fun y => min 1 (d*p y)
  have hj : Pay J := ⟨measurable_const.min (measurable_const.mul hm),
    fun y => le_min zero_le_one (mul_nonneg hd (hn y)), 1, zero_le_one, fun _ => min_le_left _ _⟩
  refine ⟨J,hj,?_,fun y hy hv => le_min le_rfl ?_⟩
  · rw [setIntegral_congr_set Ioo_ae_eq_Ico.symm]
    have hi : IntegrableOn p (Ioo a b) :=
      integrableOn_pay_mul (window_Ioo a b) ((window_Ioo a b).cont_int (vel_cont k x j).abs)
        hf.pay (state_cont k x j).continuousOn
    apply le_trans (setIntegral_mono_on (hj.int_on measure_Ioo_lt_top.ne)
      (hi.const_mul d) measurableSet_Ioo (fun y _ => min_le_right _ _))
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h.price hf.mass hf.bound) hd
  rw [show d*p y = d*|speed (coeff k x y) j| * F (state k x y j) by rw [mul_assoc]]
  exact one_le_mul_of_one_le_of_one_le hy hv

theorem early_pos {j : ℕ} {z : Torus} (h : earlyTest hk z j) : 0 < j := by
  apply Nat.pos_of_ne_zero
  intro he
  have hh := h.2.1
  rw [he,(orbitTrack hk z).start] at hh
  norm_num at hh

theorem shield {f : ℝ → ℝ} (ht : earlyTest hk (slice t x) j)
    (hl : t ∈ Icc a b) (hb : b ≤ a+radius k x t j)
    (he : ∀ z ∈ Ico a b, 0 < f z → earlyTest hk (slice z x) j ∧
      radius k x z j ≤ 1.0001*radius k x t j) :
    Shield f a b (radius k x t j) (ratio k) 0.0241 := by
  have hs := radius_scale k x t j
  have hm := speedAt_pos k x t j
  have hp : Patch hk x t a (a+radius k x t j) j :=
    ⟨early_pos ht,ht.1,⟨hl.1,hl.2.trans hb⟩,by rw [add_sub_cancel_left,hs]⟩
  obtain ⟨J,hj,hc,hh⟩ := hp.price_cap (trace_check hk)
    (show 0 ≤ 1.001/speedAt k x t j by positivity)
  rw [add_sub_cancel_left,hs] at hc
  refine ⟨J,hj,hc.trans ?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ hm,mul_assoc,mul_comm (radius _ _ _ _),hs]
    linarith only [ratio_small hk]
  intro z hz hf y hy hd
  obtain ⟨hz',hw⟩ := he z hz hf
  have hz'' : z ∈ Icc a (a+radius k x t j) := ⟨hz.1,hz.2.le.trans hb⟩
  apply hh _ _ (hp.hits (Ico_subset_Icc_self hy) hz'' hd hz'.2.2)
  rw [div_mul_eq_mul_div,le_div_iff₀ hm,one_mul]
  exact hp.kept hz'' hd hz'.1 hw

theorem height_cont (hk : 10000 ≤ K k) (x : ℝ) (j : ℕ) :
    Continuous (fun y => (tr hk x y).f j) :=
  ((at_cont k x j).log fun _ => (speedAt_pos _ _ _ _).ne').div_const _

theorem discount_cont (hk : 10000 ≤ K k) (x d : ℝ) (j : ℕ) :
    Continuous (fun y => (tr hk x y).discount d j) :=
  (height_cont hk x j).sub (continuous_const.mul (acc_cont (w := weight k x)
    (clip_cont (c := coeff k x) (coeff_cont k x) (base k)) j))

theorem early_meas (hk : 10000 ≤ K k) (x : ℝ) (j : ℕ) :
    MeasurableSet {y | earlyTest hk (slice y x) j} := by
  have hr : MeasurableSet {y | (tr hk x y).Record 0.56 j} := by
    simp only [Track.Record,ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (isClosed_le (discount_cont hk x 0.56 i) (discount_cont hk x 0.56 j)).measurableSet
  have hf : MeasurableSet {y | Fail k (coeff k x y) j} := by
    simp only [Fail,ofPred_exists]
    refine MeasurableSet.iUnion fun i => ?_
    by_cases hi : i < 11
    · simp only [hi,true_and]
      exact (isClosed_le ((coeff_cont k x (j+i)).abs.div_const _) continuous_const).measurableSet
    simp [hi]
  exact hr.inter (((isClosed_le continuous_const (height_cont hk x j)).measurableSet).inter hf)

end StandardMapModerateThreshold.Zoom
