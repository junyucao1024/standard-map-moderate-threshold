module

public import StandardMapModerateThreshold.Later.Pair

/-!
# Two cutoffs for counting rows with small growth
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Pressure

open Later Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x s t : ℝ} {hk : 10000 ≤ K k}
variable {S : Set ℝ} {a b : ℝ} {f : ℝ → ℝ}

theorem half_period (hf : Pay f) (hp : Function.Periodic f 0.5) (hab : a ≤ b) :
    (∫ x in Ioo a b, f x) ≤ (2*(b-a)+1) * ∫ x in Ioo 0 0.5, f x := by
  let m := ⌈2*(b-a)⌉
  have ht : b ≤ a + m • (0.5:ℝ) := by
    rw [zsmul_eq_mul]
    linarith only [show 2*(b-a) ≤ (m:ℝ) from Int.le_ceil _]
  calc
    _ ≤ ∫ x in Ioo a (a + m • (0.5:ℝ)), f x :=
      setIntegral_mono_set (s := Ioo a b) (t := Ioo a (a + m • (0.5:ℝ)))
        (hf.int_on measure_Ioo_lt_top.ne) (Eventually.of_forall hf.nn)
        (Eventually.of_forall fun _ hx => ⟨hx.1,hx.2.trans_le ht⟩)
    _ = (m:ℝ) * ∫ x in Ioo 0 0.5, f x := by
      rw [oo_eq (hab.trans ht),hp.intervalIntegral_add_zsmul_eq _ _ hf.interval,
        hp.intervalIntegral_add_eq a 0,zero_add,zsmul_eq_mul,oo_eq (by norm_num)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one _).le (integral_nonneg hf.nn)

def band := {x : ℝ | |cos (2*π*x)| ≤ 0.446}

def onBand := band.indicator (fun _ => (1:ℝ))

theorem band_pay : Pay onBand :=
  (pay_const zero_le_one).ind (measurableSet_le (by fun_prop) measurable_const)

theorem band_period : Function.Periodic onBand 0.5 := by
  intro x
  have he : x+0.5 ∈ band ↔ x ∈ band := by
    simp only [band,mem_ofPred_eq,show 2*π*(x+0.5) = 2*π*x+π by ring,cos_add_pi,abs_neg]
  by_cases h : x ∈ band
  · rw [onBand,indicator_of_mem h,indicator_of_mem (he.mpr h)]
  rw [onBand,indicator_of_notMem h,indicator_of_notMem (mt he.mp h)]

theorem band_bound (hx : x ∈ Ioo 0 0.5) (hb : x ∈ band) :
    x ∈ Icc 0.17625 0.32375 := by
  have he : 0.446 < sin 0.463 := lt_of_lt_of_le (by norm_num) (sin_ge_sub_cube (by norm_num))
  have ho : |sin (2*π*x-π/2)| ≤ 0.446 := by
    rw [sin_sub_pi_div_two,abs_neg]; exact hb
  have hs : 0 ≤ 2*π*x := mul_nonneg (by positivity) hx.1.le
  have ht : 2*π*x ≤ π := by linarith only [mul_le_mul_of_nonneg_left hx.2.le pi_pos.le]
  have hl : 2*π*x-π/2 < 0.463 := by
    by_contra! hu
    exact he.not_ge ((sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_pos])
      (by linarith only [ht]) hu).trans (abs_le.mp ho).2)
  have hr : -(2*π*x-π/2) < 0.463 := by
    by_contra! hu
    have hh := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_pos])
      (by linarith only [hs]) hu
    rw [sin_neg] at hh
    linarith only [hh,he,(abs_le.mp ho).1]
  constructor
  · apply le_of_mul_le_mul_left _ pi_pos
    linarith only [hr,pi_gt_d4]
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [hl,pi_gt_d4]

theorem band_length : (∫ x in Ioo 0 0.5, onBand x) ≤ 0.1475 := by
  have ht : MeasurableSet band := measurableSet_le (by fun_prop) measurable_const
  have hu : Ioo 0 0.5 ∩ band ⊆ Icc 0.17625 0.32375 := fun x hx => band_bound hx.1 hx.2
  rw [onBand,setIntegral_indicator ht,setIntegral_const,smul_eq_mul,mul_one]
  exact (measureReal_mono hu measure_Icc_lt_top.ne).trans (by norm_num)

theorem gate₁ (hk : 10000 ≤ K k) (hs : Window S) :
    (∫ x in S, gate k (highScale k) (Iic 4450) x) ≤ 0.295 * Flow.span S δ₀ := by
  have hp := gate_pay k (highScale k) (measurableSet_Iic (a := 4450))
  have hh : (∫ x in S, gate k (highScale k) (Iic 4450) x) ≤ ∫ x in S, onBand x := by
    apply integral_mono (hp.int_on hs.vol) (band_pay.int_on hs.vol)
    intro x
    by_cases he : rad k (highScale k) x ∈ Iic 4450
    · have ha := (div_le_iff₀ (Shadow.scale_pos hk)).mp (mem_Iic.mp he)
      have hb : x ∈ band := by
        change |cos (2*π*x)| ≤ _
        apply le_of_mul_le_mul_left _ (show 0 < K k by linarith only [hk])
        rw [← abs_of_pos (show 0 < K k by linarith only [hk]),← abs_mul,
          show K k*cos (2*π*x) = Large.V k x-2 by rw [Large.V_eq]; ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos (show 0 < K k by linarith only [hk]),abs_of_pos (by norm_num : (0:ℝ) < 2)]
        rw [highScale,M_eq,Large.A] at ha
        linarith only [ha,hk]
      rw [gate,indicator_of_mem he,onBand,indicator_of_mem hb]
    rw [gate,indicator_of_notMem he]; exact band_pay.nn _
  apply hh.trans
  obtain ⟨a,b,hab,rfl⟩ := hs.as_interval
  refine (half_period band_pay band_period hab).trans ((mul_le_mul_of_nonneg_left
    band_length (by linarith only [hab] : 0 ≤ 2*(b-a)+1)).trans ?_)
  rw [Flow.span,volume_real_Ioo,max_eq_left (sub_nonneg.mpr hab),δ₀]
  linarith only

theorem gate₂ (hk : 10000 ≤ K k) (hs : Window S) :
    (∫ x in S, gate k (highScale k) (Iic 630) x) ≤ 0.0411 * Flow.span S δ₀ := by
  have hl : 1550 ≤ K k := by linarith only [hk]
  have hr := zero_lt_one.trans_le (scale_high hk)
  have h : Ticket (Ioc 0 630) 0 1 (fun _ => 1) :=
    ⟨inferInstance,fun _ hx => hx.1.le,zero_le_one,measurable_const,
      fun _ _ _ _ _ => le_rfl,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩
  have he := h.low_mass (wide_density hk) hl le_rfl (by norm_num) hs (Flow.cost hl hs (le_refl δ₀))
  rw [setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left (by norm_num),smul_eq_mul,mul_one] at he
  refine le_trans (le_of_eq ?_) (he.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (span_nn _ delta_nn)))
  apply setIntegral_congr_ae hs.op.measurableSet
  filter_upwards [rad_pos hl hr] with x hx _
  simp [gate,baseCost,indicator,hx]

end StandardMapModerateThreshold.Pressure
