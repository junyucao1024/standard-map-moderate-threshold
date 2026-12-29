module

public import StandardMapModerateThreshold.Flow.Starter

/-!
# From bounded periodic payments to an integrable envelope
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal

local notation "μ₀" => OAI.StandardMapEntropy.area
local notation "ν₁" => (volume.restrict (Ioo (0:ℝ) 1))

variable {f : Torus → ℝ} {F : Point → ℝ} {c : ℝ}

def reprOne (x : UnitAddCircle) : ℝ := (AddCircle.equivIoc 1 0 x).val
def lift (z : Torus) : Point := (reprOne z.1,reprOne z.2)

theorem repr_meas : Measurable reprOne :=
  measurable_subtypeVal.comp (AddCircle.measurableEquivIoc 1 0).measurable

theorem lift_meas : Measurable lift :=
  (repr_meas.comp measurable_fst).prodMk (repr_meas.comp measurable_snd)

theorem lift_proj (z : Torus) : liftProjection (lift z) = z :=
  Prod.ext AddCircle.coe_equivIoc AddCircle.coe_equivIoc

theorem repr_integer (x : ℝ) : ∃ n : ℤ, reprOne x = x+n := by
  have he : ((reprOne x - x : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub,show (reprOne x : UnitAddCircle) = ↑x from AddCircle.coe_equivIoc,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp he
  rw [zsmul_eq_mul,mul_one] at hn
  exact ⟨n,by rw [hn,add_sub_cancel]⟩

theorem Cyclic.lift_eq (hp : Cyclic F) (z : Point) : F (lift (liftProjection z)) = F z := by
  obtain ⟨m,hm⟩ := repr_integer z.1
  obtain ⟨n,hn⟩ := repr_integer z.2
  change F (reprOne z.1, reprOne z.2) = F z
  rw [hm,hn,hp]

theorem lift_measure : MeasurePreserving liftProjection (Measure.prod ν₁ ν₁) μ₀ := by
  have he : (volume.restrict (Ioo (0:ℝ) 1)) = volume.restrict (Ioc (0:ℝ) (0+1)) := by
    rw [zero_add]; exact Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [he]
  exact (AddCircle.measurePreserving_mk 1 0).prod (AddCircle.measurePreserving_mk 1 0)

theorem transfer_integral (hF : Pay F) (hp : Cyclic F) :
    (∫ z, F (lift z) ∂μ₀) = ∫ x in Ioo 0 1, ∫ y in Ioo 0 1, F (y,x) := by
  have hm := lift_measure
  have hi : Integrable F (Measure.prod ν₁ ν₁) := hF.int aemeasurable_id
  rw [← hm.map_eq,integral_map (f := fun z => F (lift z)) hm.measurable.aemeasurable
    (hF.meas.comp lift_meas).aestronglyMeasurable]
  simp_rw [hp.lift_eq]
  exact integral_prod_symm F hi

structure Major (F : ℕ → Torus → ℝ) (c : ℝ) : Prop where
  pay : ∀ n, Pay (F n)
  inc : Monotone F
  price : ∀ n, (∫ z, F n z ∂μ₀) ≤ c

def envelope (F : ℕ → Torus → ℝ) (z : Torus) := (⨆ n, ENNReal.ofReal (F n z)).toReal

theorem envelope_nn (F : ℕ → Torus → ℝ) (z : Torus) : 0 ≤ envelope F z :=
  ENNReal.toReal_nonneg

structure Dominates (f : Torus → ℝ) (F : ℕ → Torus → ℝ) (c : ℝ) : Prop where
  int : Integrable f μ₀
  price : (∫ z, f z ∂μ₀) ≤ c
  holds : ∀ᵐ z ∂μ₀, ∀ n, F n z ≤ f z

theorem Major.dominates {H : ℕ → Torus → ℝ} (h : Major H c) :
    Dominates (envelope H) H c := by
  have := areaProbability
  let g := fun n z => ENNReal.ofReal (H n z)
  have hm (n : ℕ) : Measurable (g n) := (h.pay n).meas.ennreal_ofReal
  have hn : Monotone g := fun _ _ hnm z => ENNReal.ofReal_le_ofReal (h.inc hnm z)
  have hi : Measurable (fun z => ⨆ n, g n z) := Measurable.iSup hm
  have hb : (∫⁻ z, ⨆ n, g n z ∂μ₀) ≤ ENNReal.ofReal c := by
    rw [lintegral_iSup hm hn]
    apply iSup_le
    intro n
    have hd : Integrable (H n) μ₀ := (h.pay n).int aemeasurable_id
    unfold g
    rw [← ofReal_integral_eq_lintegral_ofReal hd (Eventually.of_forall (h.pay n).nn)]
    exact ENNReal.ofReal_le_ofReal (h.price n)
  have ht := (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have hh := ae_lt_top hi ht
  refine ⟨integrable_toReal_of_lintegral_ne_top hi.aemeasurable ht,?_,?_⟩
  · have hc := (integral_nonneg (μ := μ₀) (h.pay 0).nn).trans (h.price 0)
    unfold envelope
    rw [integral_toReal hi.aemeasurable hh]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hc)
  filter_upwards [hh] with z hz
  intro n
  have he := ENNReal.toReal_mono hz.ne (le_iSup (fun n => g n z) n)
  rw [show g n z = ENNReal.ofReal (H n z) from rfl,ENNReal.toReal_ofReal ((h.pay n).nn z)] at he
  exact he

def advancePoint (k : ℝ) (z : Point) : Point := (phi k z.1-z.2,z.1)

theorem advance_proj (k : ℝ) (z : Point) :
    liftProjection (advancePoint k z) = torusIter k 1 (liftProjection z) := by
  rw [← liftProjection_iter,liftIter,zpow_one]
  rfl

def pairPay (f : ℝ → ℝ) (F : Point → ℝ) (z : Point) := f z.2 * F z

theorem paired {f : ℝ → ℝ} (hf : Pay f) (hF : Pay F) : Pay (pairPay f F) :=
  (hf.comp measurable_snd).mul hF

theorem pair_price {f : ℝ → ℝ} {d : ℝ} (hf : Pay f) (hp : ∀ x (n : ℤ), f (x+n) = f x)
    (hF : Pay F) (hc : Cyclic F) (hd : 0 ≤ d)
    (hb : (∫ x in Ioo 0 1, f x) ≤ c)
    (hv : ∀ x, (∫ y in Ioo 0 1, F (y,x)) ≤ d) :
    (∫ z, pairPay f F (lift z) ∂μ₀) ≤ c*d := by
  have he : Cyclic (pairPay f F) := by
    intro x y m n
    change f (y+n) * F (x+m,y+n) = f y * F (x,y)
    rw [hp,hc]
  have ha := paired hf hF
  have hi : Integrable (pairPay f F) (Measure.prod ν₁ ν₁) := ha.int aemeasurable_id
  rw [transfer_integral ha he]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb hd)
  rw [← integral_mul_const]
  apply integral_mono hi.integral_prod_right
    (Integrable.mul_const (hf.int_on measure_Ioo_lt_top.ne) d)
  intro x
  change (∫ y in Ioo 0 1, f x * F (y,x)) ≤ f x*d
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hv x) (hf.nn x)

theorem alone_price (hF : Pay F) (hc : Cyclic F)
    (hv : ∀ x, (∫ y in Ioo 0 1, F (y,x)) ≤ c) :
    (∫ z, F (lift z) ∂μ₀) ≤ c := by
  have hi : Integrable F (Measure.prod ν₁ ν₁) := hF.int aemeasurable_id
  rw [transfer_integral hF hc]
  apply le_trans (integral_mono hi.integral_prod_right (integrable_const c) hv)
  simp

theorem Major.shift {H : ℕ → Torus → ℝ} (h : Major H c) (k : ℝ) (j : ℤ) :
    Major (fun n z => H n (torusIter k j z)) c :=
  ⟨fun n => (h.pay n).comp (continuous_torusIter k j).measurable,
   fun _ _ hn _ => h.inc hn _,fun n => by rw [integral_torusIter]; exact h.price _⟩

end StandardMapModerateThreshold.Flow
