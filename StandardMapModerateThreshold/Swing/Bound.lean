module

public import StandardMapModerateThreshold.Swing.Window

/-!
# A reusable recurrence for the level costs
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Swing

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z t a b r C R D B : ℝ}

open Beam Ripple
open Oscillation (cosine len len_le len_mono len_union thin)

variable {S : Set ℝ} {d p m μ E H : ℝ}
variable {u v : Arm k B}

def tab (u v : Arm k B) (r p a b : ℝ) :=
  p * len (edge u r) a b + len (testSet u v \ edge u r) a b

theorem tab_top (u v : Arm k B) (hab : a ≤ b) (hp : 0 ≤ p) (hr : 1 ≤ r) :
    tab u v r p a b ≤ p*(b-a) := by
  have hs : ∀ z : ℝ, z ∈ edge u r := fun z => (abs_cos_le_one _).trans hr
  have hl := len_void (S:=testSet u v \ edge u r)
    (a:=a) (b:=b) fun z _ h => h.2 (hs z)
  rw [tab,hl,add_zero]
  exact mul_le_mul_of_nonneg_left (len_le _ hab) hp

theorem tab_step (J : Span x a b) (hr : 0.012 ≤ r) (hR : r ≤ R)
    (hp : μ ≤ p) (hμ : μ ≤ 0.5) (hc : 0 < C)
    (hl : ∀ z ∈ Icc a b, r ≤ |u.wave z| → C ≤ |u.flux z|)
    (hv : ∀ z ∈ Icc a b, |v.flux z| ≤ H)
    (hw : Width (1.52*(H/C)^2 + 0.0023) μ)
    (he : len (edge u r) a b ≤ E) (ht : tab u v R μ a b ≤ D) :
    tab u v r p a b ≤
      (p-μ)*E + 0.5*μ*(1-μ)*((4*(u.phase b-u.phase a)+2)/(K k*C)+fee u C*(b-a)) + D := by
  have hd := hw.unit.1
  have hi := hw.mass hμ
  have hz := layer_bound J (testSet_meas u v) hr hR hc hd
    (mul_nonneg (by positivity) (sub_nonneg.mpr hw.unit.2)) hi hl (by
      intro z hz he y hy
      have hz' := Ioo_subset_Icc_self hz
      have hh := hl z hz' (le_of_not_ge (show ¬ |u.wave z| ≤ r from he.2.2))
      have hm : Beam.ratio u v z ≤ H/C :=
        div_le_div₀ (le_trans (abs_nonneg _) (hv z hz')) (hv z hz') hc hh
      rw [Oscillation.thin,mem_ofPred_eq,hy]
      exact le_trans (show |u.Fwave z| ≤ 1.52*Beam.ratio u v z^2+0.0023 from he.1) (by
        gcongr
        exact div_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hs : len (testSet u v \ edge u r) a b ≤
      len (layer u (testSet u v) r R) a b + len (testSet u v \ edge u R) a b := by
    apply le_trans _ (len_union _ _ _ _)
    apply len_mono
    intro z _ he'
    by_cases e : z ∈ edge u R
    · exact Or.inl ⟨he'.1,e,he'.2⟩
    exact Or.inr ⟨he'.1,e⟩
  rw [tab] at ht ⊢
  rw [div_eq_mul_one_div _ (K k*C)]
  linarith only [ht,hz,hs,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hp)]

theorem clipped (ht : |t| ≤ 18.02) (hm : 0 < m) (hc : 0 < C)
    (hy : C ≤ m*y) (hr : m ≤ v.rate t) :
    1-Ripple.drop y (v.phase t) ≤ shade v C t := by
  have hp : 0 < y := pos_of_mul_pos_right (hc.trans_le hy) hm.le
  rw [shade,Ripple.drop,sub_sub_cancel]
  apply min_le_min le_rfl
  rw [div_le_div_iff₀ hp hc]
  have hh : max 0 (|v.wave t|-0.00131) * m ≤ |v.flux t| := by
    rw [max_mul_of_nonneg _ _ hm.le,zero_mul]
    apply max_le (abs_nonneg _)
    rcases le_total 0 (|v.wave t|-0.00131) with he|he
    · exact (mul_le_mul_of_nonneg_left hr he).trans (flux_lo ht)
    exact (mul_nonpos_of_nonpos_of_nonneg he hm.le).trans (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left hy (le_max_left _ _)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hh hp.le)

theorem shade_floor_basic (J : Span x a b) (hc : 0 < C) (hm : 0 < m)
    (hf : ∀ z ∈ Icc a b, m ≤ v.rate z) (hy : C ≤ m*y)
    : b-a-(∫ z in Ioo a b, Ripple.drop y (v.phase z)) ≤ ∫ z in Ioo a b, shade v C z := by
  have ht := (shade_pay v hc).int_on (S:=Ioo a b) (μ:=volume) measure_Ioo_lt_top.ne
  have he := J.curve v
  have hi : IntegrableOn (fun z => Ripple.drop y (v.phase z)) (Ioo a b) := by
    have hh : Continuous (fun z => Ripple.drop y (v.phase z)) := by
      have hx : Continuous v.phase := continuous_iff_continuousAt.mpr fun z =>
        (v.phase_deriv z).hasDerivAt.continuousAt
      unfold Ripple.drop cosine; fun_prop
    exact hh.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h := setIntegral_mono_on
    ((integrableOn_const measure_Ioo_lt_top.ne).sub hi) ht measurableSet_Ioo
    (fun z hz => clipped (J.bound (Ioo_subset_Icc_self hz)) hm hc hy (hf _ (Ioo_subset_Icc_self hz)))
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrableOn_const measure_Ioo_lt_top.ne) hi,setIntegral_const,
    volume_real_Ioo,max_eq_left (sub_nonneg.mpr J.ab),smul_eq_mul,mul_one] at h
  exact h

theorem shade_floor (J : Span x a b) (hc : 0 < C) (hm : 0 < m)
    (hf : ∀ z ∈ Icc a b, m ≤ v.rate z) (hy : C ≤ m*y)
    (hD : Mass (Ripple.drop y) μ d) :
    b-a-(μ*(b-a)+d*(1/m+0.047*v.ρ^2/m^2*(b-a)/2)) ≤ ∫ z in Ioo a b, shade v C z := by
  exact (sub_le_sub_left (hD.total (J.curve v) (J.cost v hm hf)) _).trans
    (shade_floor_basic J hc hm hf hy)

end StandardMapModerateThreshold.Swing
