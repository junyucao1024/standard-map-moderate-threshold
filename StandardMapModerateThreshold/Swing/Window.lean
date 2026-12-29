module

public import StandardMapModerateThreshold.Swing.Polarity

/-!
# Clipping a flux at a prescribed height
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Swing

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z t a b r s C B : ℝ} {hk : 1550 ≤ K k}

open Beam Ripple
open Oscillation (cosine)

variable {f : ℝ → ℝ} {S T : Set ℝ} {d μ : ℝ}
variable {u : Arm k B}

theorem flux_increase (hs : |s| ≤ 18.02) (ht : |t| ≤ 18.02)
    (hs' : 0.012 ≤ |u.wave s|) (hw : 0 < u.wave s*u.wave t) (he : |u.wave s| ≤ |u.wave t|) :
    |u.flux s| - |u.flux t| ≤ 0.0472*u.ρ^2*|t-s| := by
  have hh := abs_le.mp (u.flux_residual hs ht)
  have hf := abs_le.mp (u.tilt_flux hs)
  have hr := u.rate_pos hs
  have ht' := u.rate_pos ht
  rcases lt_or_ge (u.wave s) 0 with h|h
  · have hn : u.wave t < 0 := lt_of_not_ge fun hl =>
      hw.not_ge (mul_nonpos_of_nonpos_of_nonneg h.le hl)
    rw [abs_of_neg h] at hs' he
    rw [abs_of_neg hn] at he
    have hu : u.flux s < 0 := by
      linarith only [hf.2,hr,mul_le_mul_of_nonneg_right hs' hr.le]
    rw [abs_of_neg hu]
    linarith only [neg_le_abs (u.flux t),hh.2,mul_le_mul_of_nonneg_right he ht'.le]
  have hn : 0 ≤ u.wave t := le_of_not_gt fun hl =>
    hw.not_ge (mul_nonpos_of_nonneg_of_nonpos h hl.le)
  rw [abs_of_nonneg h] at hs' he
  rw [abs_of_nonneg hn] at he
  have hu : 0 < u.flux s := by
    linarith only [hf.1,hr,mul_le_mul_of_nonneg_right hs' hr.le]
  rw [abs_of_pos hu]
  linarith only [le_abs_self (u.flux t),hh.1,mul_le_mul_of_nonneg_right he ht'.le]

def shade (u : Arm k B) (C z : ℝ) := min 1 (|u.flux z| / C)

theorem shade_cont (u : Arm k B) (C : ℝ) : Continuous (shade u C) :=
  continuous_const.min (u.flux_cont.abs.div_const _)

theorem shade_unit (u : Arm k B) (hc : 0 < C) (z : ℝ) : shade u C z ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (div_nonneg (abs_nonneg _) hc.le),min_le_left _ _⟩

theorem shade_pay (u : Arm k B) (hc : 0 < C) : Pay (shade u C) :=
  ⟨(shade_cont _ _).measurable,fun z => (shade_unit _ hc z).1,1,zero_le_one,
    fun z => (shade_unit _ hc z).2⟩

theorem shade_id (hc : 0 < C) (hf : u.flux z ≠ 0) :
    shade u C z / pace u z = 1/(K k * max C |u.flux z|) := by
  have hp := abs_pos.mpr hf
  have hk := u.kp
  rw [shade,pace]
  rcases le_total C |u.flux z| with h|h
  · rw [max_eq_right h,min_eq_left ((one_le_div hc).mpr h)]
  rw [max_eq_left h,min_eq_right ((div_le_one hc).mpr h)]
  field_simp

def fee (u : Arm k B) (C : ℝ) := 0.0472*u.ρ^2/(K k*C^2)

theorem Live.step (hw : Live u a b r) (J : Span x a b) (hr : 0.012 ≤ r) (hc : 0 < C)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (he : |u.wave s| ≤ |u.wave t|) :
    shade u C t / pace u t - shade u C s / pace u s ≤ fee u C * |t-s| := by
  have hn : ∀ z ∈ Icc a b, u.wave z ≠ 0 := fun z hz =>
    abs_pos.mp (lt_of_lt_of_le (by norm_num) (hr.trans (hw _ hz)))
  have hh := flux_increase (J.bound hs) (J.bound ht) (hr.trans (hw _ hs))
    (same_sign (wave_cont _) hs ht hn) he
  have hv : 0 ≤ 0.0472*u.ρ^2*|t-s| := by positivity
  have hl : max C |u.flux s| - max C |u.flux t| ≤ 0.0472*u.ρ^2*|t-s| := by
    rw [sub_le_iff_le_add]
    exact max_le ((le_max_left _ _).trans (le_add_of_nonneg_left hv))
      ((sub_le_iff_le_add.mp hh).trans (add_le_add_right (le_max_right _ _) _))
  have hk := u.kp
  have hg (y : ℝ) : K k*C ≤ K k*max C |u.flux y| :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hk.le
  rw [shade_id hc (hw.ne J hr _ ht),shade_id hc (hw.ne J hr _ hs)]
  apply (reciprocal_step (mul_pos hk hc) (hg s) (hg t) (mul_nonneg hk.le hv)
    (by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hl hk.le)).trans
  rw [fee]
  exact le_of_eq (by field_simp)

theorem Live.variation (hw : Live u a b r) (J : Span x a b) (hr : 0.012 ≤ r)
    (hQ : Quarter u.phase a b) (hc : 0 < C) :
    Variation (fun z => shade u C z/pace u z) a b (1/(K k*C)+fee u C*(b-a)) := by
  have hk := u.kp
  have h₂ (z : ℝ) (hz : z ∈ Icc a b) : 0 < pace u z :=
    mul_pos hk (abs_pos.mpr (hw.ne J hr z hz))
  apply from_left J.ab
  · exact (shade_cont u C).continuousOn.div
      (continuous_const.mul u.flux_cont.abs).continuousOn (fun z hz => (h₂ _ hz).ne')
  · intro z hz
    refine ⟨div_nonneg (shade_unit _ hc _).1 (h₂ _ hz).le,?_⟩
    rw [shade_id hc (hw.ne J hr _ hz)]
    exact one_div_le_one_div_of_le (mul_pos hk hc) (mul_le_mul_of_nonneg_left
      (le_max_left _ _) hk.le)
  · unfold fee; positivity
  rcases hQ with hQ|hQ
  · left
    intro s hs t ht hst
    simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using hw.step J hr hc hs ht (hQ hs ht hst)
  right
  intro s hs t ht hst
  have ht' := hw.step J hr hc ht hs (hQ hs ht hst)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)] at ht'
  exact ht'

theorem Live.cover (hw : Live u a b r) (J : Span x a b) (hr : 0.012 ≤ r)
    (hQ : Quarter u.phase a b) (hc : 0 < C)
    (hS : MeasurableSet S) (hT : Mass (mask T) μ d)
    (he : ∀ z ∈ Ioo a b, z ∈ S → ∀ y, cosine y = u.Fwave z → y ∈ T) :
    (∫ z in Ioo a b, shade u C z * mask S z) ≤
      μ * (∫ z in Ioo a b, shade u C z) + d * (1/(K k*C)+fee u C*(b-a)) := by
  obtain ⟨f,hf,hf'⟩ := orientation J (hw.ne J hr)
  have hi := hT.integral hf (hw.variation J hr hQ hc) (shade_cont _ _).continuousOn
  have ha := (shade_pay u hc).mul (mask_pay hS)
  have hy : AEMeasurable (fun z => mask T (f z)) (volume.restrict (Ioo a b)) :=
    hT.1.meas.comp_aemeasurable ((hf.continuous.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo)
  have hh : IntegrableOn (fun z => shade u C z*mask T (f z)) (Ioo a b) := by
    have hv := (shade_pay u hc).int_on (μ:=volume) (S:=Ioo a b) measure_Ioo_lt_top.ne
    apply Integrable.mono' hv (hv.aestronglyMeasurable.mul hy.aestronglyMeasurable)
    filter_upwards with z
    change ‖shade u C z * mask T (f z)‖ ≤ shade u C z
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (shade_unit u hc _).1 (hT.1.nn _))]
    exact mul_le_of_le_one_right (shade_unit u hc _).1 (mask_bound _ _)
  apply le_trans _ hi
  apply setIntegral_mono_on (ha.int_on measure_Ioo_lt_top.ne) hh measurableSet_Ioo
  intro z hz
  apply mul_le_mul_of_nonneg_left _ (shade_unit u hc _).1
  by_cases h : z ∈ S
  · rw [mask,indicator_of_mem h,mask,indicator_of_mem (he z hz h _ (hf' z))]
  rw [mask,indicator_of_notMem h]
  exact hT.1.nn _

end StandardMapModerateThreshold.Swing

/-!
## Measuring the time spent in one angular band
-/

namespace StandardMapModerateThreshold.Swing

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z t a b r s C R D B : ℝ}

open Beam Ripple
open Oscillation (cosine len len_integral len_nn len_fin thin thin_meas)

variable {S T : Set ℝ} {d p q m w μ H : ℝ}
variable {u : Arm k B} {P : Polynomial ℝ}

theorem Live.arc_bound (hw : Live u a b r) (J : Span x a b) (hr : 0.012 ≤ r)
    (hQ : Quarter u.phase a b) (hc : 0 < C) (hl : ∀ z ∈ Icc a b, C ≤ |u.flux z|)
    (hS : MeasurableSet S) (hT : Mass (mask T) μ d)
    (he : ∀ z ∈ Ioo a b, z ∈ S → ∀ y, cosine y = u.Fwave z → y ∈ T) :
    len S a b ≤ μ*(b-a) + d * (1/(K k*C)+fee u C*(b-a)) := by
  have hm : EqOn (shade u C) (fun _ => 1) (Ioo a b) :=
    fun z hz => min_eq_left ((one_le_div hc).mpr (hl _ (Ioo_subset_Icc_self hz)))
  have hi := hw.cover J hr hQ hc hS hT he
  have hh : EqOn (fun z => shade u C z * mask S z) (mask S) (Ioo a b) :=
    fun z hz => by dsimp only; rw [hm hz,one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo hh,setIntegral_congr_fun measurableSet_Ioo hm,
    setIntegral_const,volume_real_Ioo,max_eq_left (sub_nonneg.mpr J.ab),smul_eq_mul,mul_one] at hi
  rw [len_integral hS]
  exact hi

theorem trim_interval {D : ℝ → ℝ → ℝ} (h : Tiles D a b) (hab : a ≤ b) (hc : 0 ≤ C)
    (hi : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ∈ S → t ∈ S → Icc s t ⊆ S)
    (off : ∀ ⦃s t⦄, a ≤ s → s ≤ t → t ≤ b → (∀ z ∈ Ioo s t, z ∉ S) → D s t ≤ 0)
    (on : ∀ ⦃s t⦄, a ≤ s → s < t → t ≤ b → Ioo s t ⊆ S → D s t ≤ C) : D a b ≤ C := by
  let R := Icc a b ∩ S
  have mid {s t : ℝ} (hs : s ∈ closure R) (ht : t ∈ closure R) : Ioo s t ⊆ S := by
    intro z hz
    obtain ⟨p,⟨hp,hp'⟩,hpz⟩ := Real.mem_closure_iff.mp hs _ (sub_pos.mpr hz.1)
    obtain ⟨q,⟨hq,hq'⟩,hqz⟩ := Real.mem_closure_iff.mp ht _ (sub_pos.mpr hz.2)
    exact hi p hp q hq hp' hq' ⟨by linarith only [(abs_lt.mp hpz).2],
      by linarith only [(abs_lt.mp hqz).1]⟩
  apply h.trim (S:=closure R) hab hc isClosed_closure
  · intro s hs t ht h₁ h₂ z hz
    rcases hz.1.eq_or_lt with rfl|h₃
    · exact h₁
    rcases hz.2.eq_or_lt with rfl|h₄
    · exact h₂
    exact subset_closure (show z ∈ R from ⟨Icc_subset_Icc hs.1 ht.2 hz,mid h₁ h₂ ⟨h₃,h₄⟩⟩)
  · intro s t hs hst ht hn
    exact off hs hst ht fun z hz hm => hn z hz (subset_closure
      (show z ∈ R from ⟨Icc_subset_Icc hs ht (Ioo_subset_Icc_self hz),hm⟩))
  intro s t hs hst ht he
  rcases hst.eq_or_lt with rfl|h₁
  · exact (off hs le_rfl ht (by simp)).trans hc
  exact on hs h₁ ht (mid (he (left_mem_Icc.mpr hst)) (he (right_mem_Icc.mpr hst)))

def edge (u : Arm k B) (r : ℝ) := {z | |u.wave z| ≤ r}

theorem edge_meas (u : Arm k B) (r : ℝ) : MeasurableSet (edge u r) :=
  (isClosed_le (wave_cont u).abs continuous_const).measurableSet

theorem edge_mass (J : Span x a b) (hm : 0 < m) (hf : ∀ z ∈ Icc a b, m ≤ u.rate z)
    (hw : Width r p) (hd : ∀ q ∈ Icc 0 p, 0.5*q*(1-q) ≤ d) :
    len (edge u r) a b ≤ p*(b-a) + d*(1/m+0.047*u.ρ^2/m^2*(b-a)/2) := by
  have hh : Mass (mask (thin r)) p d := by
    apply mass_of_mean (a:=0) (mask_pay (thin_meas _)) (mask_bound _)
      (Oscillation.thin_period r).ind (by norm_num) _ hd
    rw [zero_add,mask,← len_integral (thin_meas _)]
    exact hw.length
  rw [len_integral (edge_meas u r)]
  exact hh.total (J.curve u) (J.cost u hm hf)

theorem edge_diff (u : Arm k B) (hr : r ≤ R) (s t : ℝ) :
    len (edge u R \ edge u r) s t = len (edge u R) s t - len (edge u r) s t := by
  unfold len
  have hs : edge u r ⊆ edge u R := fun _ hz => le_trans hz hr
  rw [show Ioo s t ∩ (edge u R \ edge u r) = (Ioo s t ∩ edge u R) \ (Ioo s t ∩ edge u r) by
    ext; simp; tauto]
  exact measureReal_sdiff (inter_subset_inter_right _ hs) (measurableSet_Ioo.inter
    (edge_meas _ _)) (len_fin _ _ _)

theorem len_full (hab : a ≤ b) (h : Ioo a b ⊆ S) : len S a b = b-a := by
  rw [Oscillation.len,inter_eq_self_of_subset_left h,volume_real_Ioo,max_eq_left (sub_nonneg.mpr hab)]

theorem len_void (h : ∀ z ∈ Ioo a b, z ∉ S) : len S a b = 0 := by
  rw [Oscillation.len,show Ioo a b ∩ S = ∅ by
    exact Set.eq_empty_of_forall_notMem (fun z hz => h z hz.1 hz.2),measureReal_empty]

def layer (u : Arm k B) (S : Set ℝ) (r R : ℝ) := S ∩ (edge u R \ edge u r)

theorem layer_bound (J : Span x a b) (hS : MeasurableSet S)
    (hr : 0.012 ≤ r) (hR : r ≤ R) (hc : 0 < C) (hμ : 0 ≤ μ)
    (hd : 0 ≤ d) (hT : Mass (mask T) μ d)
    (hl : ∀ z ∈ Icc a b, r ≤ |u.wave z| → C ≤ |u.flux z|)
    (he : ∀ z ∈ Ioo a b, z ∈ layer u S r R → ∀ y, cosine y = u.Fwave z → y ∈ T) :
    len (layer u S r R) a b ≤ μ*(len (edge u R) a b - len (edge u r) a b) +
      ((4*(u.phase b-u.phase a)+2)*(d*(1/(K k*C))) + d*fee u C*(b-a)) := by
  let H := edge u R \ edge u r
  have hh : MeasurableSet H := (edge_meas _ _).diff (edge_meas _ _)
  have hm := hS.inter hh
  let A s t := len (layer u S r R) s t - μ*len H s t
  have hA : Tiles A a b := (Tiles.length hm).minus ((Tiles.length hh).scale μ)
  have hp := u.kp
  have hf : 0 ≤ fee u C := by unfold fee; positivity
  rw [← edge_diff u hR]
  rw [add_comm (μ*_)]
  apply sub_le_iff_le_add.mp
  obtain ⟨P,hP,hq⟩ := quarters (J.curve u)
  apply hA.per J.ab P (by positivity) (by linarith only [hP])
  intro s t hs hst ht hn
  have hQ := hq hs hst ht hn
  have ho := Ioo_subset_Ioo hs ht
  have ht' := sub_nonneg.mpr hst
  apply trim_interval (S:=H) (hA.sub hs ht) hst (by positivity)
  · intro y hy z hz h₁ h₂ w hw
    have hv := Icc_subset_Icc hy.1 hz.2 hw
    rcases hQ with hQ|hQ
    · exact ⟨le_trans (hQ hv hz hw.2) h₂.1,fun he => h₁.2 (le_trans (hQ hy hv hw.1) he)⟩
    exact ⟨le_trans (hQ hy hv hw.1) h₁.1,fun he => h₂.2 (le_trans (hQ hv hz hw.2) he)⟩
  · intro y z _ _ _ he'
    unfold A
    rw [len_void (S:=layer u S r R) (fun w hw h => he' w hw h.2)]
    exact sub_nonpos.mpr (mul_nonneg hμ (len_nn _ _ _))
  intro y z hy hyz hz h'
  have hJ := J.sub (hs.trans hy) hyz.le (hz.trans ht)
  have hw : Live u y z r := by
    have hg : Ioo y z ⊆ {w | r ≤ |u.wave w|} := fun w h => le_of_not_ge (show ¬ |u.wave w| ≤ r from (h' h).2)
    have hh' := closure_minimal hg (isClosed_le continuous_const (wave_cont _).abs)
    rw [closure_Ioo hyz.ne] at hh'
    exact fun _ h => hh' h
  have he' := hw.arc_bound hJ hr (hQ.sub hy hz) hc
    (fun w h => hl _ (Icc_subset_Icc (hs.trans hy) (hz.trans ht) h) (hw _ h))
    hm hT (fun w h => he w (ho (Ioo_subset_Ioo hy hz h)))
  unfold A
  rw [len_full hyz.le h']
  change len (layer u S r R) y z ≤ _ at he'
  linarith only [he',mul_le_mul_of_nonneg_left
    (show z-y ≤ t-s by linarith only [hy,hz]) (mul_nonneg hd hf)]

end StandardMapModerateThreshold.Swing

/-!
## Accounting for polynomial roots and the slow angular test
-/

namespace StandardMapModerateThreshold.Swing

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z t a b r s C R B : ℝ} {hk : 1550 ≤ K k}

open Beam Ripple
open Oscillation (cosine len len_add len_integral len_union len_nn collar collar_meas zeros cos_cuts)

variable {S : Set ℝ} {p q M σ w μ : ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}

def index (P : Finset ℝ) (z : ℝ) : ℝ := (P.filter (· ≤ z)).card

theorem index_mono (P : Finset ℝ) : Monotone (index P) := by
  intro a b hab
  exact Nat.cast_le.mpr (Finset.card_le_card (fun z hz => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.trans hab⟩))

theorem index_le (P : Finset ℝ) (s t : ℝ) : index P t - index P s ≤ P.card :=
  (sub_le_self _ (by unfold index; positivity)).trans
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))

theorem localize (P : Finset ℝ) (hab : a ≤ b) :
    ∃ Q : Finset ℝ, (Q.card:ℝ) = index P b - index P a ∧
      ∀ z ∈ Ioo a b, z ∈ P → z ∈ Q := by
  let R := P.filter (· ≤ b)
  let S := P.filter (· ≤ a)
  have h : S ⊆ R := fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
    (Finset.mem_filter.mp hz).2.trans hab⟩
  refine ⟨R \ S,?_,fun z hz hp => Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hp,hz.2.le⟩,
    fun hs => hz.1.not_ge (Finset.mem_filter.mp hs).2⟩⟩
  rw [Finset.card_sdiff_of_subset h,Nat.cast_sub (Finset.card_le_card h)]
  rfl

theorem join_card (P Q R : Finset ℝ) :
    ((P ∪ Q ∪ R).card:ℝ) ≤ P.card + (Q.card:ℝ) + R.card := by
  exact_mod_cast (Finset.card_union_le (P ∪ Q) R).trans
    (Nat.add_le_add_right (Finset.card_union_le P Q) _)

def testSet (u v : Arm k B) := {t | |u.Fwave t| ≤ 1.52*Beam.ratio u v t^2+0.0023}

theorem f_cont (u : Arm k B) : Continuous u.F :=
  continuous_iff_continuousAt.mpr fun t => (u.F_deriv t).hasDerivAt.continuousAt

theorem testSet_meas (u v : Arm k B) : MeasurableSet (testSet u v) := by
  have hu := f_cont u
  have hv := u.flux_cont
  have hw := v.flux_cont
  unfold testSet Beam.ratio Arm.Fwave cosine
  exact measurableSet_le (by fun_prop) (by fun_prop)

def price (u v : Arm k B) (r a b : ℝ) :=
  0.49945*len (edge u r) a b + len (testSet u v \ edge u r) a b

def blank (u v : Arm k B) (P : Polynomial ℝ) (x w r : ℝ) :=
  ((testSet u v \ edge u r) ∪ vacant u v w x) ∪ collar (zeros P) (margin k)

theorem blank_meas (u v : Arm k B) (P : Polynomial ℝ) (x w r : ℝ) :
    MeasurableSet (blank u v P x w r) :=
  (((testSet_meas _ _).diff (edge_meas _ _)).union (vacant_meas _ _ _ _)).union (collar_meas _ _)

theorem charge_compl (hc : 0 < C) (hS : MeasurableSet S) :
    (∫ z in Ioo a b, shade v C z) ≤ (∫ z in Ioo a b, shade v C z*mask Sᶜ z) +
      len S a b := by
  have hp := shade_pay v hc
  have h := hp.mul (mask_pay hS.compl)
  rw [len_integral hS]
  change _ ≤ _ + ∫ z in Ioo a b, mask S z
  rw [← integral_add (h.int_on measure_Ioo_lt_top.ne) ((mask_pay hS).int_on measure_Ioo_lt_top.ne)]
  apply setIntegral_mono_on (hp.int_on measure_Ioo_lt_top.ne)
    ((h.int_on measure_Ioo_lt_top.ne).add ((mask_pay hS).int_on measure_Ioo_lt_top.ne)) measurableSet_Ioo
  intro z _
  change shade v C z ≤ shade v C z*mask Sᶜ z + mask S z
  by_cases hz : z ∈ S
  · simpa [mask,hz] using (shade_unit v hc z).2
  simp [mask,hz]

theorem slow_window (J : Span x a b) (hK : K k ≤ 10000) (hp : TrialSign u v w x 0 P)
    (hr : 0.012 ≤ r) (hu : Live u a b r) (hv : Live v a b 0.012)
    (hq : Quarter v.phase a b) (hn : ∀ z ∈ Ioo a b, z ∉ zeros P) (hc : 0 < C)
    (hh' : ∀ z ∈ Ioo a b, z ∉ edge u r) :
    0.49945*(∫ z in Ioo a b, shade v C z) - 0.49945*len (edge u r) a b - len (blank u v P x w r) a b ≤
      0.25 * (1/(K k*C)+fee v C*(b-a)) := by
  obtain ⟨σ,hσ,h⟩ := signed_cell J (hu.ne J hr) (hv.ne J le_rfl) hn
  have he := blank_meas u v P x w r
  have ht : ∀ z ∈ Ioo a b, z ∈ (blank u v P x w r)ᶜ →
      ∀ y, cosine y = v.Fwave z → y ∈ arc σ 0.0017 1 := by
    intro z hz h₀ y hy
    have h₁ : z ∉ testSet u v \ edge u r := fun e => h₀ (Or.inl (Or.inl e))
    have h₂ : z ∉ vacant u v w x := fun e => h₀ (Or.inl (Or.inr e))
    have h₃ : z ∉ collar (zeros P) (margin k) := fun e => h₀ (Or.inr e)
    have hw : σ * cosine y ≤ 1 := by
      apply (le_abs_self _).trans
      rw [abs_mul,hσ,one_mul]; exact abs_cos_le_one _
    refine ⟨?_,hw⟩
    rw [hy]
    by_contra! ht
    have hz' := Ioo_subset_Icc_self hz
    have ha := hu.guarded J hr hz'
    have hb := hv.guarded J le_rfl hz'
    obtain ⟨t,hm,hh,hd⟩ := near_hit h₂
    have hs := signed_near J.center (J.part hz') hm hd ha hb (h _ hz) h₃
    have he' := hs.test hK J.center (J.part hz') hm hd hp ha hb hh ht.le
    exact h₁ ⟨he',hh' z hz⟩
  linarith only [hv.cover J le_rfl hq hc he.compl (slow_mass hσ) ht,
    len_nn (edge u r) a b,charge_compl (v:=v) (a:=a) (b:=b) hc he]

def debit (u v : Arm k B) (P : Polynomial ℝ) (x w r q C a b : ℝ) :=
  0.49945*(∫ z in Ioo a b, shade v C z) - 0.49945*len (edge u r) a b -
    len (blank u v P x w r) a b - q * len (edge v 0.012) a b

theorem debit_tiles (u v : Arm k B) (P : Polynomial ℝ) (x w r q C a b : ℝ) :
    Tiles (debit u v P x w r q C) a b :=
  ((((Tiles.integral ((shade_cont v C).intervalIntegrable a b)).scale 0.49945).minus
    ((Tiles.length (edge_meas u r)).scale 0.49945)).minus
    (Tiles.length (blank_meas _ _ _ _ _ _))).minus ((Tiles.length (edge_meas v 0.012)).scale q)

theorem shade_le (hab : a ≤ b) (hc : 0 < C) (hv : ∀ z ∈ Ioo a b, shade v C z ≤ p) :
    (∫ z in Ioo a b, shade v C z) ≤ p*(b-a) := by
  have ht := setIntegral_mono_on (μ:=volume) (s:=Ioo a b) ((shade_pay v hc).int_on measure_Ioo_lt_top.ne)
    (integrableOn_const (C:=p) measure_Ioo_lt_top.ne) measurableSet_Ioo hv
  rwa [setIntegral_const,volume_real_Ioo,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul,mul_comm] at ht

theorem flux_up (ht : |t| ≤ 18.02) : |v.flux t| ≤ (|v.wave t|+0.00131)*v.rate t := by
  have he := abs_sub_abs_le_abs_sub (v.flux t) (v.wave t*v.rate t)
  rw [abs_mul,abs_of_pos (v.rate_pos ht)] at he
  linarith only [he,v.tilt_flux ht]

theorem debit_cell (J : Span x a b) (hK : K k ≤ 10000) (hp : TrialSign u v w x 0 P)
    (hr : 0.012 ≤ r) (hu : Crest u.phase a b)
    (hq : Quarter v.phase a b) (hn : ∀ z ∈ Ioo a b, z ∉ zeros P) (hc : 0 < C)
    (hv : ∀ z ∈ Icc a b, v.rate z ≤ M) (hM : 0 ≤ M) (hh : 0.00665*M ≤ q*C) :
    debit u v P x w r q C a b ≤ 0.25*(1/(K k*C)+fee v C*(b-a)) := by
  have hd := debit_tiles u v P x w r q C a b
  have hk := v.kp
  have h₁ : 0 ≤ q := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ 0.00665*M).trans hh) hc
  have h₂ : 0 ≤ 0.25*(1/(K k*C)+fee v C*(b-a)) := by
    have := sub_nonneg.mpr J.ab
    unfold fee; positivity
  apply trim_interval (S:=(edge u r)ᶜ) hd J.ab h₂
  · intro s hs t ht h₃ h₄ z hz
    exact (lt_of_lt_of_le (lt_min (lt_of_not_ge h₃) (lt_of_not_ge h₄)) (hu s hs t ht z hz)).not_ge
  · intro s t _ hst _ he
    unfold debit
    rw [len_full hst (S:=edge u r) (fun z hz => not_not.mp (he z hz))]
    linarith only [shade_le (v:=v) hst hc (p:=1) (fun z _ => (shade_unit v hc z).2),
      len_nn (blank u v P x w r) s t,mul_nonneg h₁ (len_nn (edge v 0.012) s t)]
  intro s t hs hst ht he
  have hl : Live u s t r := by
    have hi := closure_minimal
      (show Ioo s t ⊆ {w | r ≤ |u.wave w|} from fun _ h =>
        le_of_not_ge (show ¬ |u.wave _| ≤ r from he h))
      (isClosed_le continuous_const (wave_cont _).abs)
    rw [closure_Ioo hst.ne] at hi
    exact fun _ h => hi h
  apply (hd.sub hs ht).live (J.sub hs hst.le ht) h₂ (hq.sub hs ht).crest (r:=0.012)
  · intro y z hy hyz hz hh'
    have ha := Icc_subset_Icc (hs.trans hy) (hz.trans ht)
    have hh₀ : ∀ w ∈ Ioo y z, shade v C w ≤ 0.01331*M/C := by
      intro w hw
      have hw' := ha (Ioo_subset_Icc_self hw)
      have h₅ := flux_up (v:=v) (J.bound hw')
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (h₅.trans
        (mul_le_mul (by linarith only [hh' w hw]) (hv w hw') (v.rate_pos (J.bound hw')).le
          (by norm_num))) hc.le)
    have h₅ := shade_le hyz hc hh₀
    have h₆ : 0.49945*(0.01331*M/C) ≤ q := by
      rw [← mul_div_assoc,div_le_iff₀ hc]; linarith only [hh,hM]
    unfold debit
    rw [len_full hyz (S:=edge v 0.012) (fun w hw => (hh' _ hw).le)]
    linarith only [h₅,mul_le_mul_of_nonneg_right h₆ (sub_nonneg.mpr hyz),
      len_nn (edge u r) y z,len_nn (blank u v P x w r) y z]
  intro y z hy hyz hz hg
  have ha := hs.trans hy
  have hb := hz.trans ht
  have hw := slow_window (J.sub ha hyz hb) hK hp hr (hl.sub hy hz) hg (hq.sub ha hb)
    (fun z hz => hn z (Ioo_subset_Ioo ha hb hz)) hc (fun p h => he (Ioo_subset_Ioo hy hz h))
  unfold debit
  have hf : 0 ≤ fee v C := by unfold fee; positivity
  linarith only [hw,mul_nonneg h₁ (len_nn (edge v 0.012) y z),
    mul_le_mul_of_nonneg_left (show z-y ≤ b-a by linarith only [ha,hb]) hf]

def toll (u v : Arm k B) (P : Polynomial ℝ) (x w q C a b : ℝ) :=
  0.49945*(∫ z in Ioo a b, shade v C z) - q*len (edge v 0.012) a b -
    len (vacant u v w x) a b - len (collar (zeros P) (margin k)) a b -
    (index (zeros P) b - index (zeros P) a + 2*(u.phase b-u.phase a) + 4*(v.phase b-v.phase a)) *
      (0.25*(1/(K k*C))) - 0.25*fee v C*(b-a)

theorem toll_tiles (u v : Arm k B) (P : Polynomial ℝ) (x w q C a b : ℝ) :
    Tiles (toll u v P x w q C) a b := by
  intro s t z hs hz hz' ht
  have hi := Tiles.integral ((shade_cont v C).intervalIntegrable a b) hs hz hz' ht
  dsimp only at hi
  unfold toll
  rw [hi,len_add (edge_meas _ _) hz hz',len_add (vacant_meas _ _ _ _) hz hz',
    len_add (collar_meas _ _) hz hz']
  ring

theorem bill (J : Span x a b) (hK : K k ≤ 10000) (hp : TrialSign u v w x 0 P)
    (hr : 0.012 ≤ r) (hc : 0 < C)
    (hv : ∀ z ∈ Icc a b, v.rate z ≤ M) (hM : 0 ≤ M) (hh : 0.00665*M ≤ q*C) :
    toll u v P x w q C a b ≤ price u v r a b + 0.75/(K k*C) := by
  have hk := v.kp
  obtain ⟨Z,hZ,hz⟩ := localize (zeros P) J.ab
  obtain ⟨Q,hQ,hq⟩ := cos_cuts (J.curve u)
  obtain ⟨R,hR,hg⟩ := quarters (J.curve v)
  have h : debit u v P x w r q C a b ≤
      (index (zeros P) b-index (zeros P) a + 2*(u.phase b-u.phase a) + 4*(v.phase b-v.phase a) + 3) *
        (0.25*(1/(K k*C))) + 0.25*fee v C*(b-a) := by
    apply (debit_tiles u v P x w r q C a b).per J.ab (Z ∪ Q ∪ R) (by positivity)
    · linarith only [join_card Z Q R,hZ,hQ,hR]
    intro s t hs hst ht hn
    have he (z : ℝ) (h : z ∈ Ioo s t) : z ∉ Z ∧ z ∉ Q ∧ z ∉ R := by
      simpa only [Finset.mem_union,not_or,and_assoc] using hn z h
    rw [mul_assoc,← mul_add]
    apply debit_cell (J.sub hs hst ht) hK hp hr _ (hg hs hst ht (fun z h => (he z h).2.2)) _
      hc (fun z h => hv z (Icc_subset_Icc hs ht h)) hM hh
    · apply crest_of_no_zero ((J.curve u).sub hs ht hst)
      exact fun z h hx => (he z h).2.1 (hq z (Ioo_subset_Ioo hs ht h) hx)
    exact fun z h hx => (he z h).1 (hz z (Ioo_subset_Ioo hs ht h) hx)
  have hb : len (blank u v P x w r) a b ≤ len (testSet u v \ edge u r) a b +
      len (vacant u v w x) a b + len (collar (zeros P) (margin k)) a b :=
    (len_union _ _ _ _).trans (add_le_add_left (len_union _ _ _ _) _)
  unfold debit at h
  unfold toll price
  rw [show 0.75/(K k*C)=0.75*(1/(K k*C)) by ring]
  linarith only [h,hb]

end StandardMapModerateThreshold.Swing
