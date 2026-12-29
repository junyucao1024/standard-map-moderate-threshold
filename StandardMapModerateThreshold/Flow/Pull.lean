module

public import StandardMapModerateThreshold.Flow.Layers

/-!
# A change of variables with a uniform error for each branch
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal

variable {S T : Set ℝ} {k s t a C R B : ℝ} {g f : ℝ → ℝ} {F : Point → ℝ}

theorem Window.cont_int (h : Window S) (hc : Continuous f) : IntegrableOn f S := by
  obtain ⟨u,v,_,rfl⟩ := h.as_interval
  exact (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self

theorem integrableOn_pay_mul (h : Window S) (hi : IntegrableOn f S)
    (hf : Pay F) {p : ℝ → Point} (hp : ContinuousOn p S) :
    IntegrableOn (fun x => f x * F (p x)) S := by
  obtain ⟨b,_,hh⟩ := hf.bd
  have ha : AEMeasurable (fun x => F (p x)) (volume.restrict S) :=
    hf.meas.comp_aemeasurable (hp.aemeasurable h.op.measurableSet)
  apply (Integrable.mul_const (Integrable.norm hi) b).mono' ((Integrable.aestronglyMeasurable hi).mul ha.aestronglyMeasurable)
  filter_upwards with x
  change ‖f x * F (p x)‖ ≤ ‖f x‖ * b
  rw [norm_mul,Real.norm_eq_abs (F _),abs_of_nonneg (hf.nn _)]
  exact mul_le_mul_of_nonneg_left (hh _) (norm_nonneg _)

def discrepancy (k s C : ℝ) (F : Point → ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  (A k x - s) * F (advance k g x,x) - (A k x + s) * C

theorem discrepancy_int (h : Window S) (hg : Graph s S g) (hf : Pay F) (k C : ℝ) :
    IntegrableOn (discrepancy k s C F g) S := by
  have hi : IntegrableOn (fun x => A k x - s) S := h.cont_int ((cont_A k).sub continuous_const)
  have hj : IntegrableOn (fun x => A k x + s) S := h.cont_int ((cont_A k).add continuous_const)
  exact Integrable.sub (integrableOn_pay_mul h hi hf
    (((cont_phi k).continuousOn.sub hg.cont).prodMk continuousOn_id)) (Integrable.mul_const hj C)

theorem pull (h : Window S) (hg : Graph s S g)
    (hsa : s < a) (ha : ∀ x ∈ S, a ≤ A k x)
    (ht : 1/(a-s) ≤ t) (hf : Pay F) (hb : Bound t F C R) (hc : 0 ≤ C) :
    (∫ x in S, discrepancy k s C F g x) ≤ R := by
  let y := advance k g
  let j := Function.invFunOn y S
  obtain ⟨hy,hin,hj⟩ := hg.forward h hsa ha
  have hd (x : ℝ) (hx : x ∈ S) : HasDerivWithinAt y (V k x - deriv g x) S x :=
    (hg.step k x hx).hasDerivAt.hasDerivWithinAt
  let r := fun z => F (z,j z) - C
  have hi := graph_int hy hj hf
  have hir : IntegrableOn r (y '' S) :=
    Integrable.sub hi (integrableOn_const hy.vol)
  have hl : (∫ z in y '' S, r z) ≤ R := by
    unfold r
    rw [integral_sub hi (integrableOn_const hy.vol),setIntegral_const,smul_eq_mul,mul_comm]
    exact sub_le_iff_le_add'.mpr (hb _ hy _ (hj.mono ht))
  apply le_trans _ hl
  rw [integral_image_eq_integral_abs_deriv_smul h.op.measurableSet hd hin]
  apply setIntegral_mono_on (discrepancy_int h hg hf k C)
    ((integrableOn_image_iff_integrableOn_abs_deriv_smul h.op.measurableSet hd hin r).mp hir)
    h.op.measurableSet
  intro x hx
  change discrepancy k s C F g x ≤ |V k x - deriv g x| * (F (y x,j (y x)) - C)
  rw [show j (y x) = x from hin.leftInvOn_invFunOn hx,mul_sub]
  apply sub_le_sub
  · apply mul_le_mul_of_nonneg_right _ (hf.nn _)
    exact (sub_le_sub_left (hg.slope x hx) _).trans (abs_sub_abs_le_abs_sub _ _)
  exact mul_le_mul_of_nonneg_right
    ((abs_sub _ _).trans (add_le_add le_rfl (hg.slope x hx))) hc

variable {r : ℝ} {P : Set ℝ} {G : ℝ → ℝ}

def rad (k r : ℝ) (x : ℝ) := A k x / r

theorem rad_cont (k r : ℝ) : Continuous (rad k r) := (cont_A k).div_const r

theorem rad_le (hr : 1 ≤ r) (k x : ℝ) : rad k r x ≤ A k x :=
  div_le_self (abs_nonneg _) hr

structure Ticket (P : Set ℝ) (a B : ℝ) (G : ℝ → ℝ) : Prop where
  span : P.OrdConnected
  low : ∀ u ∈ P, a ≤ u
  cap : 0 ≤ B
  meas : Measurable G
  anti : AntitoneOn G P
  price : ∀ u ∈ P, G u ∈ Icc 0 B

def extra (s u : ℝ) := 1 + 2*s / (u-s)

def rate (G : ℝ → ℝ) (s u : ℝ) := G u * extra s u

theorem extra_nn (hs : 0 ≤ s) {u : ℝ} (hu : s < u) : 0 ≤ extra s u :=
  add_nonneg zero_le_one (div_nonneg (by positivity) (sub_nonneg.mpr hu.le))

theorem extra_anti (hs : 0 ≤ s) {u v : ℝ} (hu : s < u) (hv : u ≤ v) :
    extra s v ≤ extra s u :=
  add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity)
    (sub_pos.mpr hu) (sub_le_sub_right hv _))

theorem Ticket.rated (h : Ticket P a B G) (hs : 0 ≤ s) (hsa : s < a) :
    Pay (P.indicator (rate G s)) := by
  have he := extra_nn hs hsa
  have hm : Measurable (rate G s) :=
    h.meas.mul (measurable_const.add (measurable_const.div (measurable_id.sub measurable_const)))
  refine ⟨hm.indicator h.span.measurableSet,indicator_nonneg ?_,
    B * extra s a,mul_nonneg h.cap he,?_⟩
  · exact fun u hu => mul_nonneg (h.price u hu).1 (extra_nn hs (hsa.trans_le (h.low u hu)))
  intro u
  by_cases hu : u ∈ P
  · rw [indicator_of_mem hu]
    exact mul_le_mul (h.price u hu).2 (extra_anti hs hsa (h.low u hu))
      (extra_nn hs (hsa.trans_le (h.low u hu))) h.cap
  rw [indicator_of_notMem hu]; exact mul_nonneg h.cap he

theorem Ticket.raw (h : Ticket P a B G) : Pay (P.indicator G) := by
  refine ⟨h.meas.indicator h.span.measurableSet,indicator_nonneg (fun u hu => (h.price u hu).1),
    B,h.cap,fun u => ?_⟩
  by_cases hu : u ∈ P
  · rw [indicator_of_mem hu]; exact (h.price u hu).2
  rw [indicator_of_notMem hu]; exact h.cap

theorem scaled_error {v u g c f : ℝ} (hs : 0 ≤ s) (hu : s < u) (hv : u ≤ v)
    (hg : 0 ≤ g) (hc : 0 ≤ c) :
    g * f - c * (g * extra s u) ≤ g / (v-s) * ((v-s)*f - (v+s)*c) := by
  calc
    _ ≤ g * f - c * (g * extra s v) := by
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (extra_anti hs hu hv) hg) hc) _
    _ = _ := by
      have hp : v-s ≠ 0 := (sub_pos.mpr (hu.trans_le hv)).ne'
      unfold extra
      field_simp
      ring

def toll (k r : ℝ) (P : Set ℝ) (G : ℝ → ℝ) (s : ℝ) (x : ℝ) :=
  P.indicator (rate G s) (rad k r x)

def send (k r : ℝ) (P : Set ℝ) (G : ℝ → ℝ) (F : Point → ℝ) (p : Point) :=
  P.indicator G (rad k r p.1) * F (phi k p.1 - p.2,p.1)

theorem Ticket.pay (h : Ticket P a B G) (hf : Pay F) (k r : ℝ) :
    Pay (send k r P G F) :=
  (h.raw.comp ((rad_cont k r).measurable.comp measurable_fst)).mul
    (hf.comp ((((cont_phi k).measurable.comp measurable_fst).sub measurable_snd).prodMk measurable_fst))

theorem Ticket.fee (h : Ticket P a B G) (hs : 0 ≤ s) (hsa : s < a) (k r : ℝ) :
    Pay (toll k r P G s) :=
  (h.rated hs hsa).comp (rad_cont k r).measurable

def drift (k r s C : ℝ) (P : Set ℝ) (G : ℝ → ℝ) (F : Point → ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  send k r P G F (x,g x) - C * toll k r P G s x

theorem Ticket.drift_int (h : Ticket P a B G) (hs : 0 ≤ s) (hsa : s < a)
    (hw : Window S) (hg : Graph s S g) (hf : Pay F) (k r C : ℝ) :
    IntegrableOn (drift k r s C P G F g) S :=
  Integrable.sub (graph_int hw hg (h.pay hf k r))
    (Integrable.const_mul ((h.fee hs hsa k r).int_on hw.vol) C)

theorem single_branch (h : Ticket P a B G) (hs : 0 ≤ s) (hsa : s < a)
    (hr : 1 ≤ r) (hw : Window S) (hg : Graph s S g)
    (hm : MonotoneOn (A k) S ∨ AntitoneOn (A k) S)
    (hp : ∀ x ∈ S, rad k r x ∈ P)
    (ht : 1/(a-s) ≤ t) (hf : Pay F) (hb : Bound t F C R) (hc : 0 ≤ C) :
    (∫ x in S, drift k r s C P G F g x) ≤ B/(a-s)*R := by
  let m := fun x => G (rad k r x) / (A k x - s)
  have ha (x : ℝ) (hx : x ∈ S) := (h.low _ (hp x hx)).trans (rad_le hr k x)
  have hl (x : ℝ) (hx : x ∈ S) := hsa.trans_le (ha x hx)
  have hma {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (he : A k x ≤ A k y) :
      m y ≤ m x :=
    div_le_div₀ (h.price _ (hp x hx)).1 (h.anti (hp x hx) (hp y hy)
      (div_le_div_of_nonneg_right he (zero_le_one.trans hr)))
      (sub_pos.mpr (hl x hx)) (sub_le_sub_right he _)
  have hmo : MonotoneOn m S ∨ AntitoneOn m S :=
    hm.symm.imp (fun e _ hx _ hy hxy => hma hy hx (e hx hy hxy))
      (fun e _ hx _ hy hxy => hma hx hy (e hx hy hxy))
  have hmm : Measurable m :=
    (h.meas.comp (rad_cont k r).measurable).div ((cont_A k).measurable.sub measurable_const)
  have hmb (x : ℝ) (hx : x ∈ S) : m x ∈ Icc 0 (B/(a-s)) :=
    ⟨div_nonneg (h.price _ (hp x hx)).1 (sub_nonneg.mpr (hl x hx).le),
      div_le_div₀ h.cap (h.price _ (hp x hx)).2 (sub_pos.mpr hsa)
        (sub_le_sub_right (ha x hx) _)⟩
  have hi := discrepancy_int hw hg hf k C
  have hd := layers hw hi hmm hmo (div_nonneg h.cap (sub_nonneg.mpr hsa.le)) hmb
    (fun T hT hT' => pull hT' (hg.sub hT) hsa (fun x hx => ha x (hT hx)) ht hf hb hc)
  have hm' : ∀ᵐ x ∂volume.restrict S, ‖m x‖ ≤ B/(a-s) := by
    filter_upwards [ae_restrict_mem hw.op.measurableSet] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hmb x hx).1]
    exact (hmb x hx).2
  apply le_trans _ hd
  apply setIntegral_mono_on (h.drift_int hs hsa hw hg hf k r C)
    (Integrable.bdd_mul hi hmm.aestronglyMeasurable hm') hw.op.measurableSet
  intro x hx
  unfold drift send toll
  dsimp
  rw [indicator_of_mem (hp x hx),indicator_of_mem (hp x hx)]
  exact scaled_error hs (hsa.trans_le (h.low _ (hp x hx))) (rad_le hr _ _)
    (h.price _ (hp x hx)).1 hc

theorem branch (h : Ticket P a B G) (hs : 0 ≤ s) (hsa : s < a)
    (hr : 1 ≤ r) (hw : Window S) (hg : Graph s S g)
    (hm : MonotoneOn (A k) S ∨ AntitoneOn (A k) S)
    (ht : 1/(a-s) ≤ t) (hf : Pay F) (hb : Bound t F C R) (hc : 0 ≤ C) :
    (∫ x in S, drift k r s C P G F g x) ≤ B/(a-s)*R := by
  have hn : MonotoneOn (rad k r) S ∨ AntitoneOn (rad k r) S :=
    hm.imp (fun he _ hx _ hy hxy => div_le_div_of_nonneg_right (he hx hy hxy) (zero_le_one.trans hr))
      (fun he _ hx _ hy hxy => div_le_div_of_nonneg_right (he hx hy hxy) (zero_le_one.trans hr))
  obtain ⟨T,hts,hw',he⟩ := core (hw.lift h.span hn) (hw.bdd.subset inter_subset_left)
  have hst : T ⊆ S := hts.trans inter_subset_left
  let D := drift k r s C P G F g
  have hd : D = (rad k r ⁻¹' P).indicator D := by
    ext x
    by_cases hx : rad k r x ∈ P
    · rw [indicator_of_mem (show x ∈ rad k r ⁻¹' P from hx)]
    rw [indicator_of_notMem (show x ∉ rad k r ⁻¹' P from hx)]
    simp [D,drift,send,toll,hx]
  change (∫ x in S, D x) ≤ _
  rw [hd,setIntegral_indicator ((rad_cont k r).measurable h.span.measurableSet),setIntegral_congr_set he]
  exact single_branch h hs hsa hr hw' (hg.sub hst) (hm.imp (·.mono hst) (·.mono hst))
    (fun x hx => (hts hx).2) ht hf hb hc

end StandardMapModerateThreshold.Flow
