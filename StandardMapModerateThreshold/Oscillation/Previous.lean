module

public import StandardMapModerateThreshold.Oscillation.Narrow
public import StandardMapModerateThreshold.Oscillation.Variation

/-!
# A two-step exception from a single graph estimate
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Oscillation

open Expansion Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k y z s a b g p : ℝ} {h : ℕ}
variable {S : Set ℝ} {f : ℝ → ℝ}

def detector (k b : ℝ) (p : Point) := gate k (highScale k) (Iic b) p.1

theorem detector_pay (k b : ℝ) : Pay (detector k b) :=
  (gate_pay k _ measurableSet_Iic).comp measurable_fst

theorem detector_bound (hk : 10000 ≤ K k) (hb : 0 ≤ b) (hc : b ≤ 400) :
    Bound 1 (detector k b) (0.000064*b) (0.000064*b*0.502) := by
  intro T hT g _
  have hl : 1550 ≤ K k := by linarith only [hk]
  have hi := (gate_pay k (highScale k) (measurableSet_Iic (a := b))).int_on hT.vol
  have he := (fine_density hk).on_range (g := fun _ => (1:ℝ)) hl hT (cost hl hT le_rfl)
    le_rfl hc hi (integrableOn_const measure_Ioc_lt_top.ne) (fun _ _ => zero_le_one)
    (fun z _ hz => by rw [Flow.gate,indicator_of_mem (show rad k (highScale k) z ∈ Iic b from hz.2)])
    (fun z _ hp hz => by rw [Flow.gate,indicator_of_notMem (show rad k (highScale k) z ∉ Iic b from
      fun h => hz ⟨hp,h⟩)])
  rw [setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hb,smul_eq_mul,mul_one,
    Flow.span,mul_add] at he
  exact he

def inspect (k b : ℝ) := send k 1 (Ici 100) (fun _ => 1) (detector k b)

theorem big_ticket : Ticket (Ici 100) 100 1 (fun _ => 1) :=
  ⟨inferInstance,fun _ h => h,zero_le_one,measurable_const,fun _ _ _ _ _ => le_rfl,
    fun _ _ => ⟨zero_le_one,le_rfl⟩⟩

theorem inspect_pay (k b : ℝ) : Pay (inspect k b) :=
  big_ticket.pay (detector_pay _ _) k 1

theorem toll_price (k : ℝ) (hS : Window S) :
    (∫ z in S, toll k 1 (Ici 100) (fun _ => 1) 0.001 z) ≤ 1.001 * volume.real S := by
  have hi := big_ticket.fee (by norm_num : (0:ℝ) ≤ 0.001) (by norm_num) k 1
  have ht : ∀ z ∈ S, toll k 1 (Ici 100) (fun _ => 1) 0.001 z ≤ 1.001 := by
    intro z _
    rw [Flow.toll]
    by_cases h : rad k 1 z ∈ Ici 100
    · rw [indicator_of_mem h,Flow.rate,one_mul]
      exact (extra_anti (by norm_num) (by norm_num : (0.001:ℝ)<100) (mem_Ici.mp h)).trans
        (by norm_num [extra])
    rw [indicator_of_notMem h]; norm_num
  have hv := setIntegral_mono_on (hi.int_on hS.vol) (integrableOn_const hS.vol)
    hS.op.measurableSet ht
  rwa [setIntegral_const,smul_eq_mul,mul_comm] at hv

theorem inspect_cost (hk : 10000 ≤ K k) (hb : 0 ≤ b) (hc : b ≤ 400)
    (hw : Window S) (hg : Graph 0.001 S f) :
    (∫ y in S, inspect k b (y,f y)) ≤ 0.000064*b * (1.022 * volume.real S + 0.011) := by
  have hl : 1550 ≤ K k := by linarith only [hk]
  apply (send_le big_ticket (by norm_num) (by norm_num) le_rfl hw hg
    (cost hl hw le_rfl) (by norm_num) (detector_pay _ _) (detector_bound hk hb hc)
    (by positivity) (by positivity)).trans
  apply (add_le_add_left (mul_le_mul_of_nonneg_left (toll_price k hw) (by positivity :
    0 ≤ 0.000064*b)) _).trans
  rw [Flow.span]
  linarith only [hb,mul_nonneg hb (measureReal_nonneg (μ := volume) (s := S))]

end StandardMapModerateThreshold.Oscillation

/-!
## The preceding coordinate as a function of the current phase
-/

namespace StandardMapModerateThreshold.Oscillation

open Expansion Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z s t a b B g w : ℝ} {h : ℕ} {u : Arm k B}

def previousGraph (u : Arm k B) (s t : ℝ) :=
  u.previous ∘ Function.invFunOn u.phase (Ioo s t)

theorem previous_cont (u : Arm k B) : Continuous u.previous :=
  continuous_iff_continuousAt.mpr fun z => (u.previous_deriv z).hasDerivAt.continuousAt

theorem graph_previous (H : Curve u.phase u.rate s t)
    (hx : Centered k x) (h : Ioo s t ⊆ patch k x) :
    Graph 0.001 (Ioo (u.phase s) (u.phase t)) (previousGraph u s t) := by
  rw [← H.starts]
  let g := Function.invFunOn u.phase (Ioo s t)
  have hd (z : ℝ) : HasStrictDerivAt u.phase (deriv u.phase z) z := by
    rw [(u.phase_deriv z).hasDerivAt.deriv]
    exact u.phase_deriv _
  have hj := H.rise.injOn.mono Ioo_subset_Icc_self
  have hi := inverse_graph (window_Ioo s t) (fun z _ => hd z) hj
    (mul_pos (by norm_num : (0:ℝ) < 0.65) u.posρ) (by
      intro z hz
      rw [(u.phase_deriv z).hasDerivAt.deriv]
      exact (u.speed_range (hx.bound (h hz))).1.trans (le_abs_self _))
  have hf : LeftInvOn g u.phase (Ioo s t) := hj.leftInvOn_invFunOn
  have he (z : ℝ) (hz : z ∈ Ioo s t) : HasStrictDerivAt (previousGraph u s t)
      (u.prevRate z * deriv g (u.phase z)) (u.phase z) := by
    have hv : HasStrictDerivAt u.previous (u.prevRate z) (g (u.phase z)) := by
      rw [hf hz]; exact u.previous_deriv z
    exact hv.comp _ (hi.diff _ (mem_image_of_mem _ hz))
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [(he _ hz).hasDerivAt.deriv]
    exact he _ hz
  · rintro _ ⟨z,hz,rfl⟩
    rw [(he z hz).hasDerivAt.deriv,abs_mul]
    have hn := (hi.diff _ (mem_image_of_mem _ hz)).comp z (u.phase_deriv z)
    have heq : g ∘ u.phase =ᶠ[𝓝 z] id :=
      (isOpen_Ioo.eventually_mem hz).mono fun w hw => hf hw
    have hs : HasStrictDerivAt id (deriv g (u.phase z)*u.rate z) z := hn.congr_of_eventuallyEq heq
    have hm := congrArg abs (hs.hasDerivAt.unique (hasDerivAt_id z))
    rw [abs_mul,abs_one,mul_comm,abs_of_pos (u.rate_pos (hx.bound (h hz)))] at hm
    apply (mul_le_mul_of_nonneg_right (u.vs_previous (hx.bound (h hz))) (abs_nonneg _)).trans
    rw [mul_assoc,hm,mul_one]
  apply (isCompact_Icc.image (previous_cont u)).isBounded.subset
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨z,Ioo_subset_Icc_self hz,congrArg u.previous (hf hz).symm⟩

def exceptional (u : Arm k B) (b : ℝ) := {z |
  100 ≤ |potential k (u.phase z)| ∧ |u.future z| ≤ b}

theorem exceptional_meas (u : Arm k B) (b : ℝ) : MeasurableSet (exceptional u b) := by
  have hc : Continuous u.phase := phase_cont u
  have hd : Continuous u.previous := previous_cont u
  change MeasurableSet ({z | 100 ≤ |potential k (u.phase z)|} ∩ {z | |u.future z| ≤ b})
  apply MeasurableSet.inter
  · apply measurableSet_le measurable_const
    unfold potential; fun_prop
  apply measurableSet_le _ measurable_const
  unfold Arm.future potential phi; fun_prop

theorem inspect_hit (hz : z ∈ exceptional u b) :
    1 ≤ inspect k b (u.phase z,u.previous z) := by
  have h₁ : rad k 1 (u.phase z) ∈ Ici 100 := by
    rw [rad,div_one,Large.A,Large.V_eq]
    exact hz.1
  have h₂ : rad k (highScale k) (phi k (u.phase z) - u.previous z) ∈ Iic b := by
    rw [rad,Large.A,Large.V_eq]
    exact (div_le_self (abs_nonneg _) (scale_high u.hi)).trans hz.2
  unfold inspect send detector Flow.gate
  dsimp only
  rw [indicator_of_mem h₁,indicator_of_mem h₂,one_mul]

theorem exceptional_cost (H : Curve u.phase u.rate s t) (hx : Centered k x)
    (h : Ioo s t ⊆ patch k x) (hb : 0 ≤ b) (hc : b ≤ 400)
    (ha : ∀ z ∈ Ioo s t, a ≤ u.rate z) :
    a*len (exceptional u b) s t ≤ 0.000064*b * (1.022*(u.phase t-u.phase s)+0.011) := by
  classical
  let T := Ioo (u.phase s) (u.phase t)
  have hg := graph_previous H hx h
  let g := T.piecewise (previousGraph u s t) (fun _ => (0:ℝ))
  have hm : Measurable g :=
    hg.cont.measurable_piecewise continuousOn_const measurableSet_Ioo
  have hf : Pay (fun y => inspect k b (y,g y)) :=
    (inspect_pay k b).comp (measurable_id'.prodMk hm)
  have hh (z : ℝ) (hz : z ∈ Ioo s t) : g (u.phase z) = u.previous z := by
    have hw : u.phase z ∈ T := by unfold T; rw [← H.starts]; exact mem_image_of_mem _ hz
    rw [show g (u.phase z) = previousGraph u s t (u.phase z) from piecewise_eq_of_mem _ _ _ hw,
      previousGraph,Function.comp_apply,(H.rise.injOn.mono Ioo_subset_Icc_self).leftInvOn_invFunOn hz]
  apply (H.transfers hf (exceptional_meas u b) (fun z hz _ => ha z hz) (by
    intro z hz hn
    rw [hh z hz]
    exact inspect_hit hn)).trans
  have hp := inspect_cost u.hi hb hc (window_Ioo _ _) hg
  rw [volume_real_Ioo,max_eq_left (sub_nonneg.mpr H.ends)] at hp
  apply le_trans _ hp
  apply le_of_eq
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  exact congrArg (fun w => inspect k b (z,w)) (piecewise_eq_of_mem _ _ _ (show z ∈ T from hz))

end StandardMapModerateThreshold.Oscillation
