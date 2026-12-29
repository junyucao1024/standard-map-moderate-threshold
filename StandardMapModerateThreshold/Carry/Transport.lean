module

public import StandardMapModerateThreshold.Zoom.Early

/-!
# A derivative bound that persists under change of phase
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Carry

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large Flow
open scoped Topology ENNReal

variable {S T : Set ℝ} {g : ℝ → ℝ} {k x y t s a : ℝ} {hk : 1550 ≤ K k}

structure Bend (k s : ℝ) (S : Set ℝ) (g : ℝ → ℝ) : Prop extends Graph s S g where
  var : ∀ x ∈ S, ∀ y ∈ S, |deriv g x - deriv g y| ≤ 0.2 * K k * |x-y|

theorem Bend.sub (h : Bend k s S g) (ht : T ⊆ S) : Bend k s T g :=
  ⟨h.toGraph.sub ht, fun _ hx _ hy => h.var _ (ht hx) _ (ht hy)⟩

theorem Bend.mono (h : Bend k s S g) (hs : s ≤ t) : Bend k t S g :=
  ⟨h.toGraph.mono hs,h.var⟩

theorem growth {f : ℝ → ℝ} (hw : Window S)
    (hd : ∀ x ∈ S, HasDerivAt f (deriv f x) x)
    (hs : ∀ x ∈ S, t ≤ |deriv f x|) (hx : x ∈ S) (hy : y ∈ S) :
    t * |x-y| ≤ |f x - f y| := by
  have hh (x y) (hx : x ∈ S) (hy : y ∈ S) (he : x < y) : t * |y-x| ≤ |f y - f x| := by
    obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope f (deriv f) he
      (fun _ hu => (hd _ (hw.conn.out hx hy hu)).continuousAt.continuousWithinAt)
      (fun _ hu => hd _ (hw.conn.out hx hy (Ioo_subset_Icc_self hu)))
    have ht := hs z (hw.conn.out hx hy (Ioo_subset_Icc_self hz))
    rw [hz',abs_div,le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he.ne'))] at ht
    exact ht
  rcases lt_trichotomy x y with h|rfl|h
  · rw [abs_sub_comm,abs_sub_comm (f x)]
    exact hh _ _ hx hy h
  · simp
  exact hh _ _ hy hx h

def speed (k : ℝ) (g : ℝ → ℝ) (x : ℝ) := V k x - deriv g x

theorem d_step (h : Graph s S g) (hx : x ∈ S) (k : ℝ) :
    deriv (advance k g) x = speed k g x :=
  (h.step k x hx).hasDerivAt.deriv

theorem speed_bound (h : Graph s S g) (hx : x ∈ S) (k : ℝ) :
    A k x - s ≤ |speed k g x| ∧ |speed k g x| ≤ A k x + s :=
  ⟨(sub_le_sub_left (h.slope _ hx) _).trans (abs_sub_abs_le_abs_sub _ _),
    (abs_sub _ _).trans (add_le_add le_rfl (h.slope _ hx))⟩

theorem Bend.var_step (h : Bend k s S g) (hk : 1550 ≤ K k)
    (hx : x ∈ S) (hy : y ∈ S) :
    |speed k g x-speed k g y| ≤ 7*K k*|x-y| := by
  have hh : |potential k x-potential k y| ≤ 6.284*M k*|x-y| :=
    (potential_lipschitz k y x (kick_pos hk).le).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [pi_lt_d4] : 2*π ≤ 6.284)
        (by change 0 ≤ M k; rw [M_eq]; linarith only [hk])) (abs_nonneg _))
  have ht : 6.284*M k ≤ 6.8*K k := by rw [M_eq]; linarith only [hk]
  rw [speed,speed,sub_sub_sub_comm]
  have hu : |V k x-V k y| ≤ 6.8*K k*|x-y| :=
    hh.trans (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
  exact (abs_sub _ _).trans ((add_le_add hu (h.var _ hx _ hy)).trans_eq (by ring))

private theorem inverse_difference {x y u v d z : ℝ} (hx : u*x = 1) (hy : v*y = 1)
    (hu : 5 ≤ |x|) (hv : 5 ≤ |y|) (he : |x-y| ≤ 7*z*d) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (ht : 5*d ≤ t) :
    |u-v| ≤ 0.2*z*t := by
  have hh : (u-v)*(x*y) = y-x := by linear_combination y*hx - x*hy
  have hw := congrArg abs hh
  rw [abs_mul,abs_mul,abs_sub_comm y] at hw
  have hl := mul_le_mul_of_nonneg_left
    (mul_le_mul hu hv (by norm_num) (abs_nonneg _)) (abs_nonneg (u-v))
  linarith only [hl,hw,he,mul_le_mul_of_nonneg_left ht hz,mul_nonneg hz hd]

theorem Bend.forward (h : Bend k s S g) (hk : 1550 ≤ K k) (hw : Window S)
    (ha : 5 ≤ a-s) (hu : ∀ x ∈ S, a ≤ A k x) :
    let f := advance k g
    Window (f '' S) ∧ InjOn f S ∧ Bend k (1/(a-s)) (f '' S) (Function.invFunOn f S) := by
  obtain ⟨ht,hi,hj⟩ := h.toGraph.forward hw (by linarith only [ha] : s < a) hu
  let f := advance k g
  let j := Function.invFunOn f S
  have he (x) (hx : x ∈ S) : deriv j (f x)*speed k g x = 1 := by
    have hd := (hj.diff _ (mem_image_of_mem _ hx)).comp x (h.step k x hx)
    have hm : j ∘ f =ᶠ[𝓝 x] id := (hw.op.eventually_mem hx).mono fun _ hu =>
      hi.leftInvOn_invFunOn hu
    exact (hd.congr_of_eventuallyEq hm).hasDerivAt.unique (hasDerivAt_id x)
  have hl (x) (hx : x ∈ S) : 5 ≤ |speed k g x| :=
    ha.trans ((sub_le_sub_right (hu _ hx) _).trans (speed_bound h.toGraph hx k).1)
  refine ⟨ht,hi,hj,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  refine inverse_difference (he x hx) (he y hy) (hl x hx) (hl y hy)
    (h.var_step hk hx hy) (abs_nonneg _) (by linarith only [hk]) ?_
  apply growth hw _ _ hx hy
  · intro x hx
    rw [d_step h.toGraph hx]
    exact (h.step k _ hx).hasDerivAt
  intro x hx
  rw [d_step h.toGraph hx]
  exact hl x hx

end StandardMapModerateThreshold.Carry

/-!
## A monotone lower bound for the derivative along each accepted branch
-/

namespace StandardMapModerateThreshold.Carry

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large Flow
open scoped Topology ENNReal

variable {S T : Set ℝ} {g : ℝ → ℝ} {k x y s : ℝ} {hk : 1550 ≤ K k}

def minor (k s : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  min |speed k g x| (max (0.5 * K k) (A k x) - s)

theorem minor_meas (k s : ℝ) (g : ℝ → ℝ) : Measurable (minor k s g) :=
  ((cont_V k).measurable.sub (measurable_deriv g)).abs.min
    ((measurable_const.max (cont_A k).measurable).sub measurable_const)

theorem minor_low (hg : Graph s S g) (hx : x ∈ S) (k : ℝ) :
    A k x - s ≤ minor k s g x :=
  le_min (speed_bound hg hx k).1 (sub_le_sub_right (le_max_right _ _) _)

theorem minor_high {κ : ℝ} (hg : Graph s S g) (hκ : 1 ≤ κ)
    (hs : s+s ≤ (κ-1)*(0.5*K k-s)) (hx : x ∈ S) :
    |speed k g x| ≤ κ * minor k s g x := by
  unfold minor
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans hκ)]
  apply le_min (le_mul_of_one_le_left (abs_nonneg _) hκ)
  have hu := mul_le_mul_of_nonneg_left
    (le_max_left (0.5*K k) (A k x)) (sub_nonneg.mpr hκ)
  linarith only [(speed_bound hg hx k).2,hs,hu,le_max_right (0.5*K k) (A k x)]

theorem minor_le (k s : ℝ) (g : ℝ → ℝ) (x : ℝ) : minor k s g x ≤ |speed k g x| :=
  min_le_left _ _

theorem slope_low (hk : 1550 ≤ K k) (h : A k x < 0.5*K k) :
    0.2*K k ≤ |phiSecond k x| := by
  have hl := volume_price (by linarith only [hk] : 1550 ≤ K k) x
  linarith only [h,hk,hl]

theorem pos_or_neg (hw : Window S) (ha : ∀ x ∈ S, 0 < A k x) :
    (∀ x ∈ S, 0 ≤ V k x) ∨ (∀ x ∈ S, V k x ≤ 0) := by
  by_contra! h
  obtain ⟨⟨x,hx,hl⟩,y,hy,hr⟩ := h
  obtain ⟨z,hz,hz'⟩ := hw.conn.isPreconnected.intermediate_value hx hy (cont_V k).continuousOn
    (show (0:ℝ) ∈ Icc (V k x) (V k y) from ⟨hl.le,hr.le⟩)
  exact (abs_pos.mp (ha z hz)) hz'

theorem Bend.speed_mono (hg : Bend k s S g) (hk : 1550 ≤ K k) (hw : Window S)
    (ha : ∀ x ∈ S, s < A k x) (hb : ∀ x ∈ S, A k x < 0.5*K k)
    (hx : x ∈ S) (hy : y ∈ S) (he : A k x ≤ A k y) :
    |speed k g x| ≤ |speed k g y| := by
  have hd : ∀ x ∈ S, 0 < A k x := fun x h => ((abs_nonneg _).trans (hg.slope _ h)).trans_lt (ha x h)
  have hu := growth (f := V k) hw (fun x _ => (hasDerivAt_potential k x).differentiableAt.hasDerivAt)
    (fun x h => by rw [show deriv (V k) x = _ from (hasDerivAt_potential k x).deriv]
                   exact slope_low hk (hb x h)) hx hy
  have hv := (hg.var _ hx _ hy).trans hu
  have hl := (abs_le.mp (hg.slope _ hx))
  have hr := (abs_le.mp (hg.slope _ hy))
  have hh := ha _ hx
  have hh' := ha _ hy
  unfold A at he hh hh'
  unfold speed
  rcases pos_or_neg hw hd with h|h
  · rw [abs_of_nonneg (h _ hx),abs_of_nonneg (h _ hy)] at he
    rw [abs_of_nonneg (h _ hx)] at hh
    rw [abs_of_nonneg (h _ hy)] at hh'
    rw [abs_of_nonpos (sub_nonpos.mpr he)] at hv
    rw [abs_of_nonneg (sub_nonneg.mpr (hl.2.trans hh.le)),abs_of_nonneg (sub_nonneg.mpr (hr.2.trans hh'.le))]
    linarith only [(abs_le.mp hv).1]
  rw [abs_of_nonpos (h _ hx),abs_of_nonpos (h _ hy)] at he
  rw [abs_of_nonpos (h _ hx)] at hh
  rw [abs_of_nonpos (h _ hy)] at hh'
  rw [abs_of_nonneg (sub_nonneg.mpr (neg_le_neg_iff.mp he))] at hv
  rw [abs_of_nonpos (by linarith only [hl.1,hh] : V k x - deriv g x ≤ 0),
    abs_of_nonpos (by linarith only [hr.1,hh'] : V k y - deriv g y ≤ 0)]
  linarith only [(abs_le.mp hv).2]

theorem Bend.minor_mono (hg : Bend k s S g) (hk : 1550 ≤ K k) (hw : Window S)
    (ha : ∀ x ∈ S, s < A k x) (hm : MonotoneOn (A k) S ∨ AntitoneOn (A k) S)
    (hx : x ∈ S) (hy : y ∈ S) (he : A k x ≤ A k y) :
    minor k s g x ≤ minor k s g y := by
  by_cases hh : A k y < 0.5*K k
  · let T := S ∩ A k ⁻¹' Iio (0.5 * K k)
    have ht : Window T := ⟨hw.op.inter (isOpen_Iio.preimage (cont_A _)),hw.lift (by infer_instance) hm,
      hw.bdd.subset inter_subset_left⟩
    have hu := (hg.sub inter_subset_left).speed_mono hk ht (fun _ hz => ha _ hz.1)
      (fun _ hz => hz.2) ⟨hx,he.trans_lt hh⟩ ⟨hy,hh⟩ he
    exact min_le_min hu (sub_le_sub_right (max_le_max_left _ he) _)
  have hf := le_of_not_gt hh
  have hh' : minor k s g x ≤ A k y-s := (min_le_right _ _).trans (sub_le_sub_right (max_le hf he) _)
  exact hh'.trans (minor_low hg.toGraph hy _)

end StandardMapModerateThreshold.Carry

/-!
## Integrating over intervals of every accepted phase
-/

namespace StandardMapModerateThreshold.Carry

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large Flow
open scoped Topology ENNReal

variable {S T : Set ℝ} {g : ℝ → ℝ} {k x y t s a b r C R : ℝ} {F : Point → ℝ} {hk : 1550 ≤ K k}

def Bound (k s : ℝ) (F : Point → ℝ) (C R : ℝ) :=
  ∀ S, Window S → ∀ g, Bend k s S g → (∫ x in S, F (x,g x)) ≤ C * volume.real S + R

structure Trace (k s : ℝ) (F : Point → ℝ) (C R : ℝ) : Prop where
  pay : Pay F
  bound : Bound k s F C R
  mass : 0 ≤ C
  rest : 0 ≤ R

theorem Trace.mono {s' C' R' : ℝ} (h : Trace k s F C R) (hs : s' ≤ s)
    (hc : C ≤ C') (hr : R ≤ R') : Trace k s' F C' R' :=
  ⟨h.pay,fun _ hw _ hg => (h.bound _ hw _ (hg.mono hs)).trans
    (add_le_add (mul_le_mul_of_nonneg_right hc measureReal_nonneg) hr),
    h.mass.trans hc,h.rest.trans hr⟩

theorem trace_of_bound (k : ℝ) (h : Zoom.Trace s F C R) : Trace k s F C R :=
  ⟨h.pay,fun _ hw _ hg => h.bound _ hw _ hg.toGraph,h.mass,h.rest⟩

def delta (k C : ℝ) (F : Point → ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  |speed k g x| * (F (advance k g x,x) - C)

theorem Trace.transport (hf : Trace k t F C R) (hk : 1550 ≤ K k)
    (hw : Window S) (hg : Bend k s S g) (ha : 5 ≤ a-s) (hu : ∀ x ∈ S, a ≤ A k x)
    (ht : 1/(a-s) ≤ t) :
    IntegrableOn (delta k C F g) S ∧ (∫ x in S, delta k C F g x) ≤ R := by
  let f := advance k g
  let j := Function.invFunOn f S
  obtain ⟨hy,hin,hj⟩ := hg.forward hk hw ha hu
  have hd (x) (hx : x ∈ S) : HasDerivWithinAt f (speed k g x) S x :=
    (hg.step k x hx).hasDerivAt.hasDerivWithinAt
  let r := fun z => F (z,j z) - C
  have hi := graph_int hy hj.toGraph hf.pay
  have hir : IntegrableOn r (f '' S) := Integrable.sub hi (integrableOn_const hy.vol)
  have hl : (∫ z in f '' S, r z) ≤ R := by
    unfold r
    rw [integral_sub hi (integrableOn_const hy.vol),setIntegral_const,smul_eq_mul,mul_comm]
    exact sub_le_iff_le_add'.mpr (hf.bound _ hy _ (hj.mono ht))
  rw [integral_image_eq_integral_abs_deriv_smul hw.op.measurableSet hd hin] at hl
  have he : EqOn (fun x => |speed k g x| • r (f x)) (delta k C F g) S := by
    intro x hx
    simp only [r,show j (f x) = x from hin.leftInvOn_invFunOn hx,smul_eq_mul]; rfl
  exact ⟨((integrableOn_image_iff_integrableOn_abs_deriv_smul hw.op.measurableSet hd hin r).mp
    hir).congr_fun he hw.op.measurableSet, (setIntegral_congr_fun hw.op.measurableSet he).symm.le.trans hl⟩

variable {κ : ℝ}

private theorem price {m z u : ℝ} (hm : 0 < m) (hz : m ≤ z) (hz' : z ≤ κ*m)
    (hu : 0 ≤ u) (hc : 0 ≤ C) : u - κ*C ≤ 1/m * (z*(u-C)) := by
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ hm]
  linarith only [mul_le_mul_of_nonneg_right hz hu,mul_le_mul_of_nonneg_right hz' hc]

theorem Trace.branch (hf : Trace k t F C R) (hk : 1550 ≤ K k)
    (hw : Window S) (hg : Bend k s S g) (ha : 5 ≤ a-s) (hu : ∀ x ∈ S, a ≤ A k x)
    (ht : 1/(a-s) ≤ t) (hκ : 1 ≤ κ) (hs : s+s ≤ (κ-1)*(0.5*K k-s)) (hm : MonotoneOn (A k) S ∨ AntitoneOn (A k) S) :
    (∫ x in S, (F (advance k g x,x) - κ*C)) ≤ 1/(a-s)*R := by
  let w := fun x => 1 / minor k s g x
  have hx (x) (h : x ∈ S) : a-s ≤ minor k s g x :=
    (sub_le_sub_right (hu _ h) _).trans (minor_low hg.toGraph h _)
  have hp : 0 < a-s := by linarith only [ha]
  have hl (x) (h : x ∈ S) := hp.trans_le (hx x h)
  have hw' (x) (h : x ∈ S) : w x ∈ Icc 0 (1/(a-s)) :=
    ⟨div_nonneg zero_le_one (hl _ h).le,one_div_le_one_div_of_le hp (hx x h)⟩
  have hw'' : Measurable w := measurable_const.div (minor_meas _ _ _)
  have hmo {x y} (h : x ∈ S) (h' : y ∈ S) (he : A k x ≤ A k y) : w y ≤ w x :=
    one_div_le_one_div_of_le (hl _ h) (hg.minor_mono hk hw (fun _ hz =>
      (sub_pos.mp hp).trans_le (hu _ hz)) hm h h' he)
  have hmon : MonotoneOn w S ∨ AntitoneOn w S :=
    hm.symm.imp (fun h _ h₁ _ h₂ h' => hmo h₂ h₁ (h h₁ h₂ h'))
      (fun h _ h₁ _ h₂ h' => hmo h₁ h₂ (h h₁ h₂ h'))
  have hi := (hf.transport hk hw hg ha hu ht).1
  have he := layers hw hi hw'' hmon (by positivity) hw' fun _ h hT =>
    (hf.transport hk hT (hg.sub h) ha (fun _ hz => hu _ (h hz)) ht).2
  have hb : ∀ᵐ x ∂volume.restrict S, ‖w x‖ ≤ 1/(a-s) := by
    filter_upwards [ae_restrict_mem hw.op.measurableSet] with x h
    rw [Real.norm_eq_abs,abs_of_nonneg (hw' x h).1]
    exact (hw' x h).2
  apply le_trans _ he
  apply setIntegral_mono_on (Integrable.sub (advance_int hw hg.toGraph k hf.pay)
    (integrableOn_const hw.vol)) (Integrable.bdd_mul hi hw''.aestronglyMeasurable hb) hw.op.measurableSet
  intro x h
  exact price (hl x h) (minor_le k s g x) (minor_high hg.toGraph hκ hs h) (hf.pay.nn _) hf.mass

theorem Trace.pass_quarter (hf : Trace k t F C R) (hk : 10000 ≤ K k)
    (hw : Window S) (hg : Bend k s S g) (ha : 5 ≤ a-s)
    (ht : 1/(a-s) ≤ t) (hs : s ≤ 0.25) (hm : MonotoneOn (A k) S ∨ AntitoneOn (A k) S)
    (hq : a ≤ r*highScale k) :
    (∫ x in S, (Zoom.pass k r F (x,g x) - 1.00011*C)) ≤ 1/(a-s)*R := by
  have hr := zero_lt_one.trans_le (scale_high hk)
  have hn : MonotoneOn (rad k (highScale k)) S ∨ AntitoneOn (rad k (highScale k)) S :=
    hm.imp (fun he _ hx _ hy hxy => div_le_div_of_nonneg_right (he hx hy hxy) hr.le)
      (fun he _ hx _ hy hxy => div_le_div_of_nonneg_right (he hx hy hxy) hr.le)
  let U := rad k (highScale k) ⁻¹' Ioi r
  obtain ⟨T,hts,hw',he⟩ := core (hw.lift (inferInstance : (Ioi r).OrdConnected) hn)
    (hw.bdd.subset inter_subset_left)
  have hst : T ⊆ S := hts.trans inter_subset_left
  have hu (x) (hx : x ∈ T) : a ≤ A k x := hq.trans ((lt_div_iff₀ hr).mp (hts hx).2).le
  let f := fun x => F (advance k g x,x) - 1.00011*C
  have hi : IntegrableOn f S := Integrable.sub (advance_int hw hg.toGraph k hf.pay) (integrableOn_const hw.vol)
  have hU : MeasurableSet U := (rad_cont k (highScale k)).measurable measurableSet_Ioi
  apply le_trans (b := ∫ x in S, U.indicator f x)
  · refine setIntegral_mono_on (Integrable.sub (graph_int hw hg.toGraph (Zoom.pass_pay hf.pay k r))
      (integrableOn_const hw.vol)) (Integrable.indicator hi hU) hw.op.measurableSet fun x _ => ?_
    rw [Zoom.pass_eq]
    split
    next h => rw [indicator_of_mem (show x ∈ U from h)]; exact le_rfl
    next h =>
      rw [indicator_of_notMem (show x ∉ U from h)]
      exact sub_nonpos.mpr (mul_nonneg (by norm_num) hf.mass)
  rw [setIntegral_indicator hU,setIntegral_congr_set he]
  exact hf.branch (by linarith only [hk]) hw' (hg.sub hst) ha hu ht (by norm_num)
    (by linarith only [hk,hs]) (hm.imp (·.mono hst) (·.mono hst))

theorem Trace.pass (hf : Trace k t F C R) (hk : 10000 ≤ K k)
    (ha : 5 ≤ a-s) (ht : 1/(a-s) ≤ t) (hs : s ≤ 0.25) (hq : a ≤ r*highScale k) :
    Trace k s (Zoom.pass k r F) (1.00011*C+4*(1/(a-s)*R)) (0.502*(4*(1/(a-s)*R))) := by
  have hp := Zoom.pass_pay hf.pay k r
  have hl : 0 ≤ 1/(a-s)*R := mul_nonneg (div_nonneg zero_le_one (by linarith only [ha])) hf.rest
  have hc := hf.mass
  refine ⟨hp,?_,by positivity,by positivity⟩
  intro S hw g hg
  have hi := graph_int hw hg.toGraph hp
  have h := cost (by linarith only [hk] : 1550 ≤ K k) hw le_rfl
    (fun x => Zoom.pass k r F (x,g x)-1.00011*C) hl
    (Integrable.sub hi (integrableOn_const hw.vol))
    (fun T hT hw' hm => hf.pass_quarter hk hw' (hg.sub hT) ha ht hs hm hq)
  rw [integral_sub hi (integrableOn_const hw.vol),setIntegral_const,smul_eq_mul,span] at h
  linarith only [h]

end StandardMapModerateThreshold.Carry
