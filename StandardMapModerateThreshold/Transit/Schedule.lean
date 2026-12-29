module

public import StandardMapModerateThreshold.Slope.Integral
public import StandardMapModerateThreshold.Carry.Transport

/-!
# Curvature control on each arm of a two-sided sample
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Transit

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z t u a b r s C R : ℝ} {i j : ℕ} {hk : 1550 ≤ K k}
variable {P : Set ℝ} {F : Point → ℝ}

open Zoom (speedAt speedAt_pos coeff qn state graph dx size size_nn derivs phase prevPhase diff
  state_cont vel_cont)

open Decay (slice speed old)
open Motion Glide Lens Slope
open Carry (Trace Bend)
open Relay (unit)
open scoped Classical

structure Sample (hk : 1550 ≤ K k) (x t a b : ℝ) (i j : ℕ) : Prop where
  seed : Seed hk (slice t x) i j
  loc : t ∈ Icc a b
  upper : speedAt k x t j*(b-a) ≤ 0.00036
  lower : 0.00035 ≤ M k*(speedAt k x t j*(b-a))

variable (h : Sample hk x t a b i j)

include h in
theorem Sample.patch : Patch hk x t a b j :=
  ⟨h.seed.positive,weak h.seed.record,h.loc,h.upper.trans
    (le_trans (by norm_num : (0.00036:ℝ) ≤ 0.01025)
      (aperture_bounds ((tr hk x t).le_quota j) ((tr hk x t).quota_le j)).1)⟩

include h in
theorem Sample.select (hy : y ∈ Icc a b) : Selected hk (slice y x) i j :=
  stable h.seed ((h.patch.dist hy).trans h.upper)

include h in
theorem Sample.speeds (hy : y ∈ Icc a b) :
    0.983 * speedAt k x t j ≤ |Decay.speed (coeff k x y) j| ∧
      speedAt k x y j ≤ 1.017 * speedAt k x t j :=
  speed_last h.patch.record h.seed.positive ((h.patch.dist hy).trans h.upper)

include h in
theorem Sample.ratio (hy : y ∈ Ioo a b) :
    deriv (Zoom.graph k x a b j) (phase k x j y) * Decay.speed (coeff k x y) j =
      old (coeff k x y) j := by
  have hd := (h.patch.graph.diff _ (mem_image_of_mem _ hy)).comp y (derivs k x y j).1
  have he : Zoom.graph k x a b j ∘ phase k x j =ᶠ[𝓝 y] prevPhase k x j := by
    filter_upwards [isOpen_Ioo.eventually_mem hy] with z hz
    simp only [Zoom.graph,Function.comp_apply,h.patch.injective.leftInvOn_invFunOn hz]
  exact (hd.congr_of_eventuallyEq he).hasDerivAt.unique (derivs k x y j).2.hasDerivAt

private theorem bend_ratio {v w u d p q l H : ℝ}
    (hp : p*v = u) (hq : q*w = d) (hs : |p| ≤ 0.17)
    (hw : |w| = H) (hH : 0 < H)
    (hv : |v-w| ≤ 46*(H*l)) (hu : |u-d| ≤ 46*(H*l)) (hl : 0 ≤ l) :
    |p-q| ≤ 54*l := by
  apply le_of_mul_le_mul_right _ hH
  rw [← hw,← abs_mul,show (p-q)*w = (u-d)-p*(v-w) by linear_combination hp-hq]
  apply (abs_sub _ _).trans
  rw [abs_mul,hw]
  linarith only [hu,mul_le_mul hs hv (abs_nonneg _) (by norm_num),mul_nonneg hH.le hl]

include h in
theorem Sample.bend : Bend k 0.17 (phase k x j '' Ioo a b) (Zoom.graph k x a b j) := by
  refine ⟨h.patch.graph,?_⟩
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  have hy' := Ioo_subset_Icc_self hy
  have hz' := Ioo_subset_Icc_self hz
  have hd := abs_le.mpr (show -(b-a) ≤ y-z ∧ y-z ≤ b-a by
    constructor <;> linarith only [hy'.1,hy'.2,hz'.1,hz'.2])
  have hr : (tr hk x z).Record 0.511 j := (h.select hz').1
  have hw := speed_record hr h.seed.positive
  have hl : size k x z y j ≤ 0.001 := by
    apply (mul_le_mul (h.speeds hz').2 hd (abs_nonneg _) (by have := speedAt_pos k x t j; positivity)).trans
    rw [mul_assoc]; linarith only [h.upper]
  have hv := deviates hr le_rfl (hl.trans (by norm_num))
  obtain ⟨hx,_,hu,hu'⟩ := hv
  rw [env_last,one_pow,mul_one] at hx hu hu'
  apply (bend_ratio (h.ratio hy) (h.ratio hz) (h.patch.graph.slope _ (mem_image_of_mem _ hy))
    hw (speedAt_pos _ _ _ _) hu hu' (size_nn _ _ _ _ _)).trans
  have hh := abs_sub_abs_le_abs_sub (Decay.speed (coeff k x z) j*(y-z)) (qn k x y j-qn k x z j)
  rw [abs_mul,hw,abs_sub_comm (Decay.speed _ _ * _)] at hh
  change size k x z y j - |phase k x j y-phase k x j z| ≤ |dx k x z y j| at hh
  change 54 * size k x z y j ≤ _
  change _ ≤ 23*(size k x z y j*size k x z y j) at hx
  linarith only [hh,hx,mul_le_mul_of_nonneg_left hl (size_nn k x z y j),
    mul_le_mul_of_nonneg_right hk (abs_nonneg (phase k x j y-phase k x j z)),size_nn k x z y j]

include h in
theorem Sample.endpoint (hy : y ∈ Icc a b) :
    |phase k x j y-phase k x j t| ≤ (1+23*(speedAt k x t j*(b-a)))*size k x t y j := by
  let v := speed (coeff k x t) j
  have he := (deviates h.patch.record le_rfl ((h.patch.dist hy).trans (h.upper.trans (by norm_num)))).X
  rw [env_last,one_pow,mul_one] at he
  have ht : |v*(y-t)| = size k x t y j := by
    rw [abs_mul,show |v| = _ from speed_record h.patch.record h.seed.positive]; rfl
  have hh := abs_sub_abs_le_abs_sub (qn k x y j - qn k x t j) (v*(y-t))
  rw [ht] at hh
  change |qn k x y j - qn k x t j| - _ ≤ |dx k x t y j| at hh
  change |qn k x y j - qn k x t j| ≤ _
  change _ ≤ 23*(size k x t y j*size k x t y j) at he
  linarith only [hh,he,mul_le_mul_of_nonneg_right (h.patch.dist hy) (size_nn k x t y j)]

include h in
theorem Sample.vol :
    volume.real (phase k x j '' Ioo a b) ≤
      (1+23*(speedAt k x t j*(b-a)))*(speedAt k x t j*(b-a)) := by
  apply (measureReal_mono h.patch.sub).trans
  rw [uIcc,volume_real_Icc,max_eq_left (sub_nonneg.mpr
    ((min_le_left _ _).trans (le_max_left _ _))),max_sub_min_eq_abs]
  have he : size k x t a j + size k x t b j = speedAt k x t j*(b-a) := by
    rw [size,size,← mul_add,abs_of_nonpos (sub_nonpos.mpr h.loc.1),
      abs_of_nonneg (sub_nonneg.mpr h.loc.2),show -(a-t)+(b-t) = b-a by abel]
  nth_rw 2 [← he]
  rw [mul_add,abs_sub_comm]
  refine (abs_sub_le _ (phase k x j t) _).trans (add_le_add (h.endpoint (left_mem_Icc.mpr h.patch.ab)) ?_)
  rw [abs_sub_comm]
  exact h.endpoint (right_mem_Icc.mpr h.patch.ab)

include h in
theorem Sample.price (hf : Trace k s F C R) (hs : 0.17 ≤ s) :
    (∫ y in Ioo a b, |Decay.speed (coeff k x y) j| * F (state k x y j)) ≤
      C*((1+23*(speedAt k x t j*(b-a)))*(speedAt k x t j*(b-a))) + R := by
  have hh := hf.bound _ h.patch.image _ (h.bend.mono hs)
  have hd (y) (_ : y ∈ Ioo a b) :
      HasDerivWithinAt (phase k x j) (Decay.speed (coeff k x y) j) (Ioo a b) y :=
    (derivs _ _ _ _).1.hasDerivAt.hasDerivWithinAt
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd h.patch.injective] at hh
  refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioo ?_)) (hh.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left h.vol hf.mass) _))
  intro y hy
  dsimp only
  rw [smul_eq_mul,Zoom.graph,Function.comp_apply,h.patch.injective.leftInvOn_invFunOn hy]
  rfl

def Funded (k x a b : ℝ) (j : ℕ) (P : (Point → ℝ) → Point → ℝ) (s r u : ℝ) :=
  ∀ ⦃F C R⦄, Trace k s F C R →
    (∫ y in Ico a b, P F (state k x y j)) ≤ (b-a) * (r*C+u*R)

private theorem start_bound {w I d : ℝ} (hw : 0 < w) (hd : 0 ≤ d)
    (hu : w*d ≤ 0.00036) (hl : 0.00035 ≤ M k*(w*d)) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (hi : 0.983*w*I ≤ C*((1+23*(w*d))*(w*d))+R) :
    I ≤ d * (1.0265*C + 4520000*unit k*R) := by
  change I ≤ d * (1.0265*C + 4520000*(M k/1554)*R)
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 0.983) hw)
  linarith only [hi,mul_le_mul_of_nonneg_right hl hr,hr,
    mul_le_mul_of_nonneg_left hu (show 0 ≤ C*(w*d) by positivity),
    show 0 ≤ C*(w*d) by positivity]

include h in
theorem Sample.start : Funded k x a b j id 0.2 1.0265 (4520000*unit k) := by
  intro F C R hf
  rw [setIntegral_congr_set Ioo_ae_eq_Ico.symm]
  apply start_bound (speedAt_pos k x t j) (sub_nonneg.mpr h.patch.ab)
    h.upper h.lower hf.mass hf.rest
  rw [← integral_const_mul]
  apply le_trans _ (h.price hf (by norm_num))
  apply setIntegral_mono_on _ (integrableOn_pay_mul (window_Ioo a b)
    ((window_Ioo a b).cont_int (vel_cont k x j).abs) hf.pay (state_cont k x j).continuousOn)
    measurableSet_Ioo
  · exact fun y hy => mul_le_mul_of_nonneg_right (h.speeds (Ioo_subset_Icc_self hy)).1 (hf.pay.nn _)
  exact Integrable.const_mul ((hf.pay.comp (state_cont k x j).measurable).int_on measure_Ioo_lt_top.ne) _

end StandardMapModerateThreshold.Transit

/-!
## A uniform cost per component of an arbitrary phase band
-/

namespace StandardMapModerateThreshold.Transit

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x u a C R : ℝ} {hk : 1550 ≤ K k}
variable {S T P : Set ℝ} {g : ℝ → ℝ} {F : Point → ℝ}

open Motion Glide Lens Slope
open Carry (Trace Bend)
open Relay (unit unit_pos unit_one)
open scoped Classical
open Relay (applyGate)

def loss (k : ℝ) (P : Set ℝ) (F : Point → ℝ) (C : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  applyGate k P F (x,g x) - 1.00052*C*gate k (unit k) P x

theorem in_band (hk : 1550 ≤ K k) (hw : Window S) (hg : Bend k 0.2 S g)
    (hm : MonotoneOn (Large.A k) S ∨ AntitoneOn (Large.A k) S)
    (ha : 5.79 ≤ a) (hp : Ticket P a 1 (fun _ => 1))
    (hf : Trace k 0.2 F C R) :
    (∫ x in S, loss k P F C g x) ≤ 1/(a*unit k-0.2)*R := by
  have hr := (unit_pos hk)
  have hn : MonotoneOn (rad k (unit k)) S ∨ AntitoneOn (rad k (unit k)) S :=
    hm.imp (fun he _ hx _ hy hxy => div_le_div_of_nonneg_right (he hx hy hxy) hr.le)
      (fun he _ hx _ hy hxy => div_le_div_of_nonneg_right (he hx hy hxy) hr.le)
  obtain ⟨T,hts,hw',he⟩ := core (hw.lift hp.span hn) (hw.bdd.subset inter_subset_left)
  have hst : T ⊆ S := hts.trans inter_subset_left
  have hu (x) (hx : x ∈ T) : a*unit k ≤ Large.A k x :=
    (le_div_iff₀ hr).mp (hp.low _ (hts hx).2)
  have hh : 5 ≤ a*unit k-0.2 := by
    linarith only [ha,le_mul_of_one_le_right (by linarith only [ha] : 0 ≤ a) (unit_one hk)]
  let f := fun x => F (advance k g x,x) - 1.00052*C
  have hd : loss k P F C g = (rad k (unit k) ⁻¹' P).indicator f := by
    ext x
    by_cases hx : rad k (unit k) x ∈ P
    · simp only [loss,applyGate,gate,send,indicator_of_mem hx,
        indicator_of_mem (show x ∈ rad k (unit k) ⁻¹' P from hx),one_mul,mul_one]
      rfl
    simp only [loss,applyGate,gate,send,indicator_of_notMem hx,
      indicator_of_notMem (show x ∉ rad k (unit k) ⁻¹' P from hx),zero_mul,mul_zero,sub_zero]
  rw [hd,setIntegral_indicator ((rad_cont k _).measurable hp.span.measurableSet),
    setIntegral_congr_set he]
  exact hf.branch hk hw' (hg.sub hst) hh hu
    ((div_le_iff₀ (by linarith only [hh] : 0 < a*unit k-0.2)).mpr (by linarith only [hh]))
    (by norm_num) (by linarith only [hk]) (hm.imp (·.mono hst) (·.mono hst))

theorem band (hk : 1550 ≤ K k) (hw : Window S) (hg : Bend k 0.2 S g)
    (ha : 5.79 ≤ a) (hp : Ticket P a 1 (fun _ => 1))
    (hf : Trace k 0.2 F C R) :
    (∫ x in S, applyGate k P F (x,g x)) ≤
      1.00052*C*(∫ x in S, gate k (unit k) P x) +
        4*(1/(a*unit k-0.2)*R)*Flow.span S 0.502 := by
  have hd : 0 < a*unit k-0.2 := by
    linarith only [ha,le_mul_of_one_le_right (by linarith only [ha] : 0 ≤ a) (unit_one hk)]
  have hi : IntegrableOn (fun x => applyGate k P F (x,g x)) S := graph_int hw hg.toGraph (hp.pay hf.pay k (unit k))
  have hj := (gate_pay k (unit k) hp.span.measurableSet).int_on hw.vol
  rw [← integral_const_mul,← sub_le_iff_le_add']
  rw [← integral_sub hi (hj.const_mul _)]
  exact cost hk hw le_rfl (loss k P F C g) (mul_nonneg (by positivity) hf.rest)
    (hi.sub (hj.const_mul _))
    fun T hT hw' hm => in_band hk hw' (hg.sub hT) hm ha hp hf

theorem band_rate (hk : 1550 ≤ K k) (hw : Window S) (hg : Bend k 0.2 S g)
    (ha : 5.79 ≤ a) (hp : Ticket P a 1 (fun _ => 1))
    (hf : Trace k 0.2 F C R) (hu : 0 ≤ u) (hs : 4 ≤ u*(a-0.2)) :
    (∫ x in S, applyGate k P F (x,g x)) ≤
      1.00052*C*(∫ x in S, gate k (unit k) P x) +
        u*R/unit k*Flow.span S 0.502 := by
  apply (band hk hw hg ha hp hf).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (span_nn _ (by norm_num))
  have hd : 0 < a*unit k-0.2 := by
    linarith only [ha,le_mul_of_one_le_right (by linarith only [ha] : 0 ≤ a) (unit_one hk)]
  rw [← mul_assoc,← div_mul_eq_mul_div,← mul_div_assoc,mul_one]
  apply mul_le_mul_of_nonneg_right _ hf.rest
  rw [div_le_div_iff₀ hd (unit_pos hk)]
  linarith only [mul_le_mul_of_nonneg_right hs (unit_pos hk).le,
    mul_le_mul_of_nonneg_left (unit_one hk) hu]

theorem gate_int (hw : Window S) (hg : Bend k 0.2 S g)
    (hp : Ticket P a 1 (fun _ => 1)) (hf : Pay F) :
    IntegrableOn (fun x => applyGate k P F (x,g x)) S :=
  graph_int hw hg.toGraph (hp.pay hf k _)

end StandardMapModerateThreshold.Transit

/-!
## Branching at the high gate without paying the bulk term twice
-/

namespace StandardMapModerateThreshold.Transit

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x s C R : ℝ} {hk : 1550 ≤ K k}
variable {S : Set ℝ} {g : ℝ → ℝ} {F G : Point → ℝ}

open Motion Glide Lens Slope
open Carry (Trace)
open Relay (unit unit_pos unit_one)
open scoped Classical
open Relay (applyGate shortBand fastBand ticket)
open Zoom (ticket_one)
variable {R' : ℝ}

def pair (k : ℝ) (F G : Point → ℝ) (p : Point) :=
  applyGate k shortBand F p + applyGate k fastBand G p

theorem pair_pay (k : ℝ) (hf : Pay F) (hg : Pay G) : Pay (pair k F G) :=
  ((ticket 5.79 200).pay hf k _).add ((ticket_one 200).pay hg k _)

theorem gate_volume (hw : Window S) (k : ℝ) :
    (∫ x in S, gate k (unit k) shortBand x) +
    (∫ x in S, gate k (unit k) fastBand x) ≤ volume.real S := by
  have hi := (gate_pay k (unit k) (show MeasurableSet shortBand from measurableSet_Ioc)).int_on
    (μ := volume) hw.vol
  have hj := (gate_pay k (unit k) (show MeasurableSet fastBand from measurableSet_Ioi)).int_on
    (μ := volume) hw.vol
  rw [← integral_add hi hj]
  have ht (x : ℝ) : gate k (unit k) shortBand x + gate k (unit k) fastBand x ≤ 1 := by
    unfold gate
    by_cases hh : rad k (unit k) x ∈ shortBand
    · rw [indicator_of_mem hh,indicator_of_notMem (show rad k (unit k) x ∉ fastBand
        from notMem_Ioi.mpr hh.2),add_zero]
    rw [indicator_of_notMem hh,zero_add]
    exact indicator_le_self' (fun _ _ => zero_le_one) _
  simpa only [setIntegral_const,smul_eq_mul,mul_one,Pi.add_apply] using setIntegral_mono_on (hi.add hj)
    (integrableOn_const hw.vol) hw.op.measurableSet (fun x _ => ht x)

def drift (R R' : ℝ) := 0.716*R + 0.0201*R'

theorem step (hk : 1550 ≤ K k) (hf : Trace k 0.2 F C R) (hh : Trace k 0.2 G C R') :
    Trace k 0.2 (pair k F G) (1.00052*C+drift R R') (0.502*drift R R'/unit k) := by
  have hn : 0 ≤ drift R R' := by unfold drift; linarith only [hf.rest,hh.rest]
  have hd := hf.mass
  have hu := unit_pos hk
  refine ⟨pair_pay _ hf.pay hh.pay,?_,by positivity,by positivity⟩
  intro S hw g hg
  unfold pair shortBand fastBand
  rw [integral_add (gate_int hw hg (ticket 5.79 200) hf.pay)
    (gate_int hw hg (ticket_one 200) hh.pay)]
  have hl := band_rate hk hw hg le_rfl (ticket 5.79 200) hf
    (by norm_num : (0:ℝ) ≤ 0.716) (by norm_num)
  have hr := band_rate hk hw hg (by norm_num) (ticket_one 200) hh
    (by norm_num : (0:ℝ) ≤ 0.0201) (by norm_num)
  have hm := mul_le_mul_of_nonneg_left (gate_volume hw k)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.00052) hd)
  have hs := mul_le_mul_of_nonneg_right (div_le_self hn (unit_one hk)) (measureReal_nonneg
    (μ := volume) (s := S))
  unfold Flow.span at hl hr
  unfold drift at hs ⊢
  unfold shortBand fastBand at hm
  simp only [div_eq_mul_inv] at hs hl hr ⊢
  linarith only [hl,hr,hm,hs]

end StandardMapModerateThreshold.Transit

/-!
## Checked upper bounds for the initial variable number of advances
-/

namespace StandardMapModerateThreshold.Transit

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y t a b C R J : ℝ} {i j n m : ℕ} {hk : 1550 ≤ K k}

open Zoom (state)
open Motion Glide Lens Slope
open Carry (Trace)
open Relay (unit unit_pos unit_one)
open scoped Classical

abbrev Entry := ℕ × ℕ × ℕ

def schedule : List Entry := [
  (1000000000000,0,1000000000000),
  (1000520000000,736100000000,369522200000),
  (1001040270400,1021160667200,142908303391),
  (1001560811341,1144114015975,61456017305),
  (1002081622963,1208811463654,32179459212),
  (1002602705407,1252580538411,21656527384),
  (1003124058814,1269384761029,8108746131),
  (1003645683325,1276285999535,3133061532),
  (1004167579081,1279628236513,1344641266),
  (1004689746223,1281691702543,701825793),
  (1005212184892,1283295985697,470777342),
  (1005734895229,1284314482885,176294005),
  (1006257877375,1285118015549,68115945),
  (1006781131472,1285844510559,29233288),
  (1007304657661,1286543543364,15257617),
  (1007828456083,1287232933085,10234314),
  (1008352526881,1287909928658,3832493),
  (1008876870195,1288582591596,1480787),
  (1009401486168,1289253920497,635509),
  (1009926374941,1289924993270,331689),
  (1010451536656,1290596197466,222486)]

def entry (n : ℕ) := schedule[n]?.getD (0,0,0)

def valid (U V W : Entry) :=
  let J := 7160*U.2.2 + 201*V.2.2
  V.1 ≤ U.1 ∧ V.2.1 ≤ U.2.1 ∧
  100052*U.1 ≤ 100000*W.1 ∧ 100052*U.2.1+10*J ≤ 100000*W.2.1 ∧
  502*J ≤ 10000000*W.2.2

instance (U V W : Entry) : Decidable (valid U V W) := by unfold valid; dsimp; infer_instance

theorem verified : ∀ i : Fin 20, valid (entry i) (entry (i-Relay.skip i)) (entry (i+1)) := by
  decide +kernel

def bulk (U : Entry) (C R : ℝ) :=
  (U.1:ℝ)/10^12 * C + (U.2.1:ℝ)/10^12 * R

def rest (U : Entry) (R : ℝ) := (U.2.2:ℝ)/10^12 * R

theorem sound {U V W : Entry} (h : valid U V W) (hc : 0 ≤ C) (hr : 0 ≤ R) :
    bulk V C R ≤ bulk U C R ∧
      1.00052*bulk U C R + drift (rest U R) (rest V R) ≤ bulk W C R ∧
      0.502*drift (rest U R) (rest V R) ≤ rest W R := by
  obtain ⟨hu,hv,hw,hm,hs⟩ := h
  have hw' := (Nat.cast_le (α := ℝ)).mpr hw
  have hm' := (Nat.cast_le (α := ℝ)).mpr hm
  have hs' := (Nat.cast_le (α := ℝ)).mpr hs
  push_cast at hw' hm' hs'
  unfold bulk rest drift
  refine ⟨by gcongr,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hw' hc,mul_le_mul_of_nonneg_right hm' hr]
  linarith only [mul_le_mul_of_nonneg_right hs' hr]

/-- The argument of the continuation is elapsed time. -/
def depart (k : ℝ) (f : ℕ → Point → ℝ) : ℕ → ℕ → Point → ℝ
  | 0, i => f i
  | m+1, i => pair k (depart k f m (i+1)) (depart k f (m-Relay.skip m) (i+1))

variable {f : ℕ → Point → ℝ}

theorem depart_trace (hk : 1550 ≤ K k)
    (h : ∀ i ≤ 20, Trace k 0.2 (f i) C R) (hm : i+m ≤ 20) :
    Trace k 0.2 (depart k f m i) (bulk (entry m) C R)
      (if m = 0 then R else rest (entry m) R / unit k) := by
  have hc := (h 0 (by decide)).mass
  have hr := (h 0 (by decide)).rest
  have he (d : ℕ) : (if d = 0 then R else rest (entry d) R / unit k) ≤ rest (entry d) R := by
    split
    · subst d; norm_num [entry,schedule,rest]
    exact div_le_self (by unfold rest; positivity) (unit_one hk)
  induction m using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    cases m with
    | zero =>
      have hb : bulk (entry 0) C R = C := by norm_num [bulk,entry,schedule]
      rw [hb,depart,ite_eq_left rfl]
      exact h _ (by omega)
    | succ m =>
      have ht := verified ⟨m,by omega⟩
      dsimp only at ht
      obtain ⟨hl,hu,hs⟩ := sound ht hc hr
      have hf := (ih m (by omega) (i := i+1) (by omega)).mono le_rfl le_rfl (he _)
      have hg := (ih (m-Relay.skip m) (by omega) (i := i+1) (by omega)).mono le_rfl hl (he _)
      rw [depart,ite_eq_right (Nat.succ_ne_zero _)]
      exact (step hk hf hg).mono le_rfl hu
        (div_le_div_of_nonneg_right hs (unit_pos hk).le)

theorem initial (h : Sample hk x t a b i j)
    (hf : ∀ i ≤ 20, Trace k 0.2 (f i) C R) :
    (∫ y in Ico a b, depart k f 20 0 (state k x y j)) ≤ (b-a)*(1.038*C+2.331*R) := by
  have hi := depart_trace hk hf (show 0+20 ≤ 20 from le_rfl)
  apply le_trans (h.start hi)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h.patch.ab)
  rw [ite_eq_right (by decide : ¬20 = 0),
    show entry 20 = (1010451536656,1290596197466,222486) by decide +kernel,
    mul_assoc,mul_div_cancel₀ _ (unit_pos hk).ne']
  unfold bulk rest
  norm_num
  linarith only [(hf 0 (by decide)).mass,(hf 0 (by decide)).rest]

end StandardMapModerateThreshold.Transit
