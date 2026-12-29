module

public import StandardMapModerateThreshold.Carry.Transport

/-!
# The first graph in a two-date sample
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Carry

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large Flow
open scoped Topology ENNReal

variable {k x y t s a b r C R : ℝ} {F : Point → ℝ} {hk : 10000 ≤ K k}

open Zoom Decay Motion
variable {i j : ℕ} {z : ℝ}

structure Sample (hk : 10000 ≤ K k) (x t a b : ℝ) (i j : ℕ) : Prop where
  seed : Seed hk (slice t x) i j
  loc : t ∈ Icc a b
  upper : speedAt k x t j*(b-a) ≤ 0.00075
  lower : 0.00074 ≤ M k*(speedAt k x t j*(b-a))

variable (h : Sample hk x t a b i j)

include h in
theorem Sample.patch : Patch hk x t a b j :=
  ⟨h.seed.positive,weak h.seed.record,h.loc,h.upper.trans (by norm_num)⟩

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
    (hp : p*v = u) (hq : q*w = d) (hs : |p| ≤ 0.15)
    (hw : |w| = H) (hH : 0 < H)
    (hv : |v-w| ≤ 22.5*(H*l)) (hu : |u-d| ≤ 22.5*(H*l)) (hl : 0 ≤ l) :
    |p-q| ≤ 26*l := by
  apply le_of_mul_le_mul_right _ hH
  rw [← hw,← abs_mul,show (p-q)*w = (u-d)-p*(v-w) by linear_combination hp-hq]
  apply (abs_sub _ _).trans
  rw [abs_mul,hw]
  linarith only [hu,mul_le_mul hs hv (abs_nonneg _) (by norm_num),mul_nonneg hH.le hl]

include h in
theorem Sample.bend : Bend k 0.15 (phase k x j '' Ioo a b) (Zoom.graph k x a b j) := by
  refine ⟨h.patch.graph,?_⟩
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  have hy' := Ioo_subset_Icc_self hy
  have hz' := Ioo_subset_Icc_self hz
  have hd := abs_le.mpr (show -(b-a) ≤ y-z ∧ y-z ≤ b-a by
    constructor <;> linarith only [hy'.1,hy'.2,hz'.1,hz'.2])
  have hr : (tr hk x z).Record 0.56 j := (h.select hz').1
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
  linarith only [hh,hx,mul_le_mul_of_nonneg_left hl (size_nn k x z y j),
    mul_le_mul_of_nonneg_right hk (abs_nonneg (phase k x j y-phase k x j z)),size_nn k x z y j]

include h in
theorem Sample.price (hf : Trace k s F C R) (hs : 0.15 ≤ s) :
    (∫ y in Ioo a b, |Decay.speed (coeff k x y) j| * F (state k x y j)) ≤
      C*((1+11.25*(speedAt k x t j*(b-a)))*(speedAt k x t j*(b-a))) + R := by
  have hh := hf.bound _ h.patch.image _ (h.bend.mono hs)
  have hd (y) (_ : y ∈ Ioo a b) :
      HasDerivWithinAt (phase k x j) (Decay.speed (coeff k x y) j) (Ioo a b) y :=
    (derivs _ _ _ _).1.hasDerivAt.hasDerivWithinAt
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd h.patch.injective] at hh
  refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioo ?_)) (hh.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left h.patch.vol hf.mass) _))
  intro y hy
  dsimp only
  rw [smul_eq_mul,Zoom.graph,Function.comp_apply,h.patch.injective.leftInvOn_invFunOn hy]
  rfl

def Funded (k x a b : ℝ) (j : ℕ) (P : (Point → ℝ) → Point → ℝ) (s r u : ℝ) :=
  ∀ ⦃F C R⦄, Trace k s F C R →
    (∫ y in Ico a b, P F (state k x y j)) ≤ (b-a) * (r*C+u*R)

private theorem start_bound {w I d : ℝ} (hw : 0 < w) (hd : 0 ≤ d)
    (hu : w*d ≤ 0.00075) (hl : 0.00074 ≤ M k*(w*d)) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (hi : 0.983*w*I ≤ C*((1+11.25*(w*d))*(w*d))+R) :
    I ≤ d * (1.0265*C + 13750000*highScale k*R) := by
  change I ≤ d * (1.0265*C + 13750000*(M k/10000)*R)
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 0.983) hw)
  linarith only [hi,mul_le_mul_of_nonneg_right hl hr,hr,
    mul_le_mul_of_nonneg_left hu (show 0 ≤ C*(w*d) by positivity),
    show 0 ≤ C*(w*d) by positivity]

include h in
theorem Sample.start : Funded k x a b j id 0.25 1.0265 (13750000*highScale k) := by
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

end StandardMapModerateThreshold.Carry

/-!
## Finite transport through the relaxed entrance tests
-/

namespace StandardMapModerateThreshold.Carry

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large Flow
open scoped Topology ENNReal

variable {k x t s a b r C R : ℝ} {F : Point → ℝ} {hk : 10000 ≤ K k}

open Zoom Decay
variable {i j : ℕ} {P : (Point → ℝ) → Point → ℝ} {u v l w q : ℝ}

private theorem step_bound (h : 5 ≤ w-s) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (hc' : u*1.00011 ≤ l) (hr' : 4*(u+0.502*v) ≤ r*(w-s)) :
    u*(1.00011*C+4*(1/(w-s)*R)) + v*(0.502*(4*(1/(w-s)*R))) ≤ l*C+r*R := by
  have hp : 0 < w-s := by linarith only [h]
  have ht := mul_le_mul_of_nonneg_right hr' (div_nonneg hr hp.le)
  rw [show r*(w-s)*(R/(w-s)) = r*R by rw [mul_assoc,mul_div_cancel₀ _ hp.ne']] at ht
  rw [div_eq_mul_inv] at ht
  rw [one_div]
  linarith only [ht,mul_le_mul_of_nonneg_right hc' hc]

theorem Funded.pass (h : Funded k x a b j P s u v)
    (hk : 10000 ≤ K k) (hab : a ≤ b) (hs : s ≤ 0.25)
    (ha : 5 ≤ w-s) (ht : 1/(w-s) ≤ t) (hq : w ≤ q*highScale k)
    (hu : u*1.00011 ≤ l) (hv : 4*(u+0.502*v) ≤ r*(w-s)) :
    Funded k x a b j (P ∘ Zoom.pass k q) t l r := by
  intro F C R hf
  exact (h (hf.pass hk ha ht hs hq)).trans (mul_le_mul_of_nonneg_left
    (step_bound ha hf.mass hf.rest hu hv) (sub_nonneg.mpr hab))

theorem Funded.normal (h : Funded k x a b j P 0.25 u v)
    (hk : 10000 ≤ K k) (hab : a ≤ b) (ha : 5.99 ≤ q) (ht : 1/(q-0.25) ≤ t)
    (hu : u*1.00011 ≤ l) (hv : 4*(u+0.502*v) ≤ r*(q-0.25)) :
    Funded k x a b j (P ∘ Zoom.pass k q) t l r :=
  h.pass hk hab le_rfl (by linarith only [ha]) ht
    (le_mul_of_one_le_right (by linarith only [ha]) (scale_high hk)) hu hv

def inside (k : ℝ) (F : Point → ℝ) :=
  (Zoom.pass k 5.99)^[4] ((Zoom.pass k 15.99)^[7] F)

def enter (k : ℝ) (F : Point → ℝ) := inside k (Zoom.pass k 89.99 F)

theorem Sample.inside (h : Sample hk x t a b i j) :
    Funded k x a b j (Carry.inside k) 0.25 1.02782 0.41261 := by
  have hr := scale_high hk
  have hab := h.patch.ab
  have h₁ := h.start.pass (q := 5.99) (w := 5.99*highScale k) (t := 0.25)
    (l := 1.02662) (r := 4810105.24495) hk hab le_rfl (by linarith only [hr])
    (by rw [div_le_iff₀ (by linarith only [hr])]; linarith only [hr]) le_rfl
    (by norm_num) (by linarith only [hr])
  have h2 := h₁.normal (q := 5.99) (t := 0.25) (l := 1.02674) (r := 1682699.55372)
    hk hab (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := h2.normal (q := 5.99) (t := 0.25) (l := 1.02686) (r := 588652.40607)
    hk hab (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := h3.normal (q := 5.99) (t := 0.25) (l := 1.02698) (r := 205926.50503)
    hk hab (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := h4.normal (q := 15.99) (t := 0.25) (l := 1.0271) (r := 26270.93584)
    hk hab (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := h5.normal (q := 15.99) (t := 0.25) (l := 1.02722) (r := 3351.72476)
    hk hab (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := h6.normal (q := 15.99) (t := 0.25) (l := 1.02734) (r := 427.85084)
    hk hab (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := h7.normal (q := 15.99) (t := 0.25) (l := 1.02746) (r := 54.84332)
    hk hab (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := h8.normal (q := 15.99) (t := 0.25) (l := 1.02758) (r := 7.25764)
    hk hab (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := h9.normal (q := 15.99) (t := 0.25) (l := 1.0277) (r := 1.18702)
    hk hab (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 := h10.normal (q := 15.99) (t := 0.25) (l := 1.02782) (r := 0.41261)
    hk hab (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h11

theorem Sample.enter (h : Sample hk x t a b i j) :
    Funded k x a b j (Carry.enter k) 0.017 1.028 0.056 :=
  h.inside.normal hk h.patch.ab (by norm_num : (5.99:ℝ) ≤ 89.99) (by norm_num)
    (by norm_num) (by norm_num)

end StandardMapModerateThreshold.Carry
