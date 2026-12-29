module

public import StandardMapModerateThreshold.Seam.Meeting

/-!
# Curvature and the previous potential under inverse graphs
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.ArcStep

open Real Fine Flow Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y s t a w C E u : ℝ} {S T : Set ℝ} {f g h : ℝ → ℝ}

def U (k : ℝ) (g : ℝ → ℝ) (x : ℝ) := |V k x - deriv g x|

structure Curve (k s C : ℝ) (S : Set ℝ) (g : ℝ → ℝ)  : Prop extends Graph s S g where
  smooth : ∀ x ∈ S, HasDerivAt (deriv g) (deriv (deriv g) x) x
  bend : ∀ x ∈ S, |deriv (deriv g) x| ≤ C * K k

def Aligned (k : ℝ) (S : Set ℝ) (g : ℝ → ℝ) :=
  ∀ x ∈ S, |deriv g x| * A k (g x) ≤ 1.06

structure State (k s : ℝ) (S : Set ℝ) (g : ℝ → ℝ) : Prop extends Curve k s 0.08 S g where
  tie : Aligned k S g

theorem Curve.sub (h : Curve k s C S g) (ht : T ⊆ S) : Curve k s C T g :=
  ⟨h.toGraph.sub ht,fun x hx => h.smooth x (ht hx),fun x hx => h.bend x (ht hx)⟩

theorem State.sub (h : State k s S g) (ht : T ⊆ S) : State k s T g :=
  ⟨h.toCurve.sub ht,fun x hx => h.tie x (ht hx)⟩

theorem constant (hk : 0 < K k) (hs : 0 ≤ s) (a : ℝ) (S : Set ℝ) :
    State k s S (fun _ => a) := by
  refine ⟨⟨graph_const hs _ _,fun x _ => ?_,fun x _ => ?_⟩,fun x _ => ?_⟩
  · simpa using hasDerivAt_const x (0:ℝ)
  · simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 0.08) hk.le
  simp; norm_num

theorem lower (hg : Graph s S g) (k : ℝ) (hx : x ∈ S) : A k x - s ≤ U k g x :=
  (sub_le_sub le_rfl (hg.slope x hx)).trans (abs_sub_abs_le_abs_sub _ _)

theorem upper (hg : Graph s S g) (k : ℝ) (hx : x ∈ S) : U k g x ≤ A k x + s :=
  (abs_sub _ _).trans (add_le_add le_rfl (hg.slope x hx))

theorem second (hk : 0 < K k) (x : ℝ) : |phiSecond k x| ≤ 6.284 * K k := by
  rw [second_abs hk]
  apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hk.le (abs_sin_le_one _))
    (by positivity : 0 ≤ 2*π)).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [pi_lt_d4]) hk.le

theorem Curve.step2 (hg : Curve k s C S g) (w : Window S) (hx : x ∈ S) :
    HasDerivAt (deriv (advance k g)) (phiSecond k x-deriv (deriv g) x) x := by
  apply ((hasDerivAt_potential k x).sub (hg.smooth x hx)).congr_of_eventuallyEq
  filter_upwards [w.op.mem_nhds hx] with y hy
  exact (hg.step k _ hy).hasDerivAt.deriv

theorem Curve.bend_step (hg : Curve k s C S g) (hk : 0 < K k) (w : Window S) (hx : x ∈ S) :
    |deriv (deriv (advance k g)) x| ≤ (6.284+C)*K k := by
  rw [(hg.step2 w hx).deriv,add_mul]
  exact (abs_sub _ _).trans (add_le_add (second hk _) (hg.bend x hx))

theorem inverse_data (w : Window S)
    (hd : ∀ x ∈ S, HasStrictDerivAt f (deriv f x) x)
    (hn : ∀ x ∈ S, deriv f x ≠ 0) (hj : LeftInvOn h f S) (hx : x ∈ S) :
    HasStrictDerivAt h (deriv f x)⁻¹ (f x) := by
  have he : h ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [w.op.mem_nhds hx] with y hy using hj hy
  have hc : ContinuousAt h (f x) := by
    change map h (𝓝 (f x)) ≤ 𝓝 (h (f x))
    rw [hj hx,← (hd _ hx).map_nhds_eq (hn x hx),map_map]
    exact tendsto_id.congr' he.symm
  apply HasStrictDerivAt.of_local_left_inverse hc (f := f) (by rw [hj hx]; exact hd _ hx) (hn _ hx)
  rw [← (hd _ hx).map_nhds_eq (hn x hx),eventually_map]
  filter_upwards [w.op.mem_nhds hx] with y hy using congrArg f (hj hy)

theorem inverse_second (w : Window S)
    (hd : ∀ x ∈ S, HasStrictDerivAt f (deriv f x) x)
    (hn : ∀ x ∈ S, deriv f x ≠ 0) (hj : LeftInvOn h f S)
    (h₂ : HasDerivAt (deriv f) (deriv (deriv f) x) x) (hx : x ∈ S) :
    HasDerivAt (deriv h) (-deriv (deriv f) x/(deriv f x)^3) (f x) := by
  have hi := (inverse_data w hd hn hj hx).hasDerivAt
  have h₁ : HasDerivAt (deriv f) (deriv (deriv f) x) (h (f x)) := by rwa [hj hx]
  have hp : (deriv f ∘ h) (f x) ≠ 0 := by simpa only [Function.comp_apply,hj hx] using hn x hx
  have he := (h₁.comp _ hi).inv hp
  rw [Function.comp_apply,hj hx,show -(deriv (deriv f) x * (deriv f x)⁻¹) /
      deriv f x ^ 2 = -deriv (deriv f) x/(deriv f x)^3 by
        have := hn x hx
        field_simp] at he
  apply he.congr_of_eventuallyEq
  rw [Filter.EventuallyEq,← (hd _ hx).map_nhds_eq (hn x hx),eventually_map]
  filter_upwards [w.op.mem_nhds hx] with y hy
  change deriv h (f y) = (deriv f (h (f y)))⁻¹
  rw [hj hy,(inverse_data w hd hn hj hy).hasDerivAt.deriv]

def inv (k : ℝ) (S : Set ℝ) (g : ℝ → ℝ) := Function.invFunOn (advance k g) S

structure Next (k t E : ℝ) (S : Set ℝ) (g : ℝ → ℝ) : Prop where
  image : Window (advance k g '' S)
  one : InjOn (advance k g) S
  curv : Curve k t E (advance k g '' S) (inv k S g)
  regular : ∀ x ∈ S, 0 < U k g x
  jac : ∀ x ∈ S, |deriv (inv k S g) (advance k g x)| = (U k g x)⁻¹

theorem Curve.next (hg : Curve k s C S g) (w : Window S) (hk : 0 < K k)
    (hu : 0 < u) (hl : ∀ x ∈ S, u ≤ U k g x) (ht : 1/u ≤ t) (he : 0 ≤ E)
    (hb : 6.284+C ≤ E*u^3) : Next k t E S g := by
  let f := advance k g
  have hd (x : ℝ) (hx : x ∈ S) : HasStrictDerivAt f (deriv f x) x := by
    have h := hg.step k x hx
    unfold f; rw [h.hasDerivAt.deriv]; exact h
  have hv (x : ℝ) (hx : x ∈ S) : |deriv f x| = U k g x := by
    unfold f; rw [(hg.step k x hx).hasDerivAt.deriv]; rfl
  have hh (x : ℝ) (hx : x ∈ S) : u ≤ |deriv f x| := (hl _ hx).trans_eq (hv _ hx).symm
  have hn (x : ℝ) (hx : x ∈ S) : deriv f x ≠ 0 := abs_pos.mp (hu.trans_le (hh x hx))
  have hin := nonzero_inj w hd hn
  have hj : LeftInvOn (inv k S g) f S := hin.leftInvOn_invFunOn
  have hd₂ (x : ℝ) (hx : x ∈ S) :
      HasDerivAt (deriv (inv k S g)) (-deriv (deriv f) x / (deriv f x)^3) (f x) := by
    apply inverse_second w hd hn hj _ hx
    have h := hg.step2 w hx
    unfold f; rw [h.deriv]; exact h
  refine ⟨image_window w hd hn (hg.image_bdd w k),hin,
    ⟨(inverse_graph w hd hin hu hh).mono ht,?_,?_⟩,fun x hx => hu.trans_le (hl x hx),?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [(hd₂ _ hx).deriv]
    exact hd₂ x hx
  · rintro _ ⟨x,hx,rfl⟩
    rw [(hd₂ _ hx).deriv,abs_div,abs_neg,abs_pow,div_le_iff₀ (pow_pos (hu.trans_le (hh _ hx)) _)]
    apply (hg.bend_step hk w hx).trans
    rw [mul_right_comm E]
    exact mul_le_mul_of_nonneg_right
      (hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le (hh _ hx) 3) he)) hk.le
  intro x hx
  rw [(inverse_data w hd hn hj hx).hasDerivAt.deriv,abs_inv,hv _ hx]

theorem Next.output (h : Next k t 0.08 S g)
    (hc : ∀ x ∈ S, A k x ≤ 1.06*U k g x) :
    State k t (advance k g '' S) (inv k S g) := by
  refine ⟨h.curv,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hj : LeftInvOn (inv k S g) (advance k g) S := h.one.leftInvOn_invFunOn
  rw [hj hx,h.jac x hx,inv_mul_le_iff₀ (h.regular _ hx),mul_comm]
  exact hc x hx

theorem State.direct (hg : State k s S g) (w : Window S) (hk : 1550 ≤ K k)
    (hs : s ≤ 0.21) (ha : 5 ≤ a) (hl : ∀ x ∈ S, a ≤ A k x)
    (ht : 1/(a-s) ≤ t) :
    Next k t 0.08 S g ∧ State k t (advance k g '' S) (inv k S g) := by
  have hp : 0 < K k := by linarith only [hk]
  have hu : 4.79 ≤ a-s := by linarith only [ha,hs]
  have h (x : ℝ) (hx : x ∈ S) : a-s ≤ U k g x :=
    (sub_le_sub_right (hl x hx) _).trans (lower hg.toGraph _ hx)
  have hh : Next k t 0.08 S g := hg.next w hp (by linarith only [hu] : 0 < a-s) h ht
    (by norm_num) (by linarith only [pow_le_pow_left₀ (by norm_num) hu 3])
  exact ⟨hh,hh.output
    (fun x hx => by linarith only [lower hg.toGraph k hx,h _ hx,hu,hs])⟩

end StandardMapModerateThreshold.ArcStep

/-!
## Monotonicity of the direct Jacobian below the extreme regimes
-/

namespace StandardMapModerateThreshold.ArcStep

open Real Fine Flow Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z s t a b r L w d : ℝ} {S : Set ℝ} {f g h : ℝ → ℝ}

theorem absolute_slope (w : Window S) (hf : ∀ x ∈ S, HasDerivAt f (g x) x)
    (hx : x ∈ S) (hy : y ∈ S) :
    ∃ z ∈ S, |f x-f y| = |g z| *|x-y| := by
  suffices h : ∀ a ∈ S, ∀ b ∈ S, a < b → ∃ z ∈ S, |f b-f a| = |g z| *|b-a| by
    rcases lt_trichotomy x y with h'|h'|h'
    · simp_rw [abs_sub_comm (f x),abs_sub_comm x]
      exact h _ hx _ hy h'
    · exact ⟨x,hx,by simp [h']⟩
    exact h _ hy _ hx h'
  intro a ha b hb hab
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g hab (fun x hx =>
    (hf x (w.conn.out ha hb hx)).continuousAt.continuousWithinAt)
    (fun x hx => hf x (w.conn.out ha hb (Ioo_subset_Icc_self hx)))
  refine ⟨c,w.conn.out ha hb (Ioo_subset_Icc_self hc),?_⟩
  rw [he,abs_div,div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hab.ne'))]

theorem density (hk : 1550 ≤ K k) : Density k (unit k) 0.000413 62 := by
  apply density_test (c := 0.042) (t := 0.999) (by linarith only [hk])
    (unit_pos hk) (by norm_num) (by norm_num)
  · linarith only [(unit_compare hk).1,unit_large hk]
  · norm_num
  linarith only [(unit_compare hk).1,unit_large hk]

theorem upper_density (hk : 1550 ≤ K k) : Density k (unit k) 0.001 1250 := by
  apply density_test (c := 0.81) (t := 0.58) (by linarith only [hk])
    (unit_pos hk) (by norm_num) (by norm_num)
  · linarith only [(unit_compare hk).1,unit_large hk]
  · norm_num
  linarith only [(unit_compare hk).1,unit_large hk]

theorem above (w : Window S) (hg : Graph s S g) (h : ∀ x ∈ S, s < A k x)
    (hx : x ∈ S) (hy : y ∈ S) :
    A k y-A k x ≤ U k g y-U k g x + |deriv g x-deriv g y| := by
  have hs : 0 ≤ s := (abs_nonneg _).trans (hg.slope _ hx)
  have ht (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) (h₁ : V k x ≤ 0) (h₂ : 0 ≤ V k y) :
      False := by
    obtain ⟨z,hz,he⟩ := w.conn.isPreconnected.intermediate_value hx hy (cont_V k).continuousOn
      (show 0 ∈ Icc (V k x) (V k y) from ⟨h₁,h₂⟩)
    have hh := h _ hz
    rw [A,he,abs_zero] at hh
    exact hh.not_ge hs
  have h₁ := abs_lt.mp ((hg.slope x hx).trans_lt (h x hx))
  have h₂ := abs_lt.mp ((hg.slope y hy).trans_lt (h y hy))
  unfold A U at *
  rcases le_total (V k x) 0 with h'|h'
  · have hv : V k y ≤ 0 := le_of_not_ge (ht x y hx hy h')
    rw [abs_of_nonpos h'] at h₁
    rw [abs_of_nonpos hv] at h₂
    rw [abs_of_nonpos h',abs_of_nonpos hv,abs_of_nonpos (by linarith only [h₁.1] : V k x-deriv g x ≤ 0),
      abs_of_nonpos (by linarith only [h₂.1] : V k y-deriv g y ≤ 0)]
    linarith only [le_abs_self (deriv g x-deriv g y)]
  have hv : 0 ≤ V k y := le_of_not_ge (fun hh => ht y x hy hx hh h')
  rw [abs_of_nonneg h'] at h₁
  rw [abs_of_nonneg hv] at h₂
  rw [abs_of_nonneg h',abs_of_nonneg hv,abs_of_nonneg (sub_nonneg.mpr h₁.2.le),
    abs_of_nonneg (sub_nonneg.mpr h₂.2.le)]
  linarith only [neg_le_abs (deriv g x-deriv g y)]

theorem rad_width (w : Window S) (hd : Density k r d L)
    (h : ∀ x ∈ S, rad k r x ∈ Ioc 0 L) (hx : x ∈ S) (hy : y ∈ S) :
    4*|x-y| ≤ d*|rad k r x-rad k r y| := by
  have hl (x : ℝ) (hx : x ∈ S) := slope_rad hd.scale (h _ hx).1
  obtain ⟨z,hz,he⟩ := absolute_slope w
    (fun x hx => (hl _ hx).1.hasDerivAt) hx hy
  rw [he,(hl z hz).2,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd.slope _ (h z hz).2) (abs_nonneg _)

theorem relative (hk : 1550 ≤ K k) (w : Window S) (hg : State k s S g)
    (h : ∀ x ∈ S, s < A k x) (hs : 0 ≤ s)
    (hb : ∀ x ∈ S, rad k (unit k) x ≤ 1250) (hx : x ∈ S) (hy : y ∈ S) :
    |deriv g x-deriv g y| ≤ 0.04*|A k x-A k y| := by
  have hh (x : ℝ) (hx : x ∈ S) : rad k (unit k) x ∈ Ioc 0 (1250:ℝ) :=
    ⟨div_pos (hs.trans_lt (h x hx)) (unit_pos hk),hb x hx⟩
  obtain ⟨z,hz,he⟩ := absolute_slope w (fun x hx => hg.smooth x hx) hx hy
  have hd := rad_width w (upper_density hk) hh hx hy
  rw [rad,rad,← sub_div,abs_div,abs_of_pos (unit_pos hk),← mul_div_assoc,
    le_div_iff₀ (unit_pos hk)] at hd
  rw [he]
  apply (mul_le_mul_of_nonneg_right (hg.bend z hz) (abs_nonneg _)).trans
  linarith only [hd,mul_le_mul_of_nonneg_right (unit_compare hk).2 (abs_nonneg (x-y)),
    mul_nonneg (unit_pos hk).le (abs_nonneg (x-y))]

theorem monotone (hk : 1550 ≤ K k) (w : Window S) (hg : State k s S g)
    (h : ∀ x ∈ S, s < A k x)
    (hb : ∀ x ∈ S, rad k (unit k) x ≤ 1250) (hx : x ∈ S) (hy : y ∈ S)
    (hle : A k x ≤ A k y) : U k g x ≤ U k g y := by
  have hs := (abs_nonneg _).trans (hg.slope _ hx)
  have hv := relative hk w hg h hs hb hx hy
  rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hv
  linarith only [above w hg.toGraph h hx hy,hv,hle]

end StandardMapModerateThreshold.ArcStep

/-!
## A single layer inequality for exact, capped and perturbed densities
-/

namespace StandardMapModerateThreshold.ArcStep

open Real Fine Flow Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y s t r B w E : ℝ} {S T : Set ℝ} {f g h : ℝ → ℝ} {F G : Point → ℝ}

theorem measurable_U (k : ℝ) (g : ℝ → ℝ) : Measurable (U k g) :=
  ((cont_V k).measurable.sub (measurable_deriv g)).abs

/-- The test need only be verified on subintervals of the image of this branch. -/
def Local (F : Point → ℝ) (g : ℝ → ℝ) (S : Set ℝ) (r : ℝ) :=
  ∀ T ⊆ S, Window T → (∫ x in T, F (x,g x)) ≤ r

theorem transport (wh : Window S) (hg : Graph s S g) (h₁ : Next k t E S g)
    (hi : IntegrableOn (fun y => F (y,inv k S g y)) (advance k g '' S))
    (hb : Local F (inv k S g) (advance k g '' S) r)
    (hm : Measurable f) (ho : MonotoneOn f S ∨ AntitoneOn f S)
    (hc : 0 ≤ B) (hw : ∀ x ∈ S, f x ∈ Icc 0 B)
    (ht : IntegrableOn h S)
    (he : ∀ x ∈ S, h x ≤ f x * (U k g x * F (advance k g x,x))) :
    (∫ x in S, h x) ≤ B*r := by
  let G (y : ℝ) := F (y,inv k S g y)
  have hd (x : ℝ) (hx : x ∈ S) :
      HasDerivWithinAt (advance k g) (V k x-deriv g x) S x :=
    (hg.step k _ hx).hasDerivAt.hasDerivWithinAt
  have hi' : IntegrableOn (fun x => U k g x * G (advance k g x)) S :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul wh.op.measurableSet hd h₁.one G).mp hi
  have hL (T : Set ℝ) (hs : T ⊆ S) (w : Window T) :
      (∫ x in T, U k g x * G (advance k g x)) ≤ r := by
    have hi := (hg.sub hs).step k
    have w' : Window (advance k g '' T) := by
      apply image_window w _ _ ((hg.sub hs).image_bdd w k)
      · intro x hx
        rw [(hi _ hx).hasDerivAt.deriv]
        exact hi x hx
      intro x hx
      rw [(hi _ hx).hasDerivAt.deriv]
      exact abs_pos.mp (h₁.regular _ (hs hx))
    have hbt : (∫ y in advance k g '' T, G y) ≤ r := hb _ (image_mono hs) w'
    rw [integral_image_eq_integral_abs_deriv_smul w.op.measurableSet
      (fun x hx => (hi _ hx).hasDerivAt.hasDerivWithinAt) (h₁.one.mono hs)] at hbt
    exact hbt
  have hb' : ∀ᵐ x ∂volume.restrict S, ‖f x‖ ≤ B := by
    filter_upwards [ae_restrict_mem wh.op.measurableSet] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hw _ hx).1]
    exact (hw _ hx).2
  apply le_trans _ (layers wh hi' hm ho hc hw hL)
  apply setIntegral_mono_on ht (Integrable.bdd_mul hi' hm.aestronglyMeasurable hb') wh.op.measurableSet
  intro x hx
  have hj : LeftInvOn (inv k S g) (advance k g) S := h₁.one.leftInvOn_invFunOn
  simpa [G,hj hx] using he x hx

end StandardMapModerateThreshold.ArcStep

/-!
## A monotone floor for the modulus of the derivative
-/

namespace StandardMapModerateThreshold.ArcStep

open Real Fine Flow Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y s a B C : ℝ} {S : Set ℝ} {g h : ℝ → ℝ}

def denom (k s : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  min (U k g x) (max (1200*unit k) (A k x - s))

theorem denom_meas (k s : ℝ) (g : ℝ → ℝ) : Measurable (denom k s g) :=
  (measurable_U k g).min (measurable_const.max ((cont_A k).measurable.sub measurable_const))

theorem denom_low (hg : Graph s S g) (k : ℝ) (hx : x ∈ S) : A k x - s ≤ denom k s g x :=
  le_min (lower hg k hx) (le_max_right _ _)

theorem denom_le (k s x : ℝ) (g : ℝ → ℝ) : denom k s g x ≤ U k g x := min_le_left _ _

theorem denom_approx (hk : 1550 ≤ K k) (hg : Graph s S g) (hx : x ∈ S) :
    U k g x ≤ (1+0.001667*s)*denom k s g x := by
  have hs := (abs_nonneg _).trans (hg.slope _ hx)
  rcases le_total (U k g x) (max (1200*unit k) (A k x-s)) with h|h
  · rw [denom,min_eq_left h]
    exact le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (by positivity))
  rw [denom,min_eq_right h,add_mul,one_mul]
  have hl : 1200 ≤ max (1200*unit k) (A k x-s) :=
    le_max_of_le_left (by linarith only [unit_large hk])
  linarith only [upper hg k hx,le_max_right (1200*unit k) (A k x-s),
    mul_le_mul_of_nonneg_left hl hs,hs]

theorem denom_mono (hk : 1550 ≤ K k) (ws : Window S) (hg : State k s S g)
    (h : ∀ x ∈ S, s < A k x) (hs : s ≤ 0.21) (hm : Fine.Mono k S)
    (hx : x ∈ S) (hy : y ∈ S) (hle : A k x ≤ A k y) :
    denom k s g x ≤ denom k s g y := by
  rcases lt_or_ge (A k y) (1250*unit k) with hu|he
  · let W := S ∩ A k ⁻¹' Iio (1250*unit k)
    have hw' : Window W := ⟨ws.op.inter ((isOpen_Iio).preimage (cont_A k)),
      ws.lift ordConnected_Iio hm,ws.bdd.subset inter_subset_left⟩
    have hl (a : ℝ) (ha : a ∈ W) : rad k (unit k) a ≤ 1250 :=
      (div_le_iff₀ (unit_pos hk)).mpr (le_of_lt ha.2)
    have hU := monotone hk hw' (hg.sub inter_subset_left) (fun _ h' => h _ h'.1) hl
      ⟨hx,hle.trans_lt hu⟩ ⟨hy,hu⟩ hle
    exact min_le_min hU (max_le_max le_rfl (sub_le_sub_right hle _))
  have he' : max (1200*unit k) (A k y-s) = A k y-s :=
    max_eq_right (by linarith only [unit_large hk,he,hs])
  rw [denom,denom,he',min_eq_right (lower hg.toGraph _ hy)]
  exact min_le_of_right_le (max_le (by linarith only [unit_large hk,he,hs])
    (sub_le_sub_right hle _))

variable {P : Set ℝ} {W : ℝ → ℝ}

def densityRatio (k s : ℝ) (g W : ℝ → ℝ) (x : ℝ) :=
  W (rad k (unit k) x) / denom k s g x

structure Ratios (k s : ℝ) (g W : ℝ → ℝ) (S : Set ℝ) (C : ℝ) : Prop where
  meas : Measurable (densityRatio k s g W)
  ord : MonotoneOn (densityRatio k s g W) S ∨ AntitoneOn (densityRatio k s g W) S
  bdd : ∀ x ∈ S, densityRatio k s g W x ∈ Icc 0 C
  low : ∀ x ∈ S, W (rad k (unit k) x) ≤ densityRatio k s g W x * U k g x
  high : ∀ x ∈ S, densityRatio k s g W x * U k g x ≤
    (1+0.001667*s)*W (rad k (unit k) x)

theorem ratios (hk : 1550 ≤ K k) (ws : Window S) (hg : State k s S g)
    (hs : s ≤ 0.21) (hm : Fine.Mono k S) (ht : Ticket P a B W) (ha : s < a)
    (hr : ∀ x ∈ S, rad k (unit k) x ∈ P) : Ratios k s g W S (B/(a-s)) := by
  have hl (x : ℝ) (hx : x ∈ S) : a ≤ A k x :=
    (ht.low _ (hr x hx)).trans (rad_le (unit_large hk) k x)
  have hd (x : ℝ) (hx : x ∈ S) : a-s ≤ denom k s g x :=
    (sub_le_sub_right (hl x hx) _).trans (denom_low hg.toGraph _ hx)
  have hp (x : ℝ) (hx : x ∈ S) := (sub_pos.mpr ha).trans_le (hd x hx)
  have hv (x : ℝ) (hx : x ∈ S) : 0 ≤ densityRatio k s g W x :=
    div_nonneg (ht.price _ (hr _ hx)).1 (hp x hx).le
  have he (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) (h : A k x ≤ A k y) :
      densityRatio k s g W y ≤ densityRatio k s g W x :=
    div_le_div₀ (ht.price _ (hr _ hx)).1
      (ht.anti (hr _ hx) (hr _ hy) (div_le_div_of_nonneg_right h (unit_pos hk).le))
      (hp x hx) (denom_mono hk ws hg (fun x hx => ha.trans_le (hl x hx)) hs hm hx hy h)
  refine ⟨(ht.meas.comp (rad_cont k _).measurable).div (denom_meas _ _ _),
    hm.symm.imp (fun h _ hx _ hy hxy => he _ _ hy hx (h hx hy hxy))
      (fun h _ hx _ hy hxy => he _ _ hx hy (h hx hy hxy)),
    fun x hx => ⟨hv x hx,div_le_div₀ ht.cap (ht.price _ (hr _ hx)).2 (sub_pos.mpr ha) (hd x hx)⟩,?_,?_⟩
  · intro x hx
    apply le_trans _ (mul_le_mul_of_nonneg_left (denom_le k s x g) (hv x hx))
    rw [densityRatio,div_mul_cancel₀ _ (hp x hx).ne']
  intro x hx
  apply (mul_le_mul_of_nonneg_left (denom_approx hk hg.toGraph hx) (hv x hx)).trans
  rw [mul_left_comm,densityRatio,div_mul_cancel₀ _ (hp x hx).ne']

end StandardMapModerateThreshold.ArcStep
