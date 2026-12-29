module

public import StandardMapModerateThreshold.Steer.Bias

/-!
# Integrating the quadratic lower density in the original parameter
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance

variable {k s t x r : ℝ} {n : ℕ}

open Motion (Plane)

variable {z : Plane}

open Filter
open scoped Topology
variable {D : Set Plane} {f : Plane}

open MeasureTheory
open scoped ENNReal
local notation "μ₀" => OAI.StandardMapEntropy.area
variable {a : ℝ}
variable {l : ℝ}

def volumePoly (a l r : ℝ) :=
  r-l-a*(r^2-l^2)/2-curvature a*(r^3-l^3)/3

theorem polynomial_cont (a : ℝ) : Continuous (polynomial a) := by
  unfold polynomial; fun_prop

theorem polynomial_int (a : ℝ) (hl : l ≤ r) :
    (∫ x in Set.Icc l r, polynomial a x) = volumePoly a l r := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hl]
  unfold polynomial volumePoly
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_sub,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_pow,integral_id,smul_eq_mul]
  · push_cast; ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem polynomial_lint (ha : |a| ≤ 0.374) (hl : l ≤ r) (hi : Set.Icc l r ⊆ tube k z) :
    (∫⁻ x in Set.Icc l r, ENNReal.ofReal (polynomial a x)) = ENNReal.ofReal (volumePoly a l r) := by
  rw [← polynomial_int a hl,ofReal_integral_eq_lintegral_ofReal
    ((polynomial_cont a).integrableOn_Icc)]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact polynomial_pos ha ((in_tube.mp (hi hx)).trans (radius_le _ _))

theorem Branch.poly_lower (h : Branch k z t n) (hx : x ∈ reach k z t n) :
    ENNReal.ofReal |speed k z t n x| *
        ENNReal.ofReal (polynomial (trace k z t n) (undo k z t n x)) ≤
      ENNReal.ofReal (density k z t n x) := by
  rw [← ENNReal.ofReal_mul (abs_nonneg _),abs_of_pos (h.speed_pos hx),h.cancel hx,
    mul_right_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (h.density_pos hx).le
    (h.ratio_product (h.inverse hx).1))

theorem Branch.window_bound (h : Branch k z t n) (hl : l ≤ r) (hi : Set.Icc l r ⊆ tube k z)
    (hz : Set.MapsTo (along k z t n) (Set.Icc l r) (zone k t n a z)) :
    ENNReal.ofReal (volumePoly (trace k z t n) l r) ≤ sectionMass k t n a z := by
  let D := along k z t n '' Set.Icc l r
  have he : D ⊆ reach k z t n := fun _ ha => (hz.image_subset ha).1
  have hc : ContinuousOn (along k z t n) (Set.Icc l r) :=
    along_cont h.kick continuous_const continuous_id (fun _ _ => h) (fun _ ha => (in_tube.mp (hi ha)).trans (radius_le _ _))
  have hm : MeasurableSet D := (isCompact_Icc.image_of_continuousOn hc).measurableSet
  have hn : Set.LeftInvOn (undo k z t n) (along k z t n) (Set.Icc l r) :=
    fun _ ha => h.back (in_tube.mp (hi ha))
  have hu : Set.LeftInvOn (along k z t n) (undo k z t n) D :=
    fun _ ha => (h.inverse (he ha)).2
  refine le_trans ?_ (lintegral_mono_set (f:=fun x => ENNReal.ofReal (density k z t n x))
    (μ:=volume) hz.image_subset)
  have hj := lintegral_image_eq_lintegral_abs_deriv_mul hm
    (fun x hx => (h.undo_deriv (he hx)).mono he) hu.injOn
    (fun s => ENNReal.ofReal (polynomial (trace k z t n) s))
  have hi' : undo k z t n '' D = Set.Icc l r := hn.image_image
  rw [hi',polynomial_lint h.trace_bound hl hi] at hj
  rw [hj]
  exact setLIntegral_mono' hm (fun _ hx => h.poly_lower (he hx))

end StandardMapModerateThreshold.Steer

/-!
## Mass of the central interval and its clipped cases
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (pw pw_pos pw_one pw_add spanSize A below_A base tape_lift vals slope)

variable {k s t x r : ℝ} {c w : ℕ → ℝ} {n m : ℕ}

open Motion (Plane B C)

variable {z : Plane}

open Filter
open scoped Topology
variable {p : Params} {D : Set Plane} {y : ℝ} {d : Plane}

open MeasureTheory
open scoped ENNReal
local notation "μ₀" => OAI.StandardMapEntropy.area
variable {a b : ℝ}
variable {l u : ℝ}

private theorem complete {d p b x y : ℝ} (hd : 0 < d) (hp : d^2 ≤ 2*p)
    (he : p*x = b+y) : 2*d*(-(d*x*b)) ≤ y^2 := by
  by_cases hx : 0 ≤ x*b
  · exact (show 2*d*(-(d*x*b)) ≤ 0 by
      rw [mul_assoc d x b]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (neg_nonpos_of_nonneg (mul_nonneg hd.le hx))).trans (sq_nonneg y)
  have hh := mul_le_mul_of_nonneg_right hp (neg_nonneg.mpr (le_of_not_ge hx))
  linarith only [hh,congrArg (· * b) he,sq_nonneg (2*b+y)]

/-- The same integration argument works on the entire branch and on the
smaller support of the positive first-row weight. The latter uses zero bias. -/
structure WindowPlan (v u R C : ℝ) : Prop where
  vbox : v ∈ Set.Icc (0:ℝ) 0.062
  ubox : u ∈ Set.Icc (0.407:ℝ) 0.425
  price : R ≤ 0.971
  curve : C ≤ 0.862
  width : C*u^2 ≤ v+(0.4915-u)
  ends : R ≤ 0.575+u - 0.187*(0.575^2-u^2) - 0.0162*(0.575^3+u^3)/3
  convex : 0.45*((0.575^3+u^3)/3) ≤ (0.575^2-u^2)/2
  reserve : 8.05*v^2 ≤ 1.946*(0.972-R)

variable {v R C : ℝ}

private theorem balanced {d p z m B : ℝ} (w : WindowPlan v u R C) (hd : 0.814 ≤ d) (hh : d ≤ 1.01)
    (hp : d^2+B^2 = 2*p) (hu : |B| ≤ 0.168) (hz : p*z = B+m)
    (hm : |m| ≤ 2*v) (_ha : |a| ≤ 0.374)
    (he : d = 0.983+d*z*B) : R+0.094*curvature a ≤ d-d*a*B/2 := by
  have hd' : 0 < d := by linarith only [hd]
  have hp' : 0 ≤ p := by linarith only [hp,sq_nonneg d,sq_nonneg B]
  have hp₁ : d^2 ≤ 2*p := by linarith only [hp,sq_nonneg B]
  have hp₂ : p ≤ 0.525 := by
    have hb := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at hb
    linarith only [hp,hb,pow_le_pow_left₀ hd'.le hh 2]
  have h₁ := complete hd' hp₁ hz
  have hs := pow_le_pow_left₀ (abs_nonneg _) (hm.trans (show 2*v ≤ 0.124 by
    linarith only [w.vbox.2])) 2
  rw [sq_abs] at hs
  have hl : 0.973 ≤ d := by
    by_contra! h
    have hn := mul_le_mul_of_nonneg_left (show 0.01 ≤ 0.983-d by linarith only [h]) hd'.le
    linarith only [hd,hs,h₁,hn,congrArg (d*·) he]
  have hv : |m-p*a/2| ≤ 2*v+0.2625*|a| := by
    apply (abs_sub ..).trans
    rw [abs_div,abs_mul,abs_of_nonneg hp',abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hm,mul_le_mul_of_nonneg_right hp₂ (abs_nonneg a)]
  have hw : |m-p*a/2|^2 ≤ 1.946*(0.972-R+0.0705*|a|^2) := by
    apply (pow_le_pow_left₀ (abs_nonneg _) hv 2).trans
    linarith only [w.reserve,sq_nonneg |a|,sq_nonneg (4.05*v-0.525*|a|)]
  rw [sq_abs,sq_abs] at hw
  have h₂ := complete (x:=z-a/2) (b:=B) (y:=m-p*a/2) hd' hp₁ (by linarith only [hz])
  have ht : -(d*(z-a/2)*B) ≤ 0.972-R+0.0705*a^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*d by positivity)
    linarith only [h₂,hw,mul_le_mul_of_nonneg_right hl
      (show 0 ≤ 0.972-R+0.0705*a^2 by linarith only [w.price,sq_nonneg a])]
  unfold curvature
  linarith only [ht,he,sq_nonneg a]

private theorem curvature_nn (ha : |a| ≤ 0.374) : 0 ≤ curvature a := by
  have he := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at he
  unfold curvature
  linarith only [he]

private theorem ends_fee {D J : ℝ} (ha : |a| ≤ 0.374) (hj : 0 ≤ J)
    (hd : 0.45*J ≤ D/2) :
    a*D/2+curvature a*J ≤ 0.187*D+0.0162*J := by
  unfold curvature
  linarith only [mul_nonneg (sub_nonneg.mpr (abs_le.mp ha).2) (sub_nonneg.mpr hd),
    mul_nonneg (sq_nonneg (a-0.3)) hj,hj]

private theorem full_fee (w : WindowPlan v u R C) {d B J : ℝ}
    (ha : |a| ≤ 0.374) (hd : 1.01 ≤ d) (hb : |B| ≤ 0.168) (hj : J ≤ 0.127) :
    R ≤ d-d*a*B/2-curvature a*J := by
  have hh : a*B ≤ |a| * 0.168 :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hb (abs_nonneg _)))
  have ht := mul_nonneg (sub_nonneg.mpr hd)
    (show 0 ≤ 1-a*B/2 by linarith only [ha,hh])
  have hp := mul_le_mul_of_nonneg_left hj (curvature_nn ha)
  rw [curvature] at hp ⊢
  have hl := sq_nonneg (|a|-0.32)
  rw [sub_sq,sq_abs] at hl
  linarith only [ht,hp,ha,hh,hl,w.price]

private theorem cubic_bound {d B : ℝ} (hd : d ≤ 1.01) (hb : |B| ≤ 0.168)
    (hn : 0 ≤ d) (he : 4*(r^3-l^3) = d^3+3*d*B^2) :
    (r^3-l^3)/3 ≤ 0.094 := by
  have ht := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at ht
  linarith only [he,pow_le_pow_left₀ hn hd 3,
    mul_le_mul hd ht (sq_nonneg _) (by norm_num)]

private theorem interval_mass {c : ℝ} (w : WindowPlan v u R C) (hb : |b| ≤ 1)
    (ha : |a| ≤ 0.374) (hl : l ∈ Set.Icc (-0.575:ℝ) (-u)) (hr : r ∈ Set.Icc u 0.575)
    (hl' : proxy v b c l = -0.4915) (hr' : proxy v b c r = 0.4915) :
    R ≤ volumePoly a l r := by
  have hl₀ : |l| ≤ 0.575 := abs_le.mpr ⟨hl.1,by linarith only [w.ubox.1,hl.2]⟩
  have hr₀ : |r| ≤ 0.575 := abs_le.mpr ⟨by linarith only [w.ubox.1,hr.1],hr.2⟩
  unfold proxy at hl' hr'
  have hB : |r+l| ≤ 0.168 := by
    rw [abs_le]; constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2,w.ubox.1]
  rcases le_total 1.01 (r-l) with hd|hd
  · have hl₃ := pow_le_pow_left₀ (abs_nonneg _) hl₀ 3
    have hr₃ := pow_le_pow_left₀ (abs_nonneg _) hr₀ 3
    rw [← abs_pow] at hl₃ hr₃
    have hg := full_fee (J:=(r^3-l^3)/3) w ha hd hB
      (by linarith only [(abs_le.mp hr₃).2,(abs_le.mp hl₃).1])
    unfold volumePoly
    linarith only [hg]
  have h := balanced (d:=r-l) (p:=r^2+l^2) (B:=r+l) (z:=b*c) (m:=2*v*b) w
    (by linarith only [hl.2,hr.1,w.ubox.1]) hd (by ring)
    hB
    (by linarith only [hl',hr'])
    (by rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) w.vbox.1)]
        exact mul_le_of_le_one_right (mul_nonneg (by norm_num) w.vbox.1) hb) ha
    (by linarith only [hl',hr'])
  have hc := cubic_bound (l:=l) (r:=r) hd hB
    (by linarith only [hr.1,hl.2,w.ubox.1]) (by ring)
  unfold volumePoly
  linarith only [h,mul_le_mul_of_nonneg_left hc (curvature_nn ha)]

theorem proxy_mono {c : ℝ} (hb : |b| ≤ 1) (hc : c ∈ Set.Icc (0:ℝ) 0.862) :
    MonotoneOn (proxy v b c) (Set.Icc (-0.575) 0.575) := by
  intro u hu v hv huv
  have he : b*c*(v+u) ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hc.1]
    apply (mul_le_mul (mul_le_mul hb hc.2 hc.1 zero_le_one)
      ((abs_add_le ..).trans (add_le_add (abs_le.mpr hv) (abs_le.mpr hu)))
      (abs_nonneg _) (by norm_num)).trans
    norm_num
  unfold proxy
  linarith only [mul_le_of_le_one_right (sub_nonneg.mpr huv) he]

private theorem short {c : ℝ} (w : WindowPlan v u R C) (hb : |b| ≤ 1)
    (hc : c ∈ Set.Icc (0:ℝ) C) (hs : |s| ≤ u) : |proxy v b c s| ≤ 0.4915 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at he
  have hf := (mul_le_mul hc.2 he (sq_nonneg _) (hc.1.trans hc.2)).trans w.width
  unfold proxy
  apply (abs_add_le ..).trans
  rw [abs_mul]
  apply (add_le_add hs (mul_le_of_le_one_left (abs_nonneg _) hb)).trans
  rw [← le_sub_iff_add_le',abs_le]
  constructor <;> linarith only [hf,mul_nonneg hc.1 (sq_nonneg s),w.ubox.2,w.vbox.2]

theorem endpoints {c : ℝ} (w : WindowPlan v u R C) (hb : |b| ≤ 1) (hc : c ∈ Set.Icc (0:ℝ) C)
    (ha : |a| ≤ 0.374) : ∃ l r : ℝ, l ∈ Set.Icc (-0.575:ℝ) (-u) ∧
      r ∈ Set.Icc u 0.575 ∧ -0.4915 ≤ proxy v b c l ∧ proxy v b c r ≤ 0.4915 ∧
      R ≤ volumePoly a l r := by
  have hu := w.ubox
  have hu₀ : 0 ≤ u := by linarith only [hu.1]
  have ht : u ≤ 0.575 := hu.2.trans (by norm_num)
  have hJ : 0 ≤ (0.575^3+u^3)/3 := by positivity
  have hl := (abs_le.mp (short w hb hc (s:=-u) (by rw [abs_neg,abs_of_nonneg hu₀]))).1
  have hr := (abs_le.mp (short w hb hc (s:=u) (abs_of_nonneg hu₀).le)).2
  rcases le_total (-0.4915) (proxy v b c (-0.575)) with he|he
  · refine ⟨-0.575,u,⟨le_rfl,neg_le_neg ht⟩,⟨le_rfl,ht⟩,he,hr,?_⟩
    unfold volumePoly
    have hg := ends_fee (a:=-a) (by rwa [abs_neg]) hJ w.convex
    rw [curvature,neg_sq,← curvature] at hg
    linarith only [hg,w.ends]
  rcases le_total (proxy v b c 0.575) 0.4915 with hf|hf
  · refine ⟨-u,0.575,⟨neg_le_neg ht,le_rfl⟩,⟨ht,le_rfl⟩,hl,hf,?_⟩
    unfold volumePoly
    linarith only [ends_fee ha hJ w.convex,w.ends]
  have hg : Continuous (proxy v b c) := by unfold proxy; fun_prop
  obtain ⟨l,hl₁,hl₂⟩ := intermediate_value_Icc (neg_le_neg ht) hg.continuousOn
    (show -0.4915 ∈ Set.Icc _ _ from ⟨he,hl⟩)
  obtain ⟨r,hr₁,hr₂⟩ := intermediate_value_Icc ht hg.continuousOn
    (show 0.4915 ∈ Set.Icc _ _ from ⟨hr,hf⟩)
  exact ⟨l,r,hl₁,hr₁,hl₂.ge,hr₂.le,interval_mass w hb ha hl₁ hr₁ hl₂ hr₂⟩

theorem WindowPlan.mass (w : WindowPlan v u R C) (h : Branch k z t n)
    (hf : 0.588168 ≤ spanSize (base k) (vals k z) 1) (hc : amplitude k z t n ≤ C) :
    ENNReal.ofReal R ≤ sectionMass k t n v z := by
  obtain ⟨l,r,hl,hr,h₁,h₂,hm⟩ := endpoints w (wave_bound z) ⟨(h.amp hf).1,hc⟩ h.trace_bound
  have hlr : l ≤ r := by linarith only [hl.2,hr.1,w.ubox.1]
  have hi : Set.Icc l r ⊆ Set.Icc (-0.575) 0.575 := Set.Icc_subset_Icc hl.1 hr.2
  have hq := proxy_mono (v:=v) (wave_bound z) (h.amp hf)
  apply (ENNReal.ofReal_le_ofReal hm).trans
  apply h.window_bound hlr (by rw [tube,radius,h.full_reach hf]; exact hi)
  intro s hs
  exact h.in_zone hf w.vbox (abs_le.mpr (hi hs)) (abs_le.mpr
    ⟨h₁.trans (hq (hi (Set.left_mem_Icc.mpr hlr)) (hi hs) hs.1),
     (hq (hi hs) (hi (Set.right_mem_Icc.mpr hlr)) hs.2).trans h₂⟩)

/-- A symmetric interval in the inverse coordinate suffices for either
short-window estimate. The linear part of the density integrates to zero. -/
private theorem Branch.central_mass (h : Branch k z t n) (hv : 0 ≤ v)
    (hr : 0 ≤ r) (hr' : r ≤ 0.337) (hu : r+1.471*r^2+v < 0.4923)
    (hm : R ≤ 2*r-0.078*r^3) : ENNReal.ofReal R ≤ sectionMass k t n v z := by
  have hl := hr'.trans h.reach_ge
  have hi : Set.Icc (-r) r ⊆ tube k z := Set.Icc_subset_Icc (neg_le_neg hl) hl
  apply le_trans _ (h.window_bound (neg_le_self hr) hi ?_)
  · apply ENNReal.ofReal_le_ofReal
    unfold volumePoly curvature
    linarith only [hm,mul_nonneg (sq_nonneg (trace k z t n)) (pow_nonneg hr 3)]
  intro s hs
  refine ⟨h.enter (in_tube.mp (hi hs)),?_⟩
  have he : |s| ≤ r := abs_le.mpr hs
  have hw := h.along_bound (he.trans (hr'.trans (by norm_num)))
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at h₂
  change |along k z t n s+v*wave (dest k z t n (along k z t n s))| < _
  apply (abs_add_le ..).trans_lt
  rw [abs_mul,abs_of_nonneg hv]
  have ha := mul_le_of_le_one_right hv (wave_bound (dest k z t n (along k z t n s)))
  linarith only [ha,he,hw,h₂,hu,abs_sub_abs_le_abs_sub (along k z t n s) s]

theorem Branch.short_mass (h : Branch k z t n) (hv : v ∈ Set.Icc (0:ℝ) 0.062) :
    ENNReal.ofReal 0.595 ≤ sectionMass k t n v z :=
  h.central_mass (r:=0.2986) hv.1 (by norm_num) (by norm_num)
    (by linarith only [hv.2]) (by norm_num)

theorem Branch.steep_short_mass (h : Branch k z t n) (hv : v ∈ Set.Icc (0:ℝ) 0.024) :
    ENNReal.ofReal 0.627 ≤ sectionMass k t n v z :=
  h.central_mass (r:=0.315) hv.1 (by norm_num) (by norm_num)
    (by linarith only [hv.2]) (by norm_num)

theorem Branch.with_credit {θ : ℝ} (h : Branch k z t n) (hv : v ∈ Set.Icc (0:ℝ) 0.062)
    (hr : 0 ≤ R) (hr' : θ ≤ 0.6 ∧ R ≤ 0.952 ∨ v ≤ 0.024 ∧ R ≤ 0.97)
    (hh : θ ≤ spanSize (base k) (vals k z) 1 →
      ENNReal.ofReal R ≤ sectionMass k t n v z) :
    ENNReal.ofReal R * ENNReal.ofReal (credit θ k (liftProjection z)) ≤ sectionMass k t n v z := by
  rw [← ENNReal.ofReal_mul hr,credit,allowance]
  split
  · rename_i hd
    rw [mul_one]
    apply hh
    change θ ≤ productDistance k (liftProjection z) 0 ((1:ℕ):ℤ) at hd
    rw [← height_eq,tape_lift] at hd
    exact hd.trans (div_le_div_of_nonneg_right (log_le_log (Motion.positive _ _) (below_A _ _))
      h.pos.le)
  rcases hr' with ⟨hθ,hr'⟩|⟨hv',hr'⟩
  · rw [ite_eq_left hθ]
    exact (ENNReal.ofReal_le_ofReal (by linarith only [hr'])).trans (h.short_mass hv)
  exact (ENNReal.ofReal_le_ofReal (by split <;> linarith only [hr'])).trans (h.steep_short_mass ⟨hv.1,hv'⟩)

theorem minimum (k : ℝ) : Minimum 0.588168 k 0.06175 0.952 := by
  intro z t n h
  have w : WindowPlan 0.06175 0.409 0.952 0.862 := by constructor <;> norm_num
  apply h.with_credit w.vbox (by norm_num) (by norm_num)
  exact fun hf => w.mass h hf (h.amp hf).2

/-- With a five-eighths first step, the squared slope times M is at most
0.161. This does not require a separate support test on the ticket. -/
theorem Branch.steep (h : Branch k z t n)
    (hs : 0.625 ≤ spanSize (base k) (vals k z) 1) :
    amplitude k z t n ≤ 0.506 := by
  have he := (h.line_bound h.toRetained (show 1 < n by have := h.long; omega)).trans (h.second h.toPace)
  rw [Motion.line_succ,Motion.line_zero,Motion.lag_zero] at he
  let r := slope (vals k z) t n
  have hi : |vals k z 0*r| ≤ 1.000310 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]
  have hp := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs,mul_pow,← sq_abs (vals k z 0)] at hp
  have hu : |r| ≤ 0.01736 := (h.slope_bound h.toRetained).trans h.pivot_small
  have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hv
  have hw := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pw_pos _ _).le (h.mono hs) 2)
    (sq_nonneg r)
  rw [h.pw_size,Glide.A_one,Motion.pw_sq] at hw
  have ha : pw (base k) (2*0.625)*r^2 ≤ 1.002 := by
    linarith only [hw,hv,hp]
  have ht : pw (base k) (-0.25) ≤ 0.16 :=
    h.cert 1 4 4 25 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)
  have hb := mul_le_mul ht ha (mul_nonneg (pw_pos _ _).le (sq_nonneg r)) (by norm_num)
  rw [← mul_assoc,← pw_add,show (-0.25:ℝ)+2*0.625 = 1 by norm_num,pw_one] at hb
  have hm := Motion.second_constant h.kick
  rw [h.base_eq] at hm
  unfold amplitude
  change (2*π)^2*k/2*r^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg r),hb]

theorem broad (k : ℝ) : Minimum 0.625 k 0.0221 0.968 := by
  intro z t n h
  have w : WindowPlan 0.0221 0.423 0.968 0.506 := by constructor <;> norm_num
  apply h.with_credit w.vbox (by norm_num) (by norm_num)
  exact fun hf => w.mass h (by linarith only [hf]) (h.steep hf)

end StandardMapModerateThreshold.Steer

/-!
## From the section estimate to a two-direction counting inequality
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (base)

variable {k s t r : ℝ} {i j n : ℕ} {wide : Bool}
variable {U : Torus}

open Motion (Plane C)

variable {z : Plane}

open Filter
open scoped Topology
variable {p q : Params} {e d : Plane}

open MeasureTheory
open scoped ENNReal
local notation "μ₀" => OAI.StandardMapEntropy.area
variable {a : ℝ}
variable {f g : Torus → ℝ}

structure Price (k : ℝ) (f g : Torus → ℝ) : Prop where
  first : Measurable f
  second : Measurable g
  fin : Integrable f μ₀
  gout : Integrable g μ₀
  low : 0 ≤ f
  base : 0 ≤ g
  high : ∀ U, g U ≤ 1
  valid : ∀ {z : Plane} {t s : ℝ} {n : ℕ}, Branch k z t n → |s| ≤ 0.575 →
    f (liftProjection z) ≤ g (liftProjection (moved k z t n s))

theorem unit_price (k : ℝ) : Price k (fun _ => 1) (fun _ => 1) :=
  ⟨measurable_const,measurable_const,integrable_const _,integrable_const _,fun _ => zero_le_one,
    fun _ => zero_le_one,fun _ => le_rfl,fun _ _ => le_rfl⟩

theorem goal_meas (hk : 0 ≤ k) (i : Request) : MeasurableSet (goal k i) := by
  rw [goal]
  split
  · exact Survey.event_meas hk i.wide _ _
  exact (peak_measurable _ _ _ _).preimage (continuous_torusIter k i.a).measurable

def convertWeight (f : Torus → ℝ) := fun U => ENNReal.ofReal (f U)

theorem converted (hf : Measurable f) : Measurable (convertWeight f) :=
  ENNReal.measurable_ofReal.comp hf

theorem Price.covers (h : Price k f g) (hk : 1550 ≤ K k) (a : ℝ) (p q : Params) :
    Covered k a a p q (convertWeight f)
      ((goal k p.toRequest).indicator (convertWeight g))
      ((goal k q.toRequest).indicator fun _ => 1) := by
  intro e d hd
  have ht := strip_sub _ _ _ _ _ _ hd
  rw [Set.indicator_of_mem (endpt_target hk (valid₁ ht) (side₁ ht)),
    Set.indicator_of_mem (endpt_target hk (valid₂ ht) (side₂ ht)),mul_one,
    endpt_eq hk (valid₁ ht) (side₁ ht)]
  have hb := valid_branch hk (valid₁ ht)
  exact ENNReal.ofReal_le_ofReal (h.valid hb ((hb.inverse (side₁ ht)).1.trans (radius_le _ _)))

structure Estimate (θ k C : ℝ) where
  a : ℝ
  r : ℝ
  rp : 0 ≤ r
  cp : 0 ≤ C
  valid : Minimum θ k a r
  cap : 1 ≤ C * (0.999698 * (r*r)*0.99512)

variable {C₀ θ : ℝ}

def general_estimate (k : ℝ) : Estimate 0.588168 k 1.11 :=
  ⟨0.06175,0.952,by norm_num,by norm_num,minimum k,by norm_num⟩

def weighted_estimate (k : ℝ) : Estimate 0.625 k 1.073 :=
  ⟨0.0221,0.968,by norm_num,by norm_num,broad k,by norm_num⟩

def adjusted (θ k : ℝ) (f : Torus → ℝ) (U : Torus) := reduction θ k U * f U

theorem adjusted_nn (k : ℝ) (hf : 0 ≤ f) : 0 ≤ adjusted θ k f :=
  fun U => mul_nonneg (reduction_mem _ _ _).1 (hf U)

theorem adjusted_int (hk : 0 ≤ k) (hf : Integrable f μ₀) : Integrable (adjusted θ k f) μ₀ := by
  refine hf.mono ((reduction_meas θ hk).aestronglyMeasurable.mul hf.1) (.of_forall fun U => ?_)
  rw [adjusted,norm_mul,Real.norm_eq_abs,abs_of_nonneg (reduction_mem θ k U).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (reduction_mem _ _ _).2

theorem Price.bound (h : Price k f g) (hc : Estimate θ k C₀) (hk : 1550 ≤ K k) (p q : Params) :
    0.999698*(hc.r*hc.r)*(∫ U in both k p q, adjusted θ k f U ∂μ₀) ≤
      (μ₀).real (goal k q.toRequest) * (∫ U in goal k p.toRequest, g U ∂μ₀) := by
  have hm := goal_meas (kick_pos hk).le
  have hi := area_bound hk (converted h.first)
    ((converted h.second).indicator (hm p.toRequest)) (measurable_const.indicator (hm q.toRequest))
    (h.covers hk hc.a p q) hc.valid hc.valid
  rw [lintegral_indicator_const (hm q.toRequest),one_mul,lintegral_indicator (hm p.toRequest)] at hi
  unfold convertWeight at hi
  have hh (U : Torus) : ENNReal.ofReal (reduction θ k U)*ENNReal.ofReal (f U) =
      ENNReal.ofReal (adjusted θ k f U) := (ENNReal.ofReal_mul (reduction_mem θ k U).1).symm
  simp_rw [hh] at hi
  rw [← ofReal_integral_eq_lintegral_ofReal
      (adjusted_int (θ:=θ) (kick_pos hk).le h.fin).integrableOn (.of_forall (adjusted_nn (θ:=θ) k h.low)),
    ← ofReal_integral_eq_lintegral_ofReal h.gout.integrableOn (.of_forall h.base)] at hi
  have he := ENNReal.toReal_mono (by finiteness) hi
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 0.999698),
    ENNReal.toReal_ofReal hc.rp,
    ENNReal.toReal_ofReal (integral_nonneg (adjusted_nn (θ:=θ) k h.low)),ENNReal.toReal_ofReal (integral_nonneg h.base)] at he
  exact he

theorem Price.pair (h : Price k f g) (hc : Estimate θ k C₀) (hk : 1550 ≤ K k) (i j : Request) :
    (∫ U in joint k i j, adjusted θ k f U ∂μ₀) ≤
      C₀ * (μ₀).real (goal k j) * (∫ U in goal k i, g U ∂μ₀) := by
  obtain ⟨p,q,hp,hq,hh⟩ := select_both hk (adjusted_int (θ:=θ) (kick_pos hk).le h.fin) (adjusted_nn (θ:=θ) k h.low) i j
  have he := h.bound hc hk p q
  rw [hp,hq] at he
  have h₀ := mul_le_mul_of_nonneg_right hc.cap (integral_nonneg (μ:=(μ₀).restrict (joint k i j)) (adjusted_nn (θ:=θ) k h.low))
  have h₁ := mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.999698)
    (mul_nonneg hc.rp hc.rp))
  linarith only [h₀,mul_le_mul_of_nonneg_left (h₁.trans he) hc.cp]

end StandardMapModerateThreshold.Steer
