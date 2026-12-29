module

public import StandardMapModerateThreshold.Twist.Reading

/-!
# Restrictions on the fast angle along a selected half-period
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Twist

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y t a r L s R B : ℝ}

open Beam Ripple Swing
open Oscillation (cosine collar zeros)

variable {g f : ℝ → ℝ} {S T : Set ℝ} {q σ w : ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}
variable {c A : ℝ}
variable {F : Track u x} {G : Track v x}

/-- The central band is used for a negative sign and the edge for a positive sign. -/
def Band (σ c A : ℝ) :=
  (σ = 1 ∧ c*A^2 ≤ 3.83) ∨ (σ = -1 ∧ 4.17 ≤ c*A^2)

def Safe (u v : Arm k B) (t : ℝ) :=
  0.018 ≤ |u.Gwave t| ∧ 0.018 ≤ |v.Gwave t|

structure View (F : Track u x) (G : Track v x) (σ c q t : ℝ) : Prop where
  positive : -0.002 ≤ σ*cosine (G.f t)
  coarse : q ≤ 0.74 → σ*v.Fwave t ≤ 0.76
  weak : Safe u v t → σ*cosine (G.f t) ≤ 1.026*q^2+0.0015
  strict : Safe u v t → Band σ c (-(σ*cosine (F.f t))) →
    σ*cosine (G.f t) < -(σ*cosine (F.f t))

theorem Track.Active.same (h : F.Active t) (hy : y ∈ patch x) (hd : |t-y| ≤ margin k)
    (hr : u.regular y r) (hσ : |σ| = 1) (hs : σ*cosine (F.f t) ≤ -0.002) :
    σ*u.term y r < 0 := by
  apply sign_oppose hσ _ (u.same (F.center.bound hy) h.bound hd hr)
  have he := F.toFit.close h.point
  have hh := neg_le_abs (σ*(cosine (F.phase t)-u.Fwave t))
  rw [abs_mul,hσ,one_mul] at hh
  rw [F.flip] at hs
  linarith only [hh.trans he,hs]

theorem Track.Active.err (h : F.Active t) (hy : y ∈ patch x) (hd : |t-y| ≤ margin k)
    (hr : u.regular y r) (hσ : |σ| = 1) (hg : 0.018 ≤ |u.Gwave t|) :
    σ*cosine (F.f t)+(σ*2-0.075)/K k ≤ σ*u.term y r := by
  have he := F.toFit.term_err hy h.point hd h.wave hr hg
  have hh := neg_le_abs (σ*(u.term y r-(cosine (F.phase t)+2/K k)))
  rw [abs_mul,hσ,one_mul] at hh
  rw [F.flip,sub_div,mul_div_assoc]
  linarith only [hh.trans he]

private theorem read {U V L : ℝ} (hd : |σ| = 1) (h : U ≠ 0) (h' : V ≠ 0)
    (he : -2e-7*R ≤ σ*(R^2/V + 1/U + c/L*R)) :
    -2e-7*R ≤ R^2/(σ*V)-1/(-(σ*U))+σ*c/L*R := by
  have hp : σ^2 = 1 := by rw [← sq_abs,hd,one_pow]
  have hn := abs_pos.mp (by rw [hd]; norm_num : 0 < |σ|)
  apply he.trans_eq
  rw [mul_add,mul_add,div_neg,sub_neg_eq_add]
  congr 1
  · congr 1 <;> field_simp <;> simp only [hp,one_mul]
  ring

theorem Reading.coarse {h S T : ℝ} (e : Reading h R c σ S T) (hr : R ≤ 0.74001) :
    T ≤ 0.633 := by
  have ht := e.mul.trans (add_le_add (mul_le_mul (pow_le_pow_left₀ e.rp.le hr 2) e.sc e.sp.le
    (sq_nonneg _)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e.coeff
      e.pos.le) e.sp.le))
  linarith only [ht,mul_le_mul_of_nonneg_left e.sc e.pos.le,e.pos]

theorem Track.Active.visible (h : F.Active t) (hy : y ∈ patch x) (hd : |t-y| ≤ margin k)
    (hr : u.regular y r) (hσ : |σ| = 1) : σ*u.Fwave t ≤ σ*u.term y r+0.126 := by
  have hw := Beam.guarded F.center h.point hy hd h.guarded
  have hs := F.center.bound hy
  have ha : |u.adjust y r| ≤ 191.7 := by
    linarith only [u.ξ_bound (a:=0.7) hs hw (by norm_num) (by norm_num),u.beta_bound hr,
      u.adjusted y r]
  have he : |u.term y r-u.Fwave t| ≤ 0.126 := by
    rw [Arm.term,add_div,add_sub_right_comm]
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos u.kp]
    have hu : |u.adjust y r|/K k ≤ 0.124 := (div_le_iff₀ u.kp).mpr
      (by linarith only [ha,u.hi])
    exact (add_le_add (u.cosine_error hs h.bound hd) hu).trans (by norm_num)
  have hi := neg_le_abs (σ*(u.term y r-u.Fwave t))
  rw [abs_mul,hσ,one_mul] at hi
  linarith only [hi.trans he]

theorem view (h : F.Active t) (e : G.Active t) (hc : c ∈ Icc (0:ℝ) 32)
    (hp : TrialSign u v w x (c*(F.dir*G.dir)) P)
    (hq : F.g t ≤ q*G.g t) (hu : q ∈ Icc (0:ℝ) 1) (hs : Signed P u v t σ)
    (hy : t ∉ vacant u v w x) (hn : t ∉ collar (zeros P) (margin k))
    (ha : σ*cosine (F.f t) ≤ -0.002) : View F G σ c q t := by
  obtain ⟨y,hm,⟨r,s,rfl,hr,ht⟩,hd⟩ := near_hit hy
  have hf := h.guard_near hm hd
  have hg := e.guard_near hm hd
  have hs' := signed_near F.center h.point hm hd h.guarded e.guarded hs hn
  have he := hs'.symm.at_hit F.upper F.center hm (by rw [add_comm]; exact hp.swap) hg hf ht hr
  rw [mul_assoc c _ (orient ..),mul_comm F.dir G.dir,e.orient_eq h hm hd,mul_one] at he
  have hw := h.comp e hm hd hq hu.1 hu.2
  have ho : Reading (K k) (Beam.ratio v u y) c σ (-(σ*u.term y r)) (σ*v.term y s) := by
    have hi := u.cap (F.center.bound hm) (guarded F.center h.point hm hd h.guarded) hr
    refine ⟨u.hi,F.upper,hs.1,hc.1,hc.2,ratio_pos hg hf,
      hw.trans (add_le_add hu.2 (div_le_div_of_nonneg_right (by norm_num) u.kp.le)),
      neg_pos.mpr (h.same hm hd hr hs.1 ha),?_,?_,read hs.1 (u.term_ne hr) (v.term_ne ht) he⟩
    · apply (neg_le_abs _).trans
      rw [abs_mul,hs.1,one_mul]; exact hi
    exact mul_ne_zero (abs_ne_zero.mp (by rw [hs.1]; norm_num)) (v.term_ne ht)
  have hx : -(σ*cosine (F.f t)) ≤ 1 := by
    apply (neg_le_abs _).trans
    rw [abs_mul,hs.1,one_mul]; exact abs_cos_le_one _
  have hy (hh : Safe u v t) :
      -(σ*u.term y r) ≤ -(σ*cosine (F.f t))+(0.075-σ*2)/K k := by
    have hi := h.err hm hd hr hs.1 hh.1
    rw [sub_div] at hi ⊢
    linarith only [hi]
  refine ⟨le_of_not_gt (fun hh => ho.pos.not_ge (e.same hm hd ht hs.1 hh.le).le),?_,?_,?_⟩
  · intro hr
    have hy : 0.0003/K k ≤ 0.00001 := (div_le_iff₀ u.kp).mpr (by linarith only [u.hi])
    linarith only [e.visible hm hd ht hs.1,ho.coarse (by linarith only [hw,hr,hy])]
  · intro hh
    have hi : (0.075-σ*2)/K k ≤ 0.0014 := by
      rw [div_le_iff₀ u.kp]
      linarith only [u.hi,(abs_le.mp hs.1.le).1]
    have hu' : 0.0003/K k ≤ 0.000002 := (div_le_iff₀ u.kp).mpr (by linarith only [u.hi])
    apply ho.weak (by linarith only [hy hh,hx,hi]) _ (hw.trans (add_le_add_right hu' _)) hu
    apply le_trans _ (e.err hm hd ht hs.1 hh.2)
    rw [sub_div] at hi ⊢
    linarith only [hi]
  exact fun hh hb => ho.strict (by linarith only [ha]) hx (hy hh) (e.err hm hd ht hs.1 hh.2) hb

end StandardMapModerateThreshold.Twist

/-!
## Measuring time in increasing phase coordinates
-/

namespace StandardMapModerateThreshold.Twist

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b s B : ℝ}

open Beam Ripple Swing
open Oscillation (Curve len len_integral)

variable {g f : ℝ → ℝ} {S T : Set ℝ} {q : ℝ}
variable {u v : Arm k B}
variable {F : Track u x} {G : Track v x}

def span (g : ℝ → ℝ) (S : Set ℝ) (a b : ℝ) := ∫ z in Ioo a b, g z * mask S z

theorem mask_in (h : z ∈ S) : mask S z = 1 := indicator_of_mem h (1:ℝ → ℝ)

theorem mask_out (h : z ∉ S) : mask S z = 0 := indicator_of_notMem h _

theorem mask_nn (S : Set ℝ) (z : ℝ) : 0 ≤ mask S z := by
  by_cases hz : z ∈ S
  · rw [mask_in hz]; norm_num
  rw [mask_out hz]

namespace SpanWeight

variable (h : Curve f g a b)
include h

theorem int (hS : MeasurableSet S) :
    IntegrableOn (fun z => g z * mask S z) (Ioo a b) := by
  have hm : (fun z => g z * mask S z) = S.indicator g := by
    ext z
    by_cases hz : z ∈ S
    · rw [mask_in hz,indicator_of_mem hz,mul_one]
    rw [mask_out hz,indicator_of_notMem hz,mul_zero]
  rw [hm]; exact h.int.indicator hS

theorem nn (S : Set ℝ) : 0 ≤ span g S a b := by
  exact setIntegral_nonneg measurableSet_Ioo fun z hz =>
    mul_nonneg (h.pos z (Ioo_subset_Icc_self hz)).le (mask_nn S z)

theorem full (hS : MeasurableSet S) (he : Ioo a b ⊆ S) : f b-f a ≤ span g S a b := by
  rw [← h.length]
  apply setIntegral_mono_on h.int (int h hS) measurableSet_Ioo
  intro z hz
  rw [mask_in (he hz),mul_one]

omit h in
theorem empty (he : ∀ z ∈ Ioo a b, z ∉ S) : span g S a b = 0 := by
  have hh : EqOn (fun z => g z * mask S z) (fun _ => 0) (Ioo a b) :=
    fun z hz => by dsimp; rw [mask_out (he z hz),mul_zero]
  rw [span,setIntegral_congr_fun measurableSet_Ioo hh,integral_zero]

theorem tiles (hS : MeasurableSet S) : Tiles (span g S) a b := by
  apply Tiles.integral
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.ab]
  exact int h hS

theorem mono (hS : MeasurableSet S) (hT : MeasurableSet T)
    (he : ∀ z ∈ Ioo a b, z ∈ S → z ∈ T) : span g S a b ≤ span g T a b := by
  apply setIntegral_mono_on (int h hS) (int h hT) measurableSet_Ioo
  intro z hz
  apply mul_le_mul_of_nonneg_left _ (h.pos z (Ioo_subset_Icc_self hz)).le
  by_cases hm : z ∈ S
  · rw [mask_in hm,mask_in (he z hz hm)]
  rw [mask_out hm]; exact (mask_nn T z)

theorem union (hS : MeasurableSet S) (hT : MeasurableSet T) :
    span g (S ∪ T) a b ≤ span g S a b + span g T a b := by
  rw [span,span,span,← integral_add (int h hS) (int h hT)]
  apply setIntegral_mono_on (int h (hS.union hT)) ((int h hS).add (int h hT)) measurableSet_Ioo
  intro z hz
  simp only [Pi.add_apply,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h.pos z (Ioo_subset_Icc_self hz)).le
  by_cases hm : z ∈ S ∪ T
  · rw [mask_in hm]
    rcases hm with hm|hm
    · rw [mask_in hm]; exact le_add_of_nonneg_right (mask_nn T z)
    rw [mask_in hm]; exact le_add_of_nonneg_left (mask_nn S z)
  rw [mask_out hm]; exact add_nonneg (mask_nn S z) (mask_nn T z)

theorem sub (hS : MeasurableSet S) (hs : a ≤ s) (ht : t ≤ b) (hst : s ≤ t) :
    span g S s t ≤ span g S a b := by
  have hl := tiles h hS
  linarith only [hl le_rfl hs (hst.trans ht) le_rfl,hl hs hst ht le_rfl,
    nn (h.sub le_rfl (hst.trans ht) hs) S,nn (h.sub (hs.trans hst) le_rfl ht) S]

theorem by_rate (hS : MeasurableSet S) {F G : ℝ → ℝ} (e : Curve F G a b)
    (he : ∀ z ∈ Ioo a b, g z ≤ q*G z) : span g S a b ≤ q*span G S a b := by
  rw [span,span,← integral_const_mul]
  apply setIntegral_mono_on (int h hS) ((int e hS).const_mul _) measurableSet_Ioo
  intro z hz
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (he z hz) (mask_nn _ _)

theorem le (hS : MeasurableSet S) {F G : ℝ → ℝ} (e : Curve F G a b)
    (he : ∀ z ∈ Ioo a b, g z ≤ G z) : span g S a b ≤ span G S a b := by
  simpa only [one_mul] using by_rate h hS e (q:=1) (by simpa only [one_mul] using he)

theorem right {F G : ℝ → ℝ} (e : Curve F G a b)
    (he : ∀ z ∈ Ioo a b, g z ≤ q*G z) : f b-f a ≤ q*(F b-F a) := by
  rw [← h.length,← e.length,← integral_const_mul]
  exact setIntegral_mono_on h.int (e.int.const_mul _) measurableSet_Ioo he

theorem pull (hT : MeasurableSet T) (hS : MeasurableSet S)
    (he : ∀ z ∈ Ioo a b, z ∈ S → f z ∈ T) : span g S a b ≤ len T (f a) (f b) := by
  rw [len_integral hT,← h.coord]
  apply setIntegral_mono_on (int h hS) (h.int_weight (mask_pay hT)) measurableSet_Ioo
  intro z hz
  apply mul_le_mul_of_nonneg_left _ (h.pos z (Ioo_subset_Icc_self hz)).le
  change mask S z ≤ mask T (f z)
  by_cases hm : z ∈ S
  · rw [mask_in hm,mask_in (he _ hz hm)]
  rw [mask_out hm]; exact mask_nn _ _

end SpanWeight

end StandardMapModerateThreshold.Twist

/-!
## Transport along the third phase
-/

namespace StandardMapModerateThreshold.Twist

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b s B : ℝ}

open Beam Ripple Swing
open Oscillation (Curve cosine)

variable {f : ℝ → ℝ}
variable {u v : Arm k B}
variable {F : Track u x} {G : Track v x}

def defect (u : Arm k B) := {t | 0.024 ≤ |u.Fwave t| ∧ |u.Gwave t| ≤ 0.018}

def raw (u : Arm k B) (z : ℝ) := potential k (u.F z)*(K k*u.flux z)-u.rate z

def density (u : Arm k B) (z : ℝ) := |raw u z|/(K k * |u.Fwave z|)

theorem f_cont (u : Arm k B) : Continuous u.F :=
  continuous_iff_continuousAt.mpr fun z => (u.F_deriv z).hasDerivAt.continuousAt

theorem fw_cont (u : Arm k B) : Continuous u.Fwave := by
  have := f_cont u
  unfold Arm.Fwave cosine; fun_prop

theorem defect_meas (u : Arm k B) : MeasurableSet (defect u) := by
  have hh : Continuous u.G :=
    continuous_iff_continuousAt.mpr fun z => (u.G_deriv z).hasDerivAt.continuousAt
  have hg : Continuous u.Gwave := by unfold Arm.Gwave cosine; fun_prop
  exact ((isClosed_le continuous_const (fw_cont u).abs).inter
    (isClosed_le hg.abs continuous_const)).measurableSet

theorem raw_cont (u : Arm k B) : Continuous (raw u) := by
  have hi := f_cont u
  have hj := u.flux_cont
  have hh := u.rate_cont
  unfold raw potential; fun_prop

theorem Track.Active.pace_pos (h : F.Active t) : 0 < pace u t :=
  mul_pos u.kp ((mul_pos (by norm_num) u.posρ).trans_le h.low)

theorem Track.Active.raw_le (h : F.Active t) :
    |raw u t - K k*u.Fwave t*(K k*u.flux t)| ≤ 0.0013 * K k * pace u t := by
  have hr : u.rate t ≤ 12*|u.flux t| := by
    linarith only [flux_lo (u:=u) h.bound,
      mul_le_mul_of_nonneg_right h.wave (u.rate_pos h.bound).le,u.rate_pos h.bound]
  have hi : u.rate t ≤ 0.008*pace u t := by
    rw [pace]; linarith only [hr,abs_nonneg (u.flux t),mul_le_mul_of_nonneg_right u.hi (abs_nonneg (u.flux t))]
  have he : raw u t - K k*u.Fwave t*(K k*u.flux t) = 2*(K k*u.flux t)-u.rate t := by
    rw [raw,show potential k (u.F t) = 2+K k*u.Fwave t from rfl]; ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos u.kp,abs_of_pos (u.rate_pos h.bound),
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  change 2*pace u t+u.rate t ≤ _
  linarith only [hi,mul_le_mul_of_nonneg_right u.hi h.pace_pos.le,h.pace_pos]

theorem Track.Active.density_range (h : F.Active t) (ht : 0.024 ≤ |u.Fwave t|) :
    0.945 * pace u t ≤ density u t ∧ density u t ≤ 1.055 * pace u t := by
  have hp : 0 < K k * |u.Fwave t| := mul_pos u.kp (lt_of_lt_of_le (by norm_num) ht)
  have he := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans h.raw_le)
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos u.kp] at he
  change _ ≤ |raw u t|-K k*|u.Fwave t| *pace u t ∧ |raw u t|-K k*|u.Fwave t| *pace u t ≤ _ at he
  rw [density,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right ht (mul_pos u.kp h.pace_pos).le,mul_pos u.kp h.pace_pos,he.1,he.2]

theorem raw_orient (h : F.On a b) (hab : a ≤ b) (hw : ∀ z ∈ Icc a b, 0.024 ≤ |u.Fwave z|) :
    ∃ f, Curve f (fun z => |raw u z|) a b ∧ ∀ z, cosine (f z) = u.Gwave z := by
  have hp (t : ℝ) (ht : t ∈ Icc a b) : 0 < |raw u t| := by
    have he := (mul_pos (by norm_num) (h t ht).pace_pos).trans_le
      ((h t ht).density_range (hw _ ht)).1
    exact (abs_nonneg _).lt_of_ne fun hh => by
      rw [density,← hh,zero_div] at he; exact lt_irrefl _ he
  have hh (z : ℝ) (hz : z ∈ Icc a b) := same_sign (raw_cont u)
    (left_mem_Icc.mpr hab) hz (fun z hz => abs_pos.mp (hp _ hz))
  rcases (abs_pos.mp (hp a (left_mem_Icc.mpr hab))).lt_or_gt with he|he
  · refine ⟨fun z => -u.G z,⟨hab,?_,(raw_cont _).abs.continuousOn,hp⟩,?_⟩
    · intro z hz
      have hi : raw u z < 0 := lt_of_not_ge fun hi =>
        (hh _ hz).not_ge (mul_nonpos_of_nonpos_of_nonneg he.le hi)
      rw [abs_of_neg hi]; exact (u.G_deriv z).hasDerivAt.neg
    intro z; dsimp; rw [cosine,mul_neg,cos_neg]; rfl
  refine ⟨u.G,⟨hab,?_,(raw_cont _).abs.continuousOn,hp⟩,fun z => rfl⟩
  intro z hz
  have hi : 0 < raw u z := lt_of_not_ge fun hi =>
    (hh _ hz).not_ge (mul_nonpos_of_nonneg_of_nonpos he.le hi)
  rw [abs_of_pos hi]; exact (u.G_deriv z).hasDerivAt

theorem density_cont (u : Arm k B) (hw : ∀ z ∈ Icc a b, 0.024 ≤ |u.Fwave z|) :
    ContinuousOn (density u) (Icc a b) :=
  (raw_cont u).abs.continuousOn.div (continuousOn_const.mul (fw_cont u).abs.continuousOn)
    (fun _ hz => (mul_pos u.kp (lt_of_lt_of_le (by norm_num) (hw _ hz))).ne')

theorem density_var (h : F.On a b) (hab : a ≤ b)
    (hw : ∀ z ∈ Icc a b, 0.024 ≤ |u.Fwave z|)
    (hq : MonotoneOn (fun z => |u.Fwave z|) (Icc a b) ∨
      AntitoneOn (fun z => |u.Fwave z|) (Icc a b)) :
    Variation (fun z => density u z / |raw u z|) a b 0.027 := by
  obtain ⟨_,hg,_⟩ := raw_orient h hab hw
  have hp (z : ℝ) (hz : z ∈ Icc a b) : 0 < K k* |u.Fwave z| :=
    mul_pos u.kp (lt_of_lt_of_le (by norm_num) (hw _ hz))
  have he (z : ℝ) (hz : z ∈ Icc a b) :
      density u z/|raw u z| = 1/(K k * |u.Fwave z|) := by
    rw [density,div_right_comm,div_self (hg.pos _ hz).ne']
  rw [show (0.027:ℝ) = 0.027+0*(b-a) by ring]
  apply from_left hab ((density_cont _ hw).div hg.cont (fun z hz => (hg.pos _ hz).ne'))
    _ le_rfl
  · have hh {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
        (hle : |u.Fwave s| ≤ |u.Fwave t|) :
        density u t/|raw u t|-density u s/|raw u s| ≤ 0 := by
      rw [he _ hs,he _ ht]
      exact sub_nonpos.mpr <| one_div_le_one_div_of_le (hp _ hs)
        (mul_le_mul_of_nonneg_left hle u.kp.le)
    rcases hq with hq|hq
    · exact Or.inl fun _ hs _ ht hst => by rw [zero_mul]; exact hh hs ht (hq hs ht hst)
    exact Or.inr fun _ hs _ ht hst => by rw [zero_mul]; exact hh ht hs (hq hs ht hst)
  intro z hz
  rw [Pi.div_apply,he _ hz]
  exact ⟨(one_div_pos.mpr (hp _ hz)).le,(div_le_iff₀ (hp _ hz)).mpr (by
    linarith only [mul_le_mul u.hi (hw z hz) (by norm_num) u.kp.le])⟩

end StandardMapModerateThreshold.Twist

/-!
## A local bound for nearly singular third phases
-/

namespace StandardMapModerateThreshold.Twist

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b s D B : ℝ}

open Beam Ripple Swing
open Oscillation (Curve cosine thin thin_meas)

variable {g f W φ : ℝ → ℝ} {S : Set ℝ} {p q : ℝ}
variable {u : Arm k B} {P : Polynomial ℝ}
variable {F : Track u x}

theorem contour (hc : Curve f (pace u) a b)
    (he : ∀ z, cosine (f z) = u.Fwave z) (h : F.On a b)
    (hq : Quarter f a b) (hw : ∀ z ∈ Icc a b, 0.024 ≤ |u.Fwave z|) :
    span (pace u) (defect u) a b ≤ 0.0129*(f b-f a)+0.000164 := by
  have hm : Width 0.018 0.0115 := Width.cube (by norm_num) (by norm_num) (by norm_num)
  have hh := hm.mass (by norm_num)
  obtain ⟨φ,hg,hg'⟩ := raw_orient h hc.ab hw
  have hv := density_var h hc.ab hw (by simpa only [Quarter,he] using hq)
  have hl := hh.integral (W:=density u) hg hv (density_cont _ hw)
  have hd : IntegrableOn (density u) (Ioo a b) :=
    (density_cont _ hw).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hd' : IntegrableOn (fun z => density u z * mask (thin 0.018) (φ z)) (Ioo a b) := by
    have hi : AEMeasurable (fun z => mask (thin 0.018) (φ z)) (volume.restrict (Ioo a b)) :=
      (mask_pay (thin_meas _)).meas.comp_aemeasurable
        ((hg.continuous.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo)
    apply Integrable.mono' (Integrable.norm hd)
      (hd.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    filter_upwards with z
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (mask _ _),abs_of_nonneg (mask_nn _ _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (mask_bound _ _)
  have hu : (∫ z in Ioo a b, density u z) ≤ 1.055*(f b-f a) := by
    rw [← hc.length,← integral_const_mul]
    exact setIntegral_mono_on hd (hc.int.const_mul _) measurableSet_Ioo fun _ hz =>
      ((h _ (Ioo_subset_Icc_self hz)).density_range (hw _ (Ioo_subset_Icc_self hz))).2
  have hs : 0.945 * span (pace u) (defect u) a b ≤
      ∫ z in Ioo a b, density u z * mask (thin 0.018) (φ z) := by
    rw [span,← integral_const_mul]
    apply setIntegral_mono_on ((SpanWeight.int hc (defect_meas u)).const_mul _) hd'
      measurableSet_Ioo
    intro z hz
    have hz' := Ioo_subset_Icc_self hz
    have hn := ((h _ hz').density_range (hw _ hz')).1
    by_cases hy : z ∈ defect u
    · have ht : φ z ∈ thin 0.018 := by
        rw [Oscillation.thin,mem_ofPred_eq,hg']
        exact hy.2
      rw [mask_in hy,mask_in ht,mul_one,mul_one]; exact hn
    rw [mask_out hy,mul_zero,mul_zero]
    exact mul_nonneg ((mul_nonneg (by norm_num) (hc.pos _ hz').le).trans hn) (mask_nn _ _)
  linarith only [hl,hs,hu,hc.ends]

theorem tiles_delta (f : ℝ → ℝ) (a b : ℝ) : Tiles (fun s t => f t-f s) a b :=
  fun _ _ _ _ _ _ _ => by dsimp; abel

theorem contour_bound (hc : Curve f (pace u) a b)
    (he : ∀ z, cosine (f z) = u.Fwave z) (h : F.On a b) :
    span (pace u) (defect u) a b ≤ 0.01356*(f b-f a)+0.000328 := by
  obtain ⟨P,hp,hP⟩ := quarters hc
  let D := fun s t => span (pace u) (defect u) s t - 0.0129*(f t-f s)
  have hd : Tiles D a b :=
    (SpanWeight.tiles hc (defect_meas _)).minus ((tiles_delta f a b).scale _)
  have hq : D a b ≤ (4*(f b-f a)+2)*0.000164+0*(b-a) := by
    apply hd.per hc.ab P (by norm_num) (by linarith only [hp])
    intro s t hs hst ht ho
    have hv := hP hs hst ht ho
    rw [zero_mul,add_zero]
    apply (hd.sub hs ht).trim (S:={z | 0.024 ≤ |u.Fwave z|}) hst (by norm_num)
      (isClosed_le continuous_const (fw_cont _).abs)
    · intro p hp q hq hx hy z hz
      have hh := hv.crest p hp q hq z hz
      simp only [he] at hh
      exact (le_min hx hy).trans hh
    · intro p q hx hx' hy hn
      unfold D
      rw [SpanWeight.empty (S:=defect u) (a:=p) (b:=q) (fun z hz h => hn _ hz h.1),zero_sub]
      exact neg_nonpos.mpr <| mul_nonneg (by norm_num)
        (sub_nonneg.mpr (hc.sub (hs.trans hx) (hy.trans ht) hx').ends)
    intro p q hx hx' hy hn
    have ha := hs.trans hx
    have hb := hy.trans ht
    unfold D
    linarith only [contour (hc.sub ha hb hx') he (h.sub ha hb) (hv.sub hx hy)
      (fun z hz => hn hz)]
  unfold D at hq
  linarith only [hq,hc.ends]

theorem Track.Active.tempo (h : F.Active t) :
    F.g t ≤ 1.000001 * pace u t ∧ pace u t ≤ 1.000001 * F.g t := by
  have he : |F.g t-pace u t| ≤ 2e-9 := h.g_error
  constructor <;> linarith only [h.min_speed,(abs_le.mp he).1,(abs_le.mp he).2]

theorem Track.On.defect_bound (h : F.On a b) (hab : a ≤ b) :
    span F.g (defect u) a b ≤ 0.01357*(F.f b-F.f a)+0.000329 := by
  have hs := h _ (left_mem_Icc.mpr hab)
  obtain ⟨f,hf,he⟩ := orientation (u:=u)
    ⟨F.center,hab,hs.point,(h _ (right_mem_Icc.mpr hab)).point⟩
    (fun z hz => abs_pos.mp ((mul_pos (by norm_num) u.posρ).trans_le (h _ hz).low))
  have hc := h.curve hab
  have hh := SpanWeight.by_rate hc (defect_meas u) hf (q:=1.000001)
    (fun _ hz => (h _ (Ioo_subset_Icc_self hz)).tempo.1)
  have hi := SpanWeight.right hf hc (q:=1.000001)
    (fun _ hz => (h _ (Ioo_subset_Icc_self hz)).tempo.2)
  linarith only [contour_bound hf he h,hh,hi,hc.ends]

theorem Track.Active.safe (h : F.Active t) (he : t ∉ defect u)
    (hx : 0.025 ≤ |cosine (F.f t)|) : 0.018 ≤ |u.Gwave t| := by
  rw [F.flip] at hx
  apply le_of_not_gt fun hh => he ⟨?_,hh.le⟩
  linarith only [hx,abs_sub_abs_le_abs_sub (cosine (F.phase t)) (u.Fwave t),
    F.toFit.close h.point]

end StandardMapModerateThreshold.Twist
