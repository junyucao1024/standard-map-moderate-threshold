module

public import StandardMapModerateThreshold.Scorecard.Total

/-!
# A one-sided summation lemma for weights of bounded variation
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Abel

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k z t a b r s C R D B : ℝ} {n : ℕ}

open Beam Ripple Swing Twist

variable {W φ : ℝ → ℝ} {d δ : ℝ}
variable {u : Arm k B}

open Turn

variable {R Z : ℝ → ℝ} {D : ℝ → ℝ → ℝ}

/-- Maximum accumulated positive excess after subtracting the changes of rank. -/
theorem balance (hd : 0 ≤ d) (h : Tiles D a b)
    (hh : ∀ ⦃s t⦄, a ≤ s → s ≤ t → t ≤ b → D s t ≤ d + (R t-R s)) :
    ∃ Z : ℝ → ℝ, (∀ t ∈ Icc a b, Z t ∈ Icc 0 d) ∧
      ∀ ⦃s t⦄, a ≤ s → s ≤ t → t ≤ b → D s t ≤ Z t-Z s+(R t-R s) := by
  let Y := fun t => (fun s => D s t-(R t-R s)) '' Icc a t
  have cap (t : ℝ) (ht : t ≤ b) : ∀ z ∈ Y t, z ≤ d := by
    rintro _ ⟨s,hs,rfl⟩
    linarith only [hh hs.1 hs.2 ht]
  have inY (t : ℝ) (ht : t ∈ Icc a b) : 0 ∈ Y t := by
    refine ⟨t,right_mem_Icc.mpr ht.1,?_⟩
    linarith only [h ht.1 (le_refl t) (le_refl t) ht.2]
  refine ⟨fun t => sSup (Y t),fun t ht =>
    ⟨le_csSup ⟨d,cap _ ht.2⟩ (inY _ ht),Real.sSup_le (cap _ ht.2) hd⟩,?_⟩
  intro s t hs hst ht
  have hu : sSup (Y s) ≤ sSup (Y t)-D s t+(R t-R s) := by
    apply csSup_le ⟨0,inY s ⟨hs,hst.trans ht⟩⟩
    rintro _ ⟨u,hu,rfl⟩
    have hy : D u t-(R t-R u) ∈ Y t :=
      ⟨u,⟨hu.1,hu.2.trans hst⟩,rfl⟩
    linarith only [le_csSup (show BddAbove (Y t) from ⟨d,cap _ ht⟩) hy,h hu.1 hu.2 hst ht]
  linarith only [hu]

theorem extend (h : Tiles D a b) (hab : a ≤ b) (hδ : 0 < δ)
    (hl : ∀ ⦃s t⦄, a ≤ s → s ≤ t → t ≤ b → t-s < δ → D s t ≤ 0) :
    D a b ≤ 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(b-a)/δ)
  have step (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (hw : 2*(t-a) ≤ n*δ) : D a t ≤ 0 := by
    induction n generalizing t with
    | zero =>
      rw [Nat.cast_zero,zero_mul] at hw
      exact hl le_rfl ht.1 ht.2 (by linarith only [hw,hδ])
    | succ n ih =>
      rcases le_total (2*(t-a)) δ with hh|hh
      · exact hl le_rfl ht.1 ht.2 (by linarith only [hh,hδ])
      have hs : a ≤ t-δ/2 := by linarith only [hh]
      have hs' : t-δ/2 ≤ t := by linarith only [hδ]
      rw [h le_rfl hs hs' ht.2]
      rw [Nat.cast_succ] at hw
      exact add_nonpos (ih _ ⟨hs,hs'.trans ht.2⟩ (by linarith only [hw]))
        (hl hs hs' ht.2 (by linarith only [hδ]))
  exact step n b (right_mem_Icc.mpr hab) ((div_lt_iff₀ hδ).mp hn).le

def bound (W Z φ R : ℝ → ℝ) (d C t : ℝ) :=
  W t*Z t + d*(φ t-W t)/2 + C*R t

theorem control (h : Tracks W φ a b) (hR : Monotone R)
    (hw : ∀ z ∈ Icc a b, W z ≤ C) (he : ∀ z ∈ Icc a b, Z z ∈ Icc 0 d)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hh : r ≤ Z t-Z s+(R t-R s)) :
    W s*r ≤ bound W Z φ R d C t - bound W Z φ R d C s := by
  have hv := h.step _ hs _ ht hst
  have h₁ := (abs_le.mp hv).1
  have h₂ := (abs_le.mp hv).2
  have hm : 0 ≤ φ t-φ s-(W t-W s) := by linarith only [h₂]
  have hl : 0 ≤ φ t-φ s+(W t-W s) := by linarith only [h₁]
  unfold bound
  linarith only [mul_le_mul_of_nonneg_left hh (h.nn _ hs),
    mul_le_mul_of_nonneg_right (hw _ hs) (sub_nonneg.mpr (hR hst)),
    mul_nonneg hm (sub_nonneg.mpr (he _ ht).2),mul_nonneg hl (he _ ht).1]

theorem endpoint (h : Tracks W φ a b) (he : ∀ z ∈ Icc a b, Z z ∈ Icc 0 d) :
    bound W Z φ R d C b - bound W Z φ R d C a ≤
      d * Ripple.cost W φ a b + C*(R b-R a) := by
  have ht := right_mem_Icc.mpr h.ab
  have hs := left_mem_Icc.mpr h.ab
  unfold bound Ripple.cost
  linarith only [mul_nonneg (h.nn _ hs) (he _ hs).1,mul_le_mul_of_nonneg_left (he _ ht).2
    (h.nn _ ht)]

end StandardMapModerateThreshold.Abel

/-!
## One-sided bounds with a separate charge for jumps
-/

namespace StandardMapModerateThreshold.Abel

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k z t a b s C R : ℝ} {hk : 1550 ≤ K k}

open Beam Ripple Swing Twist

variable {g f W φ : ℝ → ℝ} {d δ E : ℝ}

open Turn

variable {R Z : ℝ → ℝ} {e : ℝ}

theorem local_bound (hg : IntervalIntegrable g volume a b)
    (hw : ContinuousOn W (Icc a b)) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b)
    (he : ∀ z ∈ Ioo s t, |W z-W s| < e) :
    (∫ z in Ioo s t, W z*g z) ≤
      W s*(∫ z in Ioo s t, g z) + e*(∫ z in Ioo s t, |g z|) := by
  have hab := hs.trans (hst.trans ht)
  have hh : IntegrableOn g (Ioo s t) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hg).mono_set (Ioo_subset_Ioo hs ht)
  have hi : IntegrableOn (fun z => W z*g z) (Ioo s t) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
      (hg.continuousOn_mul (g:=W) (by rwa [uIcc_of_le hab]))).mono_set (Ioo_subset_Ioo hs ht)
  have ha : IntegrableOn (fun z => |g z|) (Ioo s t) := hh.abs
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hh.const_mul _) (ha.const_mul _)]
  apply setIntegral_mono_on hi ((hh.const_mul _).add (ha.const_mul _)) measurableSet_Ioo
  intro z hz
  simp only [Pi.add_apply]
  have hm := le_abs_self ((W z-W s)*g z)
  rw [abs_mul] at hm
  linarith only [hm,mul_le_mul_of_nonneg_right (he z hz).le (abs_nonneg (g z))]

theorem approximate (hv : Tracks W φ a b)
    (hR : Monotone R) (hw : ∀ z ∈ Icc a b, W z ≤ C)
    (hg : IntervalIntegrable g volume a b) (hd : 0 ≤ d)
    (hh : ∀ ⦃s t⦄, a ≤ s → s ≤ t → t ≤ b → (∫ z in Ioo s t, g z) ≤ d+(R t-R s))
    (he : 0 < e) :
    (∫ z in Ioo a b, W z*g z) ≤ d*Ripple.cost W φ a b + C*(R b-R a) +
      e*(∫ z in Ioo a b, |g z|) := by
  obtain ⟨Z,hZ,h⟩ := balance hd (Tiles.integral hg) hh
  let f := bound W Z φ R d C
  have hi := hg.continuousOn_mul (g:=W) (by rw [uIcc_of_le hv.ab]; exact hv.cont)
  have ha : IntervalIntegrable (fun z => |g z|) volume a b := hg.abs
  have ht := ((Tiles.integral hi).minus
    (tiles_delta f a b)).minus ((Tiles.integral ha).scale e)
  obtain ⟨δ,hδ,hl⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hv.cont) e he
  have hr := extend ht hv.ab hδ (by
    intro s t hs hst ht hst'
    have hs' : s ∈ Icc a b := ⟨hs,hst.trans ht⟩
    have hk := control hv hR hw hZ hs' ⟨hs.trans hst,ht⟩ hst (h hs hst ht)
    have hu := local_bound hg hv.cont hs hst ht (e:=e) (by
      intro z hz
      have hi := hl z (Ioo_subset_Icc_self (Ioo_subset_Ioo hs ht hz)) s hs' (by
        rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hz.1)]; linarith only [hz.2,hst'])
      rwa [Real.dist_eq] at hi)
    dsimp only [f]
    linarith only [hk,hu])
  dsimp only [f] at hr
  linarith only [hr,endpoint (C:=C) (R:=R) hv hZ]

theorem integral (hv : Variation W a b E)
    (hR : Monotone R) (hw : ∀ z ∈ Icc a b, W z ≤ C)
    (hg : IntervalIntegrable g volume a b) (hd : 0 ≤ d)
    (hh : ∀ ⦃s t⦄, a ≤ s → s ≤ t → t ≤ b → (∫ z in Ioo s t, g z) ≤ d+(R t-R s)) :
    (∫ z in Ioo a b, W z*g z) ≤ d*E + C*(R b-R a) := by
  obtain ⟨φ,hv,hc⟩ := hv
  apply le_of_forall_pos_le_add
  intro ε hε
  let I := ∫ z in Ioo a b, |g z|
  have hi : 0 ≤ I := integral_nonneg (fun _ => abs_nonneg _)
  have hp : 0 < I+1 := by linarith only [hi]
  have he := div_pos hε hp
  apply (approximate hv hR hw hg hd hh he).trans
  apply add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hc hd) _)
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le).trans_eq
    (div_mul_cancel₀ ε hp.ne')

end StandardMapModerateThreshold.Abel

/-!
## Charging a phase estimate in the time coordinate
-/

namespace StandardMapModerateThreshold.Abel

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b s C R D B : ℝ}

open Beam Ripple Swing Twist
open Oscillation (len len_integral)

variable {g : ℝ → ℝ} {S : Set ℝ} {p μ : ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}
variable {F : Track u x} {G : Track v x}
open Turn

variable {R Q D : Polynomial ℝ}
open Scorecard (Metering rank rank_mono price price_mono phase_bound)

def debit (P Q R D : Polynomial ℝ) (z : ℝ) :=
  price P Q R z + 0.124043 * rank D z

theorem debit_mono (P Q R D : Polynomial ℝ) : Monotone (debit P Q R D) := by
  intro s t h
  unfold debit; linarith only [price_mono P Q R h,rank_mono D h]

def due (p : ℝ) (u : Arm k B) (S : Set ℝ) (z : ℝ) :=
  p*pace u z - pace u z * mask S z

theorem due_int (p : ℝ) (u : Arm k B) (hm : MeasurableSet S) (a b : ℝ) :
    IntervalIntegrable (due p u S) volume a b := by
  have he : IntervalIntegrable (pace u) volume a b := (continuous_const.mul u.flux_cont.abs : Continuous (pace u)).intervalIntegrable a b
  have hi : IntervalIntegrable (fun z => pace u z * mask S z) volume a b :=
    ((mask_pay hm).interval _ _).continuousOn_mul
      (continuous_const.mul u.flux_cont.abs).continuousOn
  exact (he.const_mul _).sub hi

theorem due_le (ha : F.Active z) (S : Set ℝ) :
    due 0.14822 u S z ≤ 0.148232 * F.g z-F.g z * mask S z := by
  unfold due
  by_cases hz : z ∈ S
  · rw [mask_in hz,mul_one,mul_one]; linarith only [ha.tempo.1,ha.pace_pos]
  rw [mask_out hz,mul_zero,mul_zero]; linarith only [ha.tempo.2,ha.pos]

theorem due_bound (H : Metering F G D a b) (h : Scorecard.Trio F G P Q R S) :
    (∫ z in Ioo a b, due 0.14822 u S z) ≤ 0.4075+(debit P Q R D b-debit P Q R D a) := by
  have hh := H.slow.curve
  have hi := SpanWeight.int hh h.meas
  have he := setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le H.ab).mp (due_int 0.14822 u h.meas a b))
    ((hh.int.const_mul 0.148232).sub hi) measurableSet_Ioo
    (fun z hz => due_le (H.slow.onTrack _ (Ioo_subset_Icc_self hz)) S)
  simp only [Pi.sub_apply] at he
  rw [integral_sub (hh.int.const_mul _) hi,integral_const_mul,hh.length] at he
  have hb := phase_bound h H
  unfold debit
  unfold Twist.span at hb
  linarith only [hb,he]

theorem to_time (p : ℝ) (H : Window F a b) (hc : 0 < C) (hm : MeasurableSet S) :
    p*(∫ z in Ioo a b, shade u C z) - len S a b ≤
    ∫ z in Ioo a b, shade u C z / pace u z * due p u S z := by
  have hi := ((shade_pay u hc).mul (mask_pay hm)).int_on
    (μ:=volume) (S:=Ioo a b) measure_Ioo_lt_top.ne
  have hl := (shade_pay u hc).int_on (μ:=volume) (S:=Ioo a b) measure_Ioo_lt_top.ne
  have hm' := (mask_pay hm).int_on (μ:=volume) (S:=Ioo a b) measure_Ioo_lt_top.ne
  have hh : EqOn (fun z => shade u C z / pace u z * due p u S z)
      (fun z => p*shade u C z-shade u C z*mask S z) (Ioo a b) := by
    intro z hz
    have hn := (H.onTrack _ (Ioo_subset_Icc_self hz)).pace_pos
    dsimp only [due]; field_simp
  rw [setIntegral_congr_fun measurableSet_Ioo hh,integral_sub (hl.const_mul _) hi,integral_const_mul]
  apply sub_le_sub_left
  rw [len_integral hm]
  exact setIntegral_mono_on hi hm' measurableSet_Ioo
    fun z _ => mul_le_of_le_one_left (mask_nn _ _) (shade_unit u hc z).2

theorem estimate (H : Metering F G D a b) (h : Scorecard.Trio F G P Q R S)
    (hc : 0 < C) (hq : Quarter u.phase a b) :
    0.14822*(∫ z in Ioo a b, shade u C z) - len S a b ≤
      0.4075*(1/(K k*C)+fee u C*(b-a)) + 1/(K k*C)*(debit P Q R D b-debit P Q R D a) := by
  have hs := H.slow.onTrack
  have J : Swing.Span x a b := ⟨F.center,H.ab,(hs _ (left_mem_Icc.mpr H.ab)).point,
    (hs _ (right_mem_Icc.mpr H.ab)).point⟩
  have hv := H.slow.wave.variation J (by norm_num) hq hc
  apply (to_time 0.14822 H.slow hc h.meas).trans
  apply integral hv (debit_mono _ _ _ _) _ (due_int 0.14822 u h.meas a b) (by norm_num)
  · exact fun _ _ ha hab hb => due_bound (H.subinterval ha hab hb) h
  intro z hz
  rw [shade_id hc (H.slow.wave.ne J (by norm_num) _ hz)]
  exact one_div_le_one_div_of_le (mul_pos u.kp hc)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) u.kp.le)

end StandardMapModerateThreshold.Abel
