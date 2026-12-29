module

public import StandardMapModerateThreshold.Beam.Read

/-!
# Integrating against a primitive of bounded oscillation
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Ripple

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {y t a b s D B : ℝ} {i j : ℕ}

open Oscillation
variable {g W φ : ℝ → ℝ} {d p q : ℝ}

/-- Control the variation of a weight by successive increments of a majorant. -/
structure Tracks (W φ : ℝ → ℝ) (a b : ℝ) : Prop where
  ab : a ≤ b
  cont : ContinuousOn W (Icc a b)
  aux : ContinuousOn φ (Icc a b)
  nn : ∀ y ∈ Icc a b, 0 ≤ W y
  step : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → |W t - W s| ≤ φ t - φ s

structure RippleBound (g : ℝ → ℝ) (a b d : ℝ) : Prop where
  int : IntervalIntegrable g volume a b
  gap : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → |∫ y in s..t, g y| ≤ d

theorem RippleBound.prior (h : RippleBound g a b d)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (∫ y in a..t, g y) - (∫ y in a..s, g y) ≤ d := by
  have sub : ∀ {s t}, s ∈ Icc a b → t ∈ Icc a b → s ≤ t → IntervalIntegrable g volume s t :=
    fun {s t} hs ht hst => h.int.mono_set (by
      rw [uIcc_of_le hst,uIcc_of_le (hs.1.trans hs.2)]
      exact Icc_subset_Icc hs.1 ht.2)
  have ha := left_mem_Icc.mpr (hs.1.trans hs.2)
  rcases le_total s t with hst | hst
  · rw [← intervalIntegral.integral_add_adjacent_intervals (sub ha hs hs.1) (sub hs ht hst),
      add_sub_cancel_left]
    exact (abs_le.mp (h.gap s hs t ht hst)).2
  rw [← intervalIntegral.integral_add_adjacent_intervals (sub ha ht ht.1) (sub ht hs hst)]
  linarith only [(abs_le.mp (h.gap t ht s hs hst)).1]

theorem ripple_mix {A B I D p q h : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hI : 0 ≤ I) (hD : 0 ≤ D) (he : A+I = B+D)
    (hp : p ≤ d) (hq : q ≤ d) (hph : p-h ≤ d) (hqh : q-h ≤ d) :
    A*p + I*(p-h) - D*(p-q) ≤ d*(B+D) := by
  have hb : A*p + I*(p-h) - D*(p-q) = B*p+D*q-I*h := by
    linarith only [congrArg (· * p) he]
  rw [hb]
  rcases le_total 0 h with hh | hh
  · linarith only [mul_le_mul_of_nonneg_left hp hB, mul_le_mul_of_nonneg_left hq hD,
      mul_nonneg hI hh]
  linarith only [mul_le_mul_of_nonneg_left hph hB, mul_le_mul_of_nonneg_left hqh hD,
    mul_nonpos_of_nonneg_of_nonpos hA hh,congrArg (· * h) he]

theorem RippleBound.weight (h : RippleBound g a b d) (hv : Tracks W φ a b) :
    (∫ y in Ioo a b, W y * g y) ≤ d*((W a+W b+φ b-φ a)/2) := by
  let I := fun y => (W y - W a + (φ y - φ a))/2
  let D := fun y => (W a - W y + (φ y - φ a))/2
  have hab := hv.ab
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hi : MonotoneOn I (Icc a b) := by
    intro s hs t ht hst
    dsimp [I]
    linarith only [(abs_le.mp (hv.step s hs t ht hst)).1]
  have hd : MonotoneOn D (Icc a b) := by
    intro s hs t ht hst
    dsimp [D]
    linarith only [(abs_le.mp (hv.step s hs t ht hst)).2]
  have hi₀ : 0 ≤ I a := by simp [I]
  have hd₀ : 0 ≤ D a := by simp [D]
  obtain ⟨i,hii,ei⟩ :=
    exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn hab hi₀ hi h.int
  obtain ⟨j,hjj,ej⟩ :=
    exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn hab hd₀ hd h.int
  have ht {t} (ht : t ∈ Icc a b) :
      (∫ y in t..b, g y) = (∫ y in a..b, g y) - ∫ y in a..t, g y := by
    rw [eq_sub_iff_add_eq', intervalIntegral.integral_add_adjacent_intervals]
    · exact h.int.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
    · exact h.int.mono_set (by rw [uIcc_of_le ht.2,uIcc_of_le hab]; exact Icc_subset_Icc_left ht.1)
  have eq : (fun y => W y * g y) =
      (fun y => W a*g y + I y*g y - D y*g y) := by
    funext y
    dsimp [I,D]
    ring
  have hi' := h.int.continuousOn_mul (g := I) (by
    rw [uIcc_of_le hab]
    exact ((hv.cont.sub continuousOn_const).add (hv.aux.sub continuousOn_const)).div_const _)
  have hd' := h.int.continuousOn_mul (g := D) (by
    rw [uIcc_of_le hab]
    exact ((continuousOn_const.sub hv.cont).add (hv.aux.sub continuousOn_const)).div_const _)
  rw [oo_eq hab,eq,intervalIntegral.integral_sub ((h.int.const_mul _).add hi') hd',
    intervalIntegral.integral_add (h.int.const_mul _) hi',intervalIntegral.integral_const_mul,ei,ej,
    ht hii,ht hjj,show (W a+W b+φ b-φ a)/2 = W b+D b by dsimp [D]; ring]
  exact ripple_mix (hv.nn _ ha) (hv.nn _ hb) (hi₀.trans (hi ha hb hab))
    (hd₀.trans (hd ha hb hab)) (by dsimp [I,D]; ring)
    (abs_le.mp (h.gap _ ha _ hb hab)).2 (abs_le.mp (h.gap _ ha _ hjj hjj.1)).2
    (h.prior hii hb) (h.prior hii hjj)

end StandardMapModerateThreshold.Ripple

/-!
## Weighted discrepancy under increasing phase changes
-/

namespace StandardMapModerateThreshold.Ripple

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {x y t a b s : ℝ}

open Oscillation
variable {g W φ : ℝ → ℝ} {d μ : ℝ}
variable {F f : ℝ → ℝ}

def mean (F : ℝ → ℝ) := 2 * ∫ x in Ioo 0 0.5, F x

def Drift (F : ℝ → ℝ) (μ d : ℝ) := ∀ ⦃s t : ℝ⦄, s ≤ t →
  |(∫ y in Ioo s t, F y) - μ*(t-s)| ≤ d

theorem transfer (H : Curve f g a b) (hf : Pay F) (hp : Drift F μ d) :
    RippleBound (fun y => g y * F (f y) - μ * g y) a b d := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le H.ab).mpr
      ((H.int_weight hf).sub (H.int.const_mul _)),?_⟩
  intro s hs t ht hst
  have h := H.sub hs.1 ht.2 hst
  rw [← oo_eq hst, integral_sub (h.int_weight hf) (h.int.const_mul _),
    integral_const_mul, h.length, h.coord F]
  exact hp h.ends

def cost (U φ : ℝ → ℝ) (a b : ℝ) := (U a+U b+φ b-φ a)/2

theorem weighted (H : Curve f g a b) (hf : Pay F) (hp : Drift F μ d)
    (hw : Tracks (fun y => W y / g y) φ a b) (hi : ContinuousOn W (Icc a b)) :
    (∫ y in Ioo a b, W y * F (f y)) ≤
      μ * (∫ y in Ioo a b, W y) + d*cost (fun y => W y / g y) φ a b := by
  have h := (transfer H hf hp).weight hw
  have he : (∫ y in Ioo a b, W y / g y * (g y * F (f y) - μ * g y)) =
      (∫ y in Ioo a b, W y * F (f y)) - μ * ∫ y in Ioo a b, W y := by
    have ii : IntegrableOn (fun y => W y * F (f y)) (Ioo a b) := by
      have hx := (intervalIntegrable_iff_integrableOn_Ioo_of_le H.ab).mpr (H.int_weight hf)
      apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le H.ab).mp
        (hx.continuousOn_mul (g := fun y => W y/g y) (by
          rw [uIcc_of_le H.ab]; exact hw.cont))).congr_fun _ measurableSet_Ioo
      intro y hy
      dsimp
      rw [← mul_assoc,div_mul_cancel₀ _ (H.pos y (Ioo_subset_Icc_self hy)).ne']
    rw [← integral_const_mul,← integral_sub ii
      ((hi.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    have hg := (H.pos y (Ioo_subset_Icc_self hy)).ne'
    dsimp
    rw [mul_sub,←mul_assoc,div_mul_cancel₀ _ hg,mul_comm (μ),←mul_assoc,
      div_mul_cancel₀ _ hg,mul_comm (W y) (μ)]
  rw [he] at h
  exact sub_le_iff_le_add'.mp h

end StandardMapModerateThreshold.Ripple

/-!
## Sharp discrepancy bound for bounded periodic weights
-/

namespace StandardMapModerateThreshold.Ripple

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {y z t a b r s C : ℝ} {n : ℕ}

open Oscillation
variable {g W φ : ℝ → ℝ} {d μ p q : ℝ}
variable {F f : ℝ → ℝ}

open intervalIntegral in
theorem density {F : ℝ → ℝ} (hf : Pay F) (hu : ∀ z, F z ≤ 1)
    (hp : Function.Periodic F p) (hp' : 0 < p)
    (ha : ∫ y in Ioo a (a+p), F y ≤ μ*p) :
    ∃ q ∈ Icc 0 μ, q ≤ 1 ∧ Drift F q (p*q*(1-q)) := by
    let q := (∫ y in a..a+p, F y)/p
    have hn (s t : ℝ) (h : s ≤ t) : 0 ≤ ∫ y in s..t, F y :=
      intervalIntegral.integral_nonneg h fun y _ => hf.nn y
    have hb (s t : ℝ) (h : s ≤ t) : (∫ y in s..t, F y) ≤ t-s := by
      simpa [smul_eq_mul] using
        integral_mono_on h (hf.interval s t) (intervalIntegrable_const (c:=(1:ℝ))) fun y _ => hu y
    have hpa := le_add_of_nonneg_right (a:=a) hp'.le
    rw [oo_eq hpa] at ha
    have hq : 0 ≤ q := div_nonneg (hn _ _ hpa) hp'.le
    have hw : q ≤ 1 := (div_le_one hp').mpr (by simpa using hb _ _ hpa)
    have he (z : ℝ) : (∫ y in z..z+p, F y) = p*q := by
      rw [hp.intervalIntegral_add_eq z a,mul_div_cancel₀ _ hp'.ne']
    refine ⟨q,⟨hq,(div_le_iff₀ hp').mpr ha⟩,hw,?_⟩
    intro s t hst
    let n := ⌊(t-s)/p⌋
    let u := s + (n:ℝ)*p
    have h₁ : u ≤ t := by
      unfold u
      linarith only [(le_div_iff₀ hp').mp (show (n:ℝ) ≤ _ from Int.floor_le _)]
    have h₂ : t ≤ u+p := by
      unfold u
      linarith only [(div_lt_iff₀ hp').mp (show (t-s)/p < (n:ℝ)+1 from Int.lt_floor_add_one _)]
    have hj : (∫ y in s..u, F y) = (n:ℝ)*(p*q) := by
      have h := hp.intervalIntegral_add_zsmul_eq n s hf.interval
      rw [zsmul_eq_mul,zsmul_eq_mul,he] at h
      exact h
    have ht : (∫ y in u..t, F y) + (∫ y in t..u+p, F y) = p*q :=
      (integral_add_adjacent_intervals (hf.interval _ _) (hf.interval _ _)).trans (he u)
    have hl : u-s = n*p := by unfold u; ring
    rw [oo_eq hst,← integral_add_adjacent_intervals (hf.interval s u) (hf.interval u t),hj]
    apply abs_le.mpr
    have hq' := sub_nonneg.mpr hw
    constructor
    · linarith only [congrArg (· * q) hl,
        mul_le_mul_of_nonneg_left (hn u t h₁) hq',
        mul_le_mul_of_nonneg_left (hb t (u+p) h₂) hq,congrArg (· * q) ht]
    linarith only [congrArg (· * q) hl,
      mul_le_mul_of_nonneg_left (hn t (u+p) h₂) hq',
      mul_le_mul_of_nonneg_left (hb u t h₁) hq,congrArg (· *(1-q)) ht]

def Mass (F : ℝ → ℝ) (μ d : ℝ) :=
  Pay F ∧ ∃ q ∈ Icc 0 μ, ∃ r ∈ Icc 0 d, Drift F q r

theorem mass_of_mean (hf : Pay F) (hu : ∀ z, F z ≤ 1) (hp : Function.Periodic F p)
    (hp' : 0 < p) (ha : ∫ y in Ioo a (a+p), F y ≤ μ*p)
    (hd : ∀ q ∈ Icc 0 μ, p*q*(1-q) ≤ d) : Mass F μ d := by
  obtain ⟨q,hq,hw,he⟩ := density hf hu hp hp' ha
  exact ⟨hf,q,hq,_,⟨mul_nonneg (mul_nonneg hp'.le hq.1) (sub_nonneg.mpr hw),hd _ hq⟩,he⟩

theorem mass_half (hf : Pay F) (hu : ∀ z, F z ≤ 1) (hp : Function.Periodic F 0.5)
    (ha : ∫ y in Ioo 0 0.5, F y ≤ μ*0.5) (hh : μ ≤ 0.5) :
    Mass F μ (0.5*μ*(1-μ)) := by
  refine mass_of_mean hf hu hp (by norm_num) (a:=0) (by simpa using ha) ?_
  intro q hq
  linarith only [mul_nonneg (sub_nonneg.mpr hq.2)
    (show 0 ≤ 1-μ-q by linarith only [hh,hq.2])]

theorem Mass.use (h : Mass F μ d) (H : Curve f g a b)
    (hw : Tracks (fun y => W y / g y) φ a b) (hi : ContinuousOn W (Icc a b))
    (hc : cost (fun y => W y / g y) φ a b ≤ C) :
    (∫ y in Ioo a b, W y * F (f y)) ≤ μ * (∫ y in Ioo a b, W y) + d*C := by
  obtain ⟨hf,q,hq,r,hr,he⟩ := h
  have hn : 0 ≤ ∫ y in Ioo a b, W y := by
    apply setIntegral_nonneg measurableSet_Ioo
    intro y hy
    simpa only [zero_mul] using (le_div_iff₀ (H.pos _ (Ioo_subset_Icc_self hy))).mp
      (hw.nn y (Ioo_subset_Icc_self hy))
  have hc' : 0 ≤ cost (fun y => W y / g y) φ a b := by
    have ha := left_mem_Icc.mpr H.ab
    have hb := right_mem_Icc.mpr H.ab
    have hu := (abs_nonneg _).trans (hw.step _ ha _ hb H.ab)
    unfold cost
    have h₁ := hw.nn a ha
    have h₂ := hw.nn b hb
    linarith only [h₁,h₂,hu]
  exact (weighted H hf he hw hi).trans (add_le_add (mul_le_mul_of_nonneg_right hq.2 hn)
    (mul_le_mul hr.2 hc hc' (hr.1.trans hr.2)))

end StandardMapModerateThreshold.Ripple

/-!
## Endpoint bounds for reciprocal phase velocities
-/

namespace StandardMapModerateThreshold.Ripple

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {y z t a b L s C : ℝ} {m : ℕ}

open Oscillation
variable {g W φ : ℝ → ℝ} {d μ m : ℝ}
variable {F f : ℝ → ℝ}

def Variation (W : ℝ → ℝ) (a b C : ℝ) := ∃ φ, Tracks W φ a b ∧ cost W φ a b ≤ C

theorem Variation.le {E : ℝ} (h : Variation W a b C) (hc : C ≤ E) :
    Variation W a b E := by
  obtain ⟨φ,h,h'⟩ := h
  exact ⟨φ,h,h'.trans hc⟩

theorem from_sides (hab : a ≤ b) (hi : ContinuousOn W (Icc a b))
    (hw : ∀ z ∈ Icc a b, W z ∈ Icc 0 C)
    (hl : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → |W t-W s| ≤ L*(t-s)) :
    Variation W a b (C+L*(b-a)/2) := by
  refine ⟨fun z => L*z,⟨hab,hi,by fun_prop,fun z hz => (hw z hz).1,?_⟩,?_⟩
  · intro s hs t ht hst
    rw [← mul_sub]; exact hl _ hs _ ht hst
  unfold cost
  linarith only [(hw _ (left_mem_Icc.mpr hab)).2,(hw _ (right_mem_Icc.mpr hab)).2]

theorem from_left (hab : a ≤ b) (hi : ContinuousOn W (Icc a b))
    (hw : ∀ z ∈ Icc a b, W z ∈ Icc 0 C) (hL : 0 ≤ L)
    (hl : (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → W t-W s ≤ L*(t-s)) ∨
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → W s-W t ≤ L*(t-s))) :
    Variation W a b (C+L*(b-a)) := by
  rcases hl with hl|hl
  · refine ⟨fun z => 2*L*z-W z,⟨hab,hi,(by fun_prop),fun z hz => (hw z hz).1,?_⟩,?_⟩
    · intro s hs t ht hst
      apply abs_le.mpr
      constructor <;> linarith only [hl _ hs _ ht hst,mul_nonneg hL (sub_nonneg.mpr hst)]
    unfold cost
    linarith only [(hw _ (left_mem_Icc.mpr hab)).2]
  refine ⟨fun z => 2*L*z+W z,⟨hab,hi,(by fun_prop),fun z hz => (hw z hz).1,?_⟩,?_⟩
  · intro s hs t ht hst
    apply abs_le.mpr
    constructor <;> linarith only [hl _ hs _ ht hst,mul_nonneg hL (sub_nonneg.mpr hst)]
  unfold cost
  linarith only [(hw _ (right_mem_Icc.mpr hab)).2]

theorem reciprocal_step (hm : 0 < m) (hs : m ≤ s) (ht : m ≤ t) (hL : 0 ≤ L)
    (hl : s-t ≤ L) : 1/t - 1/s ≤ L/m^2 := by
  rw [div_sub_div _ _ (hm.trans_le ht).ne' (hm.trans_le hs).ne',one_mul,mul_one]
  exact div_le_div₀ hL hl (by positivity) ((sq m).trans_le (mul_le_mul ht hs hm.le (hm.le.trans ht)))

theorem rate_cost (H : Curve f g a b) (hm : 0 < m) (hl : 0 ≤ L)
    (hw : ∀ z ∈ Icc a b, m ≤ g z)
    (hg : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → |g t-g s| ≤ L*(t-s)) :
    Variation (fun z => 1/g z) a b (1/m+(L/m^2)*(b-a)/2) := by
  apply from_sides (W:=fun z => 1/g z) H.ab (continuousOn_const.div H.cont (fun z hz => (H.pos z hz).ne'))
  · intro z hz
    exact ⟨div_nonneg zero_le_one (H.pos z hz).le,one_div_le_one_div_of_le hm (hw _ hz)⟩
  intro s hs t ht hst
  rw [div_mul_eq_mul_div,abs_le]
  have hn := mul_nonneg hl (sub_nonneg.mpr hst)
  have h := abs_le.mp (hg _ hs _ ht hst)
  exact ⟨by linarith only [reciprocal_step hm (hw _ ht) (hw _ hs) hn h.2],
    reciprocal_step hm (hw _ hs) (hw _ ht) hn (by linarith only [h.1])⟩

theorem Mass.integral (h : Mass F μ d) (H : Curve f g a b)
    (hw : Variation (fun y => W y/g y) a b C) (hi : ContinuousOn W (Icc a b)) :
    (∫ y in Ioo a b, W y * F (f y)) ≤ μ * (∫ y in Ioo a b, W y) + d*C := by
  obtain ⟨φ,hφ,hc⟩ := hw
  exact h.use H hφ hi hc

theorem Mass.total (h : Mass F μ d) (H : Curve f g a b)
    (hw : Variation (fun y => 1/g y) a b C) :
    (∫ y in Ioo a b, F (f y)) ≤ μ * (b-a) + d*C := by
  have he := h.integral (W:=fun _ => 1) H hw continuousOn_const
  simpa only [one_mul,setIntegral_const,volume_real_Ioo,max_eq_left (sub_nonneg.mpr H.ab),
    smul_eq_mul,mul_one] using he

end StandardMapModerateThreshold.Ripple
