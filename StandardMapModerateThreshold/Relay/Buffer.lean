module

public import StandardMapModerateThreshold.Relay.Close
public import StandardMapModerateThreshold.Zoom.Shield

/-!
# Measurability of the weighted failures
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Relay

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y a L : ℝ} {i j n : ℕ} {hk : 1550 ≤ K k}

open Zoom (speedAt_pos coeff)
open Decay (slice)
open Motion Glide Lens Slope
open scoped Classical
variable {c d : ℕ → ℝ}

open Zoom (coeff_cont at_cont)

variable {U : Torus}

def Trigger (hk : 1550 ≤ K k) (U : Torus) (j : ℕ) :=
  (orbitTrack hk U).Record 0.511 j ∧ 20 ≤ (orbitTrack hk U).f j ∧ Fail k (tape k U) j 20

def early (hk : 1550 ≤ K k) (U : Torus) (j : ℕ) : ℝ :=
  if Trigger hk U j then 1 else 0

def flag (hk : 1550 ≤ K k) (x : ℝ) (i : ℕ) (y : ℝ) :=
  (tr hk x y).quota i * early hk (slice y x) i

theorem quota_pos (hk : 1550 ≤ K k) (x y : ℝ) (i : ℕ) : 0 < (tr hk x y).quota i :=
  lt_of_lt_of_le (by norm_num) ((tr hk x y).le_quota _)

theorem flag_nn (hk : 1550 ≤ K k) (x y : ℝ) (i : ℕ) : 0 ≤ flag hk x i y :=
  mul_nonneg (quota_pos _ _ _ _).le (ite_nonneg zero_le_one le_rfl)

theorem flag_le (hk : 1550 ≤ K k) (x y : ℝ) (i : ℕ) :
    flag hk x i y ≤ (tr hk x y).quota i := by
  unfold flag early; split
  · rw [mul_one]
  rw [mul_zero]
  exact (quota_pos _ _ _ _).le

theorem flag_active (h : 0 < flag hk x i y) : Trigger hk (slice y x) i := by
  by_contra he
  rw [flag,early,ite_eq_right he,mul_zero] at h
  exact (lt_irrefl _ h)

theorem clipped_cont {α : Type*} [TopologicalSpace α] {c : α → ℕ → ℝ}
    (hc : ∀ i, Continuous (fun a => c a i)) (L : ℝ) (i : ℕ) :
    Continuous (fun a => clipped L (c a) i) :=
  ((continuous_const.max ((hc i).abs.add continuous_const)).log
    (fun _ => (lt_of_lt_of_le (by positivity : 0 < exp L/6) (le_max_left _ _)).ne')).div_const L

theorem height_cont (hk : 1550 ≤ K k) (x : ℝ) (j : ℕ) :
    Continuous (fun y => (tr hk x y).f j) :=
  ((at_cont k x j).log fun _ => (speedAt_pos _ _ _ _).ne').div_const _

theorem discount_cont (hk : 1550 ≤ K k) (x d : ℝ) (j : ℕ) :
    Continuous (fun y => (tr hk x y).discount d j) :=
  (height_cont hk x j).sub (continuous_const.mul (acc_cont (w := weight k x)
    (clipped_cont (c := coeff k x) (coeff_cont k x) (base k)) j))

theorem quota_cont (hk : 1550 ≤ K k) (x : ℝ) (j : ℕ) :
    Continuous (fun y => (tr hk x y).quota j) := by
  have he (n : ℕ) : Continuous (fun y => Decay.ceiling ((tr hk x y).discount 0.511) n) := by
    induction n with
    | zero => simpa only [Decay.ceiling_zero] using discount_cont hk x 0.511 0
    | succ n ih =>
      simp_rw [Decay.ceiling_next]
      exact ih.max (discount_cont hk x 0.511 _)
  exact continuous_const.min (continuous_const.max ((continuous_const.min
    (continuous_const.max (((discount_cont hk x 0.511 j).sub (he (j-1))).mul
      continuous_const))).add continuous_const))

theorem pay_flag (hk : 1550 ≤ K k) (x : ℝ) (i : ℕ) : Pay (flag hk x i) := by
  have hr : MeasurableSet {y | (tr hk x y).Record 0.511 i} := by
    simp only [Track.Record,ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (isClosed_le (discount_cont hk x 0.511 j) (discount_cont hk x 0.511 i)).measurableSet
  have ht : MeasurableSet {y | Trigger hk (slice y x) i} :=
    hr.inter (((isClosed_le continuous_const (height_cont hk x i)).measurableSet).inter
      (fail_meas (v := coeff k x) (coeff_cont k x) k i 20))
  exact ⟨(quota_cont hk x i).measurable.mul
    (Measurable.ite ht measurable_const measurable_const),fun _ => flag_nn _ _ _ _,
    1,zero_le_one,fun _ => (flag_le _ _ _ _).trans ((tr hk _ _).quota_le _)⟩

theorem Trigger.pos (h : Trigger hk U j) : 0 < j := by
  apply Nat.pos_of_ne_zero
  intro he
  have hh := h.2.1
  rw [he,(orbitTrack hk U).start] at hh
  norm_num at hh

end StandardMapModerateThreshold.Relay

/-!
## A weighted local integral bound including the forward enlargement
-/

namespace StandardMapModerateThreshold.Relay

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z t a b C R J : ℝ} {j : ℕ} {hk : 1550 ≤ K k}
variable {F : Point → ℝ}

open Zoom (coeff state state_cont)
open Decay (slice speed)
open Motion Glide Lens Slope
open scoped Classical
variable {d : ℕ → ℝ}

open Zoom (vel_cont)
theorem price_cap (h : Patch hk x t a b j) {F : Point → ℝ} {C R d : ℝ}
    (hf : Pay F ∧ ShortBound 0.17 F C R (reach ((tr hk x t).quota j))) (hc : 0 ≤ C) (hd : 0 ≤ d) :
    ∃ J : ℝ → ℝ, Pay J ∧
      (∫ y in Ico a b, J y) ≤ d * (C*reach ((tr hk x t).quota j) + R) ∧
      ∀ y e, e ≤ 1 → e ≤ d*|speed (coeff k x y) j| → 1 ≤ F (state k x y j) → e ≤ J y := by
  let p := fun y => |speed (coeff k x y) j| * F (state k x y j)
  have hm : Measurable p :=
    (vel_cont k x j).abs.measurable.mul (hf.1.meas.comp (state_cont k x j).measurable)
  have hn (y : ℝ) : 0 ≤ p y := mul_nonneg (abs_nonneg _) (hf.1.nn _)
  let J := fun y => min 1 (d*p y)
  have hj : Pay J := ⟨measurable_const.min (measurable_const.mul hm),
    fun y => le_min zero_le_one (mul_nonneg hd (hn y)), 1, zero_le_one, fun _ => min_le_left _ _⟩
  refine ⟨J,hj,?_,fun y e he hy hv => le_min he ?_⟩
  · rw [setIntegral_congr_set Ioo_ae_eq_Ico.symm]
    have hi : IntegrableOn p (Ioo a b) :=
      integrableOn_pay_mul (window_Ioo a b) ((window_Ioo a b).cont_int (vel_cont k x j).abs)
        hf.1 (state_cont k x j).continuousOn
    apply le_trans (setIntegral_mono_on (hj.int_on measure_Ioo_lt_top.ne)
      (hi.const_mul d) measurableSet_Ioo (fun y _ => min_le_right _ _))
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h.fee hc hf.2) hd
  rw [show d*p y = d*|speed (coeff k x y) j| * F (state k x y j) by rw [mul_assoc]]
  exact hy.trans (le_mul_of_one_le_right (mul_nonneg hd (abs_nonneg _)) hv)

theorem audit_cost (p : ℝ) :
    1.001 * (0.01317339*reach p+0.00447513*fraction p) ≤ 0.021455*divisor p := by
  unfold reach fraction divisor
  split_ifs <;> linarith

theorem covered (hK : K k ≤ 10000) (h : Trigger hk (slice t x) j)
    (hl : t ∈ Icc a b) (hb : b ≤ a+radius hk x j t) (f : ℝ → ℝ)
    (he : ∀ z ∈ Ico a b, 0 < f z → Trigger hk (slice z x) j ∧
      radius hk x j z ≤ 1.0001*radius hk x j t) :
    Cover.Mask f (flag hk x j) a b (radius hk x j t) (scale k) 0.02146 := by
  have hp : Patch hk x t a (a+radius hk x j t) j :=
    ⟨h.pos,h.1,⟨hl.1,hl.2.trans hb⟩,by rw [add_sub_cancel_left,scaled]⟩
  have hv := radius_pos hk x t j
  let p := (tr hk x t).quota j
  obtain ⟨J,hj,hc,hh⟩ := price_cap hp (initial_price hk p) (by norm_num)
    (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.001) hv.le) (divisor_pos p).le)
  refine ⟨J,hj,hc.trans ?_,?_⟩
  · have hl : (0.021455:ℝ) ≤ 0.02146-scale k := by linarith only [scale_small hk]
    apply le_trans _ (mul_le_mul_of_nonneg_right hl hv.le)
    rw [div_mul_eq_mul_div,div_le_iff₀ (divisor_pos p)]
    exact le_of_eq_of_le (by dsimp [p]; ring :
      _ = 1.001 * (0.01317339*reach p+0.00447513*fraction p) * radius hk x j t)
      ((mul_le_mul_of_nonneg_right (audit_cost p) hv.le).trans_eq (by ring))
  intro z hz hf y hy hd
  obtain ⟨hz',hw⟩ := he z hz hf
  have hz'' : z ∈ Icc a (a+radius hk x j t) := ⟨hz.1,hz.2.le.trans hb⟩
  exact (flag_le _ _ _ _).trans (hh _ _ ((tr hk _ _).quota_le _)
    (kept hp hz'' hd hz'.1 hw) (hits hK hp (Ico_subset_Icc_self hy) hz'' hd hz'.2.2))

end StandardMapModerateThreshold.Relay

/-!
## The initial radius and the separation between two test intervals
-/

namespace StandardMapModerateThreshold.Relay

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z u a b L B : ℝ} {i j : ℕ} {hk : 1550 ≤ K k}

open Motion Glide Lens Slope
open Steer (base_rule)
open scoped Classical

theorem radius_eq (hk : 1550 ≤ K k) (x y : ℝ) (j : ℕ) :
    radius hk x j y = aperture ((tr hk x y).quota j) * pw (base k) (-(tr hk x y).f j) := by
  rw [pw_neg,tr_speed,radius,div_eq_mul_inv]

theorem radius_bounds (hk : 1550 ≤ K k) (x y : ℝ) (j : ℕ) :
    0.01025*pw (base k) (-(tr hk x y).f j) ≤ radius hk x j y ∧
      radius hk x j y ≤ 0.44*pw (base k) (-(tr hk x y).f j) := by
  rw [radius_eq]
  have he := (pw_pos (base k) (-(tr hk x y).f j)).le
  have hp := aperture_bounds ((tr hk x y).le_quota j) ((tr hk x y).quota_le j)
  exact ⟨mul_le_mul_of_nonneg_right hp.1 he,mul_le_mul_of_nonneg_right hp.2.1 he⟩

theorem gap (z : Track) (hi : i ≤ j) :
    z.B i + 0.756*((j:ℝ)-i) ≤ z.B j := by
  induction j, hi using Nat.le_induction with
  | base => simp
  | succ j _ ih => rw [Nat.cast_succ]; linarith only [ih,z.lo j]

theorem radii (hr : (tr hk x y).Record 0.511 j) (hi : i+46 ≤ j) :
    1.0001 * radius hk x j y ≤ scale k * radius hk x i y := by
  have hh := hr i (by omega)
  rw [Track.discount,Track.discount] at hh
  have ht := gap (tr hk x y) (show i ≤ j by omega)
  have hd : (i : ℝ)+46 ≤ j := by exact_mod_cast hi
  have he : -(tr hk x y).f j ≤ -0.52 + (-17.25 + -(tr hk x y).f i) := by
    linarith only [hh,ht,hd]
  have h₁ := (base_rule hk).mono he
  have h₂ := (base_rule hk).cert (x := -0.52) (y := 0.0225) 13 25 9 400
    (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (radius_bounds hk x y j).2 (by norm_num : (0:ℝ) ≤ 1.0001)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (radius_bounds hk x y i).1 (pw_pos _ _).le))
  rw [scale,mul_left_comm _ 0.01025,← pw_add]
  rw [pw_add] at h₁
  have hp := pw_pos (base k) (-17.25 + -(tr hk x y).f i)
  linarith only [h₁,hp,mul_le_mul_of_nonneg_right h₂ hp.le]

def start (k : ℝ) := 0.44*pw (base k) (-20)
def firstSize (L : ℝ) := pw L (-18)

theorem start_pos (k : ℝ) : 0 < start k := mul_pos (by norm_num) (pw_pos _ _)

theorem arrangement (hK : K k ≤ 10000) (hk : 1550 ≤ K k) (x : ℝ) :
    Cover.Arrangement (flag hk x) (radius hk x) 46 (scale k) 0.02146 (start k) := by
  refine ⟨by norm_num,?_,fun _ _ _ hi _ _ hj => radii (flag_active hj).1 hi,start_pos _,?_⟩
  · intro i
    have ht : 0 < 0.01025*pw (base k) (-(i:ℝ)) := mul_pos (by norm_num) (pw_pos _ _)
    refine ⟨_,pay_flag hk x i,fun z => (flag_le _ _ _ _).trans ((tr hk x z).quota_le _),
      ht,by norm_num,pw_pos _ _,?_,?_⟩
    · intro z _
      apply le_trans _ (radius_bounds hk x z i).1
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (base_rule hk).mono
      have hh := (tr hk x z).growth (Nat.zero_le i)
      rw [(tr hk x z).start,Nat.cast_zero] at hh
      linarith only [hh]
    intro z hz a b hl he f hf
    exact covered hK (flag_active hz) hl he f fun u hu hh =>
      ⟨flag_active (hf u hu hh).1,(hf u hu hh).2⟩
  intro i z hz
  apply (radius_bounds hk x z i).2.trans
  exact mul_le_mul_of_nonneg_left
    ((base_rule hk).mono (neg_le_neg (flag_active hz).2.1)) (by norm_num)

theorem start_bound (hk : 1550 ≤ K k) (h : firstSize (base k) ≤ b-a) :
    start k ≤ 0.001*(b-a) := by
  have hu := (base_rule hk).cert (x := -2) (y := 0.001) 1 1 1 1000
    (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)
  rw [start,show (-20:ℝ) = -2 + -18 by norm_num,pw_add]
  unfold firstSize at h
  have hp := pw_pos (base k) (-18)
  linarith only [hp,h,mul_le_mul_of_nonneg_right hu hp.le]

end StandardMapModerateThreshold.Relay

/-!
## A continuous tail bound with extra length at the right endpoint
-/

namespace StandardMapModerateThreshold.Relay

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {x y z t a b r C : ℝ} {i j : ℕ}

open Decay (Rule Cash cut addStep cut_pay continuousSchedule)

variable {p : ℝ → Rule} {U : Finset ℕ} {Y : ℝ → ℝ}

theorem buffer_step (h : Cash continuousSchedule p U a b C) (hab : a ≤ b)
    (hc : b-a ≤ C) (hi : ∀ j ∈ U, i < j) (hv : 0 < z)
    (hp : ∀ x ∈ Ico a b, ∃ w, p x i w ∧ exp w ≤ z) :
    Cash continuousSchedule p (insert i U) a b (C*z) := by
  obtain ⟨Z,hz,hr,ht⟩ := h
  have hn : 0 ≤ C := (sub_nonneg.mpr hab).trans hc
  have he (t : ℝ) : (∫ x in Ico a b, cut Z t x) ≤ C * exp (-t) := by
    rcases le_total 0 t with h₀|h₀
    · exact ht ⟨h₀,rfl⟩
    have he : cut Z t = fun x => Z x - t := by
      ext x; exact max_eq_right (sub_nonneg.mpr (h₀.trans (hz.nn x)))
    rw [he,integral_sub (hz.int_on measure_Ico_lt_top.ne) (integrableOn_const measure_Ico_lt_top.ne),
      setIntegral_const,volume_real_Ico,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul]
    linarith only [ht.mean hz Decay.start_test,mul_le_mul_of_nonneg_left (add_one_le_exp (-t)) hn,
      mul_le_mul_of_nonpos_right hc h₀]
  refine ⟨addStep Z (log z),Decay.add_pay hz _,?_,?_⟩
  · intro x hx
    obtain ⟨w,hw,hle⟩ := hp x hx
    exact ((hr x hx).step hi hw).mono
      (max_le_max le_rfl (add_le_add_left ((le_log_iff_exp_le hv).mpr hle) _))
  rintro t r ⟨ht',rfl⟩
  rw [Decay.cut_addStep _ _ _ ht',mul_assoc,← exp_log hv,log_exp,← exp_add,
    show log z + -t = -(t-log z) by ring]
  exact he _

theorem buffer_restrict (h : Cash continuousSchedule p U a b C) (hy : y ≤ b) :
    Cash continuousSchedule p U a y C := by
  obtain ⟨Z,hz,hr,ht⟩ := h
  refine ⟨Z,hz,fun x hx => hr x (Ico_subset_Ico_right hy hx),?_⟩
  intro t r htr
  have hc := cut_pay hz t
  exact (setIntegral_mono_set (hc.int_on measure_Ico_lt_top.ne)
    (Eventually.of_forall hc.nn) (Eventually.of_forall (Ico_subset_Ico_right hy))).trans (ht htr)

/-- A small excess in the tail estimate of the suffix can be paid locally. -/
theorem buffer_block {d : ℝ} (hd : 0 < d) (hab : d ≤ b-a) (hi : ∀ j ∈ U, i < j)
    (hy : IntegrableOn Y (Ico a b)) (hn : ∀ t, 0 < Y t)
    (hc : (∫ t in Ico a b, Y t) ≤ 0.99998*(b-a))
    (hp : ∀ x ∈ Ico a b, ∀ t ∈ Ico a b, |x-t| ≤ 2*d → ∃ w, p x i w ∧ exp w ≤ Y t)
    (hs : ∀ x y, a ≤ x → y ≤ b → d ≤ y-x →
      Cash continuousSchedule p U x y (y-x+0.00001*d)) :
    Cash continuousSchedule p (insert i U) a b (0.99999*(b-a)) := by
  have hc' : (∫ t in Ico a b, 1.00001*Y t) ≤ 0.99999*(b-a) := by
    rw [integral_const_mul]
    linarith only [hc,hd,hab]
  apply Decay.Cash.mono _ hc'
  apply Decay.subdivide hd hab (hy.const_mul _)
  intro x y hx hy' hl hu
  have he := Ico_subset_Ico hx hy'
  have hxy : x < y := by linarith only [hd,hl]
  obtain ⟨z,hz,hf⟩ := Decay.sample hxy (hy.mono_set he)
  apply (buffer_step (hs x y hx hy' hl) hxy.le (by linarith only [hd]) hi (hn z)
    (fun t ht => hp t (he ht) z (he hz) (abs_le.mpr (by
      constructor <;> linarith only [ht.1,ht.2,hz.1,hz.2,hu])))).mono
  rw [integral_const_mul]
  linarith only [hf,mul_le_mul_of_nonneg_right hl (hn z).le]

end StandardMapModerateThreshold.Relay
