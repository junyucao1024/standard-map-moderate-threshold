module

public import StandardMapModerateThreshold.Oscillation.Basic

/-!
# Lengths within intervals and estimates on adjacent pieces
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Oscillation

open Expansion Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {x y z s t a b L d : ℝ} {h : ℕ}
variable {S T : Set ℝ}

theorem len_fin (S : Set ℝ) (s t : ℝ) : volume (Ioo s t ∩ S) ≠ ∞ :=
  measure_ne_top_of_subset inter_subset_left measure_Ioo_lt_top.ne

theorem len_nn (S : Set ℝ) (s t : ℝ) : 0 ≤ len S s t := measureReal_nonneg

theorem len_le (S : Set ℝ) (hst : s ≤ t) : len S s t ≤ t-s :=
  (measureReal_mono inter_subset_left measure_Ioo_lt_top.ne).trans_eq
    (volume_real_Ioo.trans (max_eq_left (sub_nonneg.mpr hst)))

theorem len_integral (hS : MeasurableSet S) (s t : ℝ) :
    len S s t = ∫ z in Ioo s t, S.indicator (fun _ => (1:ℝ)) z := by
  rw [setIntegral_indicator hS,setIntegral_const,smul_eq_mul,mul_one]; rfl

theorem len_add (hS : MeasurableSet S) (hst : s ≤ t) (htb : t ≤ b) :
    len S s b = len S s t + len S t b := by
  have hf := (pay_const zero_le_one).ind hS
  rw [len_integral hS,len_integral hS,len_integral hS,oo_eq (hst.trans htb),oo_eq hst,oo_eq htb]
  exact (intervalIntegral.integral_add_adjacent_intervals (hf.interval _ _) (hf.interval _ _)).symm

theorem len_subset (S : Set ℝ) (h : Ioo a b ⊆ Ioo s t) :
    len S a b ≤ len S s t := measureReal_mono (inter_subset_inter h Subset.rfl) (len_fin S s t)

theorem len_mono (h : ∀ z ∈ Ioo s t, z ∈ S → z ∈ T) : len S s t ≤ len T s t :=
  measureReal_mono (fun x hx => ⟨hx.1,h x hx.1 hx.2⟩) (len_fin T s t)

theorem len_union (S T : Set ℝ) (s t : ℝ) : len (S ∪ T) s t ≤ len S s t + len T s t := by
  rw [len,inter_union_distrib_left]
  exact measureReal_union_le _ _

theorem len_cover (hst : s ≤ t) (h : ∀ z ∈ Ioo s t, z ∉ S → z ∈ T) :
    t-s ≤ len S s t + len T s t := by
  have hs : Ioo s t ⊆ Ioo s t ∩ (S ∪ T) := fun z hz =>
    ⟨hz,Classical.or_iff_not_imp_left.mpr (h z hz)⟩
  have he := measureReal_mono hs (len_fin _ _ _)
  rw [volume_real_Ioo,max_eq_left (sub_nonneg.mpr hst)] at he
  exact he.trans (len_union _ _ _ _)

def parts (P : Finset ℝ) (s t : ℝ) := P.filter (fun z => z ∈ Ioo s t)

theorem divide {s t : ℝ} {L : ℝ → ℝ → ℝ} {C : ℝ} (P : Finset ℝ) (hst : s ≤ t) (hc : 0 ≤ C)
    (add : ∀ {a b z}, s ≤ a → a ≤ z → z ≤ b → b ≤ t → L a b = L a z + L z b)
    (each : ∀ {a b}, s ≤ a → a ≤ b → b ≤ t → (∀ z ∈ Ioo a b, z ∉ P) → L a b ≤ C) :
    L s t ≤ ((P.card:ℝ)+1)*C := by
  suffices ht : ∀ a : ℝ, s ≤ a → a ≤ t → L a t ≤ (((parts P a t).card:ℝ)+1)*C by
    apply (ht s le_rfl hst).trans
    exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr (Finset.card_filter_le _ _)) _) hc
  intro a ha hb
  by_cases hh : (parts P a t).Nonempty
  · obtain ⟨z,hz,hw⟩ := Finset.exists_min_image _ id hh
    obtain ⟨hz',hu⟩ := Finset.mem_filter.mp hz
    have hl : ∀ y ∈ Ioo a z, y ∉ P := fun y hy hp =>
      hy.2.not_ge (hw y (Finset.mem_filter.mpr ⟨hp,hy.1,hy.2.trans hu.2⟩))
    have hsub : parts P z t ⊂ parts P a t := by
      refine ⟨?_,fun h => (lt_irrefl _ (Finset.mem_filter.mp (h hz)).2.1)⟩
      intro y hy
      obtain ⟨hp,hy'⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hp,hu.1.trans hy'.1,hy'.2⟩
    have hlt := Finset.card_lt_card hsub
    have hm : ((parts P z t).card:ℝ)+1 ≤ (parts P a t).card := by exact_mod_cast hlt
    have hrec := divide (L := L) (parts P z t) hu.2.le hc
      (fun h₁ h₂ h₃ h₄ => add (ha.trans (hu.1.le.trans h₁)) h₂ h₃ h₄)
      (fun h₁ h₂ h₃ h₄ => each (ha.trans (hu.1.le.trans h₁)) h₂ h₃ fun y hy hp =>
        h₄ y hy (Finset.mem_filter.mpr ⟨hp,h₁.trans_lt hy.1,hy.2.trans_le h₃⟩))
    rw [add ha hu.1.le hu.2.le le_rfl]
    linarith only [each ha hu.1.le hu.2.le hl,hrec,mul_le_mul_of_nonneg_right hm hc]
  have he := each ha hb le_rfl (fun z hz hp => hh ⟨z,Finset.mem_filter.mpr ⟨hp,hz⟩⟩)
  rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.card_empty,Nat.cast_zero,zero_add,one_mul]
  exact he
termination_by P.card
decreasing_by exact lt_of_lt_of_le hlt (Finset.card_filter_le _ _)

def collar (P : Finset ℝ) (d : ℝ) := ⋃ z ∈ P, Icc (z-d) (z+d)

theorem collar_meas (P : Finset ℝ) (d : ℝ) : MeasurableSet (collar P d) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [collar]
  | insert z P hz ih =>
    rw [collar,Finset.set_biUnion_insert]
    exact measurableSet_Icc.union ih

theorem collar_size (P : Finset ℝ) (hd : 0 ≤ d) (s t : ℝ) :
    len (collar P d) s t ≤ P.card*(2*d) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [len,collar]
  | insert z P hz ih =>
    rw [collar,Finset.set_biUnion_insert,Finset.card_insert_of_notMem hz,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm _ (2*d)]
    apply (len_union _ _ _ _).trans
    refine add_le_add ?_ ih
    exact (measureReal_mono inter_subset_right measure_Icc_lt_top.ne).trans (by
      rw [volume_real_Icc]; exact max_le (by linarith only) (by positivity))

theorem collar_ne {P : Finset ℝ} (ht : t ∉ collar P d) (hy : |y-t| ≤ d) : y ∉ P := by
  intro hp
  apply ht
  exact mem_biUnion hp ⟨by linarith only [(abs_le.mp hy).2],by linarith only [(abs_le.mp hy).1]⟩

end StandardMapModerateThreshold.Oscillation

/-!
## Increasing phase coordinates on a subinterval
-/

namespace StandardMapModerateThreshold.Oscillation

open Expansion Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z s t a b B g : ℝ} {h : ℕ} {u : Arm k B}
variable {f g : ℝ → ℝ} {S T : Set ℝ}

structure Curve (f g : ℝ → ℝ) (s t : ℝ) : Prop where
  ab : s ≤ t
  der : ∀ x ∈ Icc s t, HasDerivAt f (g x) x
  cont : ContinuousOn g (Icc s t)
  pos : ∀ x ∈ Icc s t, 0 < g x

theorem arm_curve (u : Arm k B) (hx : Centered k x)
    (hs : s ∈ patch k x) (ht : t ∈ patch k x) (hst : s ≤ t) :
    Curve u.phase u.rate s t :=
  ⟨hst,fun _ _ => (u.phase_deriv _).hasDerivAt,u.rate_cont.continuousOn,
    fun _ h => u.rate_pos (hx.bound (between hs ht h))⟩

variable (H : Curve f g s t)
include H

theorem Curve.sub (ha : s ≤ a) (hb : b ≤ t) (hab : a ≤ b) : Curve f g a b :=
  ⟨hab,fun _ h => H.der _ (Icc_subset_Icc ha hb h),H.cont.mono (Icc_subset_Icc ha hb),
    fun _ h => H.pos _ (Icc_subset_Icc ha hb h)⟩

theorem Curve.continuous : ContinuousOn f (Icc s t) :=
  fun z hz => (H.der z hz).continuousAt.continuousWithinAt

theorem Curve.rise : StrictMonoOn f (Icc s t) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) H.continuous
  intro z hz
  have he := interior_subset hz
  rw [(H.der z he).deriv]
  exact H.pos _ he

theorem Curve.ends : f s ≤ f t := H.rise.monotoneOn (left_mem_Icc.mpr H.ab)
  (right_mem_Icc.mpr H.ab) H.ab

theorem Curve.starts : f '' Ioo s t = Ioo (f s) (f t) := by
  refine Subset.antisymm ?_ (intermediate_value_Ioo H.ab H.continuous)
  rintro _ ⟨z,hz,rfl⟩
  have hu := Ioo_subset_Icc_self hz
  exact ⟨H.rise (left_mem_Icc.mpr H.ab) hu hz.1,H.rise hu (right_mem_Icc.mpr H.ab) hz.2⟩

theorem Curve.surject (hz : z ∈ Icc (f s) (f t)) : ∃ y ∈ Icc s t, f y = z :=
  intermediate_value_Icc H.ab H.continuous hz

theorem Curve.length : (∫ z in Ioo s t, g z) = f t-f s := by
  rw [oo_eq H.ab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [uIcc_of_le H.ab]
    exact H.der
  exact H.cont.intervalIntegrable_of_Icc H.ab

theorem Curve.int : IntegrableOn g (Ioo s t) :=
  (H.cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self

theorem Curve.coord (G : ℝ → ℝ) :
    (∫ z in Ioo s t, g z * G (f z)) = ∫ y in Ioo (f s) (f t), G y := by
  rw [← H.starts,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun z hz => (H.der z (Ioo_subset_Icc_self hz)).hasDerivWithinAt)
    (H.rise.injOn.mono Ioo_subset_Icc_self)]
  exact setIntegral_congr_fun measurableSet_Ioo fun z hz => by
    rw [smul_eq_mul,abs_of_pos (H.pos _ (Ioo_subset_Icc_self hz))]

theorem Curve.lower (ha : ∀ z ∈ Ioo s t, a ≤ g z) :
    a*(t-s) ≤ f t-f s := by
  have hi := setIntegral_mono_on (integrableOn_const
    (C := a) measure_Ioo_lt_top.ne) H.int measurableSet_Ioo ha
  rwa [H.length,setIntegral_const,volume_real_Ioo,max_eq_left (sub_nonneg.mpr H.ab),
    smul_eq_mul,mul_comm] at hi

theorem Curve.upper (ha : ∀ z ∈ Ioo s t, g z ≤ a) :
    f t-f s ≤ a*(t-s) := by
  have hi := setIntegral_mono_on H.int (integrableOn_const
    (C := a) measure_Ioo_lt_top.ne) measurableSet_Ioo ha
  rwa [H.length,setIntegral_const,volume_real_Ioo,max_eq_left (sub_nonneg.mpr H.ab),
    smul_eq_mul,mul_comm] at hi

theorem Curve.int_weight {G : ℝ → ℝ} (hG : Pay G) :
    IntegrableOn (fun z => g z * G (f z)) (Ioo s t) := by
  obtain ⟨b,_,hh⟩ := hG.bd
  have ha : AEMeasurable (fun z => G (f z)) (volume.restrict (Ioo s t)) :=
    hG.meas.comp_aemeasurable ((H.continuous.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo)
  apply (Integrable.mul_const (Integrable.norm H.int) b).mono'
    ((Integrable.aestronglyMeasurable H.int).mul ha.aestronglyMeasurable)
  filter_upwards with z
  change ‖g z * G (f z)‖ ≤ ‖g z‖ * b
  rw [norm_mul,Real.norm_eq_abs (G _),abs_of_nonneg (hG.nn _)]
  exact mul_le_mul_of_nonneg_left (hh _) (norm_nonneg _)

theorem Curve.transfers {G : ℝ → ℝ} (hG : Pay G) (hS : MeasurableSet S)
    (ha : ∀ z ∈ Ioo s t, z ∈ S → a ≤ g z)
    (hb : ∀ z ∈ Ioo s t, z ∈ S → 1 ≤ G (f z)) :
    a * len S s t ≤ ∫ y in Ioo (f s) (f t), G y := by
  have hi := H.int_weight hG
  rw [← H.coord,len_integral hS,← integral_const_mul]
  apply setIntegral_mono_on (((pay_const zero_le_one).ind hS).int_on
    measure_Ioo_lt_top.ne |>.const_mul a) hi measurableSet_Ioo
  intro z hz
  have hp := (H.pos z (Ioo_subset_Icc_self hz)).le
  by_cases he : z ∈ S
  · rw [indicator_of_mem he,mul_one]
    exact (ha _ hz he).trans (le_mul_of_one_le_right hp (hb _ hz he))
  rw [indicator_of_notMem he,mul_zero]
  exact mul_nonneg hp (hG.nn _)

theorem Curve.band (hS : MeasurableSet S) (hT : MeasurableSet T)
    (ha : ∀ z ∈ Ioo s t, a ≤ g z)
    (hb : ∀ z ∈ Ioo s t, z ∈ S → f z ∈ T) :
    a * len S s t ≤ len T (f s) (f t) := by
  rw [len_integral hT]
  exact H.transfers ((pay_const zero_le_one).ind hT) hS (fun z hz _ => ha z hz)
    (fun z hz he => by rw [indicator_of_mem (hb z hz he)])

theorem Curve.split_bound (hS : MeasurableSet S) (hT : MeasurableSet T)
    (ha : ∀ z ∈ Ioo s t, g z ≤ a)
    (he : ∀ z ∈ Ioo s t, z ∉ S → f z ∈ T) :
    f t-f s ≤ a * len S s t + len T (f s) (f t) := by
  have hb := (pay_const zero_le_one).ind hT
  have hi := H.int_weight hb
  have hi' := (((pay_const zero_le_one).ind hS).int_on
    (show volume (Ioo s t) ≠ ∞ from measure_Ioo_lt_top.ne)).const_mul a
  rw [← H.length,len_integral hS,len_integral hT,← H.coord,← integral_const_mul,
    ← integral_add hi' hi]
  apply setIntegral_mono_on H.int (hi'.add hi) measurableSet_Ioo
  intro z hz
  simp only [Pi.add_apply]
  by_cases hh : z ∈ S
  · have hn := mul_nonneg (H.pos z (Ioo_subset_Icc_self hz)).le (hb.nn (f z))
    rw [indicator_of_mem hh,mul_one]
    exact le_add_of_le_of_nonneg (ha z hz) hn
  rw [indicator_of_notMem hh,indicator_of_mem (he z hz hh),mul_zero,zero_add,mul_one]

end StandardMapModerateThreshold.Oscillation
