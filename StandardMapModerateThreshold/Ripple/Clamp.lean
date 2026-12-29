module

public import StandardMapModerateThreshold.Ripple.Cost
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Angular widths and interpolation between certified endpoints
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Ripple

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {y t r s : ℝ}

open Oscillation
variable {p q : ℝ}
variable {S : Set ℝ}

structure Width (r p : ℝ) : Prop where
  unit : p ∈ Icc 0 1
  le : r ≤ sin (π/2*p)

theorem Width.one : Width 1 1 := ⟨⟨zero_le_one,le_rfl⟩,by simp⟩

theorem Width.cube (hp : 0 ≤ p) (hm : p ≤ 1)
    (he : r ≤ 1.5707*p-(1.5707*p)^3/6) : Width r p := by
  refine ⟨⟨hp,hm⟩,he.trans ((sin_ge_sub_cube (by positivity)).trans ?_)⟩
  apply sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_pos,hp])
    (mul_le_of_le_one_right pi_div_two_pos.le hm)
  exact mul_le_mul_of_nonneg_right (by linarith only [pi_gt_d4]) hp

theorem Width.top (hp : 0 ≤ p) (hm : p ≤ 1)
    (he : r ≤ 1 - (1.571*(1-p))^2/2) : Width r p := by
  refine ⟨⟨hp,hm⟩,?_⟩
  rw [← cos_pi_div_two_sub]
  apply le_trans he
  apply le_trans _ one_sub_sq_div_two_le_cos
  have hl : π/2-π/2*p = π/2*(1-p) := by ring
  rw [hl]
  gcongr; linarith only [pi_lt_d4]

theorem Width.join (hr : Width r p) (hs : Width s q) (ht : t ∈ Icc 0 1) :
    Width ((1-t)*r+t*s) ((1-t)*p+t*q) := by
  have h₁ := sub_nonneg.mpr ht.2
  have h₂ := ht.1
  have mid (y : ℝ) (hy : y ∈ Icc 0 1) : π/2*y ∈ Icc 0 π :=
    ⟨mul_nonneg pi_div_two_pos.le hy.1,
      (mul_le_of_le_one_right pi_div_two_pos.le hy.2).trans (half_le_self pi_pos.le)⟩
  have he := strictConcaveOn_sin_Icc.concaveOn.2 (mid p hr.unit) (mid q hs.unit)
    h₁ h₂ (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,show (1-t)*(π/2*p)+t*(π/2*q) =
    π/2*((1-t)*p+t*q) by ring] at he
  exact ⟨(convex_Icc (𝕜:=ℝ) 0 1) hr.unit hs.unit h₁ h₂ (by ring),
    (add_le_add (mul_le_mul_of_nonneg_left hr.le h₁)
      (mul_le_mul_of_nonneg_left hs.le h₂)).trans he⟩

theorem Width.cut (h : Width r p) (ht : t ∈ Ioo 0 0.5) (hh : t ∈ thin r) :
    |t-0.25| ≤ p/4 := by
  have he : sin |2*π*t-π/2| ≤ r := by
    have hf : |sin (2*π*t-π/2)| ≤ r := by rw [sin_sub_pi_div_two,abs_neg]; exact hh
    rcases abs_choice (2*π*t-π/2) with ha|ha
    · rw [ha]; exact (le_abs_self _).trans hf
    rw [ha,sin_neg]; exact (neg_le_abs _).trans hf
  have hp : |2*π*t-π/2| ≤ π/2 := by
    apply abs_le.mpr
    constructor <;> linarith only [mul_le_mul_of_nonneg_left ht.1.le pi_pos.le,
      mul_le_mul_of_nonneg_left ht.2.le pi_pos.le]
  have hn : |2*π*t-π/2| ≤ π/2*p :=
    le_of_not_gt fun hn => (sin_lt_sin_of_lt_of_le_pi_div_two
      ((neg_nonpos.mpr pi_div_two_pos.le).trans (mul_nonneg pi_div_two_pos.le h.unit.1))
      hp hn).not_ge (he.trans h.le)
  rw [show 2*π*t-π/2=2*π*(t-0.25) by ring,abs_mul,abs_of_pos (by positivity : 0 < 2*π)] at hn
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [hn]

theorem Width.length (h : Width r p) : len (thin r) 0 0.5 ≤ p*0.5 := by
  have he : Ioo 0 0.5 ∩ thin r ⊆ Icc (0.25-p/4) (0.25+p/4) := by
    intro t ht
    have hh := abs_le.mp (h.cut ht.1 ht.2)
    constructor <;> linarith only [hh]
  exact (measureReal_mono he measure_Icc_lt_top.ne).trans (by
    rw [volume_real_Icc]
    exact max_le (by linarith only) (by linarith only [h.unit.1]))

def mask (S : Set ℝ) := S.indicator (fun _ => (1:ℝ))

theorem mask_pay (hS : MeasurableSet S) : Pay (mask S) := (pay_const zero_le_one).ind hS

theorem mask_bound (S : Set ℝ) (t : ℝ) : mask S t ≤ 1 := by
  by_cases ht : t ∈ S
  · rw [mask,indicator_of_mem ht]
  rw [mask,indicator_of_notMem ht]; norm_num

theorem Width.mass (h : Width r p) (hp : p ≤ 0.5) :
    Mass (mask (thin r)) p (0.5*p*(1-p)) := by
  apply mass_half (mask_pay (thin_meas _)) (mask_bound _) (thin_period r).ind _ hp
  rw [mask,← len_integral (thin_meas _)]
  exact h.length

end StandardMapModerateThreshold.Ripple

/-!
## A bound for signed cosine arcs with asymmetric endpoints
-/

namespace StandardMapModerateThreshold.Ripple

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {x y z t a r s : ℝ}

open Oscillation
variable {μ p q : ℝ}
variable {σ : ℝ}

def arc (σ r s : ℝ) := {z | σ*cosine z ∈ Icc (-r) s}

theorem arc_meas (σ r s : ℝ) : MeasurableSet (arc σ r s) :=
  measurableSet_Icc.preimage (show Measurable (fun z => σ*cosine z) from by
    unfold cosine; fun_prop)

theorem arc_period (σ r s : ℝ) : periodic (arc σ r s) 1 :=
  fun z => by simp only [arc,mem_ofPred_eq,cos_turn]

theorem cos_half (t : ℝ) : cosine (t+0.5) = -cosine t := by
  rw [cosine,show 2*π*(t+0.5)=2*π*t+π by ring,cos_add_pi]; rfl

theorem arc_pair (hσ : |σ| = 1) (r s t : ℝ) :
    mask (arc σ r s) t + mask (arc σ r s) (t+0.5) ≤ mask (thin r) t + mask (thin s) t := by
  have ht : |σ*cosine t| = |cosine t| := by rw [abs_mul,hσ,one_mul]
  classical
  simp only [mask,indicator,arc,thin,mem_ofPred_eq,cos_half,mul_neg,mem_Icc,← ht]
  generalize σ*cosine t = x
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    rw [add_comm]
    exact add_le_add (by split_ifs <;> grind) (by split_ifs <;> grind)
  rw [abs_of_nonpos h]
  exact add_le_add (by split_ifs <;> grind) (by split_ifs <;> grind)

theorem arc_size (hσ : |σ| = 1) (hr : Width r p) (hs : Width s q) :
    (∫ y in Ioo 0 1, mask (arc σ r s) y) ≤ (p+q)/2 := by
  let G := mask (arc σ r s)
  have hg : Pay G := mask_pay (arc_meas _ _ _)
  have hh : Pay (fun z => G (z+0.5)) := hg.comp (p:=fun z : ℝ => z+0.5) (by fun_prop)
  have ht := mask_pay (thin_meas r)
  have hv := mask_pay (thin_meas s)
  have he := setIntegral_mono_on (μ:=volume) (s:=Ioo 0 0.5)
    ((hg.add hh).int_on measure_Ioo_lt_top.ne)
    ((ht.add hv).int_on measure_Ioo_lt_top.ne) measurableSet_Ioo
    (fun z _ => arc_pair hσ _ _ z)
  rw [integral_add (hg.int_on measure_Ioo_lt_top.ne) (hh.int_on measure_Ioo_lt_top.ne),
    integral_add (ht.int_on measure_Ioo_lt_top.ne) (hv.int_on measure_Ioo_lt_top.ne),
    oo_eq (by norm_num : (0:ℝ) ≤ 0.5),oo_eq (by norm_num : (0:ℝ) ≤ 0.5),
    intervalIntegral.integral_comp_add_right,zero_add,show (0.5:ℝ)+0.5=1 by norm_num,
    intervalIntegral.integral_add_adjacent_intervals (hg.interval _ _) (hg.interval _ _)] at he
  rw [oo_eq zero_le_one]
  have h₁ := hr.length
  have h₂ := hs.length
  rw [len_integral (thin_meas _)] at h₁ h₂
  exact he.trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem arc_mass (hσ : |σ| = 1) (hr : Width r p) (hs : Width s q) :
    Mass (mask (arc σ r s)) ((p+q)/2) 0.25 := by
  apply mass_of_mean (mask_pay (arc_meas _ _ _)) (mask_bound _) (arc_period _ _ _).ind
    (a:=0) zero_lt_one (by simpa using arc_size hσ hr hs)
  intro v _
  linarith only [sq_nonneg (v-0.5)]

theorem slow_mass (hσ : |σ| = 1) :
    Mass (mask (arc σ 0.0017 1)) 0.50055 0.25 := by
  have hr : Width 0.0017 0.0011 := Width.cube (by norm_num) (by norm_num) (by norm_num)
  rw [show (0.50055:ℝ) = (0.0011+1)/2 by norm_num]
  exact arc_mass hσ hr Width.one

end StandardMapModerateThreshold.Ripple

/-!
## Integrating clipped velocity deficits by level sets
-/

namespace StandardMapModerateThreshold.Ripple

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {z t a r s : ℝ}

open Oscillation
variable {μ p q : ℝ}

namespace Clip
variable (c : ℝ) {w : ℝ}

def drop (a : ℝ) (t : ℝ) := 1-min 1 (max 0 (|cosine t|-c)/a)

theorem drop_unit (ha : 0 < a) (t : ℝ) : drop c a t ∈ Icc 0 1 := by
  unfold drop
  exact ⟨sub_nonneg.mpr (min_le_left _ _),
    sub_le_self _ (le_min zero_le_one (div_nonneg (le_max_left _ _) (by positivity)))⟩

theorem drop_pay (ha : 0 < a) : Pay (drop c a) :=
  ⟨by unfold drop cosine; fun_prop,fun t => (drop_unit c ha t).1,1,zero_le_one,
    fun t => (drop_unit c ha t).2⟩

theorem drop_period (a : ℝ) : Function.Periodic (drop c a) 0.5 := by
  intro z
  rw [drop,drop,cos_half,abs_neg]

theorem drop_eq (ha : 0 < a) (z : ℝ) :
    drop c a z = ∫ t in Ioo 0 1, mask (thin (c+a*t)) z := by
  let v := min 1 (max 0 (|cosine z|-c)/a)
  have h₀ : 0 ≤ v := le_min zero_le_one (div_nonneg (le_max_left _ _) ha.le)
  have h₁ : v ≤ 1 := min_le_left _ _
  have he : (∫ t in Ioo 0 1, mask (thin (c+a*t)) z) =
      ∫ t in Ioo 0 1, mask (Ici v) t := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hi : z ∈ thin (c+a*t) ↔ t ∈ Ici v := by
      change |cosine z| ≤ _ ↔ v ≤ t
      rw [show v = min 1 (max 0 (|cosine z|-c)/a) from rfl,min_le_iff,or_iff_right ht.2.not_ge,div_le_iff₀ ha,
        max_le_iff,and_iff_right (mul_nonneg ht.1.le ha.le)]
      constructor <;> intro h <;> linarith only [h]
    simp only [mask,indicator,hi]
  have hs : Ioo 0 1 ∩ Ici v =ᵐ[volume] Ioo v 1 := by
    have hh : ∀ᵐ t ∂volume, t ≠ v := by simp [ae_iff]
    filter_upwards [hh] with t ht
    exact ⟨fun h => ⟨lt_of_le_of_ne h.2 (Ne.symm ht),h.1.2⟩,
      fun h => ⟨⟨h₀.trans_lt h.1,h.2⟩,h.1.le⟩⟩
  rw [he,mask,setIntegral_indicator measurableSet_Ici,setIntegral_congr_set hs,
    setIntegral_const,volume_real_Ioo,max_eq_left (sub_nonneg.mpr h₁),smul_eq_mul,mul_one]
  rfl

def portion (a t : ℝ) := len (thin (c+a*t)) 0 0.5

theorem portion_int (a : ℝ) :
    Integrable (Function.uncurry (fun z t : ℝ => mask (thin (c+a*t)) z))
      ((volume.restrict (Ioo 0 0.5)).prod (volume.restrict (Ioo 0 1))) := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ∈ thin (c+a*p.2)} := by
    simp only [thin,mem_ofPred_eq,cosine]
    exact measurableSet_le (by fun_prop) (by fun_prop)
  exact (integrable_const (1:ℝ)).indicator hs

theorem portion_eq (ha : 0 < a) :
    (∫ z in Ioo 0 0.5, drop c a z) = ∫ t in Ioo 0 1, portion c a t := by
  simp_rw [drop_eq c ha,portion,len_integral (thin_meas _)]
  exact integral_integral_swap (portion_int c a)

theorem portion_ii (a : ℝ) : IntervalIntegrable (portion c a) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  change IntegrableOn (fun t => portion c a t) _
  simp_rw [portion,len_integral (thin_meas _)]
  exact (portion_int c a).integral_prod_right

open intervalIntegral in
theorem portion_bound (ht : s ≤ t) (he : t=s+0.5) (hi : IntervalIntegrable (portion c a) volume s t)
    (hs : Width (c+a*s) p) (hu : Width (c+a*t) q) :
    (∫ r in s..t, portion c a r) ≤ (p+q)/8 := by
  have hx (r : ℝ) (hr : r ∈ Icc s t) : portion c a r ≤ (p/2-(q-p)*s)+(q-p)*r := by
    have hd := hs.join hu (show 2*(r-s) ∈ Icc (0:ℝ) 1 from
      ⟨by linarith only [hr.1],by linarith only [hr.2,he]⟩)
    rw [he,show (1-2*(r-s))*(c+a*s)+2*(r-s)*(c+a*(s+0.5)) =
      c+a*r by ring] at hd
    exact hd.length.trans_eq (by ring)
  have hy : IntervalIntegrable (fun r => (q-p)*r) volume s t :=
    (continuous_const.mul continuous_id').intervalIntegrable s t
  have h := intervalIntegral.integral_mono_on ht hi (intervalIntegrable_const.add hy) hx
  rw [intervalIntegral.integral_add intervalIntegrable_const hy,intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul,integral_id,he] at h
  rw [he]
  linarith only [h]

theorem drop_mean (hw : Width c w) (ha : 0 < a) (hp : Width (c+a*0.5) p) (hq : Width (c+a) q)
    (hm : (w+2*p+q)/4 ≤ μ) : (∫ z in Ioo 0 0.5, drop c a z) ≤ μ*0.5 := by
  have hi := portion_ii c a
  have hs : IntervalIntegrable (portion c a) volume 0 0.5 := hi.mono_set (by
    rw [uIcc_of_le zero_le_one,uIcc_of_le (by norm_num : (0:ℝ) ≤ 0.5)]
    exact Icc_subset_Icc_right (by norm_num))
  have ht : IntervalIntegrable (portion c a) volume 0.5 1 := hi.mono_set (by
    rw [uIcc_of_le zero_le_one,uIcc_of_le (by norm_num : (0.5:ℝ) ≤ 1)]
    exact Icc_subset_Icc_left (by norm_num))
  have h0 : Width (c+a*0) w := by rw [mul_zero,add_zero]; exact hw
  have h₁ := portion_bound c (by norm_num) (by norm_num) hs h0 hp
  have h₂ := portion_bound c (by norm_num) (by norm_num) ht hp (by rw [mul_one]; exact hq)
    (q:=q)
  rw [portion_eq c ha,oo_eq zero_le_one,← intervalIntegral.integral_add_adjacent_intervals hs ht]
  linarith only [h₁,h₂,hm]

end Clip

def drop (a : ℝ) (t : ℝ) := 1-min 1 (max 0 (|cosine t|-0.00131)/a)

theorem drop_pay (ha : 0 < a) : Pay (drop a) := Clip.drop_pay _ ha

theorem drop_period (a : ℝ) : Function.Periodic (drop a) 0.5 := Clip.drop_period _ _

theorem drop_mean (ha : 0 < a) (hp : Width (0.00131+a*0.5) p) (hq : Width (0.00131+a) q)
    (hm : (0.00084+2*p+q)/4 ≤ μ) : (∫ z in Ioo 0 0.5, drop a z) ≤ μ*0.5 := by
  have h : Width 0.00131 0.00084 := Width.cube (by norm_num) (by norm_num) (by norm_num)
  exact Clip.drop_mean _ h ha hp hq hm

theorem drop_mass (ha : 0 < a) (hp : Width (0.00131+a*0.5) p) (hq : Width (0.00131+a) q)
    (hm : (0.00084+2*p+q)/4 ≤ μ) (hμ : μ ≤ 0.5) : Mass (drop a) μ (0.5*μ*(1-μ)) := by
  exact mass_half (drop_pay ha) (fun z => (Clip.drop_unit 0.00131 ha z).2) (drop_period a)
    (drop_mean ha hp hq hm) hμ

end StandardMapModerateThreshold.Ripple
