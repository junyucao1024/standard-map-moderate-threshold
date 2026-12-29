module

public import StandardMapModerateThreshold.Meter.Stop
public import StandardMapModerateThreshold.Pressure.Frequency
public import StandardMapModerateThreshold.Relay.Units

/-!
# The two intervals controlling the principal cutoff
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Meter

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x a b : ℝ} {S : Set ℝ}

open Ledger Ledger.Policy
variable {m n : ℕ}
def band := {x : ℝ | |cos (2*π*x)| ≤ 0.3363}

def onBand := band.indicator (fun _ => (1:ℝ))

theorem band_pay : Pay onBand :=
  (pay_const zero_le_one).ind (measurableSet_le (by fun_prop) measurable_const)

theorem band_period : Function.Periodic onBand 0.5 := by
  intro x
  have he : x+0.5 ∈ band ↔ x ∈ band := by
    simp only [band,mem_ofPred_eq,show 2*π*(x+0.5) = 2*π*x+π by ring,cos_add_pi,abs_neg]
  by_cases h : x ∈ band
  · rw [onBand,indicator_of_mem h,indicator_of_mem (he.mpr h)]
  rw [onBand,indicator_of_notMem h,indicator_of_notMem (mt he.mp h)]

theorem band_bound (hx : x ∈ Ioo 0 0.5) (hb : x ∈ band) :
    x ∈ Icc 0.19537 0.30463 := by
  have he : 0.3363 < sin 0.3432 := lt_of_lt_of_le (by norm_num) (sin_ge_sub_cube (by norm_num))
  have ho : |sin (2*π*x-π/2)| ≤ 0.3363 := by
    rw [sin_sub_pi_div_two,abs_neg]; exact hb
  have hs : 0 ≤ 2*π*x := mul_nonneg (by positivity) hx.1.le
  have ht : 2*π*x ≤ π := by linarith only [mul_le_mul_of_nonneg_left hx.2.le pi_pos.le]
  have hl : 2*π*x-π/2 < 0.3432 := by
    by_contra! hu
    exact he.not_ge ((sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_pos])
      (by linarith only [ht]) hu).trans (abs_le.mp ho).2)
  have hr : -(2*π*x-π/2) < 0.3432 := by
    by_contra! hu
    have hh := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_pos])
      (by linarith only [hs]) hu
    rw [sin_neg] at hh
    linarith only [hh,he,(abs_le.mp ho).1]
  constructor
  · apply le_of_mul_le_mul_left _ pi_pos
    linarith only [hr,pi_gt_d4]
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [hl,pi_gt_d4]

theorem band_length : (∫ x in Ioo 0 0.5, onBand x) ≤ 0.10926 := by
  have ht : MeasurableSet band := measurableSet_le (by fun_prop) measurable_const
  have hu : Ioo 0 0.5 ∩ band ⊆ Icc 0.19537 0.30463 := fun x hx => band_bound hx.1 hx.2
  rw [onBand,setIntegral_indicator ht,setIntegral_const,smul_eq_mul,mul_one]
  exact (measureReal_mono hu measure_Icc_lt_top.ne).trans (by norm_num)

theorem band_part (hab : a ≤ b) :
    (∫ x in Ioo a b, onBand x) ≤ 0.21852 * (b-a+0.391) := by
  let n := ⌊2*(b-a)⌋
  let c := a+n • (0.5:ℝ)
  have hn : 0 ≤ n := Int.floor_nonneg.mpr (by linarith only [hab])
  have ha : a ≤ c := le_add_of_nonneg_right (zsmul_nonneg (by norm_num : (0:ℝ) ≤ 0.5) hn)
  have hb : c ≤ b := by
    rw [show c = a+(n:ℝ)*0.5 from by unfold c; rw [zsmul_eq_mul]]
    linarith only [show (n:ℝ) ≤ 2*(b-a) from Int.floor_le _]
  have hc : b ≤ c+0.5 := by
    unfold c; rw [zsmul_eq_mul]
    linarith only [show 2*(b-a) < (n:ℝ)+1 from Int.lt_floor_add_one _]
  have hl (a : ℝ) (m : ℤ) (hm : 0 ≤ m) :
      (∫ x in a..a + m • (0.5:ℝ), onBand x) ≤ m*0.10926 := by
    rw [band_period.intervalIntegral_add_zsmul_eq _ _ band_pay.interval,
      band_period.intervalIntegral_add_eq a 0,zero_add,zsmul_eq_mul,← oo_eq (by norm_num)]
    exact mul_le_mul_of_nonneg_left band_length (by exact_mod_cast hm)
  have h₁ : (∫ x in Ioo c b, onBand x) ≤ 0.10926 := by
    have hv := hl c 1 (by decide)
    rw [one_smul,Int.cast_one,one_mul,← oo_eq (hb.trans hc)] at hv
    exact le_trans (setIntegral_mono_set (band_pay.int_on measure_Ioo_lt_top.ne)
      (.of_forall band_pay.nn) (Eventually.of_forall (Ioo_subset_Ioo le_rfl hc))) hv
  have h₂ : (∫ x in Ioo c b, onBand x) ≤ b-c := by
    have ht := setIntegral_mono_on (μ:=volume) (band_pay.int_on measure_Ioo_lt_top.ne)
      (integrableOn_const measure_Ioo_lt_top.ne) (measurableSet_Ioo (a:=c) (b:=b))
      (fun x _ => show onBand x ≤ 1 from indicator_le_self' (fun _ _ => zero_le_one) _)
    rwa [setIntegral_const,smul_eq_mul,mul_one,volume_real_Ioo,max_eq_left (sub_nonneg.mpr hb)] at ht
  have ht : (∫ x in Ioo a c, onBand x) ≤ (n:ℝ)*0.10926 := by
    rw [oo_eq ha]
    exact hl a n hn
  have he : (∫ x in Ioo a c, onBand x) + (∫ x in Ioo c b, onBand x) =
      ∫ x in Ioo a b, onBand x := by
    rw [oo_eq ha,oo_eq hb,oo_eq hab]
    exact intervalIntegral.integral_add_adjacent_intervals (band_pay.interval _ _) (band_pay.interval _ _)
  rw [← he]
  linarith only [ht,h₁,h₂,show c = a+(n:ℝ)*0.5 from by unfold c; rw [zsmul_eq_mul]]

theorem gate₁ (hk : 1550 ≤ K k) (hs : Window S) :
    (∫ x in S, gate k (unit k) (Iic 519.1) x) ≤ 0.21852 * Flow.span S 0.391 := by
  have hp := gate_pay k (unit k) (measurableSet_Iic (a := 519.1))
  have hh : (∫ x in S, gate k (unit k) (Iic 519.1) x) ≤ ∫ x in S, onBand x := by
    apply integral_mono (hp.int_on hs.vol) (band_pay.int_on hs.vol)
    intro x
    by_cases he : rad k (unit k) x ∈ Iic 519.1
    · have ha := (div_le_iff₀ (unit_pos hk)).mp (mem_Iic.mp he)
      have hb : x ∈ band := by
        change |cos (2*π*x)| ≤ _
        apply le_of_mul_le_mul_left _ (show 0 < K k by linarith only [hk])
        rw [← abs_of_pos (show 0 < K k by linarith only [hk]),← abs_mul,
          show K k*cos (2*π*x) = Large.V k x-2 by rw [Large.V_eq]; ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos (show 0 < K k by linarith only [hk]),abs_of_pos (by norm_num : (0:ℝ) < 2)]
        rw [unit,M_eq,Large.A] at ha
        linarith only [ha,hk]
      rw [gate,indicator_of_mem he,onBand,indicator_of_mem hb]
    rw [gate,indicator_of_notMem he]; exact band_pay.nn _
  apply hh.trans
  obtain ⟨a,b,hab,rfl⟩ := hs.as_interval
  rw [Flow.span,volume_real_Ioo,max_eq_left (sub_nonneg.mpr hab)]
  exact band_part hab

end StandardMapModerateThreshold.Meter

/-!
## Rational majorants for a common exponential moment
-/

namespace StandardMapModerateThreshold.Meter

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {y s B w q u v : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

open Ledger Ledger.Policy
variable {m n j : ℕ}

def plan : Policy where
  w := 0.05
  j := 5.65
  l := 54
  c := 35
  f := 0.974701
  m := 1.131319
  A := 1.524096
  weakA := 1.524096
  V := 1.218827
  B := 1.131319
  q := 0.994172
  ω := 0.007946
  IW := 7.23144
  ID := 55.03443
  IC := 33.53937
  lo := 0.032518
  hi := 0.032519
  rh := 0.002814
  rd := 0.00092

theorem valid : plan.Valid := by
  constructor <;> norm_num [plan,direct,hcharge,rise,shift,head,extraW,main,ArcStep.price,ArcStep.amount]

theorem reserve : Reserve plan 0.53 := by
  constructor <;> norm_num [plan,direct,hcharge,rise,shift,head,extraW,main,ArcStep.price,ArcStep.amount,
    Policy.gap,spare,tariff]
def rate (u : ℝ) : ℝ :=
  if u ≤ 1.38 then 1.524096 else if u ≤ 9.48 then 1.218827 else if u ≤ 88.85 then 1.131319
    else if u ≤ 519.1 then 1.050095 else 0.974701

theorem rate_mono : Antitone rate := by
  intro u v huv
  unfold rate
  split_ifs <;> first | exact le_rfl | linarith

theorem rate_ticket {B : ℝ} {S : Set ℝ} (hs : S.OrdConnected)
    (ha : ∀ u ∈ S, s ≤ u) (hb : rate s ≤ B) : Ticket S s B rate := by
  have hl (u : ℝ) : 0 ≤ rate u := by unfold rate; split_ifs <;> norm_num
  exact ⟨hs,ha,(hl _).trans hb,rate_mono.measurable,rate_mono.antitoneOn _,
    fun u hu => ⟨hl _,(rate_mono (ha u hu)).trans hb⟩⟩

def count (u : ℝ) : ℝ :=
  if u ≤ 1.38 then 6 else if u ≤ 9.48 then 3 else if u ≤ 88.85 then 2
    else if u ≤ 519.1 then 1 else 0

theorem count_mono : Antitone count := by
  intro u v huv
  unfold count
  split_ifs <;> first | exact le_rfl | linarith

theorem count_pay : Pay count := by
  refine ⟨count_mono.measurable,fun u => ?_,6,by norm_num,fun u => ?_⟩ <;>
    unfold count <;> split_ifs <;> norm_num

theorem growth (n : ℕ) :
    exp (0.0745*n - 0.025628) ≤ 0.974701 * 1.07735^n := by
  have he : exp 0.0745 ≤ 1.07735 := by
    refine (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 5)).trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hb : exp (-0.025628) ≤ 0.974701 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.025628)]
  rw [sub_eq_neg_add,mul_comm,exp_add,exp_natCast_mul]
  exact mul_le_mul hb (pow_le_pow_left₀ (exp_pos _).le he n) (by positivity) (by norm_num)

theorem per_row (u : ℝ) : exp (0.0745 * count u - 0.025628) ≤ rate u := by
  have hh (n : ℕ) (y : ℝ) (hy : 0.974701 * 1.07735^n ≤ y) :=
    (growth n).trans hy
  unfold count rate
  split_ifs
  · exact hh 6 _ (by norm_num)
  · exact hh 3 _ (by norm_num)
  · exact hh 2 _ (by norm_num)
  · simpa using hh 1 1.050095 (by norm_num)
  simpa using hh 0 0.974701 (by norm_num)

end StandardMapModerateThreshold.Meter

/-!
## Evaluating the integral bounds in the stopped recursion
-/

namespace StandardMapModerateThreshold.Meter

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x s a b w q C u v : ℝ} {S : Set ℝ} {f g : ℝ → ℝ}

open Ledger Ledger.Policy
open Later (below one_of_le)
theorem rate_eq (u : ℝ) :
    rate (max 54 u) = 0.974701 + 0.075394 * below 519.1 u + 0.081224 * below 88.85 u := by
  rw [rate,ite_eq_right (by linarith only [le_max_left (54:ℝ) u]),
    ite_eq_right (by linarith only [le_max_left (54:ℝ) u])]
  rcases le_or_gt u 88.85 with hu|hu
  · rw [ite_eq_left (max_le (by norm_num) hu),one_of_le hu,
      one_of_le (show u ≤ 519.1 by linarith only [hu])]
    norm_num
  rw [ite_eq_right (fun h => hu.not_ge (le_trans (le_max_right _ _) h)),
    show below 88.85 u = 0 from indicator_of_notMem (notMem_Iic.mpr hu) _]
  rcases le_or_gt u 519.1 with hn|hn
  · rw [ite_eq_left (max_le (by norm_num) hn),one_of_le hn]
    norm_num
  rw [ite_eq_right (fun h => hn.not_ge (le_trans (le_max_right _ _) h)),below,
    indicator_of_notMem (notMem_Iic.mpr hn)]
  norm_num

theorem avg (hk : 1550 ≤ K k) (S : Set ℝ) (hs : Window S) :
    (∫ x in S, plan.Q k rate x) ≤ volume.real S*plan.q + plan.ω := by
  let f (a : ℝ) := gate k (unit k) (Iic a)
  have hi (a : ℝ) : IntegrableOn (f a) S :=
    (gate_pay _ _ measurableSet_Iic).int_on hs.vol
  have he (x : ℝ) :
      plan.Q k rate x = 0.974701 + 0.075394 * f 519.1 x + 0.081224 * f 88.85 x :=
    rate_eq _
  simp_rw [he]
  have hh : IntegrableOn (fun x => 0.974701 + 0.075394 * f 519.1 x) S :=
    Integrable.add (integrableOn_const hs.vol) (Integrable.const_mul (hi _) _)
  rw [integral_add hh (Integrable.const_mul (hi _) _),
    integral_add (integrableOn_const hs.vol) (Integrable.const_mul (hi _) _),
    setIntegral_const,smul_eq_mul,integral_const_mul,integral_const_mul]
  have h₁ : (∫ x in S, f 519.1 x) ≤ 0.21852 * (volume.real S + 0.391) := gate₁ hk hs
  have h₂ : (∫ x in S, f 88.85 x) ≤ 0.000415*88.85 * (volume.real S + 0.502) := gate_mass (Relay.fine_density hk) hk (by norm_num) (by norm_num) hs
  rw [show plan.q = 0.994172 by rfl,show plan.ω = 0.007946 by rfl]
  linarith only [h₁,h₂,measureReal_nonneg (μ := volume) (s := S)]

private theorem two {a b c u v : ℝ} (h : a ≤ b) (h' : b ≤ c)
    (he : ∀ x ∈ Ioc a b, rate x = u) (hf : ∀ x ∈ Ioc b c, rate x = v) :
    (∫ x in Ioc a c, rate x) = (b-a)*u+(c-b)*v := by
  have hi : IntegrableOn rate (Ioc a b) := (integrableOn_const (C := u)
    measure_Ioc_lt_top.ne).congr_fun (fun x hx => (he x hx).symm) measurableSet_Ioc
  have hj : IntegrableOn rate (Ioc b c) := (integrableOn_const (C := v)
    measure_Ioc_lt_top.ne).congr_fun (fun x hx => (hf x hx).symm) measurableSet_Ioc
  rw [← Ioc_union_Ioc_eq_Ioc h h',setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc hi hj,
    setIntegral_congr_fun measurableSet_Ioc (g := fun _ => u) he,
    setIntegral_congr_fun measurableSet_Ioc (g := fun _ => v) hf,
    setIntegral_const,setIntegral_const,volume_real_Ioc,volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr h'),smul_eq_mul,smul_eq_mul]

theorem small_price : (∫ x in plan.Wd, rate x) ≤ plan.IW := by
  have he := two (a:=0.05) (b:=1.38) (c:=5.65) (u:=1.524096) (v:=1.218827)
    (by norm_num) (by norm_num)
    (fun x hx => ite_eq_left hx.2) (fun x hx => by
      rw [rate,ite_eq_right hx.1.not_ge,ite_eq_left (hx.2.trans (by norm_num))])
  change (∫ x in Ioc 0.05 5.65, rate x) ≤ 7.23144
  rw [he]; norm_num

theorem pair_price (ha : 9.48 ≤ b) (hb : b ≤ 88.85) :
    (∫ x in Ioc 5.65 b, rate x) = (9.48-5.65)*1.218827+(b-9.48)*1.131319 := by
  apply two (by norm_num) ha
  · intro x hx
    rw [rate,ite_eq_right (not_le_of_gt (lt_trans (by norm_num) hx.1)),ite_eq_left hx.2]
  intro x hx
  rw [rate,ite_eq_right (not_le_of_gt (lt_trans (by norm_num) hx.1)),ite_eq_right hx.1.not_ge,
    ite_eq_left (hx.2.trans hb)]

theorem rule (hk : 1550 ≤ K k) (hu : K k ≤ 10000) : plan.Rule k rate := by
  refine ⟨valid,hk,hu,rate_ticket (S:=Ioi _) inferInstance (fun _ hx => le_of_lt hx)
    (by norm_num [plan,rate]),rate_ticket (S:=Ioi _) inferInstance (fun _ hx => le_of_lt hx)
    (by norm_num [plan,rate]),rate_ticket (S:=Ioc _ _) inferInstance (fun _ hx => hx.1.le)
    (by norm_num [plan,rate]),?_,by norm_num [plan,rate],by norm_num [plan,rate],?_,
    by norm_num [plan,rate],by norm_num [plan,rate],small_price,?_,?_,avg hk,
    ArcStep.Ticket.weakCap (rate_ticket (S:=Ioc _ _) inferInstance (fun _ hx => hx.1.le)
       (by norm_num [plan,rate]) (s:=plan.w))⟩
  · intro u; unfold rate; split_ifs <;> norm_num [plan]
  · intro u hu
    exact le_trans (by norm_num [plan,rate]) (rate_mono hu.2)
  · change (∫ x in Ioc 5.65 54, rate x) ≤ 55.03443
    rw [pair_price (by norm_num) (by norm_num)]; norm_num
  change (∫ x in Ioc 5.65 35, rate x) ≤ 33.53937
  rw [pair_price (by norm_num) (by norm_num)]; norm_num

end StandardMapModerateThreshold.Meter
