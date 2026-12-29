module

public import StandardMapModerateThreshold.Pressure.Frequency

/-!
# One rational majorant for the exponential of the four cutoffs
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Pressure

open Later Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {x s u v : ℝ} {q w : Plane} {j : ℕ}

def row : Row where
  w := 0.56
  j := 10.8
  l := 90
  sh := 0.017
  sd := 0.094
  sw := 1.85
  b := 0.971
  B := 1.12839
  V := 1.2164
  W := 1.31128
  floor := 1.12838
  q := 0.99671
  ω := 0.01291
  d := 0.000064
  ε := 0.0008
  id := 90.883
  iw := 12.783
  rh := 0.00155
  rd := 0.00122
  cw := 1.327
  rw := 0.00004
  entry := 0

theorem shape : row.Shape := by constructor <;> norm_num [row]

theorem budget : row.Budget := by
  refine ⟨shape,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [row,extra,Row.edgeCost,δ₀]
  all_goals norm_num [Row.spend,Row.width,Row.residual,Row.gap,Row.hcost,
    Row.dcost,Row.wcost,Row.pieceCost,Row.edgeCost,Row.deposit]

def rate (u : ℝ) : ℝ :=
  if u ≤ 4 then 1.31128 else if u ≤ 28 then 1.2164 else if u ≤ 630 then 1.12839
    else if u ≤ 4450 then 1.04674 else 0.971

theorem rate_mono : Antitone rate := by
  intro u v huv
  unfold rate
  split_ifs <;> first | exact le_rfl | linarith

theorem rate_ticket {B : ℝ} {S : Set ℝ} (hs : S.OrdConnected)
    (ha : ∀ u ∈ S, s ≤ u) (hb : rate s ≤ B) : Ticket S s B rate := by
  have hl (u : ℝ) : 0 ≤ rate u := by unfold rate; split_ifs <;> norm_num
  exact ⟨hs,ha,(hl _).trans hb,rate_mono.measurable,rate_mono.antitoneOn _,
    fun u hu => ⟨hl _,(rate_mono (ha u hu)).trans hb⟩⟩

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

theorem weights : row.Weights rate := by
  refine ⟨rate_ticket (S := Ioi _) inferInstance (fun _ h => le_of_lt h) (by norm_num [row,rate]),
    rate_ticket (S := Ioc _ _) inferInstance (fun _ h => h.1.le) (by norm_num [row,rate]),
    rate_ticket (S := Ioc _ _) inferInstance (fun _ h => h.1.le) (by norm_num [row,rate]),
    ?_,?_,by norm_num [row,rate],?_,?_⟩
  · intro u
    exact ⟨by unfold Row.point rate; split_ifs <;> norm_num [row],
      (rate_mono (le_max_left _ _)).trans (by norm_num [row,rate])⟩
  · intro u _ hu
    exact le_trans (by norm_num [row,rate]) (rate_mono hu)
  · have he := two (a := 10.8) (b := 28) (c := 90) (u := 1.2164) (v := 1.12839)
      (by norm_num) (by norm_num)
      (fun x hx => by rw [rate,ite_eq_right (by linarith only [hx.1]),ite_eq_left hx.2])
      (fun x hx => by rw [rate,ite_eq_right (by linarith only [hx.1]),ite_eq_right hx.1.not_ge,
        ite_eq_left (by linarith only [hx.2])])
    exact he.le.trans (by norm_num [row])
  have he := two (a := 0.56) (b := 4) (c := 10.8) (u := 1.31128) (v := 1.2164)
    (by norm_num) (by norm_num) (fun x hx => by rw [rate,ite_eq_left hx.2])
    (fun x hx => by rw [rate,ite_eq_right hx.1.not_ge,ite_eq_left (by linarith only [hx.2])])
  exact he.le.trans (by norm_num [row])

end StandardMapModerateThreshold.Pressure

/-!
## Exponential moment bounds for the individual rows
-/

namespace StandardMapModerateThreshold.Pressure

open Later Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y s u v : ℝ} {q : Plane} {n : ℕ} {hk : 10000 ≤ K k}
variable {S : Set ℝ}

theorem rate_eq (u : ℝ) :
    row.point rate u = 0.971 + 0.07574 * below 4450 u + 0.08165 * below 630 u := by
  rw [Row.point,show row.l = 90 by rfl,rate,ite_eq_right (by linarith only [le_max_left (90:ℝ) u]),
    ite_eq_right (by linarith only [le_max_left (90:ℝ) u])]
  rcases le_or_gt u 630 with hu|hu
  · rw [ite_eq_left (max_le (by norm_num) hu),one_of_le hu,
      one_of_le (show u ≤ 4450 by linarith only [hu])]
    norm_num
  rw [ite_eq_right (fun h => hu.not_ge (le_trans (le_max_right _ _) h)),
    show below 630 u = 0 from indicator_of_notMem (notMem_Iic.mpr hu) _]
  rcases le_or_gt u 4450 with hn|hn
  · rw [ite_eq_left (max_le (by norm_num) hn),one_of_le hn]
    norm_num
  rw [ite_eq_right (fun h => hn.not_ge (le_trans (le_max_right _ _) h)),below,
    indicator_of_notMem (notMem_Iic.mpr hn)]
  norm_num

theorem market (hk : 10000 ≤ K k) : row.Market k (highScale k) rate := by
  refine Row.high_market hk shape weights rfl rfl (by norm_num [row])
    (by norm_num [row,Row.width]) ?_
  intro S hs
  let f (a : ℝ) := gate k (highScale k) (Iic a)
  have hi (a : ℝ) : IntegrableOn (f a) S :=
    (gate_pay _ _ measurableSet_Iic).int_on hs.vol
  have he (x : ℝ) :
      row.frozen k (highScale k) rate x = 0.971 + 0.07574 * f 4450 x + 0.08165 * f 630 x :=
    rate_eq _
  simp_rw [he]
  have hh : IntegrableOn (fun x => 0.971 + 0.07574 * f 4450 x) S :=
    Integrable.add (integrableOn_const hs.vol) (Integrable.const_mul (hi _) _)
  rw [integral_add hh (Integrable.const_mul (hi _) _),
    integral_add (integrableOn_const hs.vol) (Integrable.const_mul (hi _) _),
    setIntegral_const,smul_eq_mul,integral_const_mul,integral_const_mul]
  have h₁ : (∫ x in S, f 4450 x) ≤ 0.295 * (volume.real S + 0.502) := gate₁ hk hs
  have h₂ : (∫ x in S, f 630 x) ≤ 0.0411 * (volume.real S + 0.502) := gate₂ hk hs
  rw [show row.q = 0.99671 by rfl,show row.ω = 0.01291 by rfl]
  linarith only [h₁,h₂,measureReal_nonneg (μ := volume) (s := S)]

def count (u : ℝ) : ℝ :=
  if u ≤ 4 then 4 else if u ≤ 28 then 3 else if u ≤ 630 then 2
    else if u ≤ 4450 then 1 else 0

theorem count_mono : Antitone count := by
  intro u v huv
  unfold count
  split_ifs <;> first | exact le_rfl | linarith

theorem count_pay : Pay count := by
  refine ⟨count_mono.measurable,fun u => ?_,4,by norm_num,fun u => ?_⟩ <;>
    unfold count <;> split_ifs <;> norm_num

theorem growth (n : ℕ) :
    exp (0.075*n - 0.0295) ≤ 0.971 * 1.078^n := by
  have he : exp 0.075 ≤ 1.078 := by
    refine (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 5)).trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hb : exp (-0.0295) ≤ 0.971 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0295)]
  rw [sub_eq_neg_add,mul_comm,exp_add,exp_natCast_mul]
  exact mul_le_mul hb (pow_le_pow_left₀ (exp_pos _).le he n) (by positivity) (by norm_num)

theorem per_row (u : ℝ) : exp (0.075 * count u - 0.0295) ≤ rate u := by
  have hh (n : ℕ) (y : ℝ) (hy : 0.971 * 1.078^n ≤ y) :=
    (growth n).trans hy
  unfold count rate
  split_ifs
  · exact hh 4 _ (by norm_num)
  · exact hh 3 _ (by norm_num)
  · exact hh 2 _ (by norm_num)
  · simpa using hh 1 1.04674 (by norm_num)
  simpa using hh 0 0.971 (by norm_num)

end StandardMapModerateThreshold.Pressure

/-!
## Exact-length weighted paths with no unfinished weak letter
-/

namespace StandardMapModerateThreshold.Pressure

open Later Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y s t : ℝ} {q : Plane} {i j n : ℕ} {hk : 10000 ≤ K k}

def word (k : ℝ) : ℕ → Option Bool → Point → ℝ
  | 0, none => fun _ => 0
  | 0, some _ => fun _ => 1
  | n+1, none => row.liftH k (highScale k) rate (word k n true)
  | n+1, some h => row.update k (highScale k) rate h (fun _ => 0)
    (word k n true) (word k n false) (word k n none)

structure Credit (k : ℝ) (n : ℕ) : Prop where
  pay : ∀ h, Pay (word k n h)
  normal : ∀ h, row.Credit k (highScale k) rate 1.03 h (word k n h)
  weak : Bound row.sw (word k n none) (1.03*row.cw) (1.03*row.rw)

theorem base_credit (k : ℝ) : Credit k 0 := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|h)
    · exact pay_const le_rfl
    exact pay_const zero_le_one
  · intro h S hw g _
    have he : (∫ _ in S, row.b) ≤ ∫ x in S, row.frozen k (highScale k) rate x :=
      setIntegral_mono_on (integrableOn_const hw.vol)
        ((weights.pay budget k _).int_on hw.vol) hw.op.measurableSet fun x _ => (weights.frozen _).1
    rw [setIntegral_const,smul_eq_mul,show row.b = 0.971 by rfl] at he
    rw [word,setIntegral_const,smul_eq_mul]
    linarith only [he,budget.res_nn h,measureReal_nonneg (μ := volume) (s := S)]
  intro S hw g _
  rw [word,integral_zero]
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (budget.qpos.trans budget.cwq)) measureReal_nonneg) (mul_nonneg (by norm_num) budget.rw0)

theorem credit (hk : 10000 ≤ K k) (n : ℕ) : Credit k n := by
  induction n with
  | zero => exact base_credit _
  | succ n ih =>
    have h₀ : Pay (fun _ : Point => (0:ℝ)) := pay_const le_rfl
    have he : row.Stop 1.03 (fun _ => 0) := by
      intro S _ _ _; rw [integral_zero,show row.entry = 0 by rfl,zero_mul,mul_zero]
    refine ⟨?_,?_,?_⟩
    · rintro (_|h)
      · rw [word]
        exact weights.high.pay (ih.pay true) _ _
      rw [word]
      exact weights.update_pay h₀ (ih.pay true) (ih.pay false) (ih.pay none) _ _ _
    · intro h
      rw [word]
      exact (market hk).advance_credit budget (by norm_num) h₀ (ih.pay true) (ih.pay false)
        (ih.pay none) he (ih.normal true) (ih.normal false) ih.weak h
    rw [word]
    exact (market hk).after_weak budget (ih.pay true) (ih.normal true) (by norm_num)

theorem word_trace (hk : 10000 ≤ K k) (n : ℕ) :
    Zoom.Trace 0.017 (word k n true) 1.027 0.015 := by
  have he := credit hk n
  have hh : Zoom.Trace row.sh (word k n true) (1.03*row.q) (1.03*(row.ω+row.rh)) :=
    ⟨he.pay true,(he.normal true).avg (market hk) (by norm_num),by norm_num [row],by norm_num [row]⟩
  exact hh.mono le_rfl (by norm_num [row]) (by norm_num [row])

open Zoom Carry

def charge (k x : ℝ) (j n : ℕ) (y : ℝ) := enter k (word k n true) (state k x y j)

theorem paid_charge (hk : 10000 ≤ K k) (x : ℝ) (j n : ℕ) : Pay (charge k x j n) :=
  (pay_inside k (pass_pay (word_trace hk n).pay k 89.99)).comp (state_cont k x j).measurable

theorem price {a b : ℝ} (h : Sample hk x t a b i j) (n : ℕ) :
    (∫ y in Ico a b, charge k x j n y) ≤ (b-a)*1.057 :=
  (h.enter (trace_of_bound _ (word_trace hk n))).trans
    (mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.mpr h.patch.ab))

end StandardMapModerateThreshold.Pressure

/-!
## Lower bound on the exact word along a passing test
-/

namespace StandardMapModerateThreshold.Pressure

open Later Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x z u : ℝ} {p : Plane} {i j n : ℕ}

open Zoom Carry Decay
variable {a b : ℝ} {h g : Option Bool}

def allowed (u : ℝ) (h g : Option Bool) :=
  (90 < u ∧ g = some true) ∨ (10.8 < u ∧ u ≤ 90 ∧ h ≠ none ∧ g = some false) ∨
  (0.56 < u ∧ u ≤ 10.8 ∧ h = some true ∧ g = none)

theorem word_step (he : allowed (U k p) h g) (n : ℕ) :
    word k (n+1) h p = rate (U k p) * word k n g (Zoom.advance k p) := by
  have hh := show U k p = rad k (highScale k) p.1 by rfl
  have ht : U k p ∈ row.H ↔ 90 < U k p := Iff.rfl
  have hd : U k p ∈ row.D ↔ 10.8 < U k p ∧ U k p ≤ 90 := Iff.rfl
  have hw : U k p ∈ row.Wd ↔ 0.56 < U k p ∧ U k p ≤ 10.8 := Iff.rfl
  rcases he with ⟨hu,rfl⟩|⟨hu,hv,hs,rfl⟩|⟨hu,hv,rfl,rfl⟩
  · have ho : ¬ U k p ≤ 10.8 := by linarith only [hu]
    rcases h with _|(_|_) <;>
      simp only [word,Row.update,Row.optionW,Bool.false_eq_true,ite_false,ite_true,
        Row.liftH,Row.liftD,Row.liftW,send,← hh,indicator_of_mem (ht.mpr hu),
        indicator_of_notMem (mt hd.mp (fun h => hu.not_ge h.2)),
        indicator_of_notMem (mt hw.mp (fun h => ho h.2)),zero_mul,zero_add,add_zero] <;> rfl
  · rcases h with _|(_|_)
    · contradiction
    all_goals simp only [word,Row.update,Row.optionW,Bool.false_eq_true,ite_false,ite_true,
      Row.liftH,Row.liftD,Row.liftW,send,← hh,indicator_of_mem (hd.mpr ⟨hu,hv⟩),
      indicator_of_notMem (mt ht.mp hv.not_gt),indicator_of_notMem (mt hw.mp (fun h => hu.not_ge h.2)),
      zero_mul,zero_add,add_zero]; rfl
  have ho : ¬ 90 < U k p := by linarith only [hv]
  simp only [word,Row.update,Row.optionW,ite_true,Row.liftH,Row.liftD,Row.liftW,send,← hh,
    indicator_of_mem (hw.mpr ⟨hu,hv⟩),indicator_of_notMem (mt ht.mp ho),
    indicator_of_notMem (mt hd.mp (fun h => hv.not_gt h.1)),zero_mul,zero_add]
  rfl

def status (u : ℝ) : Option Bool :=
  if 90 < u then some true else if 10.8 < u then some false else none

def before (c : ℕ → ℝ) (j i : ℕ) (k : ℝ) := status (value k c (j+11+i))

def points (c : ℕ → ℝ) (j : ℕ) (k : ℝ) (i : ℕ) := count (site k c j i + 0.00001)

def score (k : ℝ) (c : ℕ → ℝ) (j : ℕ) := ∑ i ∈ Finset.range 1500, points c j k i

theorem word_bill (k x z : ℝ) (j n : ℕ) (c : ℕ → ℝ)
    (hs : ∀ i < n, allowed (site k (coeff k x z) j i)
      (before (coeff k x z) j i k) (before (coeff k x z) j (i+1) k))
    (ht : before (coeff k x z) j n k ≠ none)
    (hh : ∀ i < n, site k (coeff k x z) j i ≤ site k c j i + 0.00001) :
    exp (0.075*(∑ i ∈ Finset.range n, points c j k i) - 0.0295*n) ≤
      word k n (before (coeff k x z) j 0 k) (state k x z (j+12)) := by
  suffices hv : ∀ m r : ℕ, r+m = n →
      exp (0.075*(∑ i ∈ Finset.range m, points c j k (r+i)) - 0.0295*m) ≤
        word k m (before (coeff k x z) j r k) (state k x z (j+12+r)) by
    simpa using hv n 0 (zero_add n)
  intro m
  induction m with
  | zero =>
    intro r he
    rw [Nat.add_zero] at he
    subst r
    cases h : before (coeff k x z) j n k with
    | none => exact (ht h).elim
    | some l => simp [word]
  | succ m ih =>
    intro r he
    have hi : r < n := by omega
    rw [word_step (p := state k x z (j+12+r)) (by rw [Zoom.read]; exact hs r hi),
      Zoom.read,Zoom.next,Finset.sum_range_succ',Nat.cast_succ]
    have hv := ih (r+1) (by omega)
    have hu : (∑ i ∈ Finset.range m, points c j k (r+(i+1))) =
        ∑ i ∈ Finset.range m, points c j k (r+1+i) :=
      Finset.sum_congr rfl fun i _ => by rw [show r+(i+1)=r+1+i by omega]
    rw [hu,add_zero]
    rw [show j+12+r+1 = j+12+(r+1) by omega]
    rw [show ∀ a b : ℝ, 0.075*(a+b)-0.0295*((m:ℝ)+1) =
        (0.075*b-0.0295)+(0.075*a-0.0295*m) by intros;ring,exp_add]
    refine mul_le_mul ?_ hv (exp_pos _).le ((exp_pos _).le.trans (per_row _))
    exact le_trans (exp_le_exp.mpr (sub_le_sub_right
      (mul_le_mul_of_nonneg_left (count_mono (hh r hi)) (by norm_num)) _)) (per_row _)

end StandardMapModerateThreshold.Pressure

/-!
## The four counts at a witness are covered at every nearby point
-/

namespace StandardMapModerateThreshold.Pressure

open Later Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z t u v : ℝ} {i j n : ℕ} {hk : 10000 ≤ K k}

open Zoom Carry Decay
variable {a b : ℝ} {c d : ℕ → ℝ}

theorem transition (hx : 0.56 < x) (hp : 90 < y ∨ 90 < x ∨ 10.8 < y ∧ 10.8 < x) :
    allowed x (status y) (status x) := by
  rcases lt_or_ge 90 x with h|h
  · exact .inl ⟨h,by rw [status,ite_eq_left h]⟩
  rw [status.eq_def x,ite_eq_right h.not_gt]
  have hr : 90 < y ∨ 10.8 < y ∧ 10.8 < x :=
    hp.imp_right fun hn => hn.resolve_left h.not_gt
  split
  next hu =>
    have ht : 10.8 < y := hr.elim (fun he => by linarith only [he]) And.left
    exact .inr (.inl ⟨hu,h,by unfold status; rw [ite_eq_left ht]; split <;> simp,rfl⟩)
  next hu =>
    have ht : 90 < y := hr.resolve_right fun h => hu h.2
    exact .inr (.inr ⟨hx,le_of_not_gt hu,by rw [status,ite_eq_left ht],rfl⟩)

theorem pair_close (hm : min x y ≤ 12 → 90.0001 < max x y)
    (hu : |x-u| ≤ 0.00001) (hv : |y-v| ≤ 0.00001) :
    90 < u ∨ 90 < v ∨ 10.8 < u ∧ 10.8 < v := by
  rcases le_or_gt (min x y) 12 with hl|hl
  · rcases lt_max_iff.mp (hm hl) with he|he
    · exact Or.inl (by linarith only [he,(abs_le.mp hu).2])
    exact Or.inr (Or.inl (by linarith only [he,(abs_le.mp hv).2]))
  exact .inr (.inr ⟨by linarith only [(lt_min_iff.mp hl).1,(abs_le.mp hu).2],
    by linarith only [(lt_min_iff.mp hl).2,(abs_le.mp hv).2]⟩)

theorem accepted (hw : Wide k c j) (hb : 90 < value k d (j+11))
    (hh : ∀ i < 1500, |site k c j i-site k d j i| ≤ 0.00001) (i : ℕ) (hi : i < 1500) :
    allowed (site k d j i) (before d j i k) (before d j (i+1) k) := by
  rw [before,before,show j+11+(i+1) = j+12+i by omega]
  apply transition
  · linarith only [hw.rows _ hi,(abs_le.mp (hh i hi)).2]
  cases i with
  | zero => exact Or.inl hb
  | succ i =>
    rw [show j+11+(i+1) = j+12+i by omega]
    exact pair_close (hw.pair i (by omega)) (hh i (by omega)) (hh (i+1) hi)

theorem estimate (h : Sample hk x t a b i j) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b)
    (hd : |y-z| ≤ 3*mesh (base k) i) (hw : Wide k (coeff k x y) j) :
    exp (0.075*score k (coeff k x y) j - 44.25) ≤ charge k x j 1500 z := by
  have hc {n : ℕ} (hn : n ≤ 1512) := Later.close h hy hz hd hn
  have hr : relaxed k (coeff k x z) j := by
    intro n hn
    linarith only [hw.early n hn,(abs_le.mp (hc (show n ≤ 1512 by omega))).2]
  have hb : 90 < value k (coeff k x z) (j+11) := by
    linarith only [hw.bridge,(abs_le.mp (hc (by decide : 11 ≤ 1512))).2]
  have hh (n : ℕ) (hn : n < 1500) :
      |site k (coeff k x y) j n - site k (coeff k x z) j n| ≤ 0.00001 := by
    unfold site
    rw [add_assoc]
    exact hc (by omega)
  have ht : before (coeff k x z) j 1500 k ≠ none := by
    have he : 10.8 < site k (coeff k x z) j 1499 := by
      linarith only [hw.endpt,(abs_le.mp (hh 1499 (by decide))).2]
    change status (site k (coeff k x z) j 1499) ≠ none
    unfold status
    rw [ite_eq_left he]
    split <;> simp
  have he := word_bill k x z j 1500 (coeff k x y) (accepted hw hb hh) ht
    (fun n hn => by linarith only [(abs_le.mp (hh n hn)).1])
  rw [show before (coeff k x z) j 0 k = some true by
    change status (value k (coeff k x z) (j+11)) = _
    rw [status,ite_eq_left hb],show (0.0295:ℝ) * ↑(1500:ℕ) = 44.25 by norm_num] at he
  rw [charge,enter,inside_eq hr,pass_eq,Zoom.read,ite_eq_left (show
    89.99 < value k (coeff k x z) (j+11) by linarith only [hb]),Zoom.next]
  exact he

end StandardMapModerateThreshold.Pressure

/-!
## An affine combination of the two costs and the number of exclusions
-/

namespace StandardMapModerateThreshold.Pressure

open Later Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z s t : ℝ} {w : Plane} {i j n : ℕ} {hk : 10000 ≤ K k}

open Zoom Carry Decay Cover

variable {a b : ℝ} {l : ℕ}

theorem exp_large : 11 ≤ exp 2.4 := by
  have h0 : (11:ℝ) ≤ 2.718 * 2.718 * (1 + 0.1 + 0.1^2/2)^4 := by norm_num
  rw [show (2.4:ℝ) = (1+1)+(↑(4:ℕ)*0.1) by norm_num,exp_add,exp_add,exp_natCast_mul]
  refine h0.trans (mul_le_mul (mul_self_le_mul_self (by norm_num)
    (by linarith only [exp_one_gt_d9])) (pow_le_pow_left₀ (by norm_num) ?_ 4)
    (by norm_num) (by positivity))
  linarith only [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.1)]

theorem tangent (x : ℝ) : exp 2.4 * (1+x-2.4) ≤ exp x := by
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (x-2.4)) (exp_pos 2.4).le
  rwa [← exp_add,add_sub_cancel,show x-2.4+1 = 1+x-2.4 by ring] at he

theorem depth_cost (n : ℕ) (hf : exp (0.075*x-44.25) ≤ s) (hg : exp (0.075*y-44.25) ≤ t)
    (hd : 1468 ≤ 3*(n:ℝ)+x+y) :
    14 ≤ exp (0.0324*n) + 0.144*(s+t) := by
  have he : (1.3:ℝ) ≤ (1+0.0324*n-2.4)+
      0.144*((1+(0.075*x-44.25)-2.4)+(1+(0.075*y-44.25)-2.4)) := by linarith only [hd]
  have hh := mul_le_mul exp_large he (by norm_num) (exp_pos _).le
  linarith only [hh,tangent (0.0324*n),(tangent _).trans hf,(tangent _).trans hg]

theorem depth_rate : 0.968 * exp 0.0324 ≤ 1 := by
  have he := exp_bound' (by norm_num : (0:ℝ) ≤ 0.0324) (by norm_num) (by decide : 0 < 5)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith only [he]

def total (k x : ℝ) (j l : ℕ) (z : ℝ) :=
  charge k x j 1500 z + charge k x l 1500 (mirror k x z)

theorem paid_total (hk : 10000 ≤ K k) (x : ℝ) (j l : ℕ) : Pay (total k x j l) :=
  (paid_charge hk x j 1500).add
    ((paid_charge hk x l 1500).comp (measurable_const.sub measurable_id'))

theorem total_price (h : Duo hk x t a b i j l) :
    (∫ z in Ico a b, total k x j l z) ≤ (b-a) * 2.114 := by
  have hi := (paid_charge hk x j 1500).int_on (μ := volume) (S := Ico a b) measure_Ico_lt_top.ne
  have hg : Pay (fun y => charge k x l 1500 (mirror k x y)) :=
    (paid_charge hk x l 1500).comp (measurable_const.sub measurable_id')
  have he := price h.pos 1500
  rw [reflected] at he
  unfold total
  rw [integral_add hi (hg.int_on measure_Ico_lt_top.ne),flip_sum h.ab.le]
  exact (add_le_add (price h.neg 1500) he).trans_eq (by ring)

def loss (k x : ℝ) (j l : ℕ) (y : ℝ) :=
  score k (coeff k x y) j + score k (coeff k x (mirror k x y)) l

theorem loss_nn (k x : ℝ) (j l : ℕ) (y : ℝ) : 0 ≤ loss k x j l y :=
  add_nonneg (Finset.sum_nonneg fun _ _ => count_pay.nn _)
    (Finset.sum_nonneg fun _ _ => count_pay.nn _)

def set (k x a b : ℝ) (i j l : ℕ) :=
  {z : ℝ | ∃ y ∈ Ico a b, success k x j l y ∧ |y-z| < 3*mesh (base k) i}

theorem open_set (k x a b : ℝ) (i j l : ℕ) : IsOpen (set k x a b i j l) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨y,hy,hs,hd⟩
  have he := isOpen_lt (show Continuous (fun z => |y-z|) by fun_prop) continuous_const
    (g := fun _ => 3*mesh (base k) i)
  filter_upwards [he.mem_nhds (show z ∈ _ from hd)] with w hw using ⟨y,hy,hs,hw⟩

def audit (k x a b : ℝ) (i j l : ℕ) := (set k x a b i j l).indicator
  (fun z => max 0 (14 - 0.144*total k x j l z))

theorem paid_audit (hk : 10000 ≤ K k) (x a b : ℝ) (i j l : ℕ) :
    Pay (audit k x a b i j l) := by
  have ht := paid_total hk x j l
  refine Pay.ind ?_ (open_set _ _ _ _ _ _ _).measurableSet
  exact ⟨measurable_const.max (measurable_const.sub (measurable_const.mul ht.meas)),
    fun _ => le_max_left _ _,14,by norm_num,fun z => max_le (by norm_num)
      (sub_le_self _ (mul_nonneg (by norm_num) (ht.nn _)))⟩

theorem witness (h : Duo hk x t a b i j l) (hz : z ∈ Ico a b)
    (ha : 1 < balance (audit k x a b i j l) 0.968 n z) :
    ∃ y ∈ Ico a b, success k x j l y ∧ |y-z| < 3*mesh (base k) i ∧
      3*(n:ℝ)+loss k x j l y < 1468 := by
  have hn := pos_of_balance (paid_audit hk x a b i j l) (zero_lt_one.trans ha)
  have hm : z ∈ set k x a b i j l := by
    by_contra hc
    rw [audit,indicator_of_notMem hc] at hn
    exact lt_irrefl _ hn
  obtain ⟨y,hy,hs,hd⟩ := id hm
  refine ⟨y,hy,hs,hd,lt_of_not_ge fun he => ?_⟩
  have h₁ := estimate h.neg (Ico_subset_Icc_self hy) (Ico_subset_Icc_self hz) hd.le hs.1
  have h₂ := estimate h.pos (flip_mem k x (Ico_subset_Icc_self hy))
    (flip_mem k x (Ico_subset_Icc_self hz)) ((flip_dist k x y z).trans_le hd.le) hs.2.1
  have ht : 14 ≤ exp (0.0324*n)+0.144*total k x j l z :=
    depth_cost n h₁ h₂ (by rw [add_assoc]; exact he)
  have hu : audit k x a b i j l z ≤ exp (0.0324*n) := by
    rw [audit,indicator_of_mem hm]
    exact max_le (exp_pos _).le (sub_le_iff_le_add.mpr ht)
  apply ha.not_ge
  apply (mul_le_mul_of_nonneg_left hu (pow_nonneg (by norm_num : (0:ℝ) ≤ 0.968) n)).trans
  rw [mul_comm 0.0324,exp_natCast_mul,← mul_pow]
  exact pow_le_one₀ (by positivity) depth_rate

end StandardMapModerateThreshold.Pressure
