module

public import StandardMapModerateThreshold.Flow.Starter

/-!
# Power weights and their exact interval integrals
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal
open intervalIntegral

variable {m T t u v a b : ℝ}

def boost (m T t u : ℝ) := m * (max 1 (T/u)) ^ t

theorem boost_meas (m T t : ℝ) : Measurable (boost m T t) := by
  unfold boost
  fun_prop

theorem boost_min (hm : 0 ≤ m) (ht : 0 ≤ t) (T u : ℝ) : m ≤ boost m T t u :=
  le_mul_of_one_le_right hm (one_le_rpow (le_max_left _ _) ht)

theorem boost_pos (hm : 0 < m) (T t u : ℝ) : 0 < boost m T t u :=
  mul_pos hm (rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _)

theorem boost_anti (hm : 0 ≤ m) (hT : 0 ≤ T) (ht : 0 ≤ t) (hu : 0 < u) (hv : u ≤ v) :
    boost m T t v ≤ boost m T t u :=
  mul_le_mul_of_nonneg_left (rpow_le_rpow (zero_le_one.trans (le_max_left _ _))
    (max_le_max le_rfl (div_le_div_of_nonneg_left hT hu hv)) ht) hm

theorem boost_low (hu : 0 < u) (hv : u ≤ T) (m t : ℝ) :
    boost m T t u = m*(T/u)^t := by
  rw [boost,max_eq_right ((one_le_div hu).mpr hv)]

theorem boost_high (hT : 0 < T) (hu : T ≤ u) (m t : ℝ) :
    boost m T t u = m := by
  rw [boost,max_eq_left ((div_le_one (hT.trans_le hu)).mpr hu),one_rpow,mul_one]

theorem boost_split (hu : 0 < u) (hv : u ≤ T) (m t : ℝ) :
    boost m T t u = (m*T^t)*u^(-t) := by
  rw [boost_low hu hv,div_rpow (hu.le.trans hv) hu.le,rpow_neg hu.le,div_eq_mul_inv,mul_assoc]

theorem boost_integrable (ha : 0 ≤ a) (hb : b ≤ T) (ht : t < 1) (m : ℝ) :
    IntegrableOn (boost m T t) (Ioc a b) := by
  have hi := (intervalIntegrable_rpow' (a := a) (b := b) (r := -t)
    (by linarith only [ht])).1
  exact (IntegrableOn.congr_fun (Integrable.const_mul hi (m*T^t))
    (fun u hu => (boost_split (ha.trans_lt hu.1) (hu.2.trans hb) m t).symm) measurableSet_Ioc)

theorem boost_end (ha : 0 ≤ a) (hb : a ≤ T) (ht : t < 1) (m : ℝ) :
    m*T^t*a^(-t+1) = a*boost m T t a := by
  rcases ha.eq_or_lt with he|he
  · rw [← he,zero_rpow (by linarith only [ht] : -t + 1 ≠ 0),mul_zero,zero_mul]
  rw [boost_split he hb,rpow_add he,rpow_one]
  ring

theorem boost_integral (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (ht : t < 1) (m : ℝ) :
    (∫ u in Ioc a b, boost m T t u) =
      (b * boost m T t b - a * boost m T t a)/(1-t) := by
  have he : EqOn (boost m T t) (fun u => (m*T^t)*u^(-t)) (Ioc a b) :=
    fun u hu => boost_split (ha.trans_lt hu.1) (hu.2.trans hb) m t
  rw [setIntegral_congr_fun measurableSet_Ioc he,MeasureTheory.integral_const_mul,
    ← integral_of_le hab,integral_rpow (.inl (by linarith only [ht])),
    ← mul_div_assoc,mul_sub,boost_end (ha.trans hab) hb ht,boost_end ha (hab.trans hb) ht,
    neg_add_eq_sub]

theorem sqrt_boost (hm : 0 ≤ m) (T t u : ℝ) :
    √(boost m T t u) = boost (√m) T (t/2) u := by
  rw [boost,sqrt_mul hm,sqrt_eq_rpow (max 1 (T/u) ^ t),← rpow_mul (zero_le_one.trans
    (le_max_left 1 (T/u))),mul_one_div,boost]

theorem boost_ticket {P : Set ℝ} {B : ℝ} (hm : 0 ≤ m) (hT : 0 ≤ T) (ht : 0 ≤ t)
    (hp : P.OrdConnected) (hl : ∀ x ∈ P, a ≤ x) (ha : 0 < a)
    (hb : boost m T t a ≤ B) : Ticket P a B (boost m T t) := by
  have hn (x : ℝ) := hm.trans (boost_min hm ht T x)
  refine ⟨hp,hl,(hn _).trans hb,boost_meas _ _ _,?_,?_⟩
  · exact fun _ hx _ _ hxy => boost_anti hm hT ht (ha.trans_le (hl _ hx)) hxy
  exact fun x hx => ⟨hn _,(boost_anti hm hT ht ha (hl _ hx)).trans hb⟩

theorem boost_area {l j I : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (ht : t < 1)
    (hu : boost m T t b ≤ l) (hv : j ≤ boost m T t a)
    (hi : b*l - a*j ≤ I * (1-t)) :
    (∫ u in Ioc a b, boost m T t u) ≤ I := by
  rw [boost_integral ha hab hb ht,div_le_iff₀ (sub_pos.mpr ht)]
  exact (sub_le_sub (mul_le_mul_of_nonneg_left hu (ha.trans hab))
    (mul_le_mul_of_nonneg_left hv ha)).trans hi

theorem Row.boost_weights {p : Row} {j w : ℝ} (hs : p.Budget) (hm : p.b ≤ m)
    (ht : 0 ≤ t) (ht' : t < 1) (hT : p.l ≤ T)
    (hB : boost m T t p.l ∈ Icc p.floor p.B) (hV : boost m T t p.j ∈ Icc j p.V)
    (hW : boost m T t p.w ∈ Icc w p.W)
    (hi : p.l * p.B - p.j*j ≤ p.id * (1-t))
    (hi' : p.j * p.V - p.w*w ≤ p.iw * (1-t)) :
    p.Weights (boost m T t) := by
  have h := hs.b0.trans hm
  have h₁ := hs.lpos.le.trans hT
  refine ⟨boost_ticket h h₁ ht ordConnected_Ioi (fun _ hx => hx.le) hs.lpos hB.2,
    boost_ticket h h₁ ht ordConnected_Ioc (fun _ hx => hx.1.le) hs.jpos hV.2,
    boost_ticket h h₁ ht ordConnected_Ioc (fun _ hx => hx.1.le) hs.wpos hW.2,?_,?_,hB.1,
    boost_area hs.jpos.le hs.jl hT ht' hB.2 hV.1 hi,
    boost_area hs.wpos.le hs.wj (hs.jl.trans hT) ht' hV.2 hW.1 hi'⟩
  · exact fun u => ⟨hm.trans (boost_min h ht T _),
      (boost_anti h h₁ ht hs.lpos (le_max_left _ u)).trans hB.2⟩
  exact fun u hu hu' => hB.1.trans (boost_anti h h₁ ht (hs.wpos.trans hu) hu')

theorem power_box (M A B X Y : ℕ) {l h : ℝ} (hB : 0 < B) (hu : 0 < u) (hv : u ≤ T)
    (hm : m = (M:ℝ)/10^6) (ha : T/u = (A:ℝ)/B)
    (hx : l = (X:ℝ)/10^6) (hy : h = (Y:ℝ)/10^6)
    (hl : X^40 * B^3 ≤ M^40 * A^3) (hr : M^40 * A^3 ≤ Y^40 * B^3) :
    boost m T 0.075 u ∈ Icc l h := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  have hp : 0 ≤ (A:ℝ)/B := by positivity
  have hl' : (X:ℝ)^40 * B^3 ≤ (M:ℝ)^40 * (A:ℝ)^3 := by exact_mod_cast hl
  have hr' : (M:ℝ)^40 * (A:ℝ)^3 ≤ (Y:ℝ)^40 * B^3 := by exact_mod_cast hr
  have he : (((A:ℝ)/B)^(0.075:ℝ))^(40:ℕ) = (A:ℝ)^3/B^3 := by
    rw [← rpow_mul_natCast hp,← div_pow,show (0.075:ℝ)*↑(40:ℕ) = ↑(3:ℕ) by norm_num,rpow_natCast]
  rw [boost_low hu hv,hm,ha,hx,hy,mem_Icc]
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (40:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,he,div_pow,div_pow,div_mul_div_comm]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by rw [← mul_assoc,mul_right_comm]; exact mul_le_mul_of_nonneg_right hl' (by positivity))
  apply le_of_pow_le_pow_left₀ (by decide : (40:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,he,div_pow,div_pow,div_mul_div_comm]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    (by rw [← mul_assoc _ _ ((B:ℝ)^3),mul_right_comm ((Y:ℝ)^40)]
        exact mul_le_mul_of_nonneg_right hr' (by positivity))

def τ : ℝ := 0.075
def γ : ℝ := log 10000 * τ

theorem γ_lower : 0.69075 ≤ γ := by
  have h : 9.21 ≤ log (10000:ℝ) := by
    have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3^9/(2*10000))
    rw [log_div (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num),log_pow] at he
    push_cast at he
    linarith only [he,log_three_gt_d9,log_two_lt_d9]
  unfold γ τ
  linarith only [h]

theorem gamma_pos : 0 < γ := by linarith only [γ_lower]

theorem discount (M A B : ℕ) {z : ℝ} (hb : 0 < B) (he : z * τ * B = (A:ℝ))
    (hs : m = (M:ℝ)/10^6) (hc : (10^6)^B ≤ M^B * 10000^A) :
    exp (γ * (-z)) ≤ m := by
  have hh : ((10:ℝ)^6)^B ≤ (M:ℝ)^B * 10000^A := by exact_mod_cast hc
  rw [hs]
  apply le_of_pow_le_pow_left₀ hb.ne' (by positivity)
  have ht : (B:ℝ)*(γ * -z) = -((A:ℝ)*log 10000) := by
    rw [← he,γ]; ring
  rw [← exp_natCast_mul,ht,exp_neg,exp_natCast_mul,exp_log (by norm_num),div_pow]
  rw [inv_le_iff_one_le_mul₀' (by positivity),mul_comm,div_mul_eq_mul_div,one_le_div (by positivity)]
  exact hh

theorem end_discount : exp (γ * (-18)) ≤ 0.000004 :=
  discount 4 27 20 (by decide) (by norm_num [τ]) (by norm_num) (by decide +kernel)

theorem first_discount : exp (γ * (-0.11)) ≤ 0.92683 :=
  discount 926830 33 4000 (by decide) (by norm_num [τ]) (by norm_num) (by decide +kernel)

theorem second_discount : exp (γ * (-0.028)) ≤ 0.980845 :=
  discount 980845 21 10000 (by decide) (by norm_num [τ]) (by norm_num) (by decide +kernel)

end StandardMapModerateThreshold.Flow

/-!
## Constants of the two logarithmic rows
-/

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal

def rowA : Row where
  w := 0.75
  j := 9
  l := 110
  sh := 0.0093
  sd := 0.113
  sw := 1.37
  b := 0.92683
  B := 1.29986
  V := 1.56831
  W := 1.88961
  floor := 1.29985
  q := 0.98045
  ω := 0.05362
  d := 0.000064
  ε := 0.0008
  id := 139.32
  iw := 13.73
  rh := 0.009
  rd := 0.0078
  cw := 1.733
  rw := 0.000217
  entry := 1/350

def GA := boost 0.92683 10000 τ

theorem shapeA : rowA.Shape := by
  constructor <;> norm_num [rowA]

theorem budgetA : rowA.Budget := by
  refine ⟨shapeA,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [rowA,extra,Row.edgeCost,δ₀]
  all_goals norm_num [Row.spend,Row.width,Row.residual,Row.gap,Row.hcost,
    Row.dcost,Row.wcost,Row.pieceCost,Row.edgeCost,Row.deposit]

theorem boxA0 : GA 110 ∈ Icc 1.29985 1.29986 :=
  power_box 926830 1000 11 1299850 1299860 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem boxA1 : GA 9 ∈ Icc 1.56830 1.56831 :=
  power_box 926830 10000 9 1568300 1568310 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem boxA2 : GA 0.75 ∈ Icc 1.88960 1.88961 :=
  power_box 926830 40000 3 1889600 1889610 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem weightsA : rowA.Weights GA :=
  Row.boost_weights budgetA le_rfl (by norm_num [τ]) (by norm_num [τ])
    (by norm_num [rowA]) boxA0 boxA1 boxA2
    (by norm_num [rowA,τ]) (by norm_num [rowA,τ])

def rowB : Row where
  w := 0.75
  j := 9
  l := 70
  sh := 0.0146
  sd := 0.113
  sw := 1.37
  b := 0.980845
  B := 1.26124
  V := 1.47099
  W := 1.77235
  floor := 1.26123
  q := 0.9908
  ω := 0.005
  d := 0.000064
  ε := 0.0008
  id := 81.134
  iw := 12.876
  rh := 0.0045
  rd := 0.0035
  cw := 1.655
  rw := 0.000167
  entry := 1/550

def GB := boost 0.980845 2000 τ

theorem shapeB : rowB.Shape := by
  constructor <;> norm_num [rowB]

theorem budgetB : rowB.Budget := by
  refine ⟨shapeB,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [rowB,extra,Row.edgeCost,δ₀]
  all_goals norm_num [Row.spend,Row.width,Row.residual,Row.gap,Row.hcost,
    Row.dcost,Row.wcost,Row.pieceCost,Row.edgeCost,Row.deposit]

theorem boxB0 : GB 70 ∈ Icc 1.26123 1.26124 :=
  power_box 980845 200 7 1261230 1261240 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem boxB1 : GB 9 ∈ Icc 1.47098 1.47099 :=
  power_box 980845 2000 9 1470980 1470990 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem boxB2 : GB 0.75 ∈ Icc 1.77234 1.77235 :=
  power_box 980845 8000 3 1772340 1772350 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem weightsB : rowB.Weights GB :=
  Row.boost_weights budgetB le_rfl (by norm_num [τ]) (by norm_num [τ])
    (by norm_num [rowB]) boxB0 boxB1 boxB2
    (by norm_num [rowB,τ]) (by norm_num [rowB,τ])

end StandardMapModerateThreshold.Flow
