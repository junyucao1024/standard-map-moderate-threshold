module

public import StandardMapModerateThreshold.Runs.Few

/-!
# A separate price for adjacent alarm dates
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Runs

open Flow hiding level
open Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z a u v : ℝ} {h : ℝ → ℝ}
variable {p : Policy} {W : ℝ → ℝ} {m n : ℝ}
variable {i j e : ℕ}

local notation "μ₀" => OAI.StandardMapEntropy.area

def baseInk (k x : ℝ) := ink k 1550 x
def logInk (k : ℝ) (i : ℕ) (x : ℝ) :=
  max 0 (2.21 * ink k i x - 2.15 * baseInk k x)

theorem baseInk_eq (h : level k x ∈ Ioc (0:ℝ) 5.65) : baseInk k x = 1550 := by
  rw [baseInk,ink,indicator_of_mem h,Nat.cast_ofNat,min_eq_left]
  linarith only [show 1.176 ≤ tip (level k x) from boost_min (by norm_num) (by norm_num) _ _]

theorem logInk_pay (k : ℝ) (i : ℕ) : Pay (logInk k i) := by
  have h := ink_pay k i
  refine ⟨measurable_const.max ((measurable_const.mul h.meas).sub
    (measurable_const.mul (ink_pay k 1550).meas)),fun _ => le_max_left _ _,
    2.21*i,by positivity,fun u => max_le (by positivity) ?_⟩
  have hu : ink k i u ≤ (i:ℝ) := by
    by_cases he : level k u ∈ Ioc (0:ℝ) 5.65
    · rw [ink,indicator_of_mem he]; exact min_le_left ..
    rw [ink,indicator_of_notMem he]; positivity
  unfold baseInk
  linarith only [hu,(ink_pay k 1550).nn u]

theorem logInk_period (k : ℝ) (i : ℕ) (x : ℝ) (n : ℤ) :
    logInk k i (x+n) = logInk k i x := by rw [logInk,baseInk,ink_period,ink_period]; rfl

theorem baseInk_price (hk : 1550 ≤ K k) : (∫ x in Ioo 0 1, baseInk k x) ≤ 3.617 := by
  have hv : IntegrableOn (fun _ : ℝ => (1550:ℝ)) (Ioc 0 5.65) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine ((density hk).on_range hk (window_Ioo _ _) (cost_period hk) le_rfl (by norm_num)
    ((ink_pay k 1550).int_on measure_Ioo_lt_top.ne) hv (fun _ _ => by norm_num) ?_ ?_).trans ?_
  · intro x _ hx
    exact (baseInk_eq (k:=k) (x:=x) hx).le
  · intro x _ _ hx
    change level k x ∉ Ioc 0 5.65 at hx
    rw [ink,indicator_of_notMem hx]
  rw [span_period,setIntegral_const,volume_real_Ioc,smul_eq_mul]
  norm_num

def capInk (x : ℝ) := 2.21 * (1550 * tip x) - 2.15 * 1550

theorem capInk_nn (x : ℝ) : 0 ≤ capInk x := by
  unfold capInk
  linarith only [show 1.176 ≤ tip x from boost_min (by norm_num) (by norm_num) _ _]

theorem capInk_price :
    0.000413*(∫ u in Ioc 0 5.65, capInk u) ≤ 2.067 := by
  have hi : IntegrableOn (fun u => 2.21 * (1550 * tip u)) (Ioc 0 5.65) :=
    Integrable.const_mul (Integrable.const_mul (tip_int le_rfl (by norm_num)) _) _
  unfold capInk
  rw [integral_sub hi (integrableOn_const measure_Ioc_lt_top.ne),integral_const_mul,
    integral_const_mul,setIntegral_const,volume_real_Ioc,smul_eq_mul]
  rw [tip,boost_integral le_rfl (by norm_num) le_rfl (by norm_num),
    boost_high (by norm_num) le_rfl,zero_mul]
  norm_num

theorem logInk_price (hk : 1550 ≤ K k) (i : ℕ) :
    (∫ x in Ioo 0 1, logInk k i x) ≤ 2.067 := by
  have hi : IntegrableOn capInk (Ioc 0 5.65) := Integrable.sub
    (Integrable.const_mul (Integrable.const_mul (tip_int le_rfl (by norm_num)) _) _)
    (integrableOn_const measure_Ioc_lt_top.ne)
  refine ((density hk).on_range hk (window_Ioo _ _) (cost_period hk) le_rfl (by norm_num)
    ((logInk_pay k i).int_on measure_Ioo_lt_top.ne) hi (fun u _ => capInk_nn u) ?_ ?_).trans ?_
  · intro x _ hx
    rw [logInk,baseInk_eq (k:=k) (x:=x) hx]
    refine max_le (capInk_nn _) (sub_le_sub_right ?_ _)
    exact mul_le_mul_of_nonneg_left (ink_le k x i) (by norm_num)
  · intro x _ _ hx
    change level k x ∉ Ioc 0 5.65 at hx
    rw [logInk,baseInk,ink,ink,indicator_of_notMem hx,indicator_of_notMem hx]
    norm_num
  rw [span_period,mul_one]; exact capInk_price

def sheet (k : ℝ) (i : ℕ) (z : Point) := logInk k i z.1
def jointInk (k : ℝ) (i : ℕ) :=
  rev (stamp k 1550)*sheet k i + rev (sheet k i)*stamp k 1550

theorem sheet_live (k : ℝ) (i : ℕ) : Live (sheet k i) :=
  ⟨(logInk_pay k i).comp measurable_fst,fun x _ m _ => logInk_period k i x m⟩

theorem jointInk_live (k : ℝ) (i : ℕ) : Live (jointInk k i) :=
  ((stamp_live k 1550).flip.mul (sheet_live k i)).add
    ((sheet_live k i).flip.mul (stamp_live k 1550))

theorem jointInk_price (hk : 1550 ≤ K k) (i : ℕ) :
    (∫ z, jointInk k i (lift z) ∂μ₀) ≤ 14.954 := by
  have hf := sheet_live k i
  have hg := stamp_live k 1550
  have h₁ : (∫ z, (rev (stamp k 1550) * sheet k i) (lift z) ∂μ₀) ≤ 3.617*2.067 :=
    pair_price (ink_pay k 1550) (ink_period k 1550) hf.toPay hf.period
      (by norm_num) (baseInk_price hk) (fun _ => logInk_price hk i)
  have h₂ : (∫ z, (rev (sheet k i) * stamp k 1550) (lift z) ∂μ₀) ≤ 2.067*3.617 :=
    pair_price (logInk_pay k i) (logInk_period k i) hg.toPay hg.period
      (by norm_num) (logInk_price hk i) (fun _ => baseInk_price hk)
  simp only [jointInk,Pi.add_apply]
  rw [integral_add ((hg.flip.mul hf).toPay.int lift_meas.aemeasurable) ((hf.flip.mul hg).toPay.int lift_meas.aemeasurable)]
  exact (add_le_add h₁ h₂).trans (by norm_num)

theorem log_discount (ha : 0 < a) : 2.718*log (a/1550)*1550 ≤ 2.21*a - 2.15*1550 := by
  have h : log 1.23 ≤ 0.208 := by
    rw [log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have he := log_le_sub_one_of_pos (show 0 < (a/1550)/1.23 by positivity)
  rw [log_div (by positivity) (by norm_num)] at he
  rw [show a/1550/1.23 = a*100/(1550*123) by ring] at he
  linarith only [he,h,ha]

theorem flat (h : 0 < ink k i x) : baseInk k x = 1550 := by
  apply baseInk_eq
  by_contra he
  rw [ink,indicator_of_notMem he] at h
  exact lt_irrefl _ h

theorem jointInk_covers (k : ℝ) (i : ℕ) (z : Point)
    (h : 1550^2 * exp x ≤ start k i z * stamp k i z) :
    1550^2 * 2.718 * x ≤ jointInk k i z := by
  have hh := h.trans (mul_le_mul_of_nonneg_right (start_le k i z) ((stamp_live k i).nn z))
  have hp : 0 < ink k i z.2 * ink k i z.1 := lt_of_lt_of_le (by positivity) hh
  have hv := pos_of_mul_pos_left hp ((ink_pay k i).nn z.1)
  have hu := pos_of_mul_pos_right hp hv.le
  have hx : x ≤ log (ink k i z.2/1550) + log (ink k i z.1/1550) := by
    rw [← log_mul (by positivity) (by positivity),le_log_iff_exp_le (by positivity)]
    change _ ≤ ink k i z.2 * ink k i z.1 at hh
    linarith only [hh]
  change _ ≤ baseInk k z.2 * logInk k i z.1 + logInk k i z.2 * baseInk k z.1
  rw [flat hv,flat hu]
  have cover (y : ℝ) (he : 0 < ink k i y) :
      2.21 * ink k i y - 2.15*1550 ≤ logInk k i y := by
    rw [logInk,flat he]; exact le_max_right ..
  linarith only [hx,log_discount hu,log_discount hv,cover _ hv,cover _ hu]

def returnCost (p : Policy) (k : ℝ) (W : ℝ → ℝ) (i e : ℕ) :=
  p.liftD k W (rest p k W i e)

def frontCost (p : Policy) (k : ℝ) (W : ℝ → ℝ) (i : ℕ) :=
  jointInk k i + start k i * returnCost p k W i (i-1)

theorem return_live (l : Law p k W) (i e : ℕ) : Live (returnCost p k W i e) :=
  (rest_cost l i (by norm_num) (le_refl _) e).live.send l.mid k

theorem front_live (l : Law p k W) (i : ℕ) : Live (frontCost p k W i) :=
  (jointInk_live _ _).add ((start_live _ _).mul (return_live l i _))

theorem return_cost (l : Law p k W) (i e : ℕ) :
    pair (start k i) (returnCost p k W i e) ≤ 22.88 := by
  have hh := rest_cost l i (by norm_num) (le_refl _) e
  unfold returnCost
  rw [← mid_adj l (start_live k i) hh.live]
  exact ((start_middle l i).cap hh).trans (by norm_num)

theorem exp_price {x v : ℝ} (h : 1550^2 * exp x ≤ v) : 1550^2 * 2.718 * x ≤ v := by
  rcases le_total x 0 with hx|hx
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hx).trans
      ((by positivity : 0 ≤ 1550^2 * exp x).trans h)
  have hv := mul_le_mul_of_nonneg_right (add_one_le_exp (x-1)) (exp_pos 1).le
  rw [← exp_add,sub_add_cancel] at hv
  linarith only [h,hv,mul_le_mul_of_nonneg_right exp_one_gt_d9.le hx,hx]

theorem front_paid (l : Law p k W) (i : ℕ) (z : Point)
    (h : 1550^2 * exp x ≤ (start k i * rest p k W i i) z) :
    1550^2 * 2.718 * x ≤ frontCost p k W i z := by
  cases i with
  | zero =>
    rw [rest,Pi.mul_apply,Pi.zero_apply,mul_zero] at h
    exact False.elim ((by positivity : 0 < 1550^2 * exp x).not_ge h)
  | succ i =>
    rw [frontCost,Pi.add_apply,Nat.add_sub_cancel]
    rw [rest,Pi.mul_apply,Pi.add_apply] at h
    by_cases hz : level k z.1 ∈ Ioc (0:ℝ) 5.65
    · have he : p.liftD k W (rest p k W (i+1) i) z = 0 := by
        have hm : rad k (unit k) z.1 ∉ p.D := fun h =>
          (show 5.65 < level k z.1 from l.shared.j ▸ h.1).not_ge hz.2
        rw [liftD,send,indicator_of_notMem hm,zero_mul]
      rw [he,add_zero] at h
      exact le_add_of_le_of_nonneg (jointInk_covers _ _ _ h)
        (((start_live _ _).mul (return_live l _ _)).nn _)
    rw [stamp,ink,indicator_of_notMem hz,zero_add] at h
    exact le_add_of_nonneg_of_le ((jointInk_live k (i+1)).nn z) (exp_price h)

end StandardMapModerateThreshold.Runs
