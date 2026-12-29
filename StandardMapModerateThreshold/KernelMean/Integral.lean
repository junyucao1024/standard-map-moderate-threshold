module

public import StandardMapModerateThreshold.Bond.Price

/-!
# The integrable correction to constant phase density
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.KernelMean

open Real Det Bond Large MeasureTheory intervalIntegral Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x t a b : ℝ}

def invAdd (x : ℝ) := (1+|x|)⁻¹

theorem invAdd_cont : Continuous invAdd := by
  unfold invAdd
  exact (continuous_const.add continuous_id.abs).inv₀ (fun x => by change (1:ℝ)+|x| ≠ 0; positivity)

theorem invAdd_int : (∫ x in (0:ℝ)..1, invAdd x) = log 2 := by
  have he : (∫ x in (0:ℝ)..1, invAdd x) = ∫ x in (0:ℝ)..1, (1+x)⁻¹ := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le zero_le_one]
    exact fun x hx => by rw [invAdd,abs_of_nonneg hx.1]
  rw [he]
  have h (x : ℝ) (hx : x ∈ uIcc 0 1) : HasDerivAt (fun t : ℝ => log (1+t)) (1+x)⁻¹ x := by
    rw [uIcc_of_le zero_le_one] at hx
    simpa [one_div] using (((hasDerivAt_id' x).const_add 1).log
      (show 1+x ≠ 0 by linarith only [hx.1]))
  rw [integral_eq_sub_of_hasDerivAt h]
  · norm_num
  exact ContinuousOn.intervalIntegrable (by
    refine (continuous_const.add continuous_id).continuousOn.inv₀ ?_
    rw [uIcc_of_le zero_le_one]
    exact fun x hx => (add_pos_of_pos_of_nonneg one_pos hx.1).ne')

theorem invAdd_neg : (∫ x in (-1:ℝ)..0, invAdd x) = log 2 := by
  have he := integral_comp_neg (a := 0) (b := 1) invAdd
  have h (x : ℝ) : invAdd (-x) = invAdd x := by simp [invAdd]
  simp only [h,neg_zero,invAdd_int] at he
  exact he.symm

def correction (x : ℝ) := invAdd (sin (2*π*x)) * |cos (2*π*x)|

theorem correction_cont : Continuous correction :=
  (invAdd_cont.comp (by fun_prop : Continuous (fun x => sin (2*π*x)))).mul (by fun_prop)

def sineMap (x : ℝ) := sin (2*π*x)
def velocity (x : ℝ) := cos (2*π*x)*(2*π)

theorem wave_slope (x : ℝ) : HasDerivAt sineMap (velocity x) x := by
  simpa [velocity] using! ((hasDerivAt_id' x).const_mul (2*π)).sin

theorem stretch (h : a ≤ b) (he : FixedSign velocity a b) :
    (∫ x in a..b, correction x) * (2*π) = |∫ x in sineMap a..sineMap b, invAdd x| := by
  rw [← subst_abs h wave_slope (by unfold velocity; fun_prop) he invAdd_cont
    (by intro x; unfold invAdd; positivity),← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr (fun x _ => by
    rw [velocity,abs_mul,abs_of_pos (by positivity : 0 < 2*π),correction,mul_assoc]; rfl)

private theorem left : FixedSign velocity 0 (1/4) := by
  left
  intro x hx
  have h := mul_le_mul_of_nonneg_left hx.2 pi_pos.le
  exact mul_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith only [pi_pos,mul_nonneg pi_pos.le hx.1]) (by linarith only [h])) (by positivity)

private theorem middle : FixedSign velocity (1/4) (3/4) := by
  right
  intro x hx
  exact mul_nonpos_of_nonpos_of_nonneg (cos_nonpos_of_pi_div_two_le_of_le
    (by linarith only [mul_le_mul_of_nonneg_left hx.1 pi_pos.le])
    (by linarith only [mul_le_mul_of_nonneg_left hx.2 pi_pos.le])) (by positivity)

private theorem right : FixedSign velocity (3/4) 1 := by
  left
  intro x hx
  rw [velocity,← cos_sub_two_pi]
  exact mul_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith only [mul_le_mul_of_nonneg_left hx.1 pi_pos.le])
    (by linarith only [pi_pos,mul_le_mul_of_nonneg_left hx.2 pi_pos.le])) (by positivity)

theorem correction_int : (∫ x in (0:ℝ)..1, correction x) ≤ 0.4414 := by
  have hi := correction_cont.intervalIntegrable (μ := volume)
  have hj := invAdd_cont.intervalIntegrable (μ := volume)
  have hz : sineMap 0 = 0 := by simp [sineMap]
  have he : sineMap 1 = 0 := by simp [sineMap]
  have ha : sineMap (1/4) = 1 := by
    rw [sineMap,show 2*π*(1/4) = π/2 by ring,sin_pi_div_two]
  have hb : sineMap (3/4) = -1 := by
    rw [sineMap,show 2*π*(3/4) = π/2+π by ring,sin_add_pi,sin_pi_div_two]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2*π)
  have hp := log_pos (by norm_num : (1:ℝ)<2)
  rw [← integral_add_adjacent_intervals (hi 0 (1/4)) (hi _ 1),
    ← integral_add_adjacent_intervals (hi (1/4) (3/4)) (hi _ 1),add_mul,add_mul,
    stretch (by norm_num) left,stretch (by norm_num) middle,stretch (by norm_num) right,
    hz,he,ha,hb,intervalIntegral.integral_symm (a := (-1)) (b := 1),abs_neg,
    ← integral_add_adjacent_intervals (hj (-1) 0) (hj _ 1),invAdd_int,invAdd_neg,
    abs_of_pos hp,abs_of_pos (add_pos hp hp)]
  linarith only [log_two_lt_d9,pi_gt_d4]

end StandardMapModerateThreshold.KernelMean

/-!
## A uniform density plus a bounded correction in logarithmic scale
-/

namespace StandardMapModerateThreshold.KernelMean

open Real Det Bond Large MeasureTheory intervalIntegral Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y a b B p : ℝ}

theorem correction_nn (x : ℝ) : 0 ≤ correction x := by
  unfold correction invAdd; positivity

theorem correction_le (x : ℝ) : correction x ≤ 1 := by
  rw [correction,invAdd,inv_mul_le_iff₀ (by positivity),mul_one]
  exact (abs_cos_le_one _).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem correction_id (x : ℝ) :
    correction x * |cos (2*π*x)| = 1-|sin (2*π*x)| := by
  rw [correction,invAdd,mul_assoc,← div_eq_inv_mul,div_eq_iff (by positivity),← sq,sq_abs]
  linarith only [cos_sq_add_sin_sq (2*π*x),sq_abs (sin (2*π*x))]

theorem compare (hk : 1550 ≤ K k) (x : ℝ) :
    K k ≤ 1.0013*correction x * |V k x| + 0.159375 * |phiSecond k x| := by
  have hp : 0 < K k := by linarith only [hk]
  have hc : K k * |cos (2*π*x)| ≤ |V k x| + 2 := by
    rw [← abs_of_pos hp,← abs_mul,show K k*cos (2*π*x) = V k x-2 by rw [V_eq]; ring]
    exact (abs_sub _ _).trans (by norm_num)
  have ht := mul_le_mul_of_nonneg_left hc (correction_nn x)
  rw [mul_left_comm,correction_id] at ht
  have hs := mul_le_mul_of_nonneg_right pi_gt_d4.le
    (mul_nonneg hp.le (abs_nonneg (sin (2*π*x))))
  rw [second_abs hp]
  linarith only [hk,ht,correction_le x,hs,mul_nonneg hp.le (abs_nonneg (sin (2*π*x)))]

variable {f : ℝ → ℝ}

theorem point (hk : 1550 ≤ K k) (hy : 0 ≤ y) (hb : y * |V k x| ≤ B) :
    K k*y ≤ 1.0013*B * correction x + 0.159375*(y * |phiSecond k x|) := by
  linarith only [mul_le_mul_of_nonneg_right (compare hk x) hy,
    mul_le_mul_of_nonneg_right hb (correction_nn x)]

theorem arc (e : Arc k a b) (hk : 1550 ≤ K k)
    (hc : Continuous f) (hn : ∀ y, 0 ≤ f y)
    (hu : ∀ y, |y| ≤ M k → f y * |y| ≤ B) :
    K k * (∫ x in a..b, f (V k x)) ≤
      1.0013*B*(∫ x in a..b, correction x) + 0.159375*(∫ y in -(M k)..M k, f y) := by
  have hi := (hc.comp (cont_V k)).intervalIntegrable (μ := volume) a b
  have hj := ((hc.comp (cont_V k)).mul (cont_second k).abs).intervalIntegrable (μ := volume) a b
  have ht := correction_cont.intervalIntegrable (μ := volume) a b
  have he := integral_mono_on e.le (hi.const_mul (K k))
    ((ht.const_mul (1.0013*B)).add (hj.const_mul 0.159375))
    (fun x _ => point hk (hn _) (hu _ (abs_le.mpr (V_bound hk x))))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (ht.const_mul _)
    (hj.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  have h := integral_inside hc hn (V_bound hk a) (V_bound hk b)
  rw [← subst_abs (f := V k) e.le (hasDerivAt_potential k) (cont_second k) e.slope hc hn] at h
  exact he.trans (add_le_add_right (mul_le_mul_of_nonneg_left h (by norm_num)) _)

theorem circle (hk : 1550 ≤ K k) (hb : 0 ≤ B)
    (hc : Continuous f) (hn : ∀ y, 0 ≤ f y)
    (hu : ∀ y, |y| ≤ M k → f y * |y| ≤ B) :
    K k * (∫ p : Circ, f (torusPotential k p)) ≤
      0.442*B + 0.31875*(∫ y in -(M k)..M k, f y) := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0,zero_add]
  change K k * (∫ x in (0:ℝ)..1, f (V k x)) ≤ _
  have hi := (hc.comp (cont_V k)).intervalIntegrable (μ := volume)
  have ht := correction_cont.intervalIntegrable (μ := volume)
  have h := mul_le_mul_of_nonneg_left correction_int hb
  rw [← integral_add_adjacent_intervals (ht 0 (1/2)) (ht _ 1)] at h
  change K k * (∫ x in (0:ℝ)..1, (f ∘ V k) x) ≤ _
  rw [← integral_add_adjacent_intervals (hi 0 (1/2)) (hi _ 1)]
  simp only [Function.comp_apply]
  linarith only [h,hb,arc (first_arc_above hk) hk hc hn hu,arc (second_arc_above hk) hk hc hn hu]

end StandardMapModerateThreshold.KernelMean

/-!
## Product estimates with the same phase density on each factor
-/

namespace StandardMapModerateThreshold.KernelMean

open Real Det Bond Large MeasureTheory intervalIntegral Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y t a b L B p q : ℝ}
variable {f : ℝ → ℝ}

def flat (L : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ y in -L..L, f (x*y)
def mean (k : ℝ) (f : ℝ → ℝ) (x : ℝ) := K k * (∫ p : Circ, f (x*torusPotential k p))

theorem flat_cont (hL : 0 ≤ L) (hf : Continuous f) : Continuous (flat L f) := by
  have h := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun x y => f (x*y)) (by unfold Function.uncurry; fun_prop) (isCompact_Icc (a := -L) (b := L))
  change Continuous (fun x => flat L f x)
  simpa only [flat,integral_of_le (neg_le_self hL),integral_Icc_eq_integral_Ioc] using! h

theorem mean_cont (hf : Continuous f) (k : ℝ) : Continuous (mean k f) := by
  have h := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun (x : ℝ) (p : Circ) => f (x*torusPotential k p))
    (by unfold Function.uncurry; exact hf.comp (continuous_fst.mul ((continuous_torusPotential k).comp continuous_snd))) isCompact_univ
  simp only [setIntegral_univ] at h
  exact continuous_const.mul h

theorem swap (hk : 1550 ≤ K k) (hf : Continuous f) :
    (∫ x in -(M k)..M k, mean k f x) =
      K k * ∫ p : Circ, flat (M k) f (torusPotential k p) := by
  have hm := (zero_lt_one.trans (base_one hk)).le
  let F := fun (x : ℝ) (p : Circ) => f (x*torusPotential k p)
  have hc : Continuous (Function.uncurry F) :=
    hf.comp (continuous_fst.mul ((continuous_torusPotential k).comp continuous_snd))
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Icc (-(M k)) (M k))).prod (volume : Measure Circ)) := by
    have h := hc.continuousOn.integrableOn_compact (μ := volume.prod volume)
      ((isCompact_Icc (a := -(M k)) (b := M k)).prod isCompact_univ)
    rwa [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at h
  unfold mean flat
  rw [intervalIntegral.integral_const_mul,integral_of_le (neg_le_self hm),
    ← integral_Icc_eq_integral_Ioc,integral_integral_swap hi]
  simp only [integral_of_le (neg_le_self hm),← integral_Icc_eq_integral_Ioc,F,
    mul_comm _ (torusPotential k _)]

theorem flat_cap (hL : 0 ≤ L) (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (hx : |x| ≤ L) :
    flat L f x * |x| ≤ ∫ y in -(L^2)..L^2, f y := by
  by_cases he : x = 0
  · rw [he,abs_zero,mul_zero]
    exact intervalIntegral.integral_nonneg (neg_le_self (sq_nonneg _)) fun t _ => hn _
  have hx' : |x*L| ≤ L^2 := by
    rw [abs_mul,abs_of_nonneg hL,sq]
    exact mul_le_mul_of_nonneg_right hx hL
  have h := integral_inside hf hn (abs_le.mp (show |x*(-L)| ≤ L^2 by rwa [mul_neg,abs_neg]))
    (abs_le.mp hx')
  rw [flat,integral_comp_mul_left f he,smul_eq_mul]
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_abs,abs_mul,abs_inv,mul_right_comm,inv_mul_cancel₀ (abs_ne_zero.mpr he),one_mul]
  exact h

def total (L : ℝ) (f : ℝ → ℝ) := ∫ t in -(L^2)..L^2, f t

def pair (L : ℝ) (f : ℝ → ℝ) := ∫ t in -L..L, flat L f t

theorem total_nn (L : ℝ) (hn : ∀ t, 0 ≤ f t) : 0 ≤ total L f :=
  intervalIntegral.integral_nonneg (neg_le_self (sq_nonneg _)) (fun _ _ => hn _)

theorem mean_cap (hk : 1550 ≤ K k) (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (hb : 0 ≤ B) (hu : ∀ t, f t * |t| ≤ B) (hx : |x| ≤ M k) :
    mean k f x * |x| ≤ 0.442*B + 0.31875*total (M k) f := by
  have h := circle hk hb (f := fun y => f (x*y)*|x|) (by fun_prop)
    (fun y => mul_nonneg (hn _) (abs_nonneg _)) (fun y _ => by
      rw [mul_assoc,← abs_mul]; exact hu _)
  rw [MeasureTheory.integral_mul_const,intervalIntegral.integral_mul_const,← mul_assoc] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (flat_cap (zero_lt_one.trans (base_one hk)).le hf hn hx) (by norm_num)) _)

theorem two (hk : 1550 ≤ K k) (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (hb : 0 ≤ B) (hu : ∀ t, f t * |t| ≤ B) :
    K k^2 * (∫ p : Circ, ∫ q : Circ, f (torusPotential k p * torusPotential k q)) ≤
      0.442^2 * B + 2*0.31875*0.442 * total (M k) f + 0.31875^2 * pair (M k) f := by
  have hm := (zero_lt_one.trans (base_one hk)).le
  have h := circle hk (by have ht := total_nn (M k) hn; positivity)
    (mean_cont hf k) (fun _ => mul_nonneg (by linarith only [hk])
      (MeasureTheory.integral_nonneg (fun _ => hn _))) (fun _ => mean_cap hk hf hn hb hu)
  have h' := circle hk (total_nn (M k) hn)
    (flat_cont hm hf) (fun _ => intervalIntegral.integral_nonneg
      (neg_le_self hm) (fun _ _ => hn _)) (fun _ => flat_cap hm hf hn)
  rw [swap hk hf] at h
  unfold mean at h
  rw [MeasureTheory.integral_const_mul] at h
  unfold pair
  linarith only [h,h']

end StandardMapModerateThreshold.KernelMean

/-!
## Area under truncated reciprocals of a product
-/

namespace StandardMapModerateThreshold.KernelMean

open Real Det Bond Large MeasureTheory intervalIntegral Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x y a b r L : ℝ}

theorem flat_low (hL : 0 < L) (_hr : 0 < r) (hx : |x| ≤ r/L) :
    flat L (R r) x = 2*L/r := by
  have he : EqOn (fun y => R r (x*y)) (fun _ => 1/r) (uIcc (-L) L) := by
    rw [uIcc_of_le (neg_le_self hL.le)]
    intro y hy
    dsimp only
    rw [R,abs_mul,max_eq_left ((mul_le_mul_of_nonneg_left (abs_le.mpr hy)
      (abs_nonneg _)).trans ((le_div_iff₀ hL).mp hx))]
  rw [flat,integral_congr he,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem flat_high (hL : 0 < L) (hr : 0 < r) (hx : r/L ≤ x) :
    flat L (R r) x = 2*(1+log (x*L/r))/x := by
  have hp := (div_pos hr hL).trans_le hx
  rw [flat,integral_comp_mul_left _ hp.ne',mul_neg,R_range hr ((div_le_iff₀ hL).mp hx),
    smul_eq_mul,div_eq_inv_mul _ x]

def primitive (L r x : ℝ) := 2*log (x*L/r) + log (x*L/r)^2

theorem derivative (hL : 0 < L) (hr : 0 < r) (hx : r/L ≤ x) :
    HasDerivAt (primitive L r) (flat L (R r) x) x := by
  have hp := (div_pos hr hL).trans_le hx
  have hd := (((hasDerivAt_id' x).mul_const L).div_const r).log
    (by dsimp; positivity)
  have he := (hd.const_mul (2:ℝ)).add (hd.pow 2)
  rw [flat_high hL hr hx]
  exact he.congr_deriv (by dsimp; field_simp)

theorem integral_pos (hL : 0 < L) (hr : 0 < r) (hm : r ≤ L^2) :
    (∫ x in (0:ℝ)..L, flat L (R r) x) = 2 + 2*log (L^2/r) + log (L^2/r)^2 := by
  have h : r/L ≤ L := (div_le_iff₀ hL).mpr (by rwa [← sq])
  have hi := (flat_cont hL.le (R_cont hr)).intervalIntegrable (μ := volume)
  have hl : EqOn (flat L (R r)) (fun _ => 2*L/r) (uIcc 0 (r/L)) := by
    rw [uIcc_of_le (div_pos hr hL).le]
    intro x hx
    exact flat_low hL hr ((abs_of_nonneg hx.1).trans_le hx.2)
  have he (x : ℝ) (hx : x ∈ uIcc (r/L) L) :=
    derivative hL hr ((uIcc_of_le h) ▸ hx : x ∈ Icc _ _).1
  rw [← integral_add_adjacent_intervals (hi 0 (r/L)) (hi _ L),integral_congr hl,
    intervalIntegral.integral_const,smul_eq_mul,integral_eq_sub_of_hasDerivAt he (hi _ _),
    primitive,primitive,← sq,div_mul_cancel₀ _ hL.ne', div_self hr.ne',log_one,
    sub_zero,show r/L*(2*L/r) = 2 by field_simp]
  ring

theorem reflect {f : ℝ → ℝ} (L : ℝ) :
    (∫ y in -L..L, f (-y)) = ∫ y in -L..L, f y := by
  simp

theorem flat_neg {f : ℝ → ℝ} (x : ℝ) : flat L f (-x) = flat L f x := by
  simpa only [flat,neg_mul,mul_neg] using reflect (f := fun y => f (x*y)) L

theorem pair_R (hL : 0 < L) (hr : 0 < r) (hm : r ≤ L^2) :
    pair L (R r) = 2 * (2 + 2*log (L^2/r) + log (L^2/r)^2) := by
  have he := integral_comp_neg (a := 0) (b := L) (flat L (R r))
  simp only [flat_neg,neg_zero] at he
  have hi := (flat_cont hL.le (R_cont hr)).intervalIntegrable (μ := volume)
  rw [pair,← integral_add_adjacent_intervals (hi (-L) 0) (hi _ L),← he,
    integral_pos hL hr hm,← two_mul]

end StandardMapModerateThreshold.KernelMean
