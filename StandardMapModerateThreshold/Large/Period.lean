module

public import StandardMapModerateThreshold.Large.Weight
public import StandardMapModerateThreshold.Entropy.Bounds

/-!
# Change of variable on the two half periods

A fixed sign for the derivative suffices. At the ends of a half
period the derivative may vanish.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Large

open Real Set MeasureTheory intervalIntegral OAI.StandardMapEntropy Low Charts

def V (k : ℝ) := potential k
def A (k x : ℝ) := |V k x|

def FixedSign (f : ℝ → ℝ) (a b : ℝ) :=
  (∀ x ∈ Icc a b, 0 ≤ f x) ∨ (∀ x ∈ Icc a b, f x ≤ 0)

structure Arc (k a b : ℝ) : Prop where
  le : a ≤ b
  slope : FixedSign (phiSecond k) a b

variable {k a b l r x : ℝ} {f g h : ℝ → ℝ}

theorem cont_V (k : ℝ) : Continuous (V k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_potential k x).continuousAt

theorem cont_A (k : ℝ) : Continuous (A k) := (cont_V k).abs

theorem cont_phi (k : ℝ) : Continuous (phi k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_phi k x).continuousAt

theorem cont_second (k : ℝ) : Continuous (phiSecond k) := by
  unfold phiSecond
  fun_prop

theorem potential_cap (hk : 1550 ≤ K k) (x : ℝ) : A k x ≤ K k + 3 := by
  have hp := potential_bound k x (kick_pos hk).le
  change A k x + 1 ≤ K k + 4 at hp
  linarith only [hp]

theorem FixedSign.sub (hs : FixedSign f a b) (h : Icc l r ⊆ Icc a b) :
    FixedSign f l r := hs.imp (fun t x hx => t x (h hx)) (fun t x hx => t x (h hx))

theorem FixedSign.neg (hs : FixedSign f a b) : FixedSign (fun x => -f x) a b :=
  hs.symm.imp (fun t x hx => neg_nonneg.mpr (t x hx)) (fun t x hx => neg_nonpos.mpr (t x hx))

theorem FixedSign.integral (hs : FixedSign f a b) (hab : a ≤ b) :
    (∫ x in a..b, |f x|) = |∫ x in a..b, f x| := by
  rcases hs with h|h
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hab h)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    exact fun x hx => abs_of_nonneg (h x hx)
  have ht : 0 ≤ ∫ x in a..b, -f x := intervalIntegral.integral_nonneg hab fun x hx => neg_nonneg.mpr (h x hx)
  rw [intervalIntegral.integral_neg,neg_nonneg] at ht
  rw [abs_of_nonpos ht,
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  exact fun x hx => abs_of_nonpos (h x hx)

theorem subst_abs (hab : a ≤ b) (hf : ∀ x, HasDerivAt f (h x) x) (hh : Continuous h)
    (hs : FixedSign h a b) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) :
    (∫ x in a..b, g (f x)*|h x|) = |∫ y in f a..f b, g y| := by
  have hsg : FixedSign (fun x => g (f x)*h x) a b :=
    hs.imp (fun t x hx => mul_nonneg (hn _) (t x hx))
      (fun t x hx => mul_nonpos_of_nonneg_of_nonpos (hn _) (t x hx))
  rw [← integral_comp_mul_deriv (fun x _ => hf x) hh.continuousOn hg]
  exact (intervalIntegral.integral_congr
    (show EqOn (fun x => g (f x)*|h x|) (fun x => |g (f x)*h x|) (uIcc a b) from
      fun x _ => by dsimp; rw [abs_mul,abs_of_nonneg (hn _)])).trans (hsg.integral hab)

theorem Arc.sub (e : Arc k a b) (h : l ≤ r) (hs : Icc l r ⊆ Icc a b) : Arc k l r :=
  ⟨h,e.slope.sub hs⟩

theorem Arc.mono (e : Arc k a b) : MonotoneOn (V k) (Icc a b) ∨ AntitoneOn (V k) (Icc a b) := by
  have hd (x : ℝ) (_ : x ∈ interior (Icc a b)) :=
    (hasDerivAt_potential k x).hasDerivWithinAt (s := interior (Icc a b))
  rcases e.slope with h|h
  · exact .inl (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (cont_V k).continuousOn hd (fun x hx => h x (interior_subset hx)))
  exact .inr (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (cont_V k).continuousOn hd (fun x hx => h x (interior_subset hx)))

theorem first_arc_above (hk : 1550 ≤ K k) : Arc k 0 (1/2) := by
  refine ⟨by norm_num,.inr ?_⟩
  intro x hx
  have he : 2*π*x ≤ π := by linarith only [mul_le_mul_of_nonneg_left hx.2 pi_pos.le]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (kick_pos hk).le)
    (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) hx.1) he)

theorem second_arc_above (hk : 1550 ≤ K k) : Arc k (1/2) 1 := by
  refine ⟨by norm_num,.inl ?_⟩
  intro x hx
  have h₁ : 0 ≤ 2*π-2*π*x := by linarith only [mul_le_mul_of_nonneg_left hx.2 pi_pos.le]
  have h₂ : 2*π-2*π*x ≤ π := by linarith only [mul_le_mul_of_nonneg_left hx.1 pi_pos.le]
  have hs := sin_nonneg_of_nonneg_of_le_pi h₁ h₂
  rw [sin_two_pi_sub,neg_nonneg] at hs
  exact mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (kick_pos hk).le) hs

theorem Arc.v_integral (e : Arc k a b) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    (he : ∀ x, g (-x) = g x) (hs : FixedSign (V k) a b) :
    (∫ x in a..b, g (A k x) * |phiSecond k x|) = |∫ y in A k a..A k b, g y| := by
  have ha := left_mem_Icc.mpr e.le
  have hb := right_mem_Icc.mpr e.le
  rcases hs with h|h
  · have eq (x : ℝ) (hx : x ∈ Icc a b) : A k x = V k x := abs_of_nonneg (h x hx)
    rw [eq a ha,eq b hb,← subst_abs (f := V k) e.le (hasDerivAt_potential k) (cont_second k) e.slope hg hn]
    apply integral_congr
    rw [uIcc_of_le e.le]
    intro x hx
    dsimp
    rw [eq x hx]
  have eq (x : ℝ) (hx : x ∈ Icc a b) : A k x = -V k x := abs_of_nonpos (h x hx)
  have ht := subst_abs e.le (fun x => (hasDerivAt_potential k x).neg)
    (cont_second k).neg e.slope.neg hg hn
  rw [eq a ha,eq b hb]
  apply Eq.trans _ ht
  apply integral_congr
  rw [uIcc_of_le e.le]
  intro x hx
  dsimp
  rw [eq x hx,abs_neg,he,he]
  rfl

end StandardMapModerateThreshold.Large

/-!
## Period averages and the end correction on a lift

An elementary inequality for sine and cosine pays a constant and a
multiple of the variation of the potential. This avoids any estimate
of a density near the two stationary points.
-/

namespace StandardMapModerateThreshold.Large

open Real Set MeasureTheory intervalIntegral OAI.StandardMapEntropy Low

variable {k x a b : ℝ}

theorem V_eq (k x : ℝ) : V k x = 2+K k*cos (2*π*x) := rfl

theorem second_eq (k x : ℝ) : phiSecond k x = -(2*π*K k)*sin (2*π*x) := by
  unfold phiSecond K
  ring

theorem second_abs (hk : 0 < K k) (x : ℝ) : |phiSecond k x| = 2*π*(K k*|sin (2*π*x)|) := by
  rw [second_eq,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 2*π*K k),mul_assoc]

theorem sum_trig (x : ℝ) : 1 ≤ |cos x|+|sin x| := by
  have h := le_of_sq_le_sq (a := (1:ℝ)) (b := |cos x|+|sin x|) (by
    rw [add_sq,sq_abs,sq_abs]
    linarith only [cos_sq_add_sin_sq x,mul_nonneg (abs_nonneg (cos x)) (abs_nonneg (sin x))])
    (by positivity)
  exact h

theorem volume_price (hk : 1550 ≤ K k) (x : ℝ) :
    K k ≤ 1.01*A k x + 0.161*|phiSecond k x| := by
  have hp : 0 < K k := by linarith
  have hc : K k * |cos (2*π*x)| ≤ A k x + 2 := by
    rw [← abs_of_pos hp,← abs_mul,show K k*cos (2*π*x) = V k x-2 by rw [V_eq]; ring]
    exact (abs_sub _ _).trans (by norm_num [A])
  have hs := mul_le_mul_of_nonneg_left (sum_trig (2*π*x)) hp.le
  rw [second_abs hp]
  have he := mul_le_mul_of_nonneg_right (show (6.28:ℝ) ≤ 2*π by linarith only [pi_gt_d4])
    (mul_nonneg hp.le (abs_nonneg (sin (2*π*x))))
  linarith only [hk,hc,hs,he,mul_nonneg hp.le (abs_nonneg (sin (2*π*x)))]

theorem point_price_of_mul (hk : 1550 ≤ K k) (x y : ℝ) (hy : 0 ≤ y) (hb : y*|V k x| ≤ 1) :
    K k * y ≤ 1.01 + 0.161*(y*|phiSecond k x|) := by
  have h := mul_le_mul_of_nonneg_right (volume_price hk x) hy
  unfold A at h
  linarith only [h,hb]

def weight (k x : ℝ) := W (V k x)

theorem weight_cont (k : ℝ) : Continuous (weight k) := W_cont.comp (cont_V k)

theorem weight_periodic (k : ℝ) : Function.Periodic (weight k) 1 := by
  intro x
  rw [weight,weight,V_eq,V_eq,mul_add,mul_one,cos_add_two_pi]

theorem Arc.price_of_mul (e : Arc k a b) (hk : 1550 ≤ K k) {f : ℝ → ℝ}
    (hc : Continuous f) (hn : ∀ y, 0 ≤ f y) (hu : ∀ y, f y * |y| ≤ 1) :
    K k * (∫ x in a..b, f (V k x)) ≤
      1.01*(b-a) + 0.161*|∫ y in V k a..V k b, f y| := by
  have hi := (hc.comp (cont_V k)).intervalIntegrable (μ := volume) a b
  have hj := ((hc.comp (cont_V k)).mul (cont_second k).abs).intervalIntegrable (μ := volume) a b
  have he := integral_mono_on e.le (hi.const_mul (K k))
    (intervalIntegrable_const.add (hj.const_mul 0.161)) (fun x _ => point_price_of_mul hk x _ (hn _) (hu _))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const
    (hj.const_mul _),intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a),
    intervalIntegral.integral_const_mul] at he
  rw [← subst_abs (f := V k) e.le (hasDerivAt_potential k) (cont_second k)
    e.slope hc hn]
  exact he

def scale (k : ℝ) := if K k < 0 then K k else max (min (K k) 1600) (0.625 * min (K k) 10000)

theorem scale_le (k : ℝ) : scale k ≤ K k := by
  rw [scale]
  split
  · exact le_rfl
  next hs =>
    have hk := le_of_not_gt hs
    exact max_le (min_le_left _ _) (by linarith only [hk,min_le_left (K k) (10000:ℝ)])
theorem scale_ge (hk : 1550 ≤ K k) : 1550 ≤ scale k := by
  rw [scale,ite_eq_right (by linarith only [hk])]
  exact le_max_of_le_left (le_min hk (by norm_num))
theorem scale_pos (hk : 1550 ≤ K k) : 0 < scale k := by linarith only [scale_ge hk]

theorem scale_at_10000 (hk : 10000 ≤ K k) : scale k = 6250 := by
  rw [scale,ite_eq_right (by linarith only [hk]),min_eq_right (by linarith only [hk] : 1600 ≤ K k),min_eq_right hk]
  norm_num

private theorem logarithmic {a r m : ℝ} (ha : 0 < a) (hr : 1 ≤ r)
    (hm : 0 < m) (hl : m ≤ K k) (hc : log ((m+3)/a) ≤ r) :
    m * log ((K k+3)/a) ≤ K k * r := by
  have he : 0 < K k + 3 := by linarith only [hl,hm]
  have h := log_le_sub_one_of_pos (div_pos he (show 0 < m+3 by positivity))
  have hx : (K k+3)/(m+3) ≤ K k/m := by
    rw [div_le_div_iff₀ (by positivity) hm]
    linarith only [hl]
  rw [log_div he.ne' (by positivity)] at h
  rw [log_div (by positivity : m+3 ≠ 0) ha.ne'] at hc
  rw [log_div he.ne' ha.ne']
  linarith only [mul_le_mul_of_nonneg_left hc hm.le,
    mul_le_mul_of_nonneg_left (h.trans (sub_le_sub_right hx 1)) hm.le,
    mul_div_cancel₀ (K k) hm.ne',mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hl)]

private theorem log_ratio : log (10003/1603) ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
  exact le_trans (by norm_num) (mul_self_le_mul_self (by norm_num) Real.exp_one_gt_d9.le)

theorem scaled_log (hk : 1550 ≤ K k) {a r : ℝ} (ha : 0 < a) (hr : 3.5 ≤ r)
    (hc : log (1603/a) ≤ r) : scale k * log ((K k + 3)/a) ≤ K k * r := by
  have h₁ : 0 < min (K k) 1600 := lt_min (by linarith only [hk]) (by norm_num)
  have h₂ : 0 < min (K k) 10000 := lt_min (by linarith only [hk]) (by norm_num)
  rw [scale,ite_eq_right (by linarith only [hk])]
  rcases max_choice (min (K k) 1600) (0.625 * min (K k) 10000) with he | he <;> rw [he]
  · apply logarithmic ha (by linarith only [hr]) h₁ (min_le_left _ _)
    exact (log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by linarith only [min_le_right (K k) (1600:ℝ)]) ha.le)).trans hc
  have hu : log ((min (K k) 10000 + 3)/a) ≤ r+2 := by
    apply (log_le_log (by positivity)
      (div_le_div_of_nonneg_right (show min (K k) 10000 + 3 ≤ 10003 by
        linarith only [min_le_right (K k) (10000:ℝ)]) ha.le)).trans
    have hh := log_ratio
    rw [log_div (by norm_num) (by norm_num)] at hh
    rw [log_div (by norm_num) ha.ne'] at hc ⊢
    linarith only [hh,hc]
  linarith only [logarithmic ha (by linarith only [hr]) h₂ (min_le_left _ _) hu,hk,
    mul_le_mul_of_nonneg_left hr (by linarith only [hk] : 0 ≤ K k)]

theorem scale_from_estimate (hk : 1550 ≤ K k) {I C r : ℝ}
    (hC : 0 ≤ C) (he : K k * I ≤ C + 0.161*r) {u : ℝ}
    (hr : scale k * r ≤ K k * u) : scale k * I ≤ C + 0.161*u := by
  apply le_of_mul_le_mul_left _ (by linarith only [hk] : 0 < K k)
  linarith only [mul_le_mul_of_nonneg_left he (scale_pos hk).le, hr,
    mul_le_mul_of_nonneg_right (scale_le k) hC]

theorem Arc.price (e : Arc k a b) (hk : 1550 ≤ K k) :
    K k * (∫ x in a..b, weight k x) ≤ 1.01*(b-a) + 0.161*|∫ y in V k a..V k b, W y| :=
  e.price_of_mul hk W_cont (fun x => (W_pos x).le) W_mul

private theorem scaled_cap : log 1603 ≤ 7.4 := by
  rw [Real.log_le_iff_le_exp (by norm_num),show (7.4:ℝ) = ↑(7:ℕ)*1+0.4 by norm_num,
    exp_add,exp_natCast_mul]
  have he := mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 7)
    (quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.4)) (by norm_num) (by positivity)
  linarith only [he]

theorem Arc.period_half (e : Arc k a b) (hk : 1550 ≤ K k) :
    scale k * (∫ x in a..b, weight k x) ≤ 1.01*(b-a) + 0.161*16.8 := by
  have h (z : ℝ) : V k z ∈ Icc (-(K k+3)) (K k+3) := abs_le.mp (potential_cap hk z)
  apply scale_from_estimate hk (mul_nonneg (by norm_num) (sub_nonneg.mpr e.le)) (e.price hk)
  have hi := integral_inside W_cont (fun y => (W_pos y).le) (h a) (h b)
  rw [W_period_range (by linarith only [hk])] at hi
  have hl := scaled_log hk one_pos (by norm_num : (3.5:ℝ) ≤ 7.4) (by rw [div_one]; exact scaled_cap)
  rw [div_one] at hl
  linarith only [hl,scale_le k,mul_le_mul_of_nonneg_left hi (scale_pos hk).le]

theorem weight_unit (hk : 1550 ≤ K k) :
    scale k * (∫ x in (0:ℝ)..1, weight k x) ≤ 6.43 := by
  rw [← integral_add_adjacent_intervals ((weight_cont k).intervalIntegrable 0 (1/2))
    ((weight_cont k).intervalIntegrable (1/2) 1),mul_add]
  exact (add_le_add ((first_arc_above hk).period_half hk) ((second_arc_above hk).period_half hk)).trans
    (by norm_num)

theorem weight_blocks (hk : 1550 ≤ K k) (a : ℝ) (n : ℕ) :
    scale k * (∫ x in a..a+n, weight k x) ≤ 6.43*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,← integral_add_adjacent_intervals
      ((weight_cont k).intervalIntegrable a (a+n)) ((weight_cont k).intervalIntegrable _ _),
      (weight_periodic k).intervalIntegral_add_eq (a+n) 0,zero_add,mul_add,mul_add,mul_one]
    exact add_le_add ih (weight_unit hk)

end StandardMapModerateThreshold.Large
