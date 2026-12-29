module

public import StandardMapModerateThreshold.Large.Period
public import StandardMapModerateThreshold.Entropy.RowLog
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The single-step singular value and its logarithmic excess
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Sharp

open Real MeasureTheory intervalIntegral Set OAI.StandardMapEntropy Large

variable {x a b : ℝ}

def size (x : ℝ) := x/2 + √(1+(x/2)^2)

theorem size_pos (x : ℝ) : 0 < size x := by
  rw [size,← exp_arsinh]
  exact exp_pos _

theorem size_eq (x : ℝ) : size x ^ 2 = 1 + x * size x := by
  unfold size
  nlinarith only [sq_sqrt (show 0 ≤ 1+(x/2)^2 by positivity)]

theorem size_le (hx : 0 ≤ x) : size x ≤ x+1 := by
  rw [size]
  have h : √(1+(x/2)^2) ≤ 1+x/2 := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  linarith only [h]

theorem le_size (x : ℝ) : x ≤ size x := by
  refine le_of_mul_le_mul_right ?_ (size_pos x)
  linarith only [size_eq x]

private theorem norm_quad {r a b u : ℝ} (hr : 0 ≤ r) (hu : 0 < u)
    (he : u^2 = 1 + r*u) :
    (r*a + b)^2 + a^2 ≤ u^2 * (a^2+b^2) := by
  apply le_of_mul_le_mul_right _ hu
  have hs := mul_nonneg hr (sq_nonneg (a-u*b))
  have hd : (u^2*(a^2+b^2) - ((r*a+b)^2+a^2))*u =
      r*(a-u*b)^2 + (u+r)*a^2*(u^2-(1+r*u)) + u*b^2*(u^2-(1+r*u)) := by ring
  rw [he, sub_self, mul_zero, mul_zero, add_zero, add_zero, sub_mul] at hd
  rw [he]
  exact sub_nonneg.mp (hd.ge.trans' hs)

theorem norm_upper (x : ℝ) : ‖transferStep x‖ ≤ size |x| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (size_pos _).le
  intro z
  apply le_of_sq_le_sq _ (mul_nonneg (size_pos _).le (norm_nonneg _))
  rw [mul_pow,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,
    Complex.normSq_apply,transferStep_re,transferStep_im]
  have h := norm_quad (abs_nonneg x) (size_pos _) (size_eq |x|) (a := |z.re|) (b := |z.im|)
  rw [sq_abs,sq_abs] at h
  simp only [← sq]
  refine le_trans (add_le_add_left ?_ _) h
  rw [← sq_abs (x * z.re - z.im)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans_eq (by rw [abs_mul])) _

def gap (x : ℝ) := arsinh (x/2) - log x

theorem gap_eq (x : ℝ) : gap x = log (size x) - log x := rfl

@[simp] theorem gap_zero : gap 0 = 0 := by simp [gap]

theorem gap_nonneg (hx : 0 ≤ x) : 0 ≤ gap x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  exact sub_nonneg.mpr (log_le_log h (le_size _))

theorem gap_linear (hx : 0 < x) : x * gap x ≤ size x - x := by
  rw [gap_eq, ← log_div (size_pos _).ne' hx.ne']
  have h := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos (size_pos x) hx)) hx.le
  rwa [mul_sub,mul_div_cancel₀ _ hx.ne',mul_one] at h

theorem gap_quadratic (hx : 0 < x) : x^2 * gap x ≤ 1 := by
  rw [sq,mul_assoc]
  have h := mul_le_mul_of_nonneg_left (gap_linear hx) hx.le
  have h' := mul_le_mul_of_nonneg_right (le_size x) (sub_nonneg.mpr (le_size x))
  nlinarith only [h,h',size_eq x]

/-- A primitive with range contained in [-2,0] on the positive half-line. -/
def F (x : ℝ) := x * gap x + x - 2 * √(1+(x/2)^2)

theorem F_bounds (hx : 0 < x) : F x ∈ Icc (-2) 0 := by
  have h := size_le hx.le
  have he := gap_linear hx
  have hu := le_size x
  unfold size at h he hu
  constructor <;> unfold F <;>
    linarith only [h,he,hu,mul_nonneg hx.le (gap_nonneg hx.le)]

theorem cont_gap (hx : 0 < x) : ContinuousAt gap x :=
  ((continuousAt_id.div_const 2).arsinh).sub (continuousAt_log hx.ne')

theorem F_deriv (hx : 0 < x) : HasDerivAt F (gap x) x := by
  have ha := (hasDerivAt_id' x).div_const 2
  have hs := HasDerivAt.sqrt ((ha.fun_pow 2).const_add (1:ℝ)) (by dsimp; positivity)
  have hd := (((hasDerivAt_id' x).mul (ha.arsinh.sub (hasDerivAt_log hx.ne'))).add
    (hasDerivAt_id' x)).sub (hs.const_mul 2)
  convert hd using 1
  · rfl
  simp only [gap, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul, Pi.sub_apply]
  field_simp
  ring

end StandardMapModerateThreshold.Sharp

/-!
## An integrable majorant for the excess on the real line
-/

namespace StandardMapModerateThreshold.Sharp

open Real MeasureTheory intervalIntegral Set OAI.StandardMapEntropy Large

variable {x y a b k ε : ℝ}

def smoothGap (ε x : ℝ) := gap (ε + |x|)

theorem smooth_cont (he : 0 < ε) : Continuous (smoothGap ε) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (cont_gap (by positivity : 0 < ε + |x|)).comp (f := fun t => ε + |t|)
    (continuousAt_const.add continuousAt_id.abs)

theorem smooth_nn (he : 0 < ε) (x : ℝ) : 0 ≤ smoothGap ε x :=
  gap_nonneg (by positivity)

theorem smooth_sq (he : 0 < ε) (x : ℝ) : x^2 * smoothGap ε x ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (smooth_nn he x))
    (gap_quadratic (by positivity : 0 < ε+|x|))
  rw [← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left he.le) _

theorem smooth_half (he : 0 < ε) (ha : 0 ≤ a) :
    (∫ x in 0..a, smoothGap ε x) ≤ 2 := by
  have hd (x : ℝ) (hx : x ∈ uIcc 0 a) :
      HasDerivAt (fun t => F (ε+t)) (smoothGap ε x) x := by
    rw [uIcc_of_le ha] at hx
    rw [smoothGap,abs_of_nonneg hx.1]
    simpa [Function.comp_def] using (F_deriv (add_pos_of_pos_of_nonneg he hx.1)).comp x ((hasDerivAt_id' x).const_add ε)
  rw [integral_eq_sub_of_hasDerivAt hd ((smooth_cont he).intervalIntegrable 0 a),add_zero]
  linarith only [(F_bounds he).1,(F_bounds (add_pos_of_pos_of_nonneg he ha)).2]

theorem smooth_integral (he : 0 < ε) (a b : ℝ) :
    |∫ x in a..b, smoothGap ε x| ≤ 4 := by
  let m := max |a| |b|
  have h := integral_inside (smooth_cont he) (smooth_nn he)
    (abs_le.mp (le_max_left |a| |b|)) (abs_le.mp (le_max_right |a| |b|))
  have hs := integral_comp_neg (a := 0) (b := m) (smoothGap ε)
  have heq (x : ℝ) : smoothGap ε (-x) = smoothGap ε x := by rw [smoothGap,abs_neg,smoothGap]
  simp only [heq,neg_zero] at hs
  apply h.trans
  rw [← integral_add_adjacent_intervals ((smooth_cont he).intervalIntegrable (-m) 0)
    ((smooth_cont he).intervalIntegrable 0 m),← hs]
  linarith only [smooth_half he (show 0 ≤ m from (abs_nonneg a).trans (le_max_left _ _))]

theorem square_price (hk : 1550 ≤ K k) (x : ℝ) :
    0.99998 * K k ≤ (1.1/1550)*(V k x)^2 + 0.15916 * |phiSecond k x| := by
  have hp : 0 < K k := by linarith only [hk]
  have hu : K k ^ 2 ≤ (V k x - 2)^2 + (K k * |sin (2*π*x)|)*K k := by
    rw [V_eq,add_sub_cancel_left,mul_pow]
    have h : sin (2*π*x)^2 ≤ |sin (2*π*x)| := by
      rw [← sq_abs]
      exact sq_le (abs_nonneg _) (abs_sin_le_one _)
    have ht := mul_le_mul_of_nonneg_left
      (show 1 ≤ cos (2*π*x)^2 + |sin (2*π*x)| by
        linarith only [h,cos_sq_add_sin_sq (2*π*x)]) (sq_nonneg (K k))
    linarith only [ht]
  have hv (y : ℝ) : (y-2)^2 ≤ 1.1*y^2+44 := by nlinarith only [sq_nonneg (y+20)]
  have hw : 44 ≤ 0.00002 * K k^2 := by nlinarith only [hk]
  have ht : 0.99998*K k ≤ (1.1/1550)*V k x^2+K k*|sin (2*π*x)| := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hu,hv (V k x),hw,mul_le_mul_of_nonneg_left hk (sq_nonneg (V k x))]
  rw [second_abs hp]
  apply ht.trans
  apply add_le_add le_rfl
  linarith only [mul_le_mul_of_nonneg_right
    (show (1:ℝ) ≤ 0.15916*(2*π) by linarith only [pi_gt_d6])
    (mul_nonneg hp.le (abs_nonneg (sin (2*π*x))))]

theorem smooth_point (hk : 1550 ≤ K k) (he : 0 < ε) (x : ℝ) :
    0.99998*K k * smoothGap ε (V k x) ≤
      1.1/1550+0.15916*(smoothGap ε (V k x) * |phiSecond k x|) := by
  have h := mul_le_mul_of_nonneg_right (square_price hk x) (smooth_nn he (V k x))
  linarith only [h,smooth_sq he (V k x)]

theorem smooth_arc (hk : 1550 ≤ K k) (he : 0 < ε) (e : Arc k a b) :
    0.99998*K k * (∫ x in a..b, smoothGap ε (V k x)) ≤
      1.1/1550 * (b-a) + 0.15916*4 := by
  have hc := (smooth_cont he).comp (cont_V k)
  have hi := hc.intervalIntegrable (μ := volume) a b
  have hj := (hc.mul (cont_second k).abs).intervalIntegrable (μ := volume) a b
  have ho := integral_mono_on e.le (hi.const_mul (0.99998*K k))
    (intervalIntegrable_const.add (hj.const_mul 0.15916)) (fun x _ => smooth_point hk he x)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const
    (hj.const_mul _),intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a),
    intervalIntegral.integral_const_mul] at ho
  have hs := subst_abs (f := V k) e.le (hasDerivAt_potential k) (cont_second k)
    e.slope (smooth_cont he) (smooth_nn he)
  exact ho.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hs.le.trans (smooth_integral he _ _)) (by norm_num)))

theorem smooth_period (hk : 1550 ≤ K k) (he : 0 < ε) :
    K k * (∫ x in (0:ℝ)..1, smoothGap ε (V k x)) ≤ 1.2741 := by
  have hi : ∀ l r, IntervalIntegrable (fun x => smoothGap ε (V k x)) volume l r := ((smooth_cont he).comp (cont_V k)).intervalIntegrable
  have h := add_le_add (smooth_arc hk he (first_arc_above hk))
    (smooth_arc hk he (second_arc_above hk))
  rw [← mul_add, integral_add_adjacent_intervals (hi _ _) (hi _ _)] at h
  linarith only [h]

end StandardMapModerateThreshold.Sharp
