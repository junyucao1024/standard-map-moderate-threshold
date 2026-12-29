module

public import StandardMapModerateThreshold.Certificate.Region
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The trigonometric models of the local phase charts

The center `c` is either 2 or -2 in the applications. Both signs and
both Taylor denominators follow from the same real-variable argument.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Cert

open Real Set

def phase (K c x : ℝ) :=
  x^2/2 + K^2*(1-cos ((x-c)/K)) - (x-c)^2/2

def potential (K c x : ℝ) := c + K*sin ((x-c)/K)

variable {K c : ℝ}

theorem phase_deriv (_hK : 0 < K) (c x : ℝ) :
    HasDerivAt (phase K c) (potential K c x) x := by
  have hid := hasDerivAt_id' x
  have ha := hid.sub_const c
  have h := (((hid.pow 2).div_const 2).add ((((ha.div_const K).cos).const_sub 1).const_mul
    (K^2))).sub ((ha.pow 2).div_const 2)
  convert h using 1
  · rfl
  simp only [potential,Nat.cast_ofNat,Nat.add_one_sub_one,pow_one]
  field_simp
  ring

theorem potential_deriv (hK : 0 < K) (c x : ℝ) :
    HasDerivAt (potential K c) (cos ((x-c)/K)) x := by
  have h := (((((hasDerivAt_id' x).sub_const c).div_const K).sin).const_mul K).const_add c
  convert h using 1
  · rfl
  field_simp

theorem phase_continuous (hK : 0 < K) (c : ℝ) : Continuous (phase K c) :=
  continuous_iff_continuousAt.mpr fun x => (phase_deriv hK c x).continuousAt

theorem potential_continuous (hK : 0 < K) (c : ℝ) : Continuous (potential K c) :=
  continuous_iff_continuousAt.mpr fun x => (potential_deriv hK c x).continuousAt

theorem phase_upper (hK : 0 < K) (c x : ℝ) : phase K c x ≤ x^2/2 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := (x-c)/K)
  have he : (K^2)*((x-c)/K)^2 = (x-c)^2 := by field_simp
  unfold phase
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg K),he]

theorem phase_lower (hK : 0 < K) (c x : ℝ) :
    (x^2/2 - phase K c x)*(24*K^2) ≤ (x-c)^4 := by
  have h := cos_le_one_sub_sq_div_two_add_pow_four ((x-c)/K)
  have he : K^4*((x-c)/K)^2 = K^2*(x-c)^2 := by field_simp
  have hf : K^4*((x-c)/K)^4 = (x-c)^4 := by field_simp
  unfold phase
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ K^4 by positivity),he,hf]

private theorem sin_error (x : ℝ) : |sin x-x| * 6 ≤ |x|^3 := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonpos (sub_nonpos.mpr (sin_le hx)),abs_of_nonneg hx]
    linarith only [sin_ge_sub_cube hx]
  have hn := sin_ge_sub_cube (neg_nonneg.mpr hx)
  have hl := sin_le (neg_nonneg.mpr hx)
  rw [sin_neg] at hn hl
  rw [abs_of_nonneg (by linarith : 0 ≤ sin x - x),abs_of_nonpos hx]
  linarith only [hn]

theorem potential_error (hK : 0 < K) (c x : ℝ) :
    |potential K c x - x| * (6*K^2) ≤ |x-c|^3 := by
  have he : potential K c x - x = K*(sin ((x-c)/K) - (x-c)/K) := by
    unfold potential
    field_simp
    ring
  have hs := sin_error ((x-c)/K)
  rw [abs_div, abs_of_pos hK, div_pow, le_div_iff₀ (by positivity)] at hs
  rw [he,abs_mul,abs_of_pos hK]
  linarith only [hs]

theorem den_le (m : Mode) : m.den ≤ 14415000 := by
  cases m with
  | same | opposite => norm_num [Mode.den]
  | even _ _ w => cases w <;> norm_num [Mode.den]

theorem trig_taylor (m : Mode) (hK : 1550 ≤ K) (hc : |c| ≤ 2) :
    Taylor m (phase K c) (potential K c) := by
  have hp : 0 < K := by linarith
  have hd : (m.den:ℝ) ≤ 14415000 := by exact_mod_cast den_le m
  have he : (m.den:ℝ) ≤ 6*K^2 := by nlinarith
  refine ⟨phase_upper hp c,?_,?_⟩
  · intro x
    have hs := phase_upper hp c x
    have hf : (x-c)^4 ≤ (|x|+2)^4 := by
      rw [← Even.pow_abs (by decide : Even 4)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub x c).trans (by linarith)) _
    exact (mul_le_mul_of_nonneg_left (show (4:ℝ)*m.den ≤ 24*K^2 by linarith)
      (sub_nonneg.mpr hs)).trans ((phase_lower hp c x).trans hf)
  · intro x
    exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
      ((potential_error hp c x).trans
        (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub x c).trans (by linarith)) _))

theorem potential_lip (hK : 0 < K) (c x y : ℝ) :
    |potential K c x - potential K c y| ≤ |x-y| := by
  rw [potential,potential,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hK]
  apply (mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le _ _) hK.le).trans_eq
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hK,mul_div_cancel₀ _ hK.ne']

theorem phase_diff {m : Mode} (hK : 0 < K) (t : Taylor m (phase K c) (potential K c))
    {i : Iv} {x y : ℝ} (hx : Fits i x) (hy : Fits i y) :
    B*|phase K c x - phase K c y| ≤ (m.V i).size * |x-y| := by
  wlog h : x < y generalizing x y
  · rcases (not_lt.mp h).eq_or_lt with he|he
    · simp [he]
    rw [abs_sub_comm,abs_sub_comm x]
    exact this hy hx he
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (phase K c) (potential K c) h
    (phase_continuous hK c).continuousOn (fun z _ => phase_deriv hK c z)
  have hf : Fits i u :=
    ⟨hx.1.trans (mul_le_mul_of_nonneg_left hu.1.le B_pos.le),
     (mul_le_mul_of_nonneg_left hu.2.le B_pos.le).trans hy.2⟩
  have he' := (eq_div_iff (sub_pos.mpr h).ne').mp he
  rw [abs_sub_comm,← he',abs_mul,← mul_assoc,abs_sub_comm y]
  exact mul_le_mul_of_nonneg_right (t.field hf).abs_le_size (abs_nonneg _)

theorem cos_center {x : ℝ} (hK : 1550 ≤ K) (hc : |c| ≤ 2) (hx : |x| ≤ 2.0001) :
    0.99999 ≤ cos ((x-c)/K) := by
  have hp : 0 < K := by linarith
  have hh : |(x-c)/K| ≤ 0.003 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith [abs_sub x c]
  have h := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at h
  exact (show 0.99999 ≤ 1-((x-c)/K)^2/2 by linarith).trans one_sub_sq_div_two_le_cos

theorem center_diff (hK : 1550 ≤ K) (hc : |c| ≤ 2) {x y : ℝ}
    (hx : |x| ≤ 2.0001) (hy : |y| ≤ 2.0001) :
    ((B:ℝ)-1)*|x-y| ≤ B*|potential K c x - potential K c y| := by
  wlog h : x < y generalizing x y
  · rcases (not_lt.mp h).eq_or_lt with he|he
    · simp [he]
    rw [abs_sub_comm,abs_sub_comm (potential K c x)]
    exact this hy hx he
  have hp : 0 < K := by linarith
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (potential K c) (fun z => cos ((z-c)/K)) h
    (potential_continuous hp c).continuousOn (fun z _ => potential_deriv hp c z)
  have hf : |u| ≤ 2.0001 := abs_le.mpr
    ⟨(abs_le.mp hx).1.trans hu.1.le,hu.2.le.trans (abs_le.mp hy).2⟩
  have he' := (eq_div_iff (sub_pos.mpr h).ne').mp he
  rw [abs_sub_comm,abs_sub_comm (potential K c x),← he',abs_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hh := (cos_center hK hc hf).trans (le_abs_self _)
  norm_num [B]
  linarith only [hh]

theorem trig_model (m : Mode) (hK : 1550 ≤ K) (hc : |c| ≤ 2) :
    Model m (phase K c) (potential K c) := by
  have hp : 0 < K := by linarith
  have t := trig_taylor m hK hc
  exact ⟨t,potential_lip hp c,phase_diff hp t,center_diff hK hc⟩

end StandardMapModerateThreshold.Cert
