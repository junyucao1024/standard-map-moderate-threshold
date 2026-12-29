module

public import StandardMapModerateThreshold.Motion.Distortion

/-!
# Cancellation of the first order distortion over symmetric shifts
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy

variable {k L s t x y z u v a b d H : ℝ} {c w q : ℕ → ℝ} {n : ℕ}

theorem Growth.head_mass (h : Growth L c w n) : exp L * width L w 0 ^ 2 ≤ 0.095 := by
  simpa only [range_one,sum_singleton,mass,acc_zero,pw_zero,mul_one] using h.whole h.toWeights 1

theorem System.first_error (h : System k L c w t n) (q : ℕ → ℝ) (hs : |s| ≤ 0.5) :
    |displ k L c w q t s n 0 - slope c t n*s + slope c t n * force k L c w q t s n 0| ≤
      width L w 0 * (0.00982 * s^2) := by
  have hn : 0 < n := by have := h.long; omega
  have he := h.weighted hn (a := Ico 1 n) (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
    (h.omit h.toWeights n) (by positivity) (h.load q (fixed k L c w q t s n))
  rw [sum_Ico_eq_sub _ hn,sum_range_one,kernel_zero,line_zero] at he
  rw [h.displ_eq q hs hn,response,line_zero]
  refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_left ?_ (width_pos _ _ _).le))
  · rw [← abs_neg]
    apply le_of_eq
    congr 1
    unfold force
    abel
  have hr := pow_le_pow_left₀ (norm_nonneg _) (h.radius q hs) 2
  rw [mul_pow,sq_abs] at hr
  linarith only [hr,sq_nonneg s]

structure Small (H b z s d : ℝ) : Prop where
  pos : 0 ≤ H
  bound : H ≤ 0.003
  base : 0 ≤ b
  mass : b * H^2 ≤ 0.095
  unit : |z| ≤ H
  shift : |s| ≤ 0.5
  step : |d| ≤ H * (1.25*|s|)

theorem Small.cubic (h : Small H b z s d) :
    |z| * (20*b*|d|^3) ≤ H * (0.0061*s^2) := by
  have hb := h.base
  have hp := h.pos
  refine (mul_le_mul h.unit (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) h.step 3) (by positivity)) (by positivity) hp).trans ?_
  apply mul_le_mul_of_nonneg_left _ hp
  have he : 20*b*(H*(1.25*|s|))^3 = 20*1.25^3*(b*H^2)*H*|s| * s^2 := by
    rw [← sq_abs s]
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h.mass (by positivity : 0 ≤ 20*(1.25:ℝ)^3))
      h.bound hp (by norm_num)) h.shift (abs_nonneg _) (by norm_num)).trans ?_
  norm_num

theorem Small.quad (h : Small H b z s d) :
    |z| * (20*b*|d|^2) ≤ 0.009*s^2 := by
  have hb := h.base
  have hp := h.pos
  refine (mul_le_mul h.unit (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) h.step 2) (by positivity)) (by positivity) hp).trans ?_
  have hm := mul_le_mul h.bound h.mass (by positivity) (by norm_num)
  rw [mul_pow,mul_pow,sq_abs]
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg s),sq_nonneg s]

theorem Small.error (h : Small H b z s d) (ha : |a| ≤ 6.284*b)
    (hu : |u| ≤ H * (0.016*s^2)) :
    |z*a*u| ≤ 0.01*s^2 := by
  have hb := h.base
  have hp := h.pos
  rw [abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul h.unit ha (abs_nonneg _) hp) hu (abs_nonneg _)
    (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h.mass (sq_nonneg s),sq_nonneg s]

theorem Small.cancel (h : Small H b z s d) (ha : |a| ≤ 6.284*b)
    (hu : |d-z*s+z*u| ≤ H * (0.00982*s^2))
    (hu' : |u-a*d^2/2| ≤ 20*b*|d|^3)
    (hv : |v-a*d| ≤ 20*b*|d|^2) :
    v*z ≤ z^2*a*s + 0.02*s^2 := by
  have h₁ : |d-z*s+z*(a*d^2/2)| ≤ H * (0.016*s^2) := by
    rw [show d-z*s+z*(a*d^2/2) = (d-z*s+z*u) - z*(u-a*d^2/2) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith only [hu,(mul_le_mul_of_nonneg_left hu' (abs_nonneg z)).trans h.cubic,
      mul_nonneg h.pos (sq_nonneg s)]
  have h₂ : z*(v-a*d) ≤ 0.009*s^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans h.quad
  have h₃ := (abs_le.mp (h.error ha h₁)).2
  linarith only [h₂,h₃,sq_nonneg (z*a*d),sq_nonneg s]

theorem System.cancel (h : System k L c w t n) (q : ℕ → ℝ) (hs : |s| ≤ 0.5) :
    (potential k (q 0+displ k L c w q t s n 0) - potential k (q 0))*slope c t n ≤
    (slope c t n)^2*phiSecond k (q 0)*s+0.02*s^2 := by
  have hn : 0 < n := by have := h.long; omega
  have hm : Small (width L w 0) (growthBase k) (slope c t n) s (displ k L c w q t s n 0) := by
    refine ⟨(width_pos _ _ _).le,h.w0 h.toWeights,?_,?_,?_,hs,h.displ_bound q hs 0⟩
    · rw [h.base_eq]; exact (exp_pos _).le
    · rw [h.base_eq]; exact h.head_mass
    · simpa only [line_zero] using h.line_bound h.toRetained hn
  exact hm.cancel (second_bound h.kick _) (h.first_error q hs) (rem_cubic h.kick _ _)
    (potential_error h.kick _ _)

def tilt (k x : ℝ) (c : ℕ → ℝ) (t : ℝ) (n : ℕ) := (slope c t n)^2 * phiSecond k x

def adjust (u s : ℝ) := 1-u*s-0.028*|s|

variable {p : Plane}

theorem Branch.tilt_bound (h : Branch k L p t n) :
    |tilt k p.1 (vals k p) t n| ≤ 0.6 := by
  have hn : 0 < n := by have := h.long; omega
  have hu := h.line_bound h.toRetained hn
  rw [line_zero] at hu
  rw [tilt,abs_mul,abs_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu 2) (second_bound h.kick _)
    (abs_nonneg _) (sq_nonneg _)).trans ?_
  rw [h.base_eq]
  linarith only [h.head_mass]

theorem adjust_bound (hu : |u| ≤ 0.6) (hs : |s| ≤ 0.5) :
    0 ≤ adjust u s ∧ adjust u s ≤ 1.3 := by
  have hv : |u*s| ≤ 0.6*0.5 := by
    rw [abs_mul]
    exact mul_le_mul hu hs (abs_nonneg _) (by norm_num)
  unfold adjust
  constructor <;> linarith only [(abs_le.mp hv).1,(abs_le.mp hv).2,hs,abs_nonneg s]

theorem Branch.estimate (h : Branch k L p t n) (hs : |s| ≤ 0.5) :
    adjust (tilt k p.1 (vals k p) t n) s ≤
      B (vals k p) t n / B (vals k (moved k L p t n s)) t n := by
  have hp := h.perturbed hs
  have hb := hp.B_first h.toRetained
  have hc := h.cancel (phases k p) hs
  have hd : (vals k (moved k L p t n s) 0-vals k p 0) * slope (vals k p) t n ≤
      tilt k p.1 (vals k p) t n * s+0.02*s^2 := hc
  have he : s^2 ≤ 0.5*|s| := by
    rw [← sq_abs,sq]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have hr := hp.B_nonzero h.toRetained
  have hi (y : ℝ) (hy : 0.59 ≤ y) : 2-y ≤ y⁻¹ := by
    rw [← one_div,le_div_iff₀ (by linarith only [hy])]
    linarith only [sq_nonneg (y-1)]
  rw [← inv_div]
  apply le_trans _ (hi _ hr)
  unfold adjust
  linarith only [hb,hd,he,abs_nonneg s]

end StandardMapModerateThreshold.Motion
