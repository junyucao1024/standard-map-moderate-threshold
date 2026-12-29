module

public import StandardMapModerateThreshold.Motion.Green
public import StandardMapModerateThreshold.Motion.Remainder

/-!
# The nonlinear response on the scaled sup norm ball
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy

def coord (L : ℝ) (w : ℕ → ℝ) {n : ℕ} (X : Fin n → ℝ) (i : ℕ) :=
  if hi : i < n then width L w i * X ⟨i,hi⟩ else 0

def loads (k L : ℝ) (w q : ℕ → ℝ) {n : ℕ} (X : Fin n → ℝ) (i : ℕ) :=
  rem k (q i) (coord L w X i)

def action (k L : ℝ) (c w q : ℕ → ℝ) (t s : ℝ) (n : ℕ)
    (X : Fin n → ℝ) (i : Fin n) :=
  response c (slope c t n) n s (loads k L w q X) i / width L w i

structure System (k L : ℝ) (c w : ℕ → ℝ) (t : ℝ) (n : ℕ) : Prop
    extends Growth L c w n, Retained c t n where
  kick : 0 ≤ k
  base_eq : growthBase k = exp L

variable {c w q d : ℕ → ℝ} {k L t s u x : ℝ} {n i j : ℕ} {X Y : Fin n → ℝ}

theorem coord_apply (L : ℝ) (w : ℕ → ℝ) (X : Fin n → ℝ) (hi : i < n) :
    coord L w X i = width L w i * X ⟨i,hi⟩ :=
  dite_eq_left hi

theorem coord_bound (L : ℝ) (w : ℕ → ℝ) (X : Fin n → ℝ) (i : ℕ) :
    |coord L w X i| ≤ width L w i * ‖X‖ := by
  have hw := width_pos L w i
  by_cases hi : i < n
  · rw [coord_apply L w X hi,abs_mul,abs_of_pos hw]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm X ⟨i,hi⟩) hw.le
  rw [coord,dite_eq_right hi,abs_zero]
  positivity

theorem coord_sub (L : ℝ) (w : ℕ → ℝ) (X Y : Fin n → ℝ) (i : ℕ) :
    |coord L w X i-coord L w Y i| ≤ width L w i * ‖X-Y‖ := by
  have he : coord L w X i-coord L w Y i = coord L w (X-Y) i := by
    unfold coord
    split <;> simp [mul_sub]
  rw [he]
  exact coord_bound _ _ _ _

theorem System.load (h : System k L c w t n) (q : ℕ → ℝ) (X : Fin n → ℝ) (i : ℕ) :
    |loads k L w q X i| ≤ (exp L * width L w i ^ 2) * (3.142 * ‖X‖^2) := by
  refine (rem_bound h.kick _ _).trans ?_
  rw [h.base_eq]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (coord_bound L w X i) 2) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem System.load_sub (h : System k L c w t n) (q : ℕ → ℝ)
    (hX : ‖X‖ ≤ 0.625) (hY : ‖Y‖ ≤ 0.625) (i : ℕ) :
    |loads k L w q X i-loads k L w q Y i| ≤
      (exp L * width L w i ^ 2) * (3.928 * ‖X-Y‖) := by
  have hw := width_pos L w i
  have hu := (coord_bound L w X i).trans (mul_le_mul_of_nonneg_left hX hw.le)
  have hv := (coord_bound L w Y i).trans (mul_le_mul_of_nonneg_left hY hw.le)
  refine (phi_remainder_lipschitz k (q i) _ _ _ h.kick hu hv).trans ?_
  rw [h.base_eq]
  refine (mul_le_mul_of_nonneg_left (coord_sub L w X Y i) (by positivity)).trans ?_
  have hh : 2*π*0.625 ≤ 3.928 := by linarith only [pi_lt_d4]
  linarith only [mul_le_mul_of_nonneg_right hh
    (show 0 ≤ exp L * width L w i ^ 2 * ‖X-Y‖ by positivity)]

theorem System.weighted (h : System k L c w t n) (hi : i < n)
    {a : Finset ℕ} (ha : a ⊆ range n) (hs : ∑ j ∈ a, mass L w j ≤ s)
    (hx : 0 ≤ x) (hd : ∀ j, |d j| ≤ (exp L * width L w j ^ 2) * x) :
    |∑ j ∈ a, kernel c (slope c t n) i j * d j| ≤ width L w i * (s*x) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hx)
    (width_pos _ _ _).le)
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [abs_mul]
  refine (mul_le_mul (h.kernel_bound h.toRetained hi (mem_range.mp (ha hj))) (hd j) (abs_nonneg _)
    (mul_nonneg (width_pos _ _ _).le (pw_pos _ _).le)).trans_eq ?_
  unfold mass
  ring

theorem System.resp (h : System k L c w t n) (hi : i < n)
    (hx : 0 ≤ x) (hd : ∀ j, |d j| ≤ (exp L * width L w j ^ 2) * x) (s : ℝ) :
    |response c (slope c t n) n s d i| ≤ width L w i * (|s|+0.095*x) := by
  rw [response,mul_add]
  refine (abs_sub _ _).trans (add_le_add ?_ (h.weighted hi (Subset.refl _) (h.whole h.toWeights n)
    hx hd))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h.line_bound h.toRetained hi) (abs_nonneg _)

theorem System.action_bound (h : System k L c w t n)
    (q : ℕ → ℝ) (s : ℝ) (X : Fin n → ℝ) :
    ‖action k L c w q t s n X‖ ≤ |s| + 0.299 * ‖X‖^2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hw := width_pos L w i
  rw [action,Real.norm_eq_abs,abs_div,abs_of_pos hw,div_le_iff₀ hw,mul_comm]
  refine (h.resp i.isLt (by positivity) (h.load q X) s).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg ‖X‖]) hw.le

theorem System.action_sub (h : System k L c w t n) (q : ℕ → ℝ) (s u : ℝ)
    (hX : ‖X‖ ≤ 0.625) (hY : ‖Y‖ ≤ 0.625) :
    ‖action k L c w q t s n X - action k L c w q t u n Y‖ ≤ |s-u| + 0.375 * ‖X-Y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hw := width_pos L w i
  rw [Pi.sub_apply,action,action,← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos hw,
    div_le_iff₀ hw,mul_comm]
  have he : response c (slope c t n) n s (loads k L w q X) i -
      response c (slope c t n) n u (loads k L w q Y) i =
      response c (slope c t n) n (s-u) (fun j => loads k L w q X j-loads k L w q Y j) i := by
    simp only [response,mul_sub,sum_sub_distrib]
    abel
  rw [he]
  refine (h.resp i.isLt (by positivity) (h.load_sub q hX hY) _).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [norm_nonneg (X-Y)]) hw.le

end StandardMapModerateThreshold.Motion
