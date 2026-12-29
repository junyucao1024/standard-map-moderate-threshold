module

public import StandardMapModerateThreshold.Certificate.Corners
public import Mathlib.Tactic.FieldSimp

/-!
# The five signed field entries

The residual allowance below is larger than `M⁻⁴` throughout the three
tables. All tests use the same field. In particular, the last coefficient
may be moved towards zero *after* the field has been chosen.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Cert

def ε : ℝ := 1 / 1500^4

structure Coeff where
  w : ℝ
  h : ℝ
  r : ℝ
  j : ℝ

structure Entries where
  t : ℝ
  u : ℝ
  v : ℝ
  f : ℝ
  g : ℝ

structure Encloses (a : Arm) (c : Coeff) : Prop where
  w : Fits a.W c.w
  h : Fits a.H c.h
  r : Fits a.R c.r
  j : (0 ≤ (a.J:ℝ) ∧ (a.J:ℝ) ≤ B*c.j) ∨ (B*c.j ≤ a.J ∧ (a.J:ℝ) ≤ 0)

structure Accurate (c : Coeff) (e : Entries) (D : ℝ) : Prop where
  large : 1500 ≤ D
  h : |c.h| ≤ D-2
  r : |c.r| ≤ D-2
  j : |c.j| ≤ D-2
  first : |c.w*e.t - 1 - e.u| ≤ (D^4)⁻¹
  second : |c.h*e.u - e.t - e.v| ≤ (D^4)⁻¹
  third : |c.r*e.v - e.u - e.f| ≤ (D^4)⁻¹

structure Solution (c : Coeff) (e : Entries) : Prop where
  t : |e.t| ≤ 1
  u : |e.u| ≤ 1
  v : |e.v| ≤ 1
  f : |e.f| ≤ 1
  g : |e.g| ≤ 1
  first : |c.w*e.t - 1 - e.u| ≤ ε
  second : |c.h*e.u - e.t - e.v| ≤ ε
  third : |c.r*e.v - e.u - e.f| ≤ ε
  fourth : |c.j*e.f - e.v - e.g| ≤ ε
  positive : -1 ≤ B*e.t
  accurate : ∃ D, Accurate c e D

def t2 (c : Coeff) (e : Entries) := c.w*e.t-1
def t3 (c : Coeff) (e : Entries) := c.h*t2 c e-e.t
def t4 (c : Coeff) (e : Entries) := c.r*t3 c e-t2 c e
def t5 (c : Coeff) (e : Entries) (j : ℝ) := j*t4 c e-t3 c e

variable {a : Arm} {c : Coeff} {e : Entries}

theorem Encloses.j_le (h : Encloses a c) : |(a.J:ℝ)| ≤ B*|c.j| := by
  rw [← abs_of_pos B_pos, ← abs_mul]
  rcases h.j with ⟨hp,hj⟩|⟨hj,hp⟩
  · rw [abs_of_nonneg hp]
    exact hj.trans (le_abs_self _)
  rw [abs_of_nonpos hp]
  exact (neg_le_neg hj).trans (neg_le_abs _)

theorem abs_err {x y z : ℝ} (h : |x-y| ≤ z) : |x| ≤ |y|+z := by
  have ht := abs_add_le (x-y) y
  rw [sub_add_cancel] at ht
  linarith

theorem abs_affine {l x u k a b : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (h₁ : |l*a-b| ≤ k) (h₂ : |u*a-b| ≤ k) : |x*a-b| ≤ k := by
  obtain ⟨h₃,h₄⟩ := abs_le.mp h₁
  obtain ⟨h₅,h₆⟩ := abs_le.mp h₂
  rw [abs_le]
  rcases le_total 0 a with ha|ha <;> constructor <;>
    nlinarith only [hl,hu,ha,h₃,h₄,h₅,h₆]

namespace Solution

theorem stepError {a x y u v b d r p η : ℝ} (ha : |a| ≤ p)
    (hx : |x-u| ≤ b) (hy : |y-v| ≤ d) (he : |a*u-v-r| ≤ η) :
    |a*x-y-r| ≤ p*b+d+η := by
  have h := mul_le_mul ha hx (abs_nonneg _) ((abs_nonneg _).trans ha)
  rw [← abs_mul] at h
  rw [show a*x-y-r = (a*(x-u) - (y-v)) + (a*u-v-r) by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h hy)) he)

variable {D : ℝ}

theorem shrink (h : 1500 ≤ D) {i : ℕ} (hi : i ≤ 4) :
    (D-2)*(D^i)⁻¹ + (D^i)⁻¹ + (D^4)⁻¹ ≤ D*(D^i)⁻¹ := by
  have hp : 1 ≤ D := by linarith
  have ho := inv_anti₀ (pow_pos (zero_lt_one.trans_le hp) i)
    (pow_le_pow_right₀ hp hi)
  linarith only [ho]

theorem t3_error (q : Accurate c e D) : |t3 c e-e.v| ≤ (D^3)⁻¹ := by
  have hp : 0 < D := by linarith only [q.large]
  have h := stepError q.h q.first
    (show |e.t-e.t| ≤ (D^4)⁻¹ by rw [sub_self,abs_zero]; positivity) q.second
  exact (h.trans (shrink q.large le_rfl)).trans_eq (by field_simp)

theorem t4_error (q : Accurate c e D) : |t4 c e-e.f| ≤ (D^2)⁻¹ := by
  have hp : 1 ≤ D := by linarith only [q.large]
  have h0 : 0 < D := by linarith
  have h := stepError q.r (t3_error q)
    (q.first.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp (by decide : 3 ≤ 4)))) q.third
  exact (h.trans (shrink q.large (by decide))).trans_eq (by field_simp)

theorem small_inv (hd : 1500 ≤ D) {n : ℕ} (hn : 2 ≤ n) : (D^n)⁻¹ < 0.000001 := by
  have hl : (1500:ℝ)^2 ≤ D^n := (pow_le_pow_left₀ (by norm_num) hd 2).trans
    (pow_le_pow_right₀ (by linarith only [hd]) hn)
  exact (inv_anti₀ (by norm_num) hl).trans_lt (by norm_num)

theorem t3_bound (s : Solution c e) : |t3 c e| < 1.0001 := by
  obtain ⟨D,q⟩ := s.accurate
  linarith only [abs_err (t3_error q),s.v,small_inv q.large (by decide : 2 ≤ 3)]

theorem t4_bound (s : Solution c e) : |t4 c e| < 1.0001 := by
  obtain ⟨D,q⟩ := s.accurate
  linarith only [abs_err (t4_error q),s.f,small_inv q.large le_rfl]

theorem t5_bound (s : Solution c e) (h : Encloses a c) :
    |t5 c e ((a.J:ℝ)/B)| < 1.001 := by
  obtain ⟨D,q⟩ := s.accurate
  have hJ : |(a.J:ℝ)/B| ≤ D-2 := by
    rw [abs_div, abs_of_pos B_pos, div_le_iff₀ B_pos]
    linarith only [h.j_le, mul_le_mul_of_nonneg_left q.j B_pos.le]
  have h₀ : |(0:ℝ)*e.f-e.v| ≤ 1+ε := by
    rw [zero_mul,zero_sub,abs_neg]
    unfold ε
    linarith only [s.v]
  have h₁ : |c.j*e.f-e.v| ≤ 1+ε := (abs_err s.fourth).trans (add_le_add_left s.g _)
  have hh₀ : |(a.J:ℝ)/B*e.f-e.v| ≤ 1+ε := by
    rcases h.j with ⟨hl,hu⟩|⟨hl,hu⟩
    · exact abs_affine (div_nonneg hl B_pos.le) ((div_le_iff₀ B_pos).mpr
        (by linarith only [hu])) h₀ h₁
    exact abs_affine ((le_div_iff₀ B_pos).mpr (by linarith only [hl]))
      (div_nonpos_of_nonpos_of_nonneg hu B_pos.le) h₁ h₀
  have hp : 0 < D := by linarith only [q.large]
  have hd := stepError hJ (t4_error q) (t3_error q) (show
      |(a.J:ℝ)/B*e.f-e.v-((a.J:ℝ)/B*e.f-e.v)| ≤ 0 by rw [sub_self, abs_zero])
  have hb : (D-2)*(D^2)⁻¹ ≤ (1500:ℝ)⁻¹ := by
    apply le_trans _ (inv_anti₀ (by norm_num) q.large)
    field_simp
    linarith
  have he := abs_err hd
  unfold t5
  unfold ε at hh₀
  linarith only [he,hh₀,hb,small_inv q.large (by decide : 2 ≤ 3)]

theorem top (s : Solution c e) (h : Encloses a c) : B*e.t ≤ (a.top:ℝ) := by
  rw [Arm.top, Int.cast_min, le_min_iff]
  have ht := (abs_le.mp s.t).2
  have hw : (a.W.lo:ℝ) ≤ B*c.w := h.w.1
  have hb : B*e.t ≤ (B:ℝ) := by linarith only [mul_le_mul_of_nonneg_left ht B_pos.le]
  refine ⟨hb,le_trans ?_ (le_up_div _ _ (lt_of_lt_of_le (by decide : (0:ℤ) < 1) (le_max_left _ _)))⟩
  push_cast
  rw [le_div_iff₀ (by positivity)]
  rcases le_total (a.W.lo:ℝ) 1 with hlow|hhigh
  · rw [max_eq_left hlow]
    norm_num [B] at hb ⊢
    linarith
  rw [max_eq_right hhigh]
  rcases le_total 0 e.t with hpos|hneg
  · have hprod := mul_le_mul_of_nonneg_right hw
      (mul_nonneg B_pos.le hpos)
    have hle := (abs_le.mp s.first).2
    have hu := (abs_le.mp s.u).2
    norm_num [B,ε] at hprod hle ⊢
    linarith only [hprod,hle,hu]
  have he := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos B_pos.le hneg)
    (show 0 ≤ (a.W.lo:ℝ) by linarith)
  exact he.trans (by have := B_pos; positivity)

private theorem value3 (p : Bool) (a : Arm) (c : Coeff) (e : Entries) :
    (Rule.mk .c p).value a.J (B*c.w) (B*c.h) (B*c.r) (B*e.t) =
      (B:ℝ)^3 * (sgn p*t3 c e) := by
  simp only [Rule.value,Rule.alpha,Rule.gamma,t3,t2]
  ring

private theorem value4 (p : Bool) (a : Arm) (c : Coeff) (e : Entries) :
    (Rule.mk .d p).value a.J (B*c.w) (B*c.h) (B*c.r) (B*e.t) =
      (B:ℝ)^4 * (sgn p*t4 c e) := by
  simp only [Rule.value,Rule.alpha,Rule.gamma,t4,t3,t2]
  ring

private theorem value5 (p : Bool) (a : Arm) (c : Coeff) (e : Entries) :
    (Rule.mk .e p).value a.J (B*c.w) (B*c.h) (B*c.r) (B*e.t) =
      (B:ℝ)^5 * (sgn p*t5 c e ((a.J:ℝ)/B)) := by
  simp only [Rule.value,Rule.alpha,Rule.gamma,t5,t4,t3,t2,B]
  push_cast
  ring

private theorem sign_bound (p : Bool) (x : ℝ) : sgn p*x ≤ |x| := by
  simpa only [abs_mul,abs_sgn,one_mul] using (le_abs_self (sgn p*x))

theorem feasible (s : Solution c e) (h : Encloses a c) :
    Feasible a (B*e.t) := by
  refine ⟨s.positive, s.top h, B*c.w, B*c.h, B*c.r, h.w, h.h, h.r, ?_⟩
  rintro ⟨_|_|_,p⟩
  · rw [value3]
    norm_num only [Degree.cap,B,Int.cast_ofNat]
    linarith only [sign_bound p (t3 c e),s.t3_bound]
  · rw [value4]
    norm_num only [Degree.cap,B,Int.cast_ofNat]
    linarith only [sign_bound p (t4 c e),s.t4_bound]
  · rw [value5]
    change (B:ℝ)^5 * (sgn p * _) < (↑((B+10)*B^4 : ℤ):ℝ)
    push_cast
    have hp := mul_lt_mul_of_pos_left ((sign_bound p _).trans_lt (s.t5_bound h))
      (show 0 < (B:ℝ)^5 by have := B_pos; positivity)
    apply hp.trans_eq
    norm_num [B]

end Solution

end StandardMapModerateThreshold.Cert
