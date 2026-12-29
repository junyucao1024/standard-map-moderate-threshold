module

public import StandardMapModerateThreshold.Certificate.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Soundness of signed interval arithmetic

`Box i z` tests the stored real number, whereas `Fits i x` tests
a coordinate in physical units. Negative lower endpoints are allowed.
-/

@[expose] public section

namespace StandardMapModerateThreshold.Cert

theorem B_pos : 0 < (B : ℝ) := by norm_num [B]

theorem down_le (a d : ℤ) (hd : 0 < d) : (↑(a/d) : ℝ) * d ≤ a := by
  exact_mod_cast Int.ediv_mul_le a hd.ne'

theorem le_up (a d : ℤ) (hd : 0 < d) : (a : ℝ) ≤ (up a d : ℝ) * d := by
  rw [up, Int.cast_neg, neg_mul]
  have h := down_le (-a) d hd
  rw [Int.cast_neg] at h
  linarith

theorem le_up_div (a d : ℤ) (hd : 0 < d) : (a : ℝ)/d ≤ (up a d : ℝ) :=
  (div_le_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)).mpr (le_up a d hd)

def Box (i : Iv) (x : ℝ) : Prop := i.lo ≤ x ∧ x ≤ i.hi
def Fits (i : Iv) (x : ℝ) : Prop := Box i (B*x)

variable {i j : Iv} {x y : ℝ}

namespace Box

theorem pt (n : ℤ) : Box (.pt n) n := ⟨le_rfl, le_rfl⟩

theorem nonempty (h : Box i x) : i.empty = false := by
  have hi : i.lo ≤ i.hi := by exact_mod_cast h.1.trans h.2
  simp [Iv.empty, not_lt.mpr hi]

theorem abs_le_size (h : Box i x) : |x| ≤ (i.size : ℝ) := by
  rw [Iv.size, Int.cast_max, Int.cast_neg, abs_le]
  exact ⟨by linarith [h.1, le_max_right (i.hi:ℝ) (-(i.lo:ℝ))], h.2.trans (le_max_left _ _)⟩

theorem near_between (h : Box i x) :
    (0 ≤ (i.near:ℝ) ∧ (i.near:ℝ) ≤ x) ∨ (x ≤ (i.near:ℝ) ∧ (i.near:ℝ) ≤ 0) := by
  unfold Iv.near
  push_cast
  rcases le_total 0 (i.lo:ℝ) with hl|hl
  · rw [max_eq_right hl, max_eq_left (by linarith [h.1, h.2] : -(i.hi:ℝ) ≤ 0), sub_zero]
    exact .inl ⟨hl, h.1⟩
  rw [max_eq_left hl]
  rcases le_total 0 (i.hi:ℝ) with hu|hu
  · rw [max_eq_left (neg_nonpos.mpr hu), sub_zero]
    rcases le_total 0 x with hx|hx
    · exact .inl ⟨le_rfl, hx⟩
    exact .inr ⟨hx, le_rfl⟩
  rw [max_eq_right (neg_nonneg.mpr hu), zero_sub, neg_neg]
  exact .inr ⟨h.2, hu⟩

theorem gap_le_abs (h : Box i x) : (i.gap : ℝ) ≤ |x| := by
  rw [Iv.gap, Int.cast_abs]
  rcases h.near_between with ⟨hl,hu⟩|⟨hl,hu⟩
  · rw [abs_of_nonneg hl]
    exact hu.trans (le_abs_self _)
  rw [abs_of_nonpos hu]
  exact (neg_le_neg hl).trans (neg_le_abs _)

theorem inter (h : Box i x) (g : Box j x) : Box (i.inter j) x := by
  simp only [Box, Iv.inter, Int.cast_max, Int.cast_min, max_le_iff, le_min_iff]
  exact ⟨⟨h.1,g.1⟩,h.2,g.2⟩

theorem plus (h : Box i x) (g : Box j y) : Box (i.plus j) (x+y) := by
  simp only [Box, Iv.plus, Int.cast_add]
  exact ⟨add_le_add h.1 g.1, add_le_add h.2 g.2⟩

theorem diff (h : Box i x) (g : Box j y) : Box (i.diff j) (x-y) := by
  simp only [Box, Iv.diff, Int.cast_sub]
  exact ⟨sub_le_sub h.1 g.2, sub_le_sub h.2 g.1⟩

theorem wide (h : Box i x) {r : ℤ} (he : |y-x| ≤ (r:ℝ)) : Box (i.wide r) y := by
  obtain ⟨hl,hu⟩ := abs_le.mp he
  simp only [Box, Iv.wide, Int.cast_add, Int.cast_sub]
  constructor <;> linarith [h.1,h.2]

theorem scale (h : Box i x) (s : ℤ) : Box (i.scale s) ((s:ℝ)*x) := by
  simp only [Box, Iv.scale, Int.cast_min, Int.cast_max, Int.cast_mul]
  rcases le_total 0 (s:ℝ) with hs|hs
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left h.1 hs),
      le_max_of_le_right (mul_le_mul_of_nonneg_left h.2 hs)⟩
  exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left h.2 hs),
    le_max_of_le_left (mul_le_mul_of_nonpos_left h.1 hs)⟩

theorem prod (h : Box i x) (g : Box j y) : Box (i.prod j) (x*y) := by
  simp only [Box, Iv.prod, Int.cast_min, Int.cast_max]
  rw [mul_comm x y]
  rcases le_total 0 x with hx|hx
  · exact ⟨min_le_of_left_le ((h.scale j.lo).1.trans (mul_le_mul_of_nonneg_right g.1 hx)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right g.2 hx).trans (h.scale j.hi).2)⟩
  exact ⟨min_le_of_right_le ((h.scale j.hi).1.trans (mul_le_mul_of_nonpos_right g.2 hx)),
    le_max_of_le_left ((mul_le_mul_of_nonpos_right g.1 hx).trans (h.scale j.lo).2)⟩

theorem pos (h : Box i x) : Box i.pos (max x 0) := by
  simp only [Box, Iv.pos, Int.cast_max, Int.cast_zero]
  exact ⟨max_le_max h.1 le_rfl, max_le_max h.2 le_rfl⟩

end Box

namespace Fits

theorem nonempty (h : Fits i x) : i.empty = false := Box.nonempty h

theorem abs_le_size (h : Fits i x) : B * |x| ≤ (i.size:ℝ) := by
  simpa only [abs_mul, abs_of_pos B_pos] using Box.abs_le_size h

theorem gap_le_abs (h : Fits i x) : (i.gap:ℝ) ≤ B * |x| := by
  simpa only [abs_mul, abs_of_pos B_pos] using Box.gap_le_abs h

theorem le_of_len (h : Fits i x) (g : Fits i y) : B * |x-y| ≤ (i.len:ℝ) := by
  rw [Iv.len, Int.cast_max, Int.cast_sub, Int.cast_zero, ← abs_of_pos B_pos, ← abs_mul]
  apply le_max_of_le_right
  rw [mul_sub, abs_le]
  constructor <;> linarith [h.1,h.2,g.1,g.2]

theorem inter (h : Fits i x) (g : Fits j x) : Fits (i.inter j) x := Box.inter h g

theorem plus (h : Fits i x) (g : Fits j y) : Fits (i.plus j) (x+y) := by
  rw [Fits, mul_add]
  exact Box.plus h g

theorem diff (h : Fits i x) (g : Fits j y) : Fits (i.diff j) (x-y) := by
  rw [Fits, mul_sub]
  exact Box.diff h g

theorem scale (h : Fits i x) (s : ℤ) : Fits (i.scale s) ((s:ℝ)*x) := by
  rw [Fits, mul_left_comm]
  exact Box.scale h s

theorem pos (h : Fits i x) : Fits i.pos (max x 0) := by
  rw [Fits, mul_max_of_nonneg _ _ B_pos.le, mul_zero]
  exact Box.pos h

theorem square (h : Fits i x) : Fits i.sq (x^2/2) := by
  have hl := pow_le_pow_left₀ (by rw [Iv.gap, Int.cast_abs]; positivity : 0 ≤ (i.gap:ℝ)) h.gap_le_abs 2
  rw [Iv.gap, Int.cast_abs, sq_abs, mul_pow, sq_abs] at hl
  have hu := pow_le_pow_left₀ (mul_nonneg B_pos.le (abs_nonneg _)) h.abs_le_size 2
  rw [mul_pow, sq_abs] at hu
  have hp := down_le (i.near^2) (2*B) (by decide)
  have hq := le_up (i.size^2) (2*B) (by decide)
  simp only [Int.cast_pow, Int.cast_mul, Int.cast_ofNat] at hp hq
  change (↑(i.near^2 / (2*B) : ℤ) : ℝ) ≤ B*(x^2/2) ∧ B*(x^2/2) ≤ (up (i.size^2) (2*B):ℝ)
  constructor <;> apply le_of_mul_le_mul_left _ B_pos <;> linarith

end Fits

end StandardMapModerateThreshold.Cert

/-!
## Rounding error for the phase and field functions

All subsequent enclosure lemmas work with an arbitrary pair of real
functions satisfying the Taylor bounds. Only the value of the denominator
changes between the central and positive-detuning cases.
-/

namespace StandardMapModerateThreshold.Cert

theorem den_pos (m : Mode) : 0 < m.den := by
  cases m with
  | same | opposite => norm_num [Mode.den]
  | even _ _ w => cases w <;> norm_num [Mode.den]

theorem den_real_pos (m : Mode) : 0 < (m.den:ℝ) := by exact_mod_cast den_pos m

structure Taylor (m : Mode) (g v : ℝ → ℝ) : Prop where
  upper : ∀ x, g x ≤ x^2/2
  lower : ∀ x, (x^2/2-g x)*(4*m.den) ≤ (|x|+2)^4
  near : ∀ x, |v x - x| * m.den ≤ (|x|+2)^3

variable {m : Mode} {g v : ℝ → ℝ} {i j k : Iv} {x y z : ℝ}

theorem Fits.pow_le (h : Fits i x) (n : ℕ) :
    (B:ℝ)^n*(|x|+2)^n ≤ ((i.size:ℝ)+2*B)^n := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg B_pos.le (by positivity))
  linarith [h.abs_le_size]

namespace Taylor

theorem err (t : Taylor m g v) (h : Fits i x) :
    B * (x^2/2-g x) ≤ (m.err i : ℝ) := by
  have hd := den_real_pos m
  have hb := B_pos
  have hu := le_up ((i.size+2*B)^4) (4*m.den*B^3)
    (by have := den_pos m; exact mul_pos (mul_pos (by decide) this) (by decide))
  simp only [Int.cast_pow,Int.cast_mul,Int.cast_add,Int.cast_ofNat] at hu
  unfold Mode.err
  apply le_of_mul_le_mul_right _ (show 0 < 4*(m.den:ℝ)*B^3 by positivity)
  linarith only [hu, h.pow_le 4, mul_le_mul_of_nonneg_left (t.lower x)
    (show 0 ≤ (B:ℝ)^4 by positivity)]

theorem smallErr (t : Taylor m g v) (h : Fits i x) :
    B * |v x - x| ≤ (m.smallErr i : ℝ) := by
  have hd := den_real_pos m
  have hb := B_pos
  have hu := le_up ((i.size+2*B)^3) (m.den*B^2) (mul_pos (den_pos m) (by decide))
  simp only [Int.cast_pow,Int.cast_mul,Int.cast_add,Int.cast_ofNat] at hu
  unfold Mode.smallErr
  apply le_of_mul_le_mul_right _ (show 0 < (m.den:ℝ)*B^2 by positivity)
  linarith only [hu, h.pow_le 3, mul_le_mul_of_nonneg_left (t.near x)
    (show 0 ≤ (B:ℝ)^3 by positivity)]

theorem phase (t : Taylor m g v) (h : Fits i x) : Fits (m.G i) (g x) := by
  have hq := h.square
  have he := t.err h
  have hu := mul_le_mul_of_nonneg_left (t.upper x) B_pos.le
  simp only [Fits,Box,Mode.G,Int.cast_sub]
  constructor <;> linarith only [hq.1,hq.2,he,hu]

theorem field (t : Taylor m g v) (h : Fits i x) : Fits (m.V i) (v x) := by
  apply Box.wide h
  rw [← mul_sub, abs_mul, abs_of_pos B_pos]
  exact t.smallErr h

theorem shift (h : Fits i x) (s : ℤ) :
    Fits (i.plus (.pt (s*B))) (x+s) := by
  apply h.plus
  simp only [Fits, Box, Iv.pt, Int.cast_mul, mul_comm (B:ℝ), le_refl, and_self]

/-- Simultaneous use of the phase errors at the two points. -/
theorem aux (t : Taylor m g v) (hx : Fits i x) (hy : Fits j y) (hz : Fits k z)
    (a s : ℤ) (ha : a = 1 ∨ a = -1) :
    Fits (m.aux i j k a s) (x + a * (g y - g z + s*(y-z))) := by
  have hy' := (shift hy s).square
  have hz' := (shift hz s).square
  have h := hx.plus ((hy'.diff hz').scale a)
  unfold Mode.aux
  apply Box.wide h
  rw [Int.cast_add, abs_le]
  have h₁ := t.err hy
  have h₂ := t.err hz
  have h₃ := mul_le_mul_of_nonneg_left (t.upper y) B_pos.le
  have h₄ := mul_le_mul_of_nonneg_left (t.upper z) B_pos.le
  rcases ha with rfl|rfl <;> push_cast <;> constructor <;> linarith only [h₁,h₂,h₃,h₄]

end Taylor

theorem sgn_cases (i : Bool) : sgn i = 1 ∨ sgn i = -1 := by cases i <;> decide

theorem sgn_sq (i : Bool) : (sgn i : ℝ)^2 = 1 := by cases i <;> norm_num [sgn]

theorem abs_sgn (i : Bool) : |(sgn i : ℝ)| = 1 := by cases i <;> norm_num [sgn]

end StandardMapModerateThreshold.Cert
