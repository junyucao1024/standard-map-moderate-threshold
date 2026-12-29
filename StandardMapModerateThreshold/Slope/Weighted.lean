module

public import StandardMapModerateThreshold.Slope.Deficit

/-!
# Accumulated growth after leaving the narrow cone
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Slope

open Real MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {z : ℤ → ℝ}
variable {i j n : ℕ} {r : ℤ}

open Motion Glide Finset
open Decay (point point_pos)

variable {c : ℕ → ℝ} {r : ℝ}

structure Tube (c : ℕ → ℝ) (j : ℕ) : Prop where
  back : 0.5 ≤ |c (j-1)|
  front : 30 ≤ |c (j-1)| * |c j|
  rows : ∀ i < 128, 0 < |c (j+i)|
  pairs : ∀ i < 127, 5.4 < |c (j+i)| * |c (j+(i+1))|

theorem line_lower (c : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    |c n| * |line c r n| - |lag c r n| ≤ |line c r (n+1)| := by
  rw [line_succ,← abs_mul]
  exact abs_sub_abs_le_abs_sub _ _

theorem Tube.initial (h : Tube c j)
    (hg : 0.375*|c (j-1)| *|lag c r j| ≤ |line c r j|) :
    |lag c r j| ≤ 0.09*|c j| * |line c r j| := by
  linarith only [mul_le_mul_of_nonneg_left hg (abs_nonneg (c j)),
    mul_le_mul_of_nonneg_right h.front (abs_nonneg (lag c r j)),abs_nonneg (lag c r j)]

theorem Tube.grow (h : Tube c j) (hg : 0.375*|c (j-1)| *|lag c r j| ≤ |line c r j|) (hi : i < 128) :
    0.75*|c (j+i)| * |line c r (j+i)| ≤ |line c r (j+i+1)| := by
  induction i with
  | zero =>
    rw [Nat.add_zero]
    linarith only [h.initial hg,line_lower c r j,mul_nonneg (abs_nonneg (c j)) (abs_nonneg (line c r j))]
  | succ i ih =>
    have hp := mul_le_mul_of_nonneg_right (h.pairs i (by omega)).le
      (abs_nonneg (line c r (j+i)))
    have he := mul_le_mul_of_nonneg_left (ih (by omega)) (abs_nonneg (c (j+(i+1))))
    have hl := line_lower c r (j+(i+1))
    rw [← Nat.add_assoc,lag_succ] at hl
    rw [← Nat.add_assoc] at hp he ⊢
    linarith only [hl,he,hp,abs_nonneg (line c r (j+i))]

theorem Tube.alive (h : Tube c j) (hg : 0.375*|c (j-1)| *|lag c r j| ≤ |line c r j|) (hi : i ≤ 128) :
    0 < |line c r (j+i)| := by
  induction i with
  | zero =>
    rw [Nat.add_zero]
    by_contra! hm
    have ha : 2*|lag c r j| ≤ |line c r j| := by
      linarith only [hg,mul_le_mul_of_nonneg_right h.back (abs_nonneg (lag c r j)),hm,abs_nonneg (lag c r j)]
    have hh : ‖point c r j‖ ≤ 1.12 * |line c r j| := incoming (z:=point c r j) ha
    linarith only [hh,hm,point_pos c r j]
  | succ i ih =>
    exact lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (h.rows i hi)) (ih (by omega)))
      (h.grow hg hi)

end StandardMapModerateThreshold.Slope

/-!
## Growth of the weighted coordinate along the final cone
-/

namespace StandardMapModerateThreshold.Slope

open Real MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x : ℝ} {y z : ℤ → ℝ}
variable {i j : ℕ} {a b t s r L : ℤ}

open Motion Glide Finset

variable {L r : ℝ} {c : ℕ → ℝ}

private theorem cone_weight {a b x y z t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hxy : 0.75*a*x ≤ y) (hp : 5.4 ≤ a*b)
    (hyz : b*y-x ≤ z) (hz : 0.75*b*y ≤ z) (ht : a⁻¹ ≤ t) :
    1*b*b*y ≤ (b+2*t)*z := by
  have hy : 0 ≤ y := le_trans (by positivity) hxy
  have hi : 0.75*x ≤ t*y := by
    have hv : 0.75*x ≤ a⁻¹*y := by
      rw [← div_eq_inv_mul,le_div_iff₀ ha]
      linarith only [hxy]
    exact hv.trans (mul_le_mul_of_nonneg_right ht hy)
  have hu : 4.05*x ≤ b*y := by
    linarith only [mul_le_mul_of_nonneg_left hxy hb.le,
      mul_le_mul_of_nonneg_right hp hx]
  have h₀ : 0 ≤ t := (by positivity : 0 ≤ a⁻¹).trans ht
  linarith only [mul_le_mul_of_nonneg_left hyz hb.le,mul_le_mul_of_nonneg_left hz h₀,
    mul_le_mul_of_nonneg_left hi hb.le,mul_le_mul_of_nonneg_left hu hb.le,mul_nonneg hb.le hx]

theorem Tube.weighted (h : Tube c j) (hg : 0.375*|c (j-1)| *|lag c r j| ≤ |line c r j|)
    (ha : ∀ i < 128, exp (-L) ≤ |c (j+i)|) (hi : i < 128) :
    (if i = 0 then 0.91 else 1)*|c (j+i)| *|c (j+i)| *|line c r (j+i)| ≤
      (|c (j+i)|+2*pad L c (j+i))*|line c r (j+i+1)| := by
  cases i with
  | zero =>
    rw [Nat.add_zero,ite_eq_left rfl]
    have hp := abs_nonneg (c j)
    have ht := h.initial hg
    linarith only [mul_le_mul_of_nonneg_left ht hp,
      mul_le_mul_of_nonneg_left (line_lower c r j) hp,
      mul_nonneg (pad_pos L c j).le (abs_nonneg (line c r (j+1)))]
  | succ i =>
    have hv := line_lower c r (j+(i+1))
    rw [← Nat.add_assoc,lag_succ] at hv
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    apply cone_weight (h.rows i (by omega)) (h.rows _ hi) (abs_nonneg (line c r (j+i)))
      (h.grow hg (by omega)) (h.pairs i (by omega)).le hv (h.grow hg hi)
    rw [← Nat.add_assoc,pad,cushion,max_eq_right (ha i (by omega))]
    exact le_max_right ..

def offset (L : ℝ) (c : ℕ → ℝ) (r : ℝ) (i : ℕ) :=
  gaugeLog L c r i - log |line c r i|/L

private theorem offset_start (h : 7.3485 ≤ L) (ht : Tube c j)
    (hpad : pad L c j ≤ 2)
    (hg : 0.375*|c (j-1)| *|lag c r j| ≤ |line c r j|) :
    offset L c r j ≤ 0.286 := by
  have hl : 0 < L := by linarith only [h]
  have hp : 0 < |line c r j| := ht.alive hg (i:=0) (by decide)
  have ha : gauge L c r j ≤ 8*|line c r j| := by
    unfold gauge
    linarith only [hg,mul_le_mul_of_nonneg_right hpad hp.le,
      mul_le_mul_of_nonneg_right ht.back (abs_nonneg (lag c r j)),abs_nonneg (lag c r j)]
  have hc : log 8 ≤ 2.1 := by
    rw [show (8:ℝ) = 2^3 by norm_num,log_pow]
    linarith only [log_two_lt_d9]
  have he := log_le_log (gauge_pos ..) ha
  rw [log_mul (by norm_num) hp.ne'] at he
  rw [offset,gaugeLog,← sub_div,div_le_iff₀ hl]
  linarith only [he,hc,h]

private theorem offset_end (h : 7.3485 ≤ L) (hp : 0 < |line c r j|) :
    -1 ≤ offset L c r j := by
  have hh := log_le_log (mul_pos (exp_pos (-L)) hp)
    ((mul_le_mul_of_nonneg_right (pad_min L c j) hp.le).trans
      (le_add_of_nonneg_left (abs_nonneg (lag c r j))))
  rw [log_mul (exp_pos _).ne' hp.ne',log_exp] at hh
  rw [offset,gaugeLog,← sub_div,le_div_iff₀ (by linarith only [h] : 0 < L)]
  unfold gauge
  linarith only [hh]

theorem Tube.weighted_rate (h : Tube c j) (hl : 7.3485 ≤ L)
    (hg : 0.375*|c (j-1)| *|lag c r j| ≤ |line c r j|)
    (ha : ∀ i < 128, exp (-L) ≤ |c (j+i)|) (hi : i < 128) :
    (2*(log |c (j+i)|/L) - (if i = 0 then 0.014 else 0)) + (offset L c r (j+i+1)-offset L c r (j+i)) ≤
      due L c r (j+i) := by
  have hc := h.rows i hi
  have hr := h.alive hg hi.le
  have hr' : 0 < |line c r (j+i+1)| := h.alive hg (i:=i+1) hi
  have hb := pad_pos L c (j+i)
  have hm : 0 < (if i = 0 then (0.91:ℝ) else 1) := by split <;> norm_num
  have hh := log_le_log (by positivity) (h.weighted hg ha hi)
  rw [log_mul (by positivity) hr.ne',log_mul (by positivity) hc.ne',
    log_mul hm.ne' hc.ne',log_mul (by positivity) hr'.ne'] at hh
  have h₁ : -0.1 ≤ log 0.91 := by
    rw [← exp_le_exp,exp_log (by norm_num),exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [add_one_le_exp (0.1)]
  have hv : 0 < L := by linarith only [hl]
  have hy := div_le_div_of_nonneg_right hh hv.le
  rw [add_div,add_div,add_div,add_div] at hy
  have ht : -(if i = 0 then 0.014 else 0) ≤ log (if i = 0 then 0.91 else 1)/L := by
    split
    · exact (le_div_iff₀ hv).mpr (by linarith only [hl,h₁])
    simp
  unfold due offset tariff
  linarith only [hy,ht]

theorem Tube.cone_due (h : Tube c (j+2212)) (hl : 7.3485 ≤ L)
    (hpad : pad L c (j+2212) ≤ 2)
    (hg : 0.375*|c (j+2212-1)| *|lag c r (j+2212)| ≤ |line c r (j+2212)|)
    (ha : ∀ i < 128, exp (-L) ≤ |c (j+2212+i)|) :
    2*(∑ i ∈ range 128, log |c (j+2212+i)|/L) - 1.3 ≤ 128 * pool (due L c r) j := by
  have hh := sum_le_sum (s:=range 128) fun i hi => h.weighted_rate hl hg ha (mem_range.mp hi)
  have he : ∑ i ∈ range 128,
      (offset L c r (j+2212+i+1) - offset L c r (j+2212+i)) =
      offset L c r (j+2212+128) - offset L c r (j+2212) :=
    sum_range_sub (fun i => offset L c r (j+2212+i)) 128
  have ht : -1 ≤ offset L c r (j+2212+128) :=
    offset_end hl (h.alive hg le_rfl)
  rw [sum_add_distrib,he,sum_sub_distrib,← mul_sum] at hh
  simp only [sum_ite_eq',Finset.mem_range,show 0 < (128:ℕ) by decide,ite_true] at hh
  rw [pool]
  linarith only [hh,ht,offset_start hl h hpad hg]

end StandardMapModerateThreshold.Slope
