module

public import StandardMapModerateThreshold.Expansion.Polynomial

/-!
# Uniform two-point bounds for the terminal velocities
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z s t : ℝ} {m h : ℕ}

open Metric

variable {Y Z : ℂ} {F : ℂ → ℂ} {S : ℝ}

theorem inside_bound (hs : 0 < S) (hf : Differentiable ℂ F)
    (h : ∀ z, S*‖z-(y:ℂ)‖ ≤ 0.68 → ‖F z-F (y:ℂ)‖ ≤ 0.3072*S*(S*‖z-(y:ℂ)‖))
    (hY : S*‖Y-(y:ℂ)‖ ≤ 0.023) (hZ : S*‖Z-(y:ℂ)‖ ≤ 0.023) :
    ‖F Z - F Y‖ ≤ 0.32*S^2 * ‖Z-Y‖ := by
  apply Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hf z) _
    (convex_closedBall (y:ℂ) (0.023/S))
  · rwa [mem_closedBall_iff_norm,le_div_iff₀' hs]
  · rwa [mem_closedBall_iff_norm,le_div_iff₀' hs]
  intro z hz
  rw [mem_closedBall_iff_norm,le_div_iff₀' hs] at hz
  have hd : DiffContOnCl ℂ (fun w => F w-F (y:ℂ)) (ball z (0.65/S)) :=
    (hf.sub (differentiable_const _)).differentiableOn.diffContOnCl
  rw [← deriv_sub_const (F (y:ℂ))]
  have hu (w : ℂ) (hw : w ∈ sphere z (0.65/S)) :
      ‖F w-F (y:ℂ)‖ ≤ 0.3072*S*0.673 := by
    rw [mem_sphere_iff_norm,eq_div_iff hs.ne'] at hw
    have ht : S*‖w-(y:ℂ)‖ ≤ 0.673 := by
      linarith only [hw,hz,mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub w z (y:ℂ)) hs.le]
    exact (h w (ht.trans (by norm_num))).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  apply (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hd hu).trans
  field_simp
  norm_num

variable (H : Entry k x y m)
include H

theorem pair_bound (hY : scale0 k x y m*‖Y-(y:ℂ)‖ ≤ 0.023)
    (hZ : scale0 k x y m*‖Z-(y:ℂ)‖ ≤ 0.023) :
    err (tapeC k x Z) (tapeC k x Y) m ≤ 0.32*(scale0 k x y m)^2 * ‖Z-Y‖ := by
  have ht := seq_diff (C := tapeC k x) (tapeC_diff k x) 1 0 m
  exact max_le (inside_bound (Entry_base H) ht.1 (fun _ h =>
    (le_max_left _ _).trans (prior_small H h)) hY hZ)
    (inside_bound (Entry_base H) ht.2 (fun _ h =>
      (le_max_right _ _).trans (prior_small H h)) hY hZ)

theorem vel_short (hZ : scale0 k x y m*‖Z-(y:ℂ)‖ ≤ 0.023) :
    ‖vel (tapeC k x Z) m‖ ≤ 1.008 * scale0 k x y m :=
  (prior_upper H hZ (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Entry_base H).le)

theorem pair_disp (hY : scale0 k x y m*‖Y-(y:ℂ)‖ ≤ 0.023)
    (hZ : scale0 k x y m*‖Z-(y:ℂ)‖ ≤ 0.023) :
    ‖pos k x Z m - pos k x Y m‖ ≤ 1.008 * scale0 k x y m * ‖Z-Y‖ := by
  have hs := Entry_base H
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (pos_deriv k x z m).1.hasDerivWithinAt) _
    (convex_closedBall (y:ℂ) (0.023/scale0 k x y m))
  · rwa [mem_closedBall_iff_norm,le_div_iff₀' hs]
  · rwa [mem_closedBall_iff_norm,le_div_iff₀' hs]
  intro z hz
  rw [mem_closedBall_iff_norm,le_div_iff₀' hs] at hz
  exact vel_short H hz

theorem point_bound (hs : scale0 k x y m*|s-y| ≤ 0.023)
    (ht : scale0 k x y m*|t-y| ≤ 0.023) :
    |qn k x t m - qn k x s m| ≤ 1.008 * scale0 k x y m * |t-s| := by
  have h₁ : scale0 k x y m * ‖(s:ℂ)-(y:ℂ)‖ ≤ 0.023 := by
    rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have h₂ : scale0 k x y m * ‖(t:ℂ)-(y:ℂ)‖ ≤ 0.023 := by
    rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have he := pair_disp H h₁ h₂
  rw [(tracks_real _ _ _ _).1,(tracks_real _ _ _ _).1,← Complex.ofReal_sub,
    ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at he
  exact he

theorem speed_pair (hs : scale0 k x y m*|s-y| ≤ 0.023)
    (ht : scale0 k x y m*|t-y| ≤ 0.023) :
    |speed (coeff k x t) (m+1) - speed (coeff k x s) (m+1)| ≤
      34 * rapid k x y m ^ 2 / M k * |t-s| := by
  have h₁ : scale0 k x y m * ‖(s:ℂ)-(y:ℂ)‖ ≤ 0.023 := by
    rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have h₂ : scale0 k x y m * ‖(t:ℂ)-(y:ℂ)‖ ≤ 0.023 := by
    rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hm := sizeP H.hi
  have hv := Entry_base H
  have hp := pair_bound H h₁ h₂
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hp
  have hD : ‖tapeC k x (s:ℂ) m‖ + 1 ≤ M k := by
    rw [tapeC_real,Complex.norm_real,Real.norm_eq_abs,M_eq]
    have hh : |coeff k x s m| ≤ K k + 2 :=
      v_le (kick_pos (by linarith only [H.hi])).le _ _
    linarith only [hh]
  have hc : ‖tapeC k x (t:ℂ) m - tapeC k x (s:ℂ) m‖ ≤
      6.284*M k * (1.008 * scale0 k x y m * |t-s|) := by
    rw [tapeC_real,tapeC_real,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      coeff_eq,coeff_eq]
    exact (Zoom.second H.hi _ _).trans (mul_le_mul_of_nonneg_left (point_bound H hs ht) (by positivity))
  have he := advance (tapeC k x (t:ℂ)) _ hD
  have hb : |speed (coeff k x t) (m+1)-speed (coeff k x s) (m+1)| ≤
      err (tapeC k x (t:ℂ)) (tapeC k x (s:ℂ)) (m+1) := by
    rw [err,(vel_real _ _ _ _).1,(vel_real _ _ _ _).1,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact le_max_left _ _
  apply (hb.trans he).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hp hm.le)
    (mul_le_mul hc (vel_short H h₂) (norm_nonneg _) (by positivity))).trans
  have hq := pow_le_pow_left₀ (mul_nonneg hm.le hv.le) (rapid_ratio H).2 2
  rw [div_mul_eq_mul_div,le_div_iff₀ hm]
  linarith only [mul_le_mul_of_nonneg_right hq (abs_nonneg (t-s)),
    mul_nonneg (sq_nonneg (rapid k x y m)) (abs_nonneg (t-s))]

end StandardMapModerateThreshold.Expansion

/-!
## Real speed, phase drift, and the preceding coordinate
-/

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y s t r : ℝ} {m h : ℕ}

namespace Arm

variable {B : ℝ} (u : Arm k B) {Z : ℂ}

theorem arg_sub (s t : ℝ) : |u.realArg t - u.realArg s| = |t-s|/B := by
  rw [realArg,realArg,add_sub_add_left_eq_sub,← sub_div,← mul_sub,
    abs_div,abs_mul,u.unit,one_mul,abs_of_pos u.bp]

theorem rate_lip (hs : |s| ≤ 1.001*turns k) (ht : |t| ≤ 1.001*turns k) :
    |u.rate t-u.rate s| ≤ 34*u.ρ^2/M k * |t-s| := by
  have he := speed_pair u.entry (u.S_step hs) (u.S_step ht)
  rw [u.arg_sub] at he
  rw [rate,rate,← sub_div,← mul_sub,abs_div,abs_mul,u.slopeSign_abs,one_mul,abs_of_pos u.bp]
  apply (div_le_div_of_nonneg_right he u.bp.le).trans
  rw [ρ,V]
  exact le_of_eq (by ring)

theorem phase_lip (hs : |s| ≤ 1.001*turns k) (ht : |t| ≤ 1.001*turns k) :
    |u.phase t-u.phase s| ≤ 1.35*u.ρ * |t-s| := by
  have he := (convex_Icc (𝕜 := ℝ) (-(1.001*turns k)) (1.001*turns k)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (u.phase_deriv r).hasDerivAt.hasDerivWithinAt)
      (fun r hr => (show ‖u.rate r‖ ≤ 1.35*u.ρ by
        rw [Real.norm_eq_abs,abs_of_pos (u.rate_pos (abs_le.mpr hr))]
        exact (u.speed_range (abs_le.mpr hr)).2))
      (abs_le.mp hs) (abs_le.mp ht)
  simpa only [Real.norm_eq_abs] using he

def previous (h : ℝ) := u.orientation * qn k u.x (u.realArg h) u.m
def prevRate (h : ℝ) := u.slopeSign * speed (u.tapeAt h) u.m / B

theorem previous_deriv (h : ℝ) : HasStrictDerivAt u.previous (u.prevRate h) h := by
  have ha : HasStrictDerivAt u.realArg (u.side/B) h := by
    simpa only [realArg,mul_one] using!
      (((hasStrictDerivAt_id (𝕜 := ℝ) h).const_mul u.side).div_const B).const_add u.y
  convert (((Zoom.derivs k u.x (u.realArg h) u.m).1.comp h ha).const_mul u.orientation)
    using 1 <;> try rfl
  rw [prevRate,tapeAt,← u.orient_side]
  ring

theorem prev_small (ht : |t| ≤ 1.001*turns k) : |u.prevRate t| ≤ 0.00023*u.ρ := by
  have hh : u.S * ‖(u.realArg t:ℂ) - (u.y:ℂ)‖ ≤ 0.023 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact u.S_step ht
  have hv := vel_short u.entry hh
  rw [vel_norm] at hv
  rw [prevRate,abs_div,abs_mul,slopeSign_abs,one_mul,abs_of_pos u.bp]
  apply (div_le_div_of_nonneg_right hv u.bp.le).trans
  change 1.008*u.S/B ≤ _
  rw [mul_div_assoc]
  have hp := mul_le_mul_of_nonneg_left (size_min u.hi) (div_pos u.sp u.bp).le
  linarith only [u.S_limit,hp,u.posρ]

theorem vs_previous (ht : |t| ≤ 1.001*turns k) :
    |u.prevRate t| ≤ 0.001 * u.rate t := by
  linarith only [u.prev_small ht,(u.speed_range ht).1,u.posρ]

end Arm

end StandardMapModerateThreshold.Expansion

/-!
## Real boundary values and the signed reciprocal identity
-/

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y t a r : ℝ} {c : ℕ → ℝ} {i j n h : ℕ} {hk : 10000 ≤ K k}

def Facing (c : ℕ → ℝ) (n : ℕ) (r : ℝ) :=
  Match.fall c r (n+1) 2 ∧ Match.fall c r (n+1+1) 2

theorem facing (hk : 10000 ≤ K k) (hw : Wide k c j) (ht : tip c j r) (hn : n < 1498) :
    Facing c (date j n+1) r := by
  rw [Facing,date,Nat.add_assoc j,Nat.add_assoc j,Nat.add_assoc j]
  exact ⟨(Match.backward hk hw ht (by omega) (by omega)).1,
    (Match.backward hk hw ht (by omega) (by omega)).1⟩

theorem lead_real (k x y r : ℝ) (i : ℕ) :
    lead (tapeC k x (y:ℂ)) r i = line (coeff k x y) r i ∧
    prior (tapeC k x (y:ℂ)) r i = lag (coeff k x y) r i := by
  induction i with
  | zero =>
    rw [line_zero,lag_zero,Complex.ofReal_one]
    exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [lead_step,prior_step,ih.1,ih.2,line_succ,lag_succ,
      tapeC_real,Complex.ofReal_sub,Complex.ofReal_mul]
    exact ⟨rfl,rfl⟩

theorem root_eq (k x t : ℝ) (i : ℕ) :
    root k x t i = -line (coeff k x t) 0 i / speed (coeff k x t) i := by
  rw [root,start,← Complex.ofReal_zero,(lead_real _ _ _ _ _).1,
    (vel_real _ _ _ _).1,← Complex.ofReal_neg,← Complex.ofReal_div,Complex.ofReal_re]

theorem line_formula (k x t r : ℝ) (i : ℕ) (h : speed (coeff k x t) i ≠ 0) :
    line (coeff k x t) r i = (r-root k x t i) * speed (coeff k x t) i := by
  rw [root_eq,sub_mul,div_mul_cancel₀ _ h,line,line,speed]
  ring

def deviation (c : ℕ → ℝ) (n : ℕ) (r : ℝ) :=
  -(line c r (n+1) / line c r n) - old c n / speed c n

theorem Facing.nonzero (h : Facing c n r) : line c r n ≠ 0 := by
  intro he
  have ht := h.1
  rw [Match.fall,lag_succ,he,abs_zero,mul_zero,abs_nonpos_iff] at ht
  have hd := Decay.determinant c r (n+1)
  rw [ht,lag_succ,he,mul_zero,mul_zero,sub_zero] at hd
  exact zero_ne_one hd

theorem Facing.identity (h : Facing c n r) (hs : speed c n ≠ 0) :
    (c n + deviation c n r) * (speed c n * line c r n) = 1 := by
  rw [deviation,line_succ]
  have hp := h.nonzero
  field_simp
  linear_combination Decay.determinant c r n

theorem Facing.coarse (h : Facing c n r) (hs : |old c n| ≤ 0.001*|speed c n|)
    (hne : speed c n ≠ 0) :
    |deviation c n r| ≤ 2.001 := by
  have ht := h.1
  rw [Match.fall,lag_succ] at ht
  apply (abs_sub _ _).trans
  rw [abs_neg,abs_div,abs_div]
  linarith only [(div_le_iff₀ (abs_pos.mpr h.nonzero)).mpr ht,(div_le_iff₀ (abs_pos.mpr hne)).mpr hs]

theorem Facing.tight (h : Facing c n r) (hs : |old c n| ≤ 0.001*|speed c n|)
    (hne : speed c n ≠ 0) (ha : 0 < a) (hv : 2+a ≤ |c (n+1)|) :
    |deviation c n r| ≤ 0.001 + 1/a := by
  have he := h.2.bound hv
  rw [lag_succ] at he
  apply (abs_sub _ _).trans
  rw [abs_neg,abs_div,abs_div,add_comm]
  exact add_le_add ((div_le_iff₀ (abs_pos.mpr hne)).mpr hs)
    ((div_le_div_iff₀ (abs_pos.mpr h.nonzero) ha).mpr (by rwa [mul_comm,one_mul]))

end StandardMapModerateThreshold.Expansion
