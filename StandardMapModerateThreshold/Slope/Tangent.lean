module

public import StandardMapModerateThreshold.Steer.Physical
public import StandardMapModerateThreshold.Zoom.Phase
public import StandardMapModerateThreshold.Slope.Grid

/-!
# Logarithmic tracks with a sixth of the growth base as floor
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Slope

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x : ℝ} {w y z f u : ℤ → ℝ}
variable {i n : ℕ} {a b r L : ℤ}

open Motion Glide
open Steer (base_exp base_rule)
open Decay (scale tau scale_pos scale_up Final left right cost_split coeff_left coeff_right)

variable {c w : ℕ → ℝ} {L r : ℝ}

theorem _root_.StandardMapModerateThreshold.Glide.Base.iff (h : Base L) {x y : ℝ} :
    pw L x ≤ pw L y ↔ x ≤ y :=
  exp_le_exp.trans (mul_le_mul_iff_right₀ h.pos)

def clipped (L : ℝ) (c : ℕ → ℝ) (i : ℕ) := log (max (exp L/6) (|c i|+2)) / L

structure Walls (L : ℝ) (c w : ℕ → ℝ) : Prop extends Base L where
  lo : ∀ i, 0.756 ≤ w i
  hi : ∀ i, w i ≤ 1
  ctrl : ∀ i, |c i| + 1 ≤ pw L (w i)

theorem exp_div (h : Base L) {a : ℝ} (ha : 0 < a) :
    pw L (log a/L) = a := by
  rw [pw,mul_div_cancel₀ _ h.pos.ne',exp_log ha]

theorem pw_tau (h : Base L) (c : ℕ → ℝ) (i : ℕ) :
    pw L (tau L c i) = scale c i :=
  exp_div h (scale_pos _ _)

def track (h : Walls L c w) : Track where
  f := tau L c
  B := acc w
  start := by simp [tau,scale]
  zero := acc_zero _
  up i := by
    rw [acc_succ,add_sub_cancel_left,sub_le_iff_le_add,h.iff.symm,
      pw_add,pw_tau h.toBase,pw_tau h.toBase]
    exact (scale_up _ _).trans (mul_le_mul_of_nonneg_right (h.ctrl _) (scale_pos _ _).le)
  lo i := by rw [acc_succ,add_sub_cancel_left]; exact h.lo i
  hi i := by rw [acc_succ,add_sub_cancel_left]; exact h.hi i

theorem log_two (h : Base L) : log 2 / L ≤ 0.095 := by
  rw [div_le_iff₀ h.pos]
  linarith only [log_two_lt_d9,h.log]

theorem final_height {E : ℝ} (h : Walls L c w) (he : 0 < E)
    (hf : Final c r n E) : -log E/L - 0.095 ≤ (track h).f n := by
  have ht := log_le_log zero_lt_one hf.product
  rw [log_one,log_mul (scale_pos _ _).ne' (by positivity),log_mul (by norm_num) he.ne'] at ht
  change _ ≤ log _/L
  rw [← div_le_div_iff_of_pos_right h.pos] at ht
  simp only [add_div,zero_div] at ht
  rw [neg_div]
  linarith only [ht,log_two h.toBase]

theorem pw_clipped (h : Base L) (c : ℕ → ℝ) (i : ℕ) :
    pw L (clipped L c i) = max (exp L/6) (|c i|+2) := by
  exact exp_div h (by positivity)

theorem orbit_cost (hk : 1550 ≤ K k) (u : Torus) (i : ℕ) :
    clipped (base k) (tape k u) i = rowWeight 6 k u i := by
  rw [clipped,base_exp hk]; rfl

theorem orbit_rows (hk : 1550 ≤ K k) (u : Torus) :
    Walls (base k) (tape k u) (clipped (base k) (tape k u)) := by
  have hw := rows_bound hk u
  refine ⟨base_rule hk,?_,?_,?_⟩
  · intro i; rw [orbit_cost hk]; exact hw.floor _
  · intro i; rw [orbit_cost hk]; exact hw.ceiling _
  intro i
  rw [pw_clipped (base_rule hk)]
  exact le_max_of_le_right (by linarith only)

def orbitTrack (hk : 1550 ≤ K k) (z : Torus) := track (orbit_rows hk z)

theorem split_weight (hk : 1550 ≤ K k) (z : Torus) (a b : ℕ) :
    rowSum (rowWeight 6 k) (a+1) (b+1) z =
    (orbitTrack hk (left z)).B a + (orbitTrack hk (right k z)).B b := by
  rw [rowSum,cost_split]
  unfold orbitTrack track
  simp only [acc,orbit_cost hk,rowWeight,coeff_left,coeff_right]

end StandardMapModerateThreshold.Slope
