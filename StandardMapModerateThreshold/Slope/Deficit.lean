module

public import StandardMapModerateThreshold.Slope.Diagonal
public import StandardMapModerateThreshold.Slope.Debit

/-!
# Clipped terminal charge and the norm deficit
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Slope

open Real MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {d : ℤ → ℤ → ℝ} {w z : ℤ → ℝ}
variable {i n : ℕ} {a s r L : ℤ}

open Motion Glide
open Decay (Final)

variable {c w : ℕ → ℝ} {L r : ℝ}

open Finset
def endpoint {E W : ℝ} (h : Walls L c w) (he : 0 < E) (hf : Final c r n E) (hu : E ≤ 1)
    {e : ℕ → ℝ} (hn : ∀ i, 0 ≤ e i) (hc : ∑ i ∈ range (n-2340), (track h).quota i * e i ≤ 0.0251*((n-2340:ℕ):ℝ)+W) :
    EndPoint (track h) (-log E/L) n e W where
  S := acc (tariff L c) n + 1.1
  d := due L c r
  height := final_height h he hf
  nonneg := by
    have hv : 0 ≤ -log E/L := div_nonneg (neg_nonneg.mpr (log_nonpos he.le hu)) h.pos.le
    have hd := sum_nonneg (s:=range n) fun i _ => due_nn h.toBase c r i
    linarith only [hd,hv,due_sum h.toBase he hf]
  pos := fun _ _ => due_nn h.toBase _ _ _
  total := by linarith only [due_sum h.toBase he hf]
  early := hn
  counted := hc

/-- The penalty only needs a single clipped logarithm. -/
theorem incoming {z : ℂ} (h : 2*|z.im| ≤ |z.re|) :
    ‖z‖ ≤ 1.12*|z.re| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,mul_pow,sq_abs]
  have ht := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,sq_abs,sq_abs] at ht
  nlinarith only [ht,sq_nonneg z.re]

end StandardMapModerateThreshold.Slope
