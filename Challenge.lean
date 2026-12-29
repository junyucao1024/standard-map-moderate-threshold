module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Tactic.Ring

/-!
# Metric entropy of the sine standard map

The torus has period one in both coordinates. The kick is `k sin(2π x)`,
so the angular kick in period-`2π` coordinates would be `2π k`.
We use normalized Lebesgue area and natural logarithms throughout.
-/

@[expose] public section

namespace StandardMapModerateThreshold

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

/-- The unit circle `ℝ/ℤ` of period `1`. -/
abbrev Circle := AddCircle (1 : ℝ)

/-- The unit two-torus `(ℝ/ℤ)²`. -/
abbrev Torus := Circle × Circle

/-- A unit shift in the input adds one full turn to the phase. -/
lemma sine_periodic : Function.Periodic (fun x : ℝ => Real.sin (2 * Real.pi * x)) 1 := by
  intro x
  dsimp only
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring]
  exact Real.sin_add_two_pi _

/-- `sin(2π x)` lifted to `ℝ/ℤ`. -/
noncomputable def sine (x : Circle) : ℝ := sine_periodic.lift x

/-- The sine standard map `f_k(x, y) = (x + y', y') mod 1` with `y' = y + k sin(2π x)`. -/
noncomputable def standardMap (k : ℝ) (z : Torus) : Torus :=
  (z.1 + z.2 + (k * sine z.1 : ℝ), z.2 + (k * sine z.1 : ℝ))

/-- Normalized Lebesgue area measure `m` on `(ℝ/ℤ)²`. -/
noncomputable def area : Measure Torus :=
  (volume : Measure Circle).prod (volume : Measure Circle)

/-- A measurable labelling with `r + 1` labels. Fibres are the cells, which may be empty. -/
def FinitePartition (r : ℕ) := { p : Torus → Fin (r + 1) // Measurable p }

/-- Refinement atom for `n` iterates of `f` under partition `p` and word `w`. -/
def blockAtom {r : ℕ} (f : Torus → Torus) (p : FinitePartition r)
    (n : ℕ) (w : Fin n → Fin (r + 1)) : Set Torus :=
  { z | ∀ i : Fin n, p.val (f^[i.val] z) = w i }

/-- Shannon entropy of the length-`n` word distribution, in nats. Zero masses contribute zero. -/
noncomputable def blockEntropy {r : ℕ} (μ : Measure Torus) (f : Torus → Torus)
    (p : FinitePartition r) (n : ℕ) : ℝ :=
  - ∑ w : Fin n → Fin (r + 1),
    (μ (blockAtom f p n w)).toReal * Real.log (μ (blockAtom f p n w)).toReal

/-- Infimum of entropy per symbol over all positive block lengths. For an invariant
probability measure, subadditivity identifies it with the entropy rate of the partition. -/
noncomputable def partitionEntropy {r : ℕ} (μ : Measure Torus) (f : Torus → Torus)
    (p : FinitePartition r) : ℝ≥0∞ :=
  ⨅ n : ℕ, ENNReal.ofReal (blockEntropy μ f p (n + 1) / (n + 1 : ℝ))

/-- Supremum of entropy rates over all finite measurable partitions. For an invariant
probability measure, this is the Kolmogorov–Sinai entropy with natural logarithms. -/
noncomputable def metricEntropy (μ : Measure Torus) (f : Torus → Torus) : ℝ≥0∞ :=
  ⨆ r : ℕ, ⨆ p : FinitePartition r, partitionEntropy μ f p

/-- `H(k) = h_m(f_k)`: metric entropy of the sine standard map for normalized area `m`. -/
noncomputable def H (k : ℝ) : ℝ≥0∞ :=
  metricEntropy area (standardMap k)

/-- Candidate starting points of a closed positive-entropy ray. -/
def rays : Set ℝ := { b | 0 < b ∧ ∀ k : ℝ, b ≤ k → 0 < H k }

/-- Infimum of positive starting points. This definition makes no assertion at the infimum. -/
noncomputable def k₀ : ℝ := sInf rays

open Real

/-- A quantitative lower bound in nats for the metric entropy of the standard map
with normalized area. The starting point is included. -/
theorem entropy_lower_bound :
    ∀ k : ℝ, 1565 / π ≤ k →
      0 < log (π * k) - 11 / 1250 * log (2 * π * k + 4) ∧
      log (π * k) - 11 / 1250 * log (2 * π * k + 4) ≤ (H k).toReal := by
  sorry

/-- The infimum of the positive-entropy ray starts is at most `1565 / π`. -/
theorem threshold_bound :
    k₀ ≤ 1565 / π := by
  sorry

end StandardMapModerateThreshold
