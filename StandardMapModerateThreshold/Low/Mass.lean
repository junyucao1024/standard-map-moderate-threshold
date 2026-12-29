module

public import StandardMapModerateThreshold.Fields.Cost
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Area in units of one part in four million -/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Low

open MeasureTheory Set OAI.StandardMapEntropy

def mass (E : Set Torus) := 2000^2 * OAI.StandardMapEntropy.area.real E

theorem mass_nonneg (E : Set Torus) : 0 ≤ mass E :=
  mul_nonneg (by positivity) measureReal_nonneg

theorem mass_mono {E F : Set Torus} (h : E ⊆ F) : mass E ≤ mass F :=
  mul_le_mul_of_nonneg_left (measureReal_mono h) (by positivity)

end StandardMapModerateThreshold.Low
