module

public import StandardMapModerateThreshold.Gauge.Data
public import StandardMapModerateThreshold.Units.Data

/-!
# Uniform exclusions for the paired trials
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Units

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x B : ℝ} {hk : 1550 ≤ K k}

theorem exclusion (hK : K k ≤ 10000) : Beam.Exclusion k := by
  intro B u v w x h hv hx
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact Gauge.unequal u v hK ha hb w x hx
  exact equal u v hK ha ⟨hb,hv.trans_eq ha⟩ w x hx

theorem tests {A : Slope.Deal} (hk : 1550 ≤ K k) (hK : K k ≤ 10000) :
    Slope.Tests A 0.299196 hk := Pilot.Exclusions.tests (Rhythm.Local.exclusions hK
      (Beam.Exclusion.local_test hk (exclusion hK) hK)) hK

end StandardMapModerateThreshold.Units
