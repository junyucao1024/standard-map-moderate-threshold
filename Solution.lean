module

public import StandardMapModerateThreshold

/-!
# Metric entropy from the angular kick 3130 onwards

These are the two results compared with the independent statement module.
-/

public section

namespace StandardMapModerateThreshold

open Real

/-- A quantitative lower bound in nats for the metric entropy of the standard map
with normalized area. The starting point is included. -/
theorem entropy_lower_bound :
    ∀ k : ℝ, 1565 / π ≤ k →
      0 < log (π * k) - 11 / 1250 * log (2 * π * k + 4) ∧
      log (π * k) - 11 / 1250 * log (2 * π * k + 4) ≤ (H k).toReal := by
  intro k hk
  have h := (div_le_iff₀ pi_pos).mp hk
  have hl : 3130 ≤ K k := by rw [K]; linarith only [h]
  exact bound_of_lossControl hl (loss_control hl)

/-- The infimum of the positive-entropy ray starts is at most `1565 / π`. -/
theorem threshold_bound :
    k₀ ≤ 1565 / π := by
  apply csInf_le rays_bddBelow
  refine ⟨by positivity, fun k hk => ?_⟩
  obtain ⟨hp,hb⟩ := entropy_lower_bound k hk
  exact entropy_pos_of_bound hp hb

end StandardMapModerateThreshold
