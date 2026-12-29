module

public import StandardMapModerateThreshold.Comparison.Upper
public import StandardMapModerateThreshold.Comparable.Gap

/-!
# Loss control on the closed ray

The moderate and large angular kick estimates meet at K = 10000.
-/

public section

namespace StandardMapModerateThreshold

theorem loss_control {k : ℝ} (hk : 3130 ≤ K k) : LossControl k := by
  rcases le_total (K k) 10000 with hu | hl
  · exact Region.upper_control hk hu
  exact Expansion.loss hl (Comparable.uniform k)

end StandardMapModerateThreshold
