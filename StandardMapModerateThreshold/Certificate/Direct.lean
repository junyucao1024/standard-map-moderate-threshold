module

public import StandardMapModerateThreshold.Certificate.Sectors

/-!
# Direct integrals and the opposite equal-sign chart

The two positive first coordinates cost the positive part of the
parabola, up to a uniform Taylor remainder. The two negative first
coordinates at the reflected center cost at most the negative part.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Cert

open Set Real MeasureTheory

variable {d : ℝ} {S N : Set (ℝ × ℝ)}

/-- The negative-neighbor sector is expressed with positive moduli
at the reflected center. The phase upper bound has already been used. -/
structure Negative (d : ℝ) (S : Set (ℝ × ℝ)) : Prop where
  measurable : MeasurableSet S
  x : ∀ p ∈ S, p.1 ∈ Icc (0:ℝ) 2
  y : ∀ p ∈ S, 0 ≤ p.2 ∧ 2*p.2 ≤ p.1^2/2-d

theorem Negative.area {b : ℝ} (h : Negative d N) (hb : 0 ≤ b) (hu : b ≤ 2) (hd : b ≤ d) :
    volume.real N ≤ 2/3-b+2*b*√(2*b)/6 := by
  rw [← minus_integral hb hu]
  apply area_by_height h.measurable (by norm_num) _ (continuous_minus b).continuousOn
    (fun _ _ => div_nonneg (le_max_right _ _) (by norm_num)) h.x
  intro p hp
  refine ⟨(h.y p hp).1,?_⟩
  unfold minus
  linarith only [(h.y p hp).2,hd,le_max_left (p.1^2/2-b) 0]

end StandardMapModerateThreshold.Cert
