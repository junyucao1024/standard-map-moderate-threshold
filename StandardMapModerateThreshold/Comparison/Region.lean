module

public import StandardMapModerateThreshold.Steer.Projection
public import StandardMapModerateThreshold.Units.Conclusion

/-!
# A comparison using the allowances on one parameter range

Keep the physical peak mass in the rebate and in the charge for the
simultaneous test. The two marginal bounds share the same unweighted total.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Region

open Survey

variable {r k Y Z E P T R : ℝ} {n : ℕ} {A : Slope.Deal}

structure Bound (k Y Z E P : ℝ) : Prop where
  full : 2000^2 * fullMean k ≤ Y
  cut : 2000^2 * cutMean k ≤ Z
  charge : Bridge.charge k + 11.095*Low.mass (chi k) ≤ E
  peaks : Low.mass (chi k) ≤ P

theorem Bound.gap (h : Bound k Y Z E P) :
    2000^2 * gaps k ≤ Z + (E - 11.095*Low.mass (chi k)) := by
  rw [gaps,mul_add]
  exact add_le_add h.cut (le_sub_iff_add_le.mpr h.charge)

theorem Bound.toAllowance (h : Bound k Y Z E P) (hK : 3130 ≤ K k) :
    Allowance k Y Z (Z+E) P :=
  ⟨h.full,h.cut,h.gap.trans (add_le_add le_rfl (sub_le_self _
    (mul_nonneg (by norm_num) (Low.mass_nonneg _)))),h.peaks,extra_le hK⟩

def Short (k C : ℝ) := Trim.shortCharge k + 11.095 * Low.mass (chi k) ≤ C

variable {C : ℝ}

theorem Short.cut (h : Short k C) (hz : 2000^2 * cutMean k ≤ Z) :
    2000^2*Saddle.shortGaps k ≤ Z+(C-11.095*Low.mass (chi k)) := by
  rw [Saddle.shortGaps,mul_add]
  exact add_le_add hz (le_sub_iff_add_le.mpr h)

def cost (A : Slope.Deal) (Y Z E C T R p : ℝ) :=
  let e := E - 11.095*p
  Saddle.expenses A.toWeights Y Z e (Z+(C-11.095*p)) p (1.073/2000^2 * T * R) (A.price*p)

theorem necessary (hK : 3130 ≤ K k) (hu : K k ≤ 10000) (hc : LowCrossing k n)
    (ht : Slope.Tests A r (preliminary hK)) (hr : Slope.Risk A r) (hf : A.limit ≤ A.flat)
    (h : Bound k Y Z E P) (hs : Short k C) (l : Steer.Limits Y Z (Z+E) P T R) :
    35200*A.x ≤ cost A Y Z E C T R (Low.mass (chi k)) := by
  have hk := preliminary hK
  have hp := (kick_pos hk).le
  exact Saddle.necessary_bounds A.toWeights hK hu hp hc h.full h.cut
    (le_sub_iff_add_le.mpr h.charge) (hs.cut h.cut) le_rfl
    (Steer.projected_income hK hu hc (h.toAllowance hK) l)
    (Slope.fee_bound hu hr hf ht hp n)

theorem using_tests (hK : 3130 ≤ K k) (hu : K k ≤ 10000)
    (ht : Slope.Tests A r (preliminary hK)) (hr : Slope.Risk A r) (hf : A.limit ≤ A.flat)
    (h : Bound k Y Z E P) (hs : Short k C) (l : Steer.Limits Y Z (Z+E) P T R)
    (hc : ∀ p ∈ Set.Icc (0 : ℝ) P, cost A Y Z E C T R p < 35200*A.x) : LossControl k := by
  have hk := preliminary hK
  apply control_of_low_comparison (kick_pos hk).le
  intro n hn
  exact (hc _ ⟨Low.mass_nonneg _,h.peaks⟩).not_ge (necessary hK hu hn ht hr hf h hs l)

theorem control (hK : 3130 ≤ K k) (hu : K k ≤ 10000)
    (hr : Slope.Risk A 0.299196) (hf : A.limit ≤ A.flat)
    (h : Bound k Y Z E P) (hs : Short k C) (l : Steer.Limits Y Z (Z+E) P T R)
    (hc : ∀ p ∈ Set.Icc (0 : ℝ) P, cost A Y Z E C T R p < 35200*A.x) : LossControl k :=
  using_tests hK hu (Units.tests (preliminary hK) hu) hr hf h hs l hc

end StandardMapModerateThreshold.Region
