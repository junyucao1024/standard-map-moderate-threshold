module

public import StandardMapModerateThreshold.Outer.Together
public import StandardMapModerateThreshold.Comparison.High
public import StandardMapModerateThreshold.Determinant.Average
public import StandardMapModerateThreshold.Determinant.Short

/-!
# Two initial lengths for the first-crossing arguments

There are no detuning, parity or non-resonance hypotheses. The two
normalizations below are useful for the two first-crossing arguments.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold

open Set Charts Large MeasureTheory

variable {k : ℝ}

theorem scale_upper (hK : 3130 ≤ K k) : scale k ≤ 0.625 * K k := by
  rw [scale,ite_eq_right (by linarith only [hK])]
  exact max_le ((min_le_right _ _).trans (by linarith only [hK]))
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))

theorem scale_floor (hK : 3130 ≤ K k) : 1956.25 ≤ scale k := by
  rw [scale,ite_eq_right (by linarith only [hK])]
  apply le_trans _ (le_max_right ..)
  have ht : 3130 ≤ min (K k) 10000 := le_min hK (by norm_num)
  linarith only [ht]

theorem radius_five (hK : 3130 ≤ K k) :
    amount (scale k * K k) (R5 k) ≤ 0.4491 := by
  have hk := preliminary hK
  have h₀ : 0 ≤ K k := by linarith only [hK]
  have hc := mul_nonneg (scale_pos hk).le h₀
  have hs : scale k * K k ≤ 0.625 * K k ^ 2 := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (scale_upper hK) h₀
  by_cases hj : Near k
  · exact (Low.near_split hk hj hc zero_le_one (by norm_num) (by rw [one_mul]) hs).trans
      (by norm_num)
  exact (Outer.split hk hj hc zero_le_one (by norm_num) (by rw [one_mul]) hs).trans
    (by norm_num)

theorem Low.radius_mass (hK : 3130 ≤ K k) : mass (R5 k) ≤ 0.294 := by
  have hk := preliminary hK
  have hs := scale_floor hK
  have hb : 2000^2 ≤ (0.654 : ℝ) * (scale k * K k) :=
    le_trans (by norm_num : (2000:ℝ)^2 ≤ 0.654 * (1956.25*3130))
      (mul_le_mul_of_nonneg_left (mul_le_mul hs hK (by norm_num) (scale_pos hk).le)
        (by norm_num))
  unfold mass
  refine (mul_le_mul_of_nonneg_right hb measureReal_nonneg).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (radius_five hK)
    (by norm_num : (0:ℝ) ≤ 0.654)).trans (by norm_num)

theorem Low.peak_mass (hK : 3130 ≤ K k) : mass (chi k) ≤ 0.294 :=
  (mass_mono (chi_subset_R5 (kick_pos (preliminary hK)).le)).trans (radius_mass hK)

theorem Low.start (hK : 3130 ≤ K k) : scaledLoss k 60000 < 35200 := by
  have hk := preliminary hK
  have ht := Det.short_test hk (by decide : 0 < 60000) (by decide) (Set.Subset.rfl (s := chi k))
  have h := Short.bound (P := chi k) hk (by norm_num : (0:ℝ) ≤ 2000^2)
    (by decide : Even 60000) (by decide) (Det.fee_integrable hk) (peak_measurable _ _ _ _) ht
  have hb : 4 / (K k * 7) ≤ 4 / (3130 * 7) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hK])
  have hm := peak_mass hK
  unfold mass at hm
  unfold scaledLoss
  norm_num at h
  linarith only [h,hb,hm,Det.fee_low hk]

theorem High.five_mass_tight (hk : 10000 ≤ K k) :
    10^8 * OAI.StandardMapEntropy.area.real (R5 k) ≤ 0.751 := by
  have h0 : 1550 ≤ K k := by linarith only [hk]
  have h1 : (10:ℝ)^8 ≤ 1.6 * (scale k * K k) := by
    rw [scale_at_10000 hk]
    linarith only [hk]
  have h2 : (10:ℝ)^8 ≤ 1 * (K k)^2 := by
    rw [one_mul]
    exact (by norm_num : (10:ℝ)^8 ≤ 10000^2).trans (pow_le_pow_left₀ (by norm_num) hk 2)
  by_cases hj : Near k
  · exact (Low.near_split h0 hj (by positivity) (by norm_num) zero_le_one h1 h2).trans (by norm_num)
  exact (Outer.split h0 hj (by positivity) (by norm_num) zero_le_one h1 h2).trans (by norm_num)

theorem High.five_mass (hk : 10000 ≤ K k) :
    10^8 * OAI.StandardMapEntropy.area.real (R5 k) ≤ 1.93 :=
  (five_mass_tight hk).trans (by norm_num)

theorem High.peak_mass (hk : 10000 ≤ K k) :
    10^8 * OAI.StandardMapEntropy.area.real (chi k) ≤ 0.751 := by
  have h0 : 1550 ≤ K k := by linarith only [hk]
  exact (amount_mono (by norm_num : (0:ℝ) ≤ 10^8) (chi_subset_R5 (kick_pos h0).le)).trans
    (five_mass_tight hk)

theorem High.ray_start (hk : 10000 ≤ K k) :
    x k 300000 < 300000 := by
  have h0 : 1550 ≤ K k := by linarith only [hk]
  have ht := Det.short_test h0 (by decide : 0 < 300000) (by decide) (Set.Subset.rfl (s := chi k))
  have h := Short.bound (P := chi k) h0 (by norm_num : (0:ℝ) ≤ 10^8)
    (by decide : Even 300000) (by decide) (Det.fee_integrable h0) (peak_measurable _ _ _ _) ht
  have hb : 4 / (K k * 7) ≤ 4 / (10000 * 7) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hk])
  unfold High.x
  norm_num at h
  linarith only [h,hb,peak_mass hk,Det.fee_high hk]

end StandardMapModerateThreshold
