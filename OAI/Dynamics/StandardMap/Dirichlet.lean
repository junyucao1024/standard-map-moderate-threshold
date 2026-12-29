/-
Adapted from OpenAI, openai/math (Apache-2.0).
Modified for Lean modules and the reduced import graph. See NOTICE.
-/
module

public import OAI.Dynamics.StandardMap.StandardMap

@[expose] public section

namespace OAI

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace StandardMapEntropy

noncomputable def growthBase (k : ℝ) : ℝ := 2 * Real.pi * k + 4
lemma growthBase_ge_four (k : ℝ) (hk : 0 ≤ k) : 4 ≤ growthBase k := by
  have h : 0 ≤ 2 * Real.pi * k := mul_nonneg (by positivity) hk
  unfold growthBase
  linarith

lemma potential_bound (k x : ℝ) (hk : 0 ≤ k) : |potential k x| + 1 ≤ growthBase k := by
  have hK : 0 ≤ 2 * Real.pi * k := by positivity
  have hc := Real.abs_cos_le_one (2 * Real.pi * x)
  calc
    |potential k x| + 1 ≤ (2 + (2 * Real.pi * k) * |Real.cos (2 * Real.pi * x)|) + 1 := by
      unfold potential
      have h := abs_add_le (2 : ℝ) (2 * Real.pi * k * Real.cos (2 * Real.pi * x))
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_pos Real.pi_pos, abs_of_nonneg hk] at h
      linarith only [h]
    _ ≤ growthBase k := by
      have h := mul_le_mul_of_nonneg_left hc hK
      unfold growthBase
      linarith

lemma potential_lipschitz (k x y : ℝ) (hk : 0 ≤ k) :
    |potential k y - potential k x| ≤ (2 * Real.pi * growthBase k) * |y - x| := by
  have hK : 0 ≤ 2 * Real.pi * k := by positivity
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  have hid : potential k y - potential k x =
      (2 * Real.pi * k) * (Real.cos (2 * Real.pi * y) - Real.cos (2 * Real.pi * x)) := by
    unfold potential
    ring
  rw [hid, abs_mul, abs_of_nonneg hK]
  have hdiff : |2 * Real.pi * y - 2 * Real.pi * x| = (2 * Real.pi) * |y - x| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hπ]
  calc
    (2 * Real.pi * k) * |Real.cos (2 * Real.pi * y) - Real.cos (2 * Real.pi * x)| ≤
        (2 * Real.pi * k) * ((2 * Real.pi) * |y - x|) := by
      apply mul_le_mul_of_nonneg_left _ hK
      rw [← hdiff]
      exact Real.abs_cos_sub_cos_le _ _
    _ ≤ (2 * Real.pi * growthBase k) * |y - x| := by
      have h : 2 * Real.pi * k ≤ growthBase k := by unfold growthBase; linarith
      have h' := mul_le_mul_of_nonneg_right h (mul_nonneg hπ (abs_nonneg (y - x)))
      nlinarith only [h']

lemma abs_sub_left_of_mem_uIcc (x y z : ℝ) (hz : z ∈ uIcc x y) : |z - x| ≤ |y - x| := by
  rcases le_total x y with hxy | hyx
  · rw [uIcc_of_le hxy] at hz
    rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith [hz.2]
  · rw [uIcc_of_ge hyx] at hz
    rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos (sub_nonpos.mpr hyx)]
    linarith [hz.1]

noncomputable def phiSecond (k x : ℝ) : ℝ := -(2 * Real.pi) ^ 2 * k * Real.sin (2 * Real.pi * x)

lemma hasDerivAt_potential (k x : ℝ) : HasDerivAt (potential k) (phiSecond k x) x := by
  have h := (hasDerivAt_const x (2 : ℝ)).add
    ((((hasDerivAt_id x).const_mul (2 * Real.pi)).cos).const_mul (2 * Real.pi * k))
  convert! h using 1
  simp only [id_eq]
  unfold phiSecond
  ring

noncomputable def phiThird (k x : ℝ) : ℝ := -(2 * Real.pi) ^ 3 * k * Real.cos (2 * Real.pi * x)
lemma hasDerivAt_phiSecond (k x : ℝ) : HasDerivAt (phiSecond k) (phiThird k x) x := by
  have h := ((((hasDerivAt_id x).const_mul (2 * Real.pi)).sin).const_mul (-(2 * Real.pi) ^ 2 * k))
  convert! h using 1
  simp only [id_eq, phiThird]
  ring


end StandardMapEntropy

end OAI
