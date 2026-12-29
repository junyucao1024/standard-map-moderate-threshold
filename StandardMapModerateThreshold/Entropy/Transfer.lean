module

public import StandardMapModerateThreshold.Statement
public import OAI.Dynamics.StandardMap.Entropy.FiniteBinCoding

/-!
# Entropy from companion transfer products

In companion coordinates, write `d(i,j)` for the logarithm of the Euclidean
operator norm of the transfer from date `i` to date `j`, in base `M = K + 4`.
The entropy identity for the sine family comes from the imported OAI
development (see also entry db0126acf32e93e1 of the research note).
To compute the loss, we subtract the mean per iterate of a block from
the one-step mean in the same coordinates and the same base.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold

open MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped ENNReal Topology BigOperators

/-- The kick expressed in angular coordinates of period `2π`. -/
def K (k : ℝ) : ℝ := 2 * Real.pi * k

/-- The growth base, with the normalization used in the estimates. -/
abbrev M (k : ℝ) : ℝ := growthBase k

theorem M_eq (k : ℝ) : M k = K k + 4 := rfl

theorem H_eq (k : ℝ) :
    H k = OAI.StandardMapEntropy.metricEntropy OAI.StandardMapEntropy.area
      (OAI.StandardMapEntropy.standardMap k) := rfl

/-- The integrated distance across the half-open segment `[0,n)`. -/
def distanceMean (k : ℝ) (n : ℕ) : ℝ :=
  ∫ z, productDistance k z 0 n ∂OAI.StandardMapEntropy.area

/-- Loss of expansion relative to the sum of the single steps along the orbit. -/
def loss (k : ℝ) (n : ℕ) (z : Torus) : ℝ :=
  (∑ i ∈ Finset.range n, productDistance k z i ((i : ℤ) + 1)) - productDistance k z 0 n

/-- Mean loss per iterate. Only strictly positive lengths enter the supremum. -/
def beta (k : ℝ) (n : ℕ) : ℝ :=
  (∫ z, loss k n z ∂OAI.StandardMapEntropy.area) / n

theorem distanceMean_bounds {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    0 ≤ distanceMean k n ∧ distanceMean k n ≤ n :=
  integral_productDistance_bounds k hk n

@[simp] theorem distanceMean_zero (k : ℝ) : distanceMean k 0 = 0 := by
  simp [distanceMean]

theorem stepMean_shift (k : ℝ) (i : ℤ) :
    (∫ z, productDistance k z i (i + 1) ∂OAI.StandardMapEntropy.area) =
      distanceMean k 1 := by
  simpa only [distanceMean, Nat.cast_one, zero_add, add_zero, add_comm] using
    integral_distance_shift k 0 1 i

theorem loss_integrable {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    Integrable (loss k n) OAI.StandardMapEntropy.area := by
  unfold loss
  exact (integrable_finsetSum (Finset.range n) fun i _ => integrable_productDistance k hk i (i + 1)).sub
    (integrable_productDistance k hk 0 n)

theorem integrated_loss {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    (∫ z, loss k n z ∂OAI.StandardMapEntropy.area) =
      n * distanceMean k 1 - distanceMean k n := by
  have hi (i : ℕ) (_ : i ∈ Finset.range n) :=
    integrable_productDistance k hk i ((i : ℤ) + 1)
  unfold loss
  rw [integral_sub (integrable_finsetSum _ hi) (integrable_productDistance k hk 0 n),
    integral_finsetSum _ hi]
  simp only [stepMean_shift, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rfl

theorem beta_eq {k : ℝ} (hk : 0 ≤ k) {n : ℕ} (hn : 0 < n) :
    beta k n = distanceMean k 1 - distanceMean k n / n := by
  rw [beta, integrated_loss hk, sub_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

@[simp] theorem beta_zero (k : ℝ) : beta k 0 = 0 := by simp [beta]

theorem distanceMean_subadditive {k : ℝ} (hk : 0 ≤ k) :
    Subadditive (distanceMean k) := by
  intro m n
  have h := meanLoss_superadditive k hk m n
  change (m : ℝ) - distanceMean k m + ((n : ℝ) - distanceMean k n) ≤
    ((m + n : ℕ) : ℝ) - distanceMean k (m+n) at h
  rw [Nat.cast_add] at h
  linarith

theorem loss_nonneg {k : ℝ} (hk : 0 ≤ k) (n : ℕ) (z : Torus) :
    0 ≤ loss k n z := by
  unfold loss
  apply sub_nonneg.mpr
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    exact (productDistance_triangle k hk z 0 n ((n : ℤ) + 1)).trans
      (add_le_add_left ih _)

theorem beta_bounds {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    0 ≤ beta k n ∧ beta k n ≤ distanceMean k 1 := by
  refine ⟨div_nonneg (integral_nonneg (loss_nonneg hk n)) (Nat.cast_nonneg n), ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [beta_zero]
    exact (distanceMean_bounds hk 1).1
  rw [beta_eq hk hn]
  exact sub_le_self _ (div_nonneg (distanceMean_bounds hk n).1 (Nat.cast_nonneg n))

/-- The stationary coordinate change is involutive and has Jacobian of absolute value one. -/
theorem integral_coordinates (g : Torus → ℝ) :
    (∫ z, g (recurrenceCoordinates z) ∂OAI.StandardMapEntropy.area) =
      ∫ z, g z ∂OAI.StandardMapEntropy.area := by
  let e : Torus ≃ᵐ Torus :=
    { toFun := recurrenceCoordinates
      invFun := recurrenceCoordinates
      left_inv := recurrenceCoordinates_involutive
      right_inv := recurrenceCoordinates_involutive
      measurable_toFun := measurable_recurrenceCoordinates
      measurable_invFun := measurable_recurrenceCoordinates }
  exact measurePreserving_recurrenceCoordinates.integral_comp e.measurableEmbedding g

/-- The limiting mean growth in base `M`. -/
def rate (k : ℝ) (hk : 0 ≤ k) : ℝ :=
  ∫ z, (transferCocycle k hk).lowerRate z ∂OAI.StandardMapEntropy.area

theorem H_real {k : ℝ} (hk : 0 ≤ k) :
    (H k).toReal = Real.log (M k) * rate k hk := by
  rw [H_eq, metricEntropy_eq_integral_standardLyapunov k hk,
    ENNReal.toReal_ofReal (integral_nonneg (standardLyapunov_nonneg k hk))]
  unfold standardLyapunov
  rw [integral_coordinates]
  exact integral_const_mul _ _

theorem tendsto_distanceMean {k : ℝ} (hk : 0 ≤ k) :
    Tendsto (fun n : ℕ => distanceMean k n / n) atTop (𝓝 (rate k hk)) := by
  refine ((transferCocycle k hk).tendsto_integral_average
    (measurePreserving_torusStep k)).congr fun n => ?_
  exact integral_div (n : ℝ) _

theorem tendsto_beta {k : ℝ} (hk : 0 ≤ k) :
    Tendsto (beta k) atTop (𝓝 (distanceMean k 1 - rate k hk)) := by
  refine (tendsto_const_nhds.sub (tendsto_distanceMean hk)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (beta_eq hk hn).symm

end StandardMapModerateThreshold
