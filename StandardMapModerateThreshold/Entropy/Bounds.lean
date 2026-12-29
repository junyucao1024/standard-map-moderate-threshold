module

public import StandardMapModerateThreshold.Entropy.SingleStep

/-!
# From transfer losses to the closed parameter ray

The loss control holds at every positive length. Passing to the limit
and using the one-step Jensen bound yields the stated entropy inequality.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold

open MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

theorem preliminary {k : ℝ} (hK : 3130 ≤ K k) : 1550 ≤ K k :=
  le_trans (by norm_num) hK

theorem kick_pos {k : ℝ} (hk : 1550 ≤ K k) : 0 < k :=
  pos_of_mul_pos_right (show 0 < 2 * Real.pi * k from lt_of_lt_of_le (by norm_num) hk)
    (by positivity)

theorem lowerBound_pos {k : ℝ} (hk : 3130 ≤ K k) : 0 < lowerBound k := by
  have h : 1565 ≤ Real.pi * k := by unfold K at hk; linarith only [hk]
  have hl : 0 < Real.log (Real.pi * k) := Real.log_pos (by linarith)
  have hM : 0 < 2 * Real.pi * k + 4 := by linarith
  have hsq : 2 * Real.pi * k + 4 < (Real.pi * k)^2 := by
    linarith only [h,sq_nonneg (Real.pi * k - 2)]
  have hlog := Real.log_lt_log hM hsq
  rw [Real.log_pow] at hlog
  norm_num at hlog
  unfold lowerBound
  linarith

/-- Arbitrarily long blocks suffice, without a uniform choice of block lengths in `k`. -/
theorem entropy_from_losses {k c : ℝ} (hk : 0 < k)
    (h : ∃ᶠ n in atTop, beta k n ≤ c) :
    Real.log (Real.pi * k) - c * Real.log (M k) ≤ (H k).toReal := by
  have hb : distanceMean k 1 - rate k hk.le ≤ c :=
    le_of_tendsto_of_tendsto_of_frequently (tendsto_beta hk.le) tendsto_const_nhds h
  have hm : 0 < Real.log (M k) := log_growthBase_pos k hk.le
  have he := single_step_lower hk
  rw [H_real hk.le]
  linarith only [he, mul_le_mul_of_nonneg_left hb hm.le]

/-- The moderate-kick loss is scaled by `2000²`. -/
def scaledLoss (k : ℝ) (n : ℕ) : ℝ := 2000^2 * beta k n

/-- All lengths in this predicate are positive. A strict finite bound can become
a non-strict bound at the supremum. -/
def LossControl (k : ℝ) : Prop := ∀ n : ℕ, 0 < n → scaledLoss k n < 35200

theorem bound_of_lossControl {k : ℝ} (hk : 3130 ≤ K k) (h : LossControl k) :
    0 < lowerBound k ∧ lowerBound k ≤ (H k).toReal := by
  refine ⟨lowerBound_pos hk, entropy_from_losses (c := 11/1250) (kick_pos (preliminary hk)) ?_⟩
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hb := h n hn
  unfold scaledLoss at hb
  linarith

theorem entropy_pos_of_bound {k : ℝ} (hp : 0 < lowerBound k)
    (hl : lowerBound k ≤ (H k).toReal) : 0 < H k :=
  ENNReal.toReal_pos_iff.mp (hp.trans_le hl) |>.1

theorem rays_bddBelow : BddBelow rays := by
  exact ⟨0, fun _ hb => hb.1.le⟩

end StandardMapModerateThreshold
