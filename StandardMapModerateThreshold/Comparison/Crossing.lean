module

public import StandardMapModerateThreshold.Entropy.Bounds

/-!
# The first crossing of a scaled mean loss

The subadditive distances control loss at multiples of any fixed length.
The triangle inequality in the *reverse* direction controls the overshoot
on adjoining a single row. Neither estimate uses a sampling argument.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold

open MeasureTheory Set Filter OAI.StandardMapEntropy

theorem beta_mul {k : ℝ} (hk : 0 ≤ k) {n a : ℕ} (hn : 0 < n) (ha : 0 < a) :
    beta k n ≤ beta k (a * n) := by
  rw [beta_eq hk hn, beta_eq hk (Nat.mul_pos ha hn)]
  apply sub_le_sub_left
  have h := (distanceMean_subadditive hk).apply_mul_add_le a n 0
  rw [Nat.add_zero, distanceMean_zero, add_zero] at h
  rw [Nat.cast_mul]
  calc
    _ ≤ (a * distanceMean k n) / (a * (n : ℝ)) :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = _ := mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr ha.ne')

theorem distanceMean_backstep {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    distanceMean k n ≤ distanceMean k (n+1) + distanceMean k 1 := by
  have h := integral_mono (integrable_productDistance k hk 0 n)
    ((integrable_productDistance k hk 0 ((n+1 : ℕ) : ℤ)).add
      (integrable_productDistance k hk n ((n : ℤ) + 1)))
    (fun z => by
      simp only [Pi.add_apply, Nat.cast_succ]
      rw [productDistance_symm k z n ((n : ℤ) + 1)]
      exact productDistance_triangle k hk z 0 ((n : ℤ) + 1) n)
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_productDistance k hk _ _)
    (integrable_productDistance k hk _ _), stepMean_shift] at h
  exact h

theorem beta_mul_length {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    (n : ℝ) * beta k n = n * distanceMean k 1 - distanceMean k n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rw [beta_eq hk hn, mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- The increase of total loss from the next row is at most twice its mean norm
in logarithmic units. In particular, it is at most two. -/
theorem beta_increment {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    ((n : ℝ) + 1) * beta k (n + 1) ≤ (n : ℝ) * beta k n + 2 := by
  rw [← Nat.cast_succ, beta_mul_length hk, beta_mul_length hk, Nat.cast_succ]
  have h := (distanceMean_bounds hk 1).2
  rw [Nat.cast_one] at h
  linarith [distanceMean_backstep hk n]

/-- Crossing after the specified starting length. Earlier indices may be below
the starting length, where a separate upper bound is available. -/
def FirstCrossing (x : ℕ → ℝ) (start : ℕ) (level : ℝ) (N : ℕ) : Prop :=
  start ≤ N ∧ level ≤ x N ∧ ∀ j, start ≤ j → j < N → x j < level

theorem first_crossing_exists {k Q level : ℝ} (hk : 0 ≤ k) (hQ : 0 ≤ Q)
    {start n : ℕ} (hs : 0 < start) (hn : 0 < n) (h : level ≤ Q * beta k n) :
    ∃ N, FirstCrossing (fun i => Q * beta k i) start level N := by
  classical
  have hbad : ∃ j, start ≤ j ∧ level ≤ Q * beta k j :=
    ⟨start*n, Nat.le_mul_of_pos_right _ hn,
      h.trans (mul_le_mul_of_nonneg_left (beta_mul hk hn hs) hQ)⟩
  exact ⟨Nat.find hbad, (Nat.find_spec hbad).1, (Nat.find_spec hbad).2,
    fun j hj hj' => lt_of_not_ge fun hge => Nat.find_min hbad hj' ⟨hj, hge⟩⟩

theorem first_overshoot {k Q level : ℝ} {start N : ℕ} (hk : 0 ≤ k)
    (hQ : 0 ≤ Q) (hlevel : 0 ≤ level)
    (hc : FirstCrossing (fun i => Q * beta k i) start level N)
    (hN : start < N) :
    (N : ℝ) * (Q * beta k N - level) ≤ 2 * Q := by
  cases N with
  | zero => omega
  | succ n =>
    have hprev : Q * beta k n < level := hc.2.2 n (by omega) (by omega)
    have hi := mul_le_mul_of_nonneg_left (beta_increment hk n) hQ
    rw [Nat.cast_succ]
    linarith only [hi, mul_le_mul_of_nonneg_left hprev.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
      hlevel]

/-- A first crossing of the prescribed bound at or after the initial length. -/
def LowCrossing (k : ℝ) : ℕ → Prop := FirstCrossing (scaledLoss k) 60000 35200

theorem control_of_low_comparison {k : ℝ} (hk : 0 ≤ k)
    (hexclude : ∀ N, LowCrossing k N → False) : LossControl k := by
  intro n hn
  by_contra! h
  obtain ⟨N, hc⟩ := first_crossing_exists (Q := 2000^2) hk (by norm_num)
    (show 0 < 60000 by decide) hn h
  exact hexclude N hc

end StandardMapModerateThreshold
