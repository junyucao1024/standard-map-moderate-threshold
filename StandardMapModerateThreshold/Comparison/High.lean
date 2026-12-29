module

public import StandardMapModerateThreshold.Comparison.Crossing

/-!
# First crossing on the upper ray

For `K ≥ 10000` we scale the loss by `10⁸`. The estimate at length
300000 and the bounds at a first crossing rule out every violation.
The argument follows entries 8c15304f0c93984e and 892a7c3dd8b21498
in the research note.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.High

open Filter

def x (k : ℝ) (n : ℕ) : ℝ := 10^8 * beta k n

def Crossing (k : ℝ) : ℕ → Prop := FirstCrossing (x k) 300000 400000

/-- Algebraic form of the finite comparison. The observables used to
verify these bounds are separate from the crossing argument. -/
structure Estimates (k : ℝ) (charge failures : ℕ → ℝ) : Prop where
  start : x k 300000 < 400000
  increasing : Monotone charge
  decay : ∃ᶠ n in atTop, charge n ≤ 6200
  simultaneous : ∀ n, Crossing k n →
    failures n ≤ 1.04 / 10^8 * ((x k n + 10000) / 0.32)^2
  comparison : ∀ n, 300000 < n → Crossing k n →
    0.1 * x k n ≤ 13800 + 1.4 * charge n + failures n

theorem charge_le {k : ℝ} {c p : ℕ → ℝ} (h : Estimates k c p) (n : ℕ) :
    c n ≤ 6200 := by
  obtain ⟨m, hm, hmn⟩ := (h.decay.and_eventually (eventually_ge_atTop n)).exists
  exact (h.increasing hmn).trans hm

theorem crossing_impossible {k : ℝ} (hk : 0 ≤ k) {c p : ℕ → ℝ}
    (h : Estimates k c p) {N : ℕ} (hc : Crossing k N) : False := by
  have hlow : 400000 ≤ x k N := hc.2.1
  have hn : 300000 < N := by
    rcases hc.1.eq_or_lt with hh | hh
    · subst N
      linarith [h.start]
    exact hh
  have hn' : (300000 : ℝ) < N := by exact_mod_cast hn
  have hstep : (N : ℝ) * (x k N - 400000) ≤ 2 * 10^8 :=
    first_overshoot (Q := 10^8) hk (by norm_num) (by norm_num : (0 : ℝ) ≤ 400000) hc hn
  have hhi : x k N < 401000 := by nlinarith
  have hquad : (x k N + 10000)^2 ≤ 411000^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hp : p N < 17200 := by
    have hsim := h.simultaneous N hc
    rw [div_pow] at hsim
    norm_num at hsim hquad
    linarith only [hsim, hquad]
  linarith only [hlow, hp, h.comparison N hn hc, charge_le h N]

theorem loss_lt {k : ℝ} (hk : 0 ≤ k) {c p : ℕ → ℝ}
    (h : Estimates k c p) {n : ℕ} (hn : 0 < n) :
    beta k n < 1/250 := by
  by_contra! hbad
  have hhigh : 400000 ≤ 10^8 * beta k n := by linarith
  obtain ⟨N, hc⟩ := first_crossing_exists hk (by norm_num : (0 : ℝ) ≤ 10^8)
    (by decide : 0 < 300000) hn hhigh
  exact crossing_impossible hk h hc

theorem control {k : ℝ} (hk : 10000 ≤ K k) {c p : ℕ → ℝ} (h : Estimates k c p) :
    LossControl k := by
  have hk' := kick_pos (k := k) (by linarith)
  intro n hn
  unfold scaledLoss
  linarith only [loss_lt hk'.le h hn]

end StandardMapModerateThreshold.High
