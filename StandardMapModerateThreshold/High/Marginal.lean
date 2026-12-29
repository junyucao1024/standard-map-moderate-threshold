module

public import StandardMapModerateThreshold.High.Joint
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Simultaneous failures from marginal bounds
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long

variable {f g p : ℕ → ℝ} {N : ℕ} {r : ℝ}

theorem reverse_sum (hf : Monotone f) (N : ℕ) :
    ∑ i ∈ range N, f i ≤ ∑ i ∈ range N, f (N-i) := by
  rw [← sum_range_reflect f N]
  exact sum_le_sum fun i _ => hf (by omega)

theorem opposite (hf : Monotone f) (hg : Monotone g) (hg' : ∀ i, 0 ≤ g i)
    (hv : ∀ i, i < N → p i ≤ 1.04 * f i * g (N-i)) :
    N*(∑ i ∈ range N, p i) ≤ 1.04*(∑ i ∈ range N, f (N-i))*(∑ i ∈ range N, g (N-i)) := by
  have ha : Antitone (fun i => g (N-i)) := fun _ _ h => hg (Nat.sub_le_sub_left h _)
  have hb := ((hf.antivary ha).antivaryOn (range N)).card_mul_sum_le_sum_mul_sum
  rw [card_range] at hb
  have hc : (∑ i ∈ range N, p i) ≤ 1.04 * ∑ i ∈ range N, f i * g (N-i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← mul_assoc]
    exact hv i (mem_range.mp hi)
  apply (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg N)).trans
  rw [mul_left_comm, mul_assoc (1.04:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_right (reverse_sum hf _) (sum_nonneg fun _ _ => hg' _)))
    (by norm_num)

private theorem square_bound {a b c n r : ℝ} (hn : 0 < n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : 10^8*a ≤ n*r) (h₂ : 10^8*b ≤ n*r) (h₃ : n*c ≤ 1.04*a*b) :
    10^8 / n * c ≤ 1.04 / 10^8 * r^2 := by
  have hp := mul_le_mul h₁ h₂ (by positivity) ((by positivity : 0 ≤ 10^8*a).trans h₁)
  apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  rw [show n^2*(10^8/n*c) = 10^8*(n*c) by field_simp]
  linarith only [hp,h₃]

theorem square (hn : 0 < N) (hf : Monotone f) (hg : Monotone g)
    (hf' : ∀ i, 0 ≤ f i) (hg' : ∀ i, 0 ≤ g i)
    (hv : ∀ i, i < N → p i ≤ 1.04 * f i * g (N-i))
    (h₁ : 10^8 * (∑ i ∈ range N, f (N-i)) ≤ N*r)
    (h₂ : 10^8 * (∑ i ∈ range N, g (N-i)) ≤ N*r) :
    10^8/N * (∑ i ∈ range N, p i) ≤ 1.04 / 10^8 * r^2 :=
  square_bound (Nat.cast_pos.mpr hn) (sum_nonneg fun _ _ => hf' _)
    (sum_nonneg fun _ _ => hg' _) h₁ h₂ (opposite hf hg hg' hv)

theorem Sample.simultaneous_le {k c : ℝ} {y z p e : Torus → ℤ → ℝ} {m : Rates}
    (hk : 0 ≤ k) (h : Sample k (productDistance k) (rowWeight 5 k) y z p e m)
    (hc : m.adequate c) (hm : Coupling k) (hn : 300000 < N) :
    simultaneous k N ≤ 1.04 / 10^8 * ((x k N + c) / 0.32)^2 :=
  square (p := fun i => OAI.StandardMapEntropy.area.real (doubleFailure k N i))
    (by omega) (freq_mono _ _) (freq_mono _ _) (fun _ => MeasureTheory.measureReal_nonneg)
    (fun _ => MeasureTheory.measureReal_nonneg) (fun _ hi => hm.at_date hk hi.le)
    (h.reverse.marginal (stationary_rev hk) hc hn) (h.marginal (stationary hk) hc hn)

theorem Rates.pays {m : Rates} (h₁ : 10^8*m.y ≤ 450) (h₂ : 10^8*m.z ≤ 435)
    (h₃ : 10^8*m.p ≤ 0.751) (h₄ : 10^8*m.e ≤ 318) : m.adequate 10000 := by
  unfold Rates.adequate Rates.extra Rates.endCost
  linarith only [h₁,h₂,h₃,h₄]

end StandardMapModerateThreshold.High
