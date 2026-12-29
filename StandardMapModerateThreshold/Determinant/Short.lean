module

public import StandardMapModerateThreshold.Determinant.Fee

/-!
# A pointwise triangular determinant bound
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Det

open Matrix
open scoped ComplexConjugate
open Real OAI.StandardMapEntropy

def net (k : ℝ) (z : Torus) (P : Set Torus) (n j : ℕ) :=
  ell k (torusIter k j z) - fee k (torusIter k j z) -
    Short.oddWeight n j * P.indicator (1 : Torus → ℝ) (torusIter k j z)

variable {k : ℝ} {z : Torus} {n : ℕ} {P : Set Torus}

theorem net_le (k : ℝ) (z : Torus) (P : Set Torus) (n j : ℕ) :
    net k z P n j ≤ ell k (torusIter k j z) - fee k (torusIter k j z) := by
  apply sub_le_self
  have hp : 0 ≤ P.indicator (1 : Torus → ℝ) (torusIter k j z) :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  unfold Short.oddWeight
  positivity

theorem net_small (hk : 1550 ≤ K k) {j : ℕ} (h : log ((M k ^ 11)⁻¹) / log (M k) < net k z P n j) :
    fee k (torusIter k j z) < 12 := by
  rw [log_inv,log_pow,neg_div,mul_div_cancel_right₀ _ (log_pos (base_one hk)).ne'] at h
  norm_num at h
  linarith only [h,net_le k z P n j,ell_le_one hk z j]

theorem net_prices (hk : 1550 ≤ K k) (z : Torus) (P : Set Torus) (n : ℕ) :
    Prices (log (M k)) ((M k^11)⁻¹) (torusSegmentCoefficient k z 0) (net k z P n) n := by
  have hp := zero_lt_one.trans (base_one hk)
  refine ⟨log_pos (base_one hk),by positivity,?_,?_⟩
  · intro j _ hj
    have hu := (unmarked hk (net_small hk hj)).1
    rw [coefficient_eq,zero_add]
    exact ⟨lt_trans (mul_pos (by norm_num) (Large.W_pos _)) hu,
      (net_le _ _ _ _ _).trans (sub_le_self _ (fee_nonneg hk _))⟩
  intro j _ hj hj'
  have hl := net_small hk hj
  have hr := net_small hk hj'
  rw [Nat.cast_succ] at hr
  obtain ⟨he,hh⟩ := pair_fee hk hl hr
  rw [coefficient_eq,zero_add,show j+2 = j+1+1 by rfl,coefficient_eq,zero_add,Nat.cast_succ]
  refine ⟨he,?_⟩
  have hb := net_le k z P n (j+1)
  rw [ell_shift,Nat.cast_succ] at hb
  linarith only [hb,hh]

theorem short_pointwise (hk : 1550 ≤ K k) (z : Torus) (hn : 0 < n) (hn' : n ≤ 580000)
    (hp : chi k ⊆ P) :
    Short.orbitSum k n (ell k) z - Short.orbitSum k n (fee k) z - Short.penalty k n P z ≤
      Short.detLog k (productDistance k z 0 n) := by
  have h := net_prices hk z P n
  have hd : ∀ (i : Fin n) δ u, Pivot (block k z n) i δ u →
      δ < (M k^11)⁻¹ → net k z P n i.val ≤ log δ / log (M k) := by
    intro i δ u hx he
    have hc := hx.chain hn'
    rw [net,Set.indicator_of_mem (hp (hc.twelve hk he)),Pi.one_apply,mul_one,ell_shift]
    linarith only [hc.log_price hk (small_delta hk (by decide) he).le,
      fee_nonneg hk (torusIter k i.val z)]
  have hh := h.det_lower hn hd
  rw [← zero_add (n:ℤ),detLog_eq (kick_pos hk).le z 0 hn]
  simpa only [net,Finset.sum_sub_distrib,Short.orbitSum,Short.penalty] using hh

theorem short_test (hk : 1550 ≤ K k) (hn : 0 < n) (hn' : n ≤ 580000)
    (hp : chi k ⊆ P) : Short.Test k (fee k) P n :=
  Filter.Eventually.of_forall fun z => short_pointwise hk z hn hn' hp

end StandardMapModerateThreshold.Det
