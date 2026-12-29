module

public import StandardMapModerateThreshold.Sharp.Mean
public import StandardMapModerateThreshold.High.Physical
public import StandardMapModerateThreshold.Long.Expectation
public import StandardMapModerateThreshold.Long.DetError

/-!
# Averaging the determinant surplus on the two local windows
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long
open MeasureTheory
local notation "μ₀" => OAI.StandardMapEntropy.area
variable {k : ℝ} {n : ℕ} {u : Torus} {y z : ℤ → ℝ}

theorem diagonal_error (hk : 10000 ≤ K k) :
    10^8 * (distanceMean k 1 - (∫ u, ell k u ∂μ₀)) ≤ 1385 := by
  have hl : 1550 ≤ K k := by linarith only [hk]
  have hd := Sharp.distance_gap hl
  rw [← mul_assoc] at hd
  have hb := mul_le_mul hk (high_log hk).le (by norm_num) (by linarith only [hl])
  rcases le_total (distanceMean k 1 - (∫ u, ell k u ∂μ₀)) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h).trans (by norm_num)
  linarith only [(mul_le_mul_of_nonneg_right hb h).trans hd]

theorem Debts.delta (h : Debts k u y z) (hk : 10000 ≤ K k) (hn : 1800 ≤ n) :
    Short.detLog k (productDistance k u 0 n) ≤ productDistance k u 0 n + n/10^8 +
      0.00007*(excess (productDistance k u) 0 n+seg y 0 n) := by
  have hl : 1550 ≤ K k := by linarith only [hk]
  have hh := h.regular hk
  have hm : (1800:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0:ℤ) ≤ n := by omega
  rcases le_total 1 (productDistance k u 0 n) with hd|hd
  · have hM : 10000 ≤ M k := by rw [M_eq]; linarith only [hk]
    have ht : 1/(M k^2 * log (M k)) ≤ 1 / (10^8 * 7) :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num)
        (mul_le_mul (by convert pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10000) hM 2 using 1; norm_num)
          (log_M_gt hl).le (by norm_num) (sq_nonneg _))
    have hu := det_surplus (n := 2) hl (u := productDistance k u 0 n)
      (by push_cast; linarith only [hd])
    linarith only [hu,ht,hm,hh.path.loss.pos _ _ h₀,seg_nn h.ypos 0 n]
  have hh' := hh.lower h₀
  rw [Int.cast_natCast,Int.cast_zero,sub_zero] at hh'
  unfold excess
  linarith only [hh',hd,hm,Short.detLog_le hl (hh.path.nonneg 0 n)]

theorem orbit_exp (k : ℝ) (n : ℕ) {g : Torus → ℝ} (hi : Integrable g μ₀) :
    Expectation (Short.orbitSum k n g) (n * (∫ z, g z ∂μ₀)) :=
  ⟨Short.orbitSum_integrable k n hi,Short.orbitSum_integral k n hi⟩

theorem penalty_exp (k : ℝ) (hn : Even n) :
    Expectation (Short.penalty k n (chi k))
      ((n:ℝ)^2/2 * OAI.StandardMapEntropy.area.real (chi k)) :=
  ⟨Short.penalty_integrable k n (peak_measurable _ _ _ _),
    Short.penalty_integral k hn (peak_measurable _ _ _ _)⟩

theorem Errors.window (h : Errors k) (hk : 10000 ≤ K k) (hn : 1800 ≤ n)
    (hn' : n ≤ 580000) (he : Even n) :
    (1-0.00007)*x k n ≤ 1705 + (n:ℝ)/2 * 0.751 := by
  have hl : 1550 ≤ K k := by linarith only [hk]
  have hp := (kick_pos hl).le
  have hi := (orbit_exp k n (ell_integrable hl)).sub (orbit_exp k n (Det.reduced_int hl))
  have hs : Expectation (fun u => productDistance k u 0 n) (distanceMean k n) :=
    ⟨integrable_productDistance k hp _ _,rfl⟩
  have hu := (hs.add (Expectation.const (n/10^8))).add
    (((loss_exp hp n).add (h.ym.start n)).mul 0.00007)
  have hd := (hi.sub (penalty_exp k he)).le hu (h.debts.mono fun u hh =>
    (Det.reduced_bound hl u (by omega : 0 < n) hn').trans (hh.delta hk hn))
  unfold totalLoss at hd
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h₁ := mul_le_mul_of_nonneg_left (diagonal_error hk) hn₀.le
  have h₂ := mul_le_mul_of_nonneg_left (reduced_high hk) hn₀.le
  have h₃ := mul_le_mul_of_nonneg_left (peak_mass hk) (sq_nonneg (n:ℝ))
  have h₄ := mul_le_mul_of_nonneg_left h.hy hn₀.le
  apply le_of_mul_le_mul_left _ hn₀
  unfold x
  linarith only [h₁,h₂,h₃,h₄,hd,beta_mul_length hp n,hn₀]

theorem Errors.first_window (h : Errors k) (hk : 10000 ≤ K k) : x k 1800 ≤ 2390 := by
  have ht := h.window hk (by decide : 1800 ≤ 1800) (by decide) (by decide)
  push_cast at ht
  linarith only [ht]

theorem Errors.second_window (h : Errors k) (hk : 10000 ≤ K k) : x k 3000 ≤ 2840 := by
  have ht := h.window hk (by decide : 1800 ≤ 3000) (by decide) (by decide)
  push_cast at ht
  linarith only [ht]

end StandardMapModerateThreshold.High
