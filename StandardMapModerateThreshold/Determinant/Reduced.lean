module

public import StandardMapModerateThreshold.Determinant.Five
public import StandardMapModerateThreshold.Determinant.Average

/-!
# A reduced cost at rows retained above the fifth-power cutoff
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Det

open Matrix
open scoped ComplexConjugate
open Real OAI.StandardMapEntropy MeasureTheory
local notation "μ₀" => OAI.StandardMapEntropy.area

def factor (k : ℝ) := if 9.1 ≤ log (M k) then (0.44:ℝ) else 0.60

def reduced (k : ℝ) (z : Torus) :=
  factor k * fee k z + 12 * (R5 k).indicator (1 : Torus → ℝ) z

variable {k : ℝ} {z : Torus}

theorem factor_lb (k : ℝ) : 0.44 ≤ factor k := by unfold factor; split <;> norm_num

theorem factor_log (hk : 1550 ≤ K k) : 4 ≤ factor k * log (M k) := by
  unfold factor
  split <;> linarith [log_M_gt hk]

theorem factor_fee (k : ℝ) (z : Torus) : factor k * fee k z ≤ reduced k z :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))

theorem reduced_nn (hk : 1550 ≤ K k) (z : Torus) : 0 ≤ reduced k z :=
  (mul_nonneg ((by norm_num : (0:ℝ) ≤ 0.44).trans (factor_lb k))
    (fee_nonneg hk z)).trans (factor_fee k z)

theorem reduced_peak (hk : 1550 ≤ K k) (hz : z ∈ R5 k) : 12 ≤ reduced k z := by
  rw [reduced,Set.indicator_of_mem hz,Pi.one_apply,mul_one]
  exact le_add_of_nonneg_left
    (mul_nonneg ((by norm_num : (0:ℝ) ≤ 0.44).trans (factor_lb k)) (fee_nonneg hk z))

theorem reduced_int (hk : 1550 ≤ K k) : Integrable (reduced k) μ₀ :=
  ((fee_integrable hk).const_mul _).add
    (((integrable_const (1:ℝ)).indicator (peak_measurable k 5 5 _)).const_mul _)

theorem reduced_mean (hk : 1550 ≤ K k) :
    (∫ z, reduced k z ∂μ₀) =
      factor k * (∫ z, fee k z ∂μ₀) + 12*OAI.StandardMapEntropy.area.real (R5 k) := by
  have hi : MeasurableSet (R5 k) := peak_measurable _ _ _ _
  have hi' : Integrable ((R5 k).indicator (1 : Torus → ℝ)) μ₀ := (integrable_const _).indicator hi
  unfold reduced
  rw [integral_add ((fee_integrable hk).const_mul _)
    (hi'.const_mul _), integral_const_mul,integral_const_mul,
    integral_indicator_one hi]

theorem not_marked (hk : 1550 ≤ K k) {j : ℤ}
    (hr : -5 < ell k (torusIter k j z) - reduced k (torusIter k j z)) :
    4 < |v k z j| ∨ fee k (torusIter k j z) < 12 := by
  by_cases h : 4 < |v k z j|
  · exact Or.inl h
  have hh : ell k (torusIter k j z) ≤ 0.20 := by
    rw [ell_shift,div_le_iff₀ (log_pos (base_one hk))]
    have hx : log |v k z j| ≤ log 4 := by
      rcases (abs_nonneg (v k z j)).eq_or_lt with ht|ht
      · rw [← ht,log_zero]
        exact log_nonneg (by norm_num)
      exact log_le_log ht (le_of_not_gt h)
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow] at hx
    push_cast at hx
    linarith only [hx,log_two_lt_d9,log_M_gt hk]
  have hp := (mul_le_mul_of_nonneg_right (factor_lb k)
    (fee_nonneg hk (torusIter k j z))).trans (factor_fee _ _)
  exact Or.inr (by linarith only [hp,hr,hh])

theorem reduced_split (hk : 1550 ≤ K k) {j : ℤ}
    (hr : -5 < ell k (torusIter k j z) - reduced k (torusIter k j z)) :
    4*Large.W (v k z (j-1)) < |v k z j| ∧ 4*Large.W (v k z (j+1)) < |v k z j| := by
  rcases not_marked hk hr with hh|hh
  · have ht (x : ℝ) : Large.W x ≤ 1 := by
      rw [Large.W,div_le_one (by positivity)]
      exact le_max_left _ _
    exact ⟨by linarith only [hh,ht (v k z (j-1))],by linarith only [hh,ht (v k z (j+1))]⟩
  exact unmarked hk hh

theorem reduced_pair (hk : 1550 ≤ K k) {j : ℤ}
    (hj : -5 < ell k (torusIter k j z) - reduced k (torusIter k j z))
    (hj' : -5 < ell k (torusIter k (j+1) z) - reduced k (torusIter k (j+1) z)) :
    4 ≤ |v k z j| * |v k z (j+1)| ∧
    4/(|v k z j| * |v k z (j+1)|)/log (M k) ≤ reduced k (torusIter k (j+1) z) := by
  have hl := (reduced_split hk hj').1
  rw [add_sub_cancel_right] at hl
  have he := separated (reduced_split hk hj).2 hl
  have hp := (by norm_num : (0:ℝ) ≤ 0.44).trans (factor_lb k)
  refine ⟨he,le_trans ?_ ((mul_le_mul_of_nonneg_left (fee_lower _ _) hp).trans (factor_fee _ _))⟩
  simp only [v_shift,zero_add,show -1+(j+1) = j by omega]
  rw [U_recip hk (v_le_M hk z (j+1)) he,
    U_recip hk (v_le_M hk z j) (by rw [mul_comm]; exact he),one_div_mul_one_div,
    div_le_iff₀ (log_pos (base_one hk)),mul_right_comm,mul_one_div]
  exact div_le_div_of_nonneg_right (factor_log hk) (by positivity)

end StandardMapModerateThreshold.Det

/-!
## Fifth-power pivot payments and the common triangular weight
-/

namespace StandardMapModerateThreshold.Det

open Matrix
open scoped ComplexConjugate
open Real OAI.StandardMapEntropy

def offer (k : ℝ) (z : Torus) (n j : ℕ) :=
  ell k (torusIter k j z) - reduced k (torusIter k j z) -
    Short.oddWeight n j * (chi k).indicator (1 : Torus → ℝ) (torusIter k j z)

variable {k : ℝ} {z : Torus} {n j : ℕ}

theorem offer_le (k : ℝ) (z : Torus) (n j : ℕ) :
    offer k z n j ≤ ell k (torusIter k j z) - reduced k (torusIter k j z) := by
  apply sub_le_self
  have hp : 0 ≤ (chi k).indicator (1 : Torus → ℝ) (torusIter k j z) :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  unfold Short.oddWeight
  positivity

theorem offer_small (hk : 1550 ≤ K k)
    (h : log ((M k ^ 5)⁻¹) / log (M k) < offer k z n j) :
    -5 < ell k (torusIter k j z) - reduced k (torusIter k j z) := by
  rw [log_inv,log_pow,neg_div,mul_div_cancel_right₀ _ (log_pos (base_one hk)).ne'] at h
  push_cast at h
  exact h.trans_le (offer_le _ _ _ _)

theorem offer_prices (hk : 1550 ≤ K k) (z : Torus) (n : ℕ) :
    Prices (log (M k)) ((M k^5)⁻¹) (torusSegmentCoefficient k z 0) (offer k z n) n := by
  have hp := zero_lt_one.trans (base_one hk)
  refine ⟨log_pos (base_one hk),by positivity,?_,?_⟩
  · intro j _ hj
    have hu := (reduced_split hk (offer_small hk hj)).1
    rw [coefficient_eq,zero_add]
    exact ⟨lt_trans (mul_pos (by norm_num) (Large.W_pos _)) hu,
      (offer_le _ _ _ _).trans (sub_le_self _ (reduced_nn hk _))⟩
  intro j _ hj hj'
  have hl := offer_small hk hj
  have hr := offer_small hk hj'
  rw [Nat.cast_succ] at hr
  obtain ⟨he,hh⟩ := reduced_pair hk hl hr
  rw [coefficient_eq,zero_add,show j+2 = j+1+1 by rfl,coefficient_eq,zero_add,Nat.cast_succ]
  refine ⟨he,?_⟩
  have hb := offer_le k z n (j+1)
  rw [ell_shift,Nat.cast_succ] at hb
  linarith only [hb,hh]

theorem offer_cut (hk : 1550 ≤ K k) {i : Fin n} {δ : ℝ} {X : ℤ → ℂ}
    (hc : Chain k z n i δ X) (he : δ < (M k^5)⁻¹) :
    offer k z n i.val ≤ log δ / log (M k) := by
  rcases lt_or_ge δ ((M k^11)⁻¹) with hh|hh
  · rw [offer,Set.indicator_of_mem (hc.twelve hk hh),Pi.one_apply,mul_one,ell_shift]
    linarith only [hc.log_price hk (small_delta hk (by decide) he).le,
      reduced_nn hk (torusIter k i.val z)]
  have hp := log_pos (base_one hk)
  have hm := zero_lt_one.trans (base_one hk)
  have ht := div_le_div_of_nonneg_right (log_le_log (by positivity) hh) hp.le
  rw [log_inv,log_pow,neg_div,mul_div_cancel_right₀ _ hp.ne'] at ht
  push_cast at ht
  exact (offer_le ..).trans (by
    linarith only [reduced_peak hk (hc.five hk he),ell_le_one hk z i.val,ht])

theorem reduced_bound (hk : 1550 ≤ K k) (z : Torus) (hn : 0 < n) (hn' : n ≤ 580000) :
    Short.orbitSum k n (ell k) z - Short.orbitSum k n (reduced k) z -
      Short.penalty k n (chi k) z ≤ Short.detLog k (productDistance k z 0 n) := by
  have hh := (offer_prices hk z n).det_lower hn
    (fun _ _ _ hx he => offer_cut hk (hx.chain hn') he)
  rw [← zero_add (n:ℤ),detLog_eq (kick_pos hk).le z 0 hn]
  simpa only [offer,Finset.sum_sub_distrib,Short.orbitSum,Short.penalty] using hh

end StandardMapModerateThreshold.Det
