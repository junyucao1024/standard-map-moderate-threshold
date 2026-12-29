module

public import StandardMapModerateThreshold.Entropy.Majorant
public import StandardMapModerateThreshold.Comparison.Crossing

/-!
# Averaging a short determinant estimate

One even length suffices on each parameter range. The logarithmic determinant
is bounded by the segment distance plus 1/10 pointwise. This deliberately
avoids a small-value probability estimate. No sum of length 60000 or 300000
is evaluated in the proof.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Short

open Real MeasureTheory Set OAI.StandardMapEntropy

local notation "μ" => OAI.StandardMapEntropy.area

def detLog (k u : ℝ) := log (M k ^ u + M k ^ (-u)) / log (M k)

theorem detLog_le {k u : ℝ} (hk : 1550 ≤ K k) (hu : 0 ≤ u) :
    detLog k u ≤ u + 1/10 := by
  have hm := log_M_gt hk
  have h1 : 1 < M k := by rw [M_eq]; linarith
  have h0 : 0 < M k := by linarith
  have h := rpow_le_rpow_of_exponent_le h1.le (neg_le_self hu)
  have hj : M k ^ u + M k ^ (-u) ≤ 2 * M k ^ u := by linarith
  have hl := log_le_log (by positivity) hj
  rw [log_mul (by norm_num) (by positivity), log_rpow h0] at hl
  rw [detLog, div_le_iff₀ (by linarith : 0 < log (M k))]
  linarith [log_two_lt_d9]

def oddWeight (n i : ℕ) : ℝ := 2 * (min i (n-1-i) : ℕ) + 1

theorem odd_sum (m : ℕ) : ∑ i ∈ Finset.range m, (2*(i:ℝ)+1) = (m:ℝ)^2 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem weight_sum {n : ℕ} (hn : Even n) :
    ∑ i ∈ Finset.range n, oddWeight n i = (n:ℝ)^2 / 2 := by
  obtain ⟨m, rfl⟩ := hn
  rw [Finset.sum_range_add]
  have h₁ : ∑ i ∈ Finset.range m, oddWeight (m+m) i = (m:ℝ)^2 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (odd_sum m)
    intro i hi
    rw [oddWeight, min_eq_left (by simp at hi; omega)]
  have h₂ : ∑ i ∈ Finset.range m, oddWeight (m+m) (m+i) = (m:ℝ)^2 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) ((Finset.sum_range_reflect
      (fun i => 2*(i:ℝ)+1) m).trans (odd_sum m))
    intro i hi
    rw [oddWeight, show min (m+i) (m+m-1-(m+i)) = m-1-i by omega]
  rw [h₁,h₂,Nat.cast_add]
  ring

def orbitSum (k : ℝ) (n : ℕ) (f : Torus → ℝ) (z : Torus) :=
  ∑ i ∈ Finset.range n, f (torusIter k i z)

theorem orbitSum_integrable (k : ℝ) (n : ℕ) {f : Torus → ℝ} (hf : Integrable f μ) :
    Integrable (orbitSum k n f) μ :=
  integrable_finsetSum _ fun i _ => (measurePreserving_torusIter k i).integrable_comp_of_integrable hf

theorem orbitSum_integral (k : ℝ) (n : ℕ) {f : Torus → ℝ} (hf : Integrable f μ) :
    ∫ z, orbitSum k n f z ∂μ = n * ∫ z, f z ∂μ := by
  rw [show orbitSum k n f = fun z => ∑ i ∈ Finset.range n, f (torusIter k i z) from rfl,
    integral_finsetSum (Finset.range n) (f := fun i z => f (torusIter k i z))
      (fun i _ => (measurePreserving_torusIter k i).integrable_comp_of_integrable hf)]
  simp only [integral_torusIter, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

def penalty (k : ℝ) (n : ℕ) (P : Set Torus) (z : Torus) :=
  ∑ i ∈ Finset.range n, oddWeight n i * P.indicator (1 : Torus → ℝ) (torusIter k i z)

theorem penalty_integrable (k : ℝ) (n : ℕ) {P : Set Torus} (hp : MeasurableSet P) :
    Integrable (penalty k n P) μ := by
  have hi : Integrable (P.indicator (1 : Torus → ℝ)) μ := (integrable_const _).indicator hp
  exact integrable_finsetSum _ fun i _ =>
    ((measurePreserving_torusIter k i).integrable_comp_of_integrable hi).const_mul _

theorem penalty_integral (k : ℝ) {n : ℕ} (hn : Even n) {P : Set Torus} (hp : MeasurableSet P) :
    ∫ z, penalty k n P z ∂μ = (n:ℝ)^2 / 2 * (μ).real P := by
  have hi : Integrable (P.indicator (1 : Torus → ℝ)) μ := (integrable_const _).indicator hp
  unfold penalty
  rw [integral_finsetSum (Finset.range n)
    (f := fun i z => oddWeight n i * P.indicator (1 : Torus → ℝ) (torusIter k i z))
    (fun i _ => ((measurePreserving_torusIter k i).integrable_comp_of_integrable hi).const_mul _)]
  simp_rw [integral_const_mul, integral_torusIter, integral_indicator_one hp]
  rw [← Finset.sum_mul, weight_sum hn]

/-- Charged determinant estimate for the one length used in the crossing proof. -/
def Test (k : ℝ) (E : Torus → ℝ) (P : Set Torus) (n : ℕ) : Prop :=
  ∀ᵐ z ∂μ, orbitSum k n (ell k) z - orbitSum k n E z - penalty k n P z ≤
    detLog k (productDistance k z 0 n)

theorem average {k : ℝ} (hk : 1550 ≤ K k) {E : Torus → ℝ} {P : Set Torus} {n : ℕ}
    (hn : Even n) (hE : Integrable E μ) (hp : MeasurableSet P) (ht : Test k E P n) :
    (n:ℝ) * (∫ z, ell k z ∂μ) - n * (∫ z, E z ∂μ) - (n:ℝ)^2 / 2 * (μ).real P ≤
      distanceMean k n + 1/10 := by
  have hk' := (kick_pos hk).le
  have h1 := orbitSum_integrable k n (ell_integrable hk)
  have h2 := orbitSum_integrable k n hE
  have h3 := penalty_integrable k n hp
  have h4 := integrable_productDistance k hk' 0 n
  have h5 : Integrable (fun _ : Torus => (1:ℝ)/10) μ := integrable_const _
  have he := integral_mono_ae (((h1.sub h2).sub h3)) (h4.add h5) (by
    filter_upwards [ht] with z hz
    exact hz.trans (detLog_le hk (productDistance_nonneg k hk' z 0 n)))
  simp only [Pi.sub_apply, Pi.add_apply] at he
  have h12 : Integrable (fun z => orbitSum k n (ell k) z - orbitSum k n E z) μ := h1.sub h2
  rw [integral_sub h12 h3, integral_sub h1 h2, integral_add h4 h5,
    orbitSum_integral k n (ell_integrable hk), orbitSum_integral k n hE,
    penalty_integral k hn hp, integral_const] at he
  simpa only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, distanceMean] using he

theorem actual_bound {k Q : ℝ} (hk : 1550 ≤ K k) (hQ : 0 ≤ Q)
    {E : Torus → ℝ} {P : Set Torus} {n : ℕ} (hn : Even n) (hn' : 0 < n)
    (hE : Integrable E μ) (hp : MeasurableSet P) (ht : Test k E P n) :
    Q * beta k n ≤ Q * (distanceMean k 1 - (∫ z, ell k z ∂μ)) + Q * (∫ z, E z ∂μ) +
      n / 2 * (Q * (μ).real P) + Q / (10 * n) := by
  have h := average hk hn hE hp ht
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn'
  apply le_of_mul_le_mul_left _ hpos
  have hh : (n:ℝ) * (Q / (10*n)) = Q / 10 := by field_simp
  rw [mul_add, hh]
  have hβ := congrArg (fun a => Q*a) (beta_mul_length (kick_pos hk).le n)
  linarith only [hβ, mul_le_mul_of_nonneg_left h hQ]

theorem bound {k Q : ℝ} (hk : 1550 ≤ K k) (hQ : 0 ≤ Q)
    {E : Torus → ℝ} {P : Set Torus} {n : ℕ} (hn : Even n) (hn' : 0 < n)
    (hE : Integrable E μ) (hp : MeasurableSet P) (ht : Test k E P n) :
    Q * beta k n ≤ Q * (4 / (K k * 7)) + Q * (∫ z, E z ∂μ) +
      n / 2 * (Q * (μ).real P) + Q / (10 * n) := by
  have h := actual_bound hk hQ hn hn' hE hp ht
  linarith only [h,mul_le_mul_of_nonneg_left (row_error hk) hQ]

end StandardMapModerateThreshold.Short
