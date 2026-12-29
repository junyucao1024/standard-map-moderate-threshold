module

public import StandardMapModerateThreshold.Sharp.Mean
public import StandardMapModerateThreshold.Bond.Peak
public import StandardMapModerateThreshold.Bond.Step

/-!
# A common row payment, with no exceptional orbits
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Bond

open Real Det MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k z : ℝ} {j m n : ℕ}
variable {δ : ℝ} {Z : Torus} {I : Fin n} {U : Fin n → ℂ} {X : ℤ → ℂ}

def bit (P : Set Torus) : Torus → ℝ := P.indicator 1

theorem bit_nn {P : Set Torus} : 0 ≤ bit P Z :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem bit_in {P : Set Torus} (h : Z ∈ P) : bit P Z = 1 := Set.indicator_of_mem h _

theorem bit_out {P : Set Torus} (h : Z ∉ P) : bit P Z = 0 := Set.indicator_of_notMem h _

def peakFee (k : ℝ) (Z : Torus) :=
  4.095 * bit (R3 k) Z + 7 * bit (R5 k) Z - 11.095 * bit (chi k) Z

def rowFee (k : ℝ) (Z : Torus) :=
  peakFee k Z + 2 * bit {z | v k z 0 = 0} Z

def toll (k : ℝ) (Z : Torus) := fee (v k Z (-1)) (v k Z 0)
def physical (k : ℝ) (Z : Torus) := rowFee k Z + toll k Z

def target (k : ℝ) (Z : Torus) (n j : ℕ) :=
  ell k (torusIter k j Z) - rowFee k (torusIter k j Z) -
    Short.oddWeight n j * bit (chi k) (torusIter k j Z)

theorem peakFee_nn (hk : 1550 ≤ K k) (Z : Torus) : 0 ≤ peakFee k Z := by
  by_cases hz : Z ∈ chi k
  · have hr := chi_subset_R5 (kick_pos hk).le hz
    have ht : Z ∈ R3 k := by
      obtain ⟨u,hu⟩ := hr
      exact ⟨u,hu.restrict (by decide) (by decide) (fun _ _ _ =>
        inv_anti₀ (pow_pos (zero_lt_one.trans (base_one hk)) _)
          (pow_le_pow_right₀ (base_one hk).le (by decide)))⟩
    rw [peakFee,bit_in hz,bit_in hr,bit_in ht]
    norm_num
  rw [peakFee,bit_out hz,mul_zero,sub_zero]
  exact add_nonneg (mul_nonneg (by norm_num) bit_nn) (mul_nonneg (by norm_num) bit_nn)

theorem row_le : peakFee k Z ≤ rowFee k Z :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) bit_nn)

theorem row_nn (hk : 1550 ≤ K k) : 0 ≤ rowFee k Z := (peakFee_nn hk Z).trans row_le

theorem physical_nn (hk : 1550 ≤ K k) : 0 ≤ physical k Z :=
  add_nonneg (row_nn hk) fee_nn

theorem target_le :
    target k Z n j ≤ ell k (torusIter k j Z) - rowFee k (torusIter k j Z) := by
  exact sub_le_self _ (mul_nonneg (by unfold Short.oddWeight; positivity) bit_nn)

theorem target_rows (hk : 1550 ≤ K k) (Z : Torus) (n : ℕ) :
    Bond.Rows 2 (torusSegmentCoefficient k Z 0) (target k Z n) n (log (M k)) := by
  intro j _ hj
  rw [coefficient_eq,zero_add]
  have ht := target_le (k := k) (Z := Z) (n := n) (j := j)
  rw [ell_shift] at ht
  refine ⟨?_,ht.trans (sub_le_self _ (row_nn hk))⟩
  intro he
  have hz : torusIter k j Z ∈ {z | v k z 0 = 0} := by
    simp only [Set.mem_ofPred_eq,v_shift,zero_add,he]
  rw [he,abs_zero,log_zero,zero_div,rowFee,bit_in hz] at ht
  linarith only [ht,hj,peakFee_nn hk (torusIter k j Z)]

theorem power_cost (hk : 1550 ≤ K k) (m : ℕ) :
    log ((M k ^ m)⁻¹) / log (M k) = -(m:ℝ) := by
  rw [log_inv,log_pow,neg_div,mul_div_cancel_right₀ _ (log_pos (base_one hk)).ne']

theorem peak_log (hk : 1550 ≤ K k)
    (h : Chain k Z n I δ X) (hd : δ < (M k^2)⁻¹) :
    ell k (torusIter k I.val Z) ≤ 0.095 := by
  have hm := zero_lt_one.trans (base_one hk)
  have hh : δ ≤ 0.001 := by
    rw [← one_div] at hd
    exact hd.le.trans ((one_div_le_one_div_of_le (by norm_num)
      ((base_lower hk).trans (le_self_pow₀ (base_one hk).le (by decide : 2 ≠ 0)))).trans
        (by norm_num))
  rw [ell_shift, div_le_iff₀ (log_pos (base_one hk))]
  rcases (abs_nonneg (v k Z I.val)).eq_or_lt with h₀|h₀
  · rw [← h₀,log_zero]
    exact mul_nonneg (by norm_num) (log_pos (base_one hk)).le
  have hu := log_le_log h₀ (show |v k Z I.val| ≤ 2*1.001 by linarith only [h.diagonal,hh])
  rw [log_mul (by norm_num) (by norm_num)] at hu
  linarith only [hu,log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.001),
    Sharp.log_lower hk]

theorem charge (hk : 1550 ≤ K k) (h : Chain k Z n I δ (Det.extend U))
    (hd : δ < (M k^2)⁻¹) : target k Z n I.val ≤ log δ / log (M k) := by
  by_cases hz : torusIter k I.val Z ∈ chi k
  · rw [target,bit_in hz,mul_one,ell_shift]
    linarith only [h.log_price hk (small_delta hk (by decide) hd).le,
      row_nn hk (Z := torusIter k I.val Z)]
  have hr := three h hk hd
  have ht := peak_log hk h hd
  have hl (m : ℕ) (he : (M k^m)⁻¹ ≤ δ) : -(m:ℝ) ≤ log δ / log (M k) := by
    rw [← power_cost hk m]
    have hm := zero_lt_one.trans (base_one hk)
    exact div_le_div_of_nonneg_right (log_le_log (by positivity) he) (log_pos (base_one hk)).le
  apply target_le.trans
  apply (sub_le_sub_left row_le _).trans
  rw [peakFee,bit_in hr,bit_out hz]
  rcases lt_or_ge δ ((M k^4)⁻¹) with hh|hh
  · rw [bit_in (five h hk hh)]
    have hu := hl 11 (le_of_not_gt (fun h' => hz (h.twelve hk h')))
    push_cast at hu
    linarith only [hu,ht]
  have hu := hl 4 hh
  push_cast at hu
  linarith only [hu,ht,bit_nn (P := R5 k) (Z := torusIter k I.val Z)]

theorem toll_shift (k : ℝ) (Z : Torus) (j : ℕ) :
    toll k (torusIter k j Z) =
      fee (torusSegmentCoefficient k Z 0 j) (torusSegmentCoefficient k Z 0 (j+1)) := by
  rw [toll,v_shift,v_shift,coefficient_eq,show (-1:ℤ)+j = 0+j-1 by omega]
  rfl

private theorem deletion : Bond.Deletion 2 2.15 fee where
  nonneg _ _ := fee_nn
  cap := by norm_num
  erase := by norm_num
  step hL ha ht := afford hL ha (le_max_left ..) ht

theorem bound (hk : 1550 ≤ K k) (Z : Torus) (hn : 0 < n) (hn' : n ≤ 580000) :
    Short.orbitSum k n (ell k) Z - Short.orbitSum k n (physical k) Z -
      Short.penalty k n (chi k) Z ≤ Short.detLog k (productDistance k Z 0 n) := by
  have hm := zero_lt_one.trans (base_one hk)
  have h := Bond.signed_lower deletion hn (Sharp.log_lower hk).le (target_rows hk Z n)
    (by positivity : 0 < (M k^2)⁻¹) (by simpa using power_cost hk 2)
    (fun _ _ _ hx he => charge hk (hx.chain hn') he)
  rw [← zero_add (n:ℤ),detLog_eq (kick_pos hk).le Z 0 hn]
  simp only [Short.orbitSum,Short.penalty,physical,toll_shift,Finset.sum_add_distrib]
  simp only [target,Finset.sum_sub_distrib,Bond.charges,bit] at h
  linarith only [h]

end StandardMapModerateThreshold.Bond
