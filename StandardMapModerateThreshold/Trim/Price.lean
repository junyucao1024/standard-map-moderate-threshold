module

public import StandardMapModerateThreshold.Trim.Step
public import StandardMapModerateThreshold.Trim.Edge

/-!
# Short interval payment with a split radius-three charge
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Trim

open Real MeasureTheory Set Filter Det
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x δ P : ℝ} {j n : ℕ} {z : Torus} {f : Field} {Z : Torus} {I : Fin n} {U : Fin n → ℂ}

open Bond (bit bit_nn bit_in bit_out)
def peakFee (k : ℝ) (Z : Torus) :=
  2.095 * bit (wide k) Z + 2 * bit (R3 k) Z + 7 * bit (R5 k) Z - 11.095 * bit (chi k) Z

def rowFee (k : ℝ) (Z : Torus) :=
  peakFee k Z + 2 * bit {z | v k z 0 = 0} Z

def toll (k : ℝ) (Z : Torus) := fee (v k Z (-1)) (v k Z 0)
def physical (k : ℝ) (Z : Torus) := rowFee k Z + toll k Z

def target (k : ℝ) (Z : Torus) (n j : ℕ) :=
  ell k (torusIter k j Z) - rowFee k (torusIter k j Z) -
    Short.oddWeight n j * bit (chi k) (torusIter k j Z)

theorem widen (hk : 1550 ≤ K k) : R3 k ⊆ wide k := by
  have hm := zero_lt_one.trans (base_one hk)
  rintro Z ⟨f,hf⟩
  refine ⟨f,hf.restrict (by decide) (by decide) fun _ _ _ => ?_⟩
  exact inv_anti₀ (by positivity : 0 < 18*M k)
    (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [base_lower hk]) hm.le)

theorem peakFee_ge (hk : 1550 ≤ K k) (Z : Torus) : Bond.peakFee k Z ≤ peakFee k Z := by
  have ht : bit (R3 k) Z ≤ bit (wide k) Z := by
    by_cases he : Z ∈ R3 k
    · rw [bit_in he,bit_in (widen hk he)]
    rw [bit_out he]
    exact bit_nn
  unfold peakFee Bond.peakFee
  linarith only [ht]

theorem peakFee_nn (hk : 1550 ≤ K k) (Z : Torus) : 0 ≤ peakFee k Z :=
  (Bond.peakFee_nn hk Z).trans (peakFee_ge hk Z)

theorem row_le : peakFee k Z ≤ rowFee k Z :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) bit_nn)

theorem row_nn (hk : 1550 ≤ K k) : 0 ≤ rowFee k Z := (peakFee_nn hk Z).trans row_le

theorem target_le :
    target k Z n j ≤ ell k (torusIter k j Z) - rowFee k (torusIter k j Z) := by
  exact sub_le_self _ (mul_nonneg (by unfold Short.oddWeight; positivity) bit_nn)

theorem target_rows (hk : 1550 ≤ K k) (Z : Torus) (n : ℕ) :
    Bond.Rows 1.4 (torusSegmentCoefficient k Z 0) (target k Z n) n (log (M k)) := by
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

theorem pivot_price (hk : 1550 ≤ K k) (hp : Pivot (block k Z n) I δ U)
    (hn : n ≤ 580000) (hd : δ < strength k) (he : 0 ≤ x) (hf : δ ≤ tolerance k →
      torusIter k I.val Z ∈ wide k ∨ 2.095 ≤ x) :
    target k Z n I.val ≤ log δ / log (M k) + x := by
  have h := hp.chain (by omega)
  rcases lt_or_ge δ ((M k^2)⁻¹) with hδ|hδ
  · refine le_trans ?_ ((Bond.charge hk h hδ).trans (le_add_of_nonneg_right he))
    unfold target Bond.target rowFee Bond.rowFee
    linarith only [peakFee_ge hk (torusIter k I.val Z)]
  have ht := hd.le.trans (tolerant hk)
  have hd' := ht.trans (tolerance_cap hk)
  by_cases hz : torusIter k I.val Z ∈ chi k
  · rw [target,bit_in hz,mul_one,ell_shift]
    linarith only [he,h.log_price hk (by linarith only [hd']),row_nn hk (Z := torusIter k I.val Z)]
  have hm := zero_lt_one.trans (base_one hk)
  have hl : -2 ≤ log δ / log (M k) := by
    have hu := div_le_div_of_nonneg_right (log_le_log (by positivity) hδ) (log_pos (base_one hk)).le
    rw [Bond.power_cost hk] at hu
    simpa using hu
  have hℓ : ell k (torusIter k I.val Z) ≤ 0.095 := by
    rw [ell_shift, div_le_iff₀ (log_pos (base_one hk))]
    rcases (abs_nonneg (v k Z I.val)).eq_or_lt with h₀|h₀
    · rw [← h₀,log_zero]
      exact mul_nonneg (by norm_num) (log_pos (base_one hk)).le
    have hu := log_le_log h₀ (show |v k Z I.val| ≤ 2*1.001 by linarith only [h.diagonal,hd'])
    rw [log_mul (by norm_num) (by norm_num)] at hu
    linarith only [hu,log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.001),
      Sharp.log_lower hk]
  apply target_le.trans
  apply (sub_le_sub_left row_le _).trans
  have hw : 2.095 ≤ 2.095 * bit (wide k) (torusIter k I.val Z) + x := by
    rcases hf ht with hw|hw
    · rw [bit_in hw]; linarith only [he]
    exact hw.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) bit_nn))
  rw [peakFee,bit_out hz]
  linarith only [hℓ,hw,hl,bit_nn (P := R5 k) (Z := torusIter k I.val Z),
    bit_nn (P := R3 k) (Z := torusIter k I.val Z)]

theorem charge (hk : 1550 ≤ K k) (hp : Pivot (block k Z n) I δ U)
    (hn : n ≤ 304) (hd : δ < strength k) : target k Z n I.val ≤ log δ / log (M k) := by
  simpa only [add_zero] using pivot_price hk hp (by omega) hd (le_refl 0) (fun ht => .inl (three hk hp hn ht))

theorem toll_shift (k : ℝ) (Z : Torus) (j : ℕ) :
    toll k (torusIter k j Z) =
      fee (torusSegmentCoefficient k Z 0 j) (torusSegmentCoefficient k Z 0 (j+1)) := by
  rw [toll,v_shift,v_shift,coefficient_eq,show (-1:ℤ)+j = 0+j-1 by omega]
  rfl

theorem deletion : Bond.Deletion 1.4 1.55 fee where
  nonneg _ _ := fee_nn
  cap := by norm_num
  erase := by norm_num
  step hL ha ht := afford hL ha (le_max_left ..) ht

theorem bound (hk : 1550 ≤ K k) (Z : Torus) (hn : 0 < n) (hn' : n ≤ 304) :
    Short.orbitSum k n (ell k) Z - Short.orbitSum k n (physical k) Z -
      Short.penalty k n (chi k) Z ≤ Short.detLog k (productDistance k Z 0 n) := by
  have hm := zero_lt_one.trans (base_one hk)
  have h := Bond.signed_lower deletion hn (Sharp.log_lower hk).le (target_rows hk Z n)
    (show 0 < strength k from exp_pos _) (by rw [strength,log_exp,mul_div_cancel_right₀ _ (log_pos (base_one hk)).ne'])
    (fun _ _ _ hx he => charge hk hx hn' he)
  rw [← zero_add (n:ℤ),detLog_eq (kick_pos hk).le Z 0 hn]
  simp only [Short.orbitSum,Short.penalty,physical,toll_shift,Finset.sum_add_distrib]
  simp only [target,Finset.sum_sub_distrib,Bond.charges,bit] at h
  linarith only [h]

end StandardMapModerateThreshold.Trim
