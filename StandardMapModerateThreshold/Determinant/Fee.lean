module

public import StandardMapModerateThreshold.Determinant.Peaks
public import StandardMapModerateThreshold.Determinant.Retain
public import StandardMapModerateThreshold.Large.Weight

/-!
# One common price for the initial length

We allow either neighbor to pay for removing a small bond. The reciprocal
is clipped far below every endpoint of a retained bond. No logarithmic
singularity needs a separate exceptional set.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Det

open Matrix
open scoped ComplexConjugate
open Real OAI.StandardMapEntropy Large

def U (k x : ℝ) := 1 / max (1/M k) |x|
def mark (x y : ℝ) := if |x| ≤ 4*W y then (1:ℝ) else 0
def fee (k : ℝ) (z : Torus) :=
  12*(mark (v k z 0) (v k z (-1)) + mark (v k z 0) (v k z 1)) +
    U k (v k z (-1)) * U k (v k z 0)

variable {k x y : ℝ} {z : Torus}

theorem U_pos (hk : 1550 ≤ K k) (x : ℝ) : 0 < U k x := by
  have hp := zero_lt_one.trans (base_one hk)
  unfold U
  positivity

theorem U_cont (hk : 1550 ≤ K k) : Continuous (U k) := by
  have hp := zero_lt_one.trans (base_one hk)
  exact continuous_const.div (continuous_const.max continuous_id.abs) (fun _ => by positivity)

theorem U_recip (hk : 1550 ≤ K k) (hy : |y| ≤ M k) (hxy : 4 ≤ |x| * |y|) :
    U k x = 1/|x| := by
  have hm := zero_lt_one.trans (base_one hk)
  have he : 1/M k ≤ |x| := by
    rw [div_le_iff₀ hm]
    linarith only [hxy,mul_le_mul_of_nonneg_left hy (abs_nonneg x)]
  rw [U,max_eq_right he]

theorem mark_nonneg (x y : ℝ) : 0 ≤ mark x y := by unfold mark; split <;> norm_num

theorem fee_lower (k : ℝ) (z : Torus) : U k (v k z (-1)) * U k (v k z 0) ≤ fee k z :=
  le_add_of_nonneg_left (mul_nonneg (by norm_num) (add_nonneg (mark_nonneg _ _) (mark_nonneg _ _)))

theorem fee_nonneg (hk : 1550 ≤ K k) (z : Torus) : 0 ≤ fee k z :=
  (mul_nonneg (U_pos hk _).le (U_pos hk _).le).trans (fee_lower _ _)

theorem fee_shift (k : ℝ) (z : Torus) (j : ℤ) :
    fee k (torusIter k j z) =
      12*(mark (v k z j) (v k z (j-1))+mark (v k z j) (v k z (j+1))) +
      U k (v k z (j-1))*U k (v k z j) := by
  simp only [fee,v_shift,zero_add,add_comm (-1:ℤ),add_comm (1:ℤ),sub_eq_add_neg]

theorem unmarked (hk : 1550 ≤ K k) {j : ℤ} (he : fee k (torusIter k j z) < 12) :
    4*W (v k z (j-1)) < |v k z j| ∧ 4*W (v k z (j+1)) < |v k z j| := by
  rw [fee_shift] at he
  have hn := mul_nonneg (U_pos hk (v k z (j-1))).le (U_pos hk (v k z j)).le
  constructor
  · by_contra! h
    rw [show mark (v k z j) (v k z (j-1)) = 1 from ite_eq_left h] at he
    linarith only [he,hn,mark_nonneg (v k z j) (v k z (j+1))]
  by_contra! h
  rw [show mark (v k z j) (v k z (j+1)) = 1 from ite_eq_left h] at he
  linarith only [he,hn,mark_nonneg (v k z j) (v k z (j-1))]

theorem separated (hx : 4*W y < |x|) (hy : 4*W x < |y|) : 4 ≤ |x| * |y| := by
  rcases le_total 1 |y| with h|h
  · rw [W_of_one h,mul_one_div,div_lt_iff₀ (zero_lt_one.trans_le h)] at hx
    exact hx.le
  rw [W,max_eq_left h] at hx
  have hp : 1 ≤ |x| := by norm_num at hx; linarith only [hx]
  rw [W_of_one hp,mul_one_div,div_lt_iff₀ (zero_lt_one.trans_le hp),mul_comm] at hy
  exact hy.le

theorem v_le_M (hk : 1550 ≤ K k) (z : Torus) (i : ℤ) : |v k z i| ≤ M k :=
  (v_le (kick_pos hk).le z i).trans (by rw [M_eq]; linarith)

theorem pair_fee (hk : 1550 ≤ K k) {j : ℤ}
    (h₁ : fee k (torusIter k j z) < 12) (h₂ : fee k (torusIter k (j+1) z) < 12) :
    4 ≤ |v k z j| * |v k z (j+1)| ∧
    4/(|v k z j| * |v k z (j+1)|)/log (M k) ≤ fee k (torusIter k (j+1) z) := by
  have hl := (unmarked hk h₂).1
  rw [add_sub_cancel_right] at hl
  have he := separated (unmarked hk h₁).2 hl
  refine ⟨he,le_trans ?_ (fee_lower _ _)⟩
  simp only [v_shift,zero_add,show -1+(j+1) = j by omega]
  rw [U_recip hk (v_le_M hk z (j+1)) he,
    U_recip hk (v_le_M hk z j) (by rw [mul_comm]; exact he),one_div_mul_one_div]
  rw [div_le_iff₀ (by linarith only [log_M_gt hk] : 0 < log (M k)),
    div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right (by linarith only [log_M_gt hk]) (by positivity)

theorem ell_le_one (hk : 1550 ≤ K k) (z : Torus) (i : ℤ) :
    ell k (torusIter k i z) ≤ 1 := by
  have hm := log_pos (base_one hk)
  rw [ell_shift,div_le_one hm]
  rcases (abs_nonneg (v k z i)).eq_or_lt with h|h
  · rw [← h,log_zero]; exact hm.le
  exact log_le_log h (v_le_M hk z i)

end StandardMapModerateThreshold.Det
