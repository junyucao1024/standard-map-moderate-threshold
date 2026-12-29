module

public import StandardMapModerateThreshold.Long.Clear

/-!
# Logarithmic determinant surplus at positive distance
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Long

open Real Finset OAI.StandardMapEntropy

variable {k u v : ℝ} {n : ℕ}

theorem det_surplus (hk : 1550 ≤ K k) (hu : (n:ℝ) ≤ 2*u) :
    Short.detLog k u ≤ u + 1 / (M k ^ n * log (M k)) := by
  have hl : 0 < log (M k) := by linarith only [log_M_gt hk]
  have hm : 1 ≤ M k := by rw [M_eq]; linarith only [hk]
  have hm' : 0 < M k := zero_lt_one.trans_le hm
  have hh := log_le_sub_one_of_pos (show 0 < (M k ^ u + M k ^ (-u))/M k ^ u by positivity)
  rw [log_div (by positivity) (by positivity), log_rpow hm',add_div,div_self (by positivity),
    add_sub_cancel_left,← rpow_sub hm'] at hh
  have he := rpow_le_rpow_of_exponent_le hm (show -u-u ≤ -(n:ℝ) by linarith only [hu])
  rw [rpow_neg hm'.le,rpow_natCast,← one_div] at he
  rw [Short.detLog,div_mul_eq_div_div,div_le_iff₀ hl,add_mul,div_mul_cancel₀ _ hl.ne']
  exact sub_le_iff_le_add'.mp (hh.trans he)

theorem det_cut (hk : 10000 ≤ K k) (hv : 0.825 ≤ v) (hu : 0 ≤ u)
    (hh : u ≤ 0.77*v) : Short.detLog k u ≤ 0.77*v + 0.00005 := by
  have hk' : 1550 ≤ K k := by linarith only [hk]
  rcases le_total u 0.5 with h|h
  · exact (Short.detLog_le hk' hu).trans (by linarith only [h,hv])
  have hw : 10000 ≤ M k := by rw [M_eq]; linarith only [hk]
  have hd := det_surplus (n := 1) hk' (by push_cast; linarith only [h])
  rw [pow_one] at hd
  have he : 1 / (M k * log (M k)) ≤ 1 / (10000 * 7) :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (mul_le_mul hw (log_M_gt hk').le (by norm_num) (by linarith only [hw]))
  linarith only [hd,he,hh]

end StandardMapModerateThreshold.Long
