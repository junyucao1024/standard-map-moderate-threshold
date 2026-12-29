module

public import StandardMapModerateThreshold.Determinant.Ends
public import StandardMapModerateThreshold.Determinant.Deletion
public import StandardMapModerateThreshold.Comparison.Short

/-!
# Log determinant on an actual orbit segment
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Det

open Matrix
open scoped ComplexConjugate
open Real OAI.StandardMapEntropy

variable {n : ℕ}

theorem segment_unit (w : ℕ → ℝ) (hn : 0 < n) : IsUnit (segment w n) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,← norm_pos_iff,det_norm _ _ hn]
  have hp := (transferProduct_area w n).singular_pair.choose_spec.2.2.2.2
  exact add_pos_of_pos_of_nonneg (by linarith) (by positivity)

theorem detLog_eq {k : ℝ} (hk : 0 ≤ k) (z : Torus) (a : ℤ) (hn : 0 < n) :
    Short.detLog k (productDistance k z a (a+n)) =
      log ‖(segment (torusSegmentCoefficient k z a) n).det‖ / log (M k) := by
  have hm : 0 < M k := (by norm_num : (0:ℝ) < 4).trans_le (growthBase_ge_four k hk)
  have hl : 0 < log (M k) := log_growthBase_pos k hk
  have hp : 0 < ‖torusSegmentTransfer k z a n‖ :=
    zero_lt_one.trans_le (torusSegmentTransfer_norm_bounds k hk z a _).1
  have hd : M k ^ productDistance k z a (a+n) = ‖torusSegmentTransfer k z a n‖ := by
    rw [productDistance_forward,Real.rpow_def_of_pos hm, mul_div_cancel₀ _ hl.ne',Real.exp_log hp]
  rw [Short.detLog,rpow_neg hm.le,hd,det_norm _ _ hn]
  rfl

theorem coefficient_eq (k : ℝ) (z : Torus) (a : ℤ) (i : ℕ) :
    torusSegmentCoefficient k z a (i+1) = v k z (a+i) := by
  simp [torusSegmentCoefficient,v,q,← add_assoc]

end StandardMapModerateThreshold.Det
