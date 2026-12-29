module

public import StandardMapModerateThreshold.High.Regular

/-!
# Bounds on clipped logarithmic rows
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long

variable {k : ℝ} {u : Torus}

theorem high_log (hk : 10000 ≤ K k) : 9.21 < log (M k) := by
  have ht := log_le_log (by norm_num : (0:ℝ)<10000) (show 10000 ≤ M k by
    rw [M_eq]; linarith only [hk])
  have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(3^9/2)/10000)
  rw [log_div (by norm_num) (by norm_num),log_div (by norm_num) (by norm_num),log_pow] at hh
  push_cast at hh
  linarith only [hh,ht,log_two_lt_d9,log_three_gt_d9]

theorem high_floor (hk : 10000 ≤ K k) : 0.825 ≤ log (M k/5)/log (M k) := by
  have hp := high_log hk
  have hm : 10000 ≤ M k := by rw [M_eq]; linarith only [hk]
  have ht := log_le_log (by norm_num : (0:ℝ)<(2*5)^4)
    (by linarith only [hm] : (2*5)^4 ≤ M k)
  rw [log_pow,log_mul (by norm_num) (by norm_num)] at ht
  have hs := log_le_log (by norm_num : (0:ℝ)<5^3) (by norm_num : (5:ℝ)^3 ≤ 2^7)
  rw [log_pow,log_pow] at hs
  push_cast at ht hs
  rw [log_div (by linarith only [hm]) (by norm_num),le_div_iff₀ (by linarith only [hp] : 0 < log (M k))]
  linarith only [ht,hs]

theorem high_rows (hk : 10000 ≤ K k) (u : Torus) :
    Budget (productDistance k u) (rowWeight 5 k u) 0.825 := by
  have hk' := (kick_pos (k := k) (by linarith only [hk])).le
  refine ⟨?_,rowWeight_le hk' (by norm_num) u,rowNorm_le_weight hk' 5 u⟩
  intro i
  apply (high_floor hk).trans
  exact div_le_div_of_nonneg_right
    (log_le_log (by have : 0 < M k := by rw [M_eq]; linarith only [hk]
                    positivity) (le_max_left _ _)) (log_growthBase_pos k hk').le

theorem log_le_step (hk : 0 ≤ k) (u : Torus) (i : ℤ) :
    observe k (ell k) u i ≤ steps (productDistance k u) i := by
  rw [observe,ell_shift]
  change _ ≤ rowNorm k u i
  rcases (abs_nonneg (v k u i)).eq_or_lt with h|h
  · rw [← h,log_zero,zero_div]
    exact (rowNorm_bounds hk u i).1
  rw [rowNorm_eq]
  apply div_le_div_of_nonneg_right _ (log_growthBase_pos k hk).le
  apply log_le_log h
  simpa using (Complex.abs_re_le_norm (transferStep (v k u i) 1)).trans
    ((transferStep (v k u i)).le_opNorm 1)

/-- The loss due to clipping alone, allowing two units in the numerator
of the row weight before taking logarithms. -/
def clip (k : ℝ) (u : Torus) (i : ℤ) :=
  max 0 (log (M k/5)/log (M k) - observe k (ell k) u i)

theorem clip_nn (k : ℝ) (u : Torus) (i : ℤ) : 0 ≤ clip k u i := le_max_left _ _

private theorem log_shift {x L : ℝ} (hx : 2000 ≤ x) (hl : 9.21 < L) :
    log (x+2)/L ≤ log x/L + 0.0002 := by
  have hx' : 0 < x := by linarith only [hx]
  have hu := log_le_sub_one_of_pos (show 0 < (x+2)/x by positivity)
  rw [log_div (by positivity) hx'.ne'] at hu
  have hv : (x+2)/x ≤ 1.001 := (div_le_iff₀ hx').mpr (by linarith only [hx])
  rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ (by linarith only [hl] : 0 < L)]
  linarith only [hu,hv,hl]

theorem weight_le_clip (hk : 10000 ≤ K k) (u : Torus) (i : ℤ) :
    rowWeight 5 k u i ≤ observe k (ell k) u i + clip k u i + 0.0002 := by
  let x := max (M k/5) |v k u i|
  have hx : 2000 ≤ x := (show 2000 ≤ M k/5 by
    rw [M_eq]; linarith only [hk]).trans (le_max_left _ _)
  have hl : 0 < log (M k) := by linarith only [high_log hk]
  have hu : max (M k/5) (|v k u i| + 2) ≤ x+2 := by
    refine max_le ?_ (add_le_add_left (le_max_right _ _) _)
    exact (le_max_left _ _).trans (le_add_of_nonneg_right (by norm_num))
  have hv := log_le_log ((show 0 < |v k u i| + 2 by positivity).trans_le (le_max_right _ _)) hu
  apply (div_le_div_of_nonneg_right hv hl.le).trans
  apply (log_shift hx (high_log hk)).trans
  apply add_le_add_left
  rcases max_choice (M k/5) |v k u i| with h|h
  · rw [show x = _ from h]
    exact sub_le_iff_le_add'.mp (le_max_right 0 _)
  rw [show x = _ from h,observe,ell_shift]
  exact le_add_of_nonneg_right (clip_nn _ _ _)

theorem seg_weight (hk : 10000 ≤ K k) (u : Torus) {a b : ℤ} (hab : a ≤ b) :
    seg (rowWeight 5 k u) a b ≤ seg (observe k (ell k) u) a b +
      seg (clip k u) a b + ((b:ℝ)-a)*0.0002 := by
  rw [← seg_const _ hab,← seg_add,← seg_add]
  exact seg_le fun _ _ _ => weight_le_clip hk u _

end StandardMapModerateThreshold.High
