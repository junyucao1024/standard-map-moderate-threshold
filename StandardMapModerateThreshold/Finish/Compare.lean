module

public import StandardMapModerateThreshold.Finish.Plan

/-!
# Logarithmic growth and the slightly enlarged measurement interval
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Finish

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x v : ℝ}

theorem log_top : log 185000 ≤ 12.5 := by
  rw [log_le_iff_le_exp (by norm_num),show (12.5:ℝ)=12+0.5 by norm_num,exp_add,
    show (12:ℝ)=(12:ℕ)*(1:ℝ) by norm_num,exp_natCast_mul]
  exact le_trans (by norm_num) (mul_le_mul
    (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 12)
    (add_one_le_exp 0.5) (by norm_num) (by positivity))

theorem compare (hk : 1550 ≤ K k) (hv : 0.0084 < v / Relay.unit k)
    (hx : 0 < x) (hd : x ≤ v / Relay.unit k + 0.000011) :
    Trail.tilt₁ * (0.8697 - log v/log (M k)) ≤ point k x := by
  have hp := Relay.unit_pos hk
  have hh : 0 < v / Relay.unit k := lt_trans (by norm_num) hv
  have hu : 0 < v := (div_pos_iff_of_pos_right hp).mp hh
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  have ht := Sharp.log_lower hk
  have hl : 0 < log (M k) := by linarith only [ht]
  have he : 1554/(v / Relay.unit k) = M k / v := by
    unfold Relay.unit; field_simp
  have hs : log (M k / v) / log (M k) = 1 - log v/log (M k) := by
    rw [log_div hm.ne' hu.ne',sub_div,div_self hl.ne']
  have h₁ : log (M k/v) ≤ 12.5 := by
    apply le_trans _ log_top
    apply log_le_log (div_pos hm hu)
    rw [← he,div_le_iff₀ hh]
    linarith only [hv]
  have h₂ : log (M k/v) ≤ log (max 1 (1554/x)) + 0.0015 := by
    have hn : 0 < max 1 (1554/x) := zero_lt_one.trans_le (le_max_left _ _)
    have hw : M k / v ≤ max 1 (1554/x) * 1.0015 := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by norm_num))
      rw [← he,div_mul_eq_mul_div,div_le_div_iff₀ hh hx]
      linarith only [hd,hv]
    have hy := log_le_log (div_pos hm hu) hw
    rw [log_mul hn.ne' (by norm_num : (1.0015:ℝ) ≠ 0)] at hy
    linarith only [hy,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.0015)]
  rw [point,Trail.tilt₁]
  refine le_min ?_ ?_
  · have hr : log (M k / v) / log (M k) ≤ 1.71 :=
      (div_le_iff₀ hl).mpr (by linarith only [h₁,ht])
    linarith only [hr,hs]
  have hb : (log (M k/v)-log (max 1 (1554/x))) / log (M k) ≤ 0.0003 :=
    (div_le_iff₀ hl).mpr (by linarith only [ht,h₂])
  rw [sub_div] at hb
  linarith only [hs,hb]

end StandardMapModerateThreshold.Finish
