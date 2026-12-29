module

public import StandardMapModerateThreshold.Steer.Count

/-!
# A joint cost with parameter dependent allowances
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (T)
open Survey (Allowance total zero_mem fixed)

variable {k Y Z G P T R : ℝ} {n : ℕ}

/-- The enlarged test only enters the coefficient multiplying the unweighted total. -/
def enlargedLimit (Y Z G P : ℝ) :=
  3.098 * 35334 + 1.022*(1.24*Y+1.88*Z+3150*P+26.54*G) + 201

def fraction (Y Z G P : ℝ) := 1.11/2000^2 * enlargedLimit Y Z G P / 0.6146

def projected (Y G P x : ℝ) := gain x*35334 + fixed Y G P

structure Limits (Y Z G P T R : ℝ) : Prop where
  yn : 0 ≤ Y
  zn : 0 ≤ Z
  gn : 0 ≤ G
  pn : 0 ≤ P
  rate : fraction Y Z G P < 1
  plain : projected Y G P 0 + fraction Y Z G P * T ≤ T
  weighted : projected Y G P 0.715 + fraction Y Z G P * T ≤ R

theorem projected_income (hK : 3130 ≤ K k) (hu : K k ≤ 10000) (hc : LowCrossing k n)
    (h : Allowance k Y Z G P) (l : Limits Y Z G P T R) :
    2000^2 * income k n / n ≤ 1.073/2000^2 * T * R := by
  have hk := preliminary hK
  have hn : 0 < n := lt_of_lt_of_le (by decide) hc.1
  have hL := Survey.overshoot hK hc
  have hw : total k 0 true n ≤ enlargedLimit Y Z G P := by
    unfold enlargedLimit
    exact (h.wide_le hk hu hc.1 l.yn l.zn l.gn l.pn).trans (by gcongr)
  have ht := Survey.total_nn hk zero_mem false n
  have hs := (Survey.coupled hk hn zero_mem (coupling hk)).trans (mul_le_mul_of_nonneg_left
    hw (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.11/2000^2) ht))
  have hq (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      total k x false n ≤ projected Y G P x + fraction Y Z G P * total k 0 false n := by
    apply (h.tally_le hK hu hc.1 hx l.gn l.pn).trans
    unfold projected fraction
    rw [div_mul_eq_mul_div,mul_right_comm _ (enlargedLimit _ _ _ _)]
    rw [add_right_comm (gain x * 35334)]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hL (gain_pos hx))
      (div_le_div_of_nonneg_right hs (by norm_num))) le_rfl
  have hb : total k 0 false n ≤ T := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr l.rate)
    linarith only [hq 0 zero_mem,l.plain]
  have hx : (0.715:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hj : 0 ≤ fraction Y Z G P := by
    have hp := (Survey.total_nn hk zero_mem true n).trans hw
    unfold fraction
    positivity
  have hr : total k 0.715 false n ≤ R := (hq _ hx).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hj)).trans l.weighted)
  have := Survey.total_nn hk hx false n
  apply (income_bound hk hu hn).trans
  have ht₀ := ht.trans hb
  gcongr

end StandardMapModerateThreshold.Steer
