module

public import StandardMapModerateThreshold.Balance.Rows

/-!
# The reversible budget almost everywhere on the physical orbit
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Balance

open Real MeasureTheory Set Filter Long OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k : ℝ}
variable {i : ℕ} {a b : ℤ}
variable {U : Torus}

def full (k : ℝ) := observe k (Trail.fullError k)
def clipped (k : ℝ) := observe k (Trail.cutError k)
def extras (k : ℝ) (U : Torus) (i : ℤ) := clipped k U i + Bridge.debit k U i

theorem floor (hk : 1550 ≤ K k) : 0.756 ≤ log (M k/6)/log (M k) := by
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  have ht := Sharp.log_lower hk
  rw [log_div hm.ne' (by norm_num),le_div_iff₀ (by linarith only [ht] : 0 < log (M k)),
    show (6:ℝ) = 2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith only [ht,log_two_lt_d9,log_three_lt_d9]

theorem rows_bound (hk : 1550 ≤ K k) (U : Torus) :
    Budget (productDistance k U) (rowWeight 6 k U) 0.756 := by
  have hp := (kick_pos hk).le
  refine ⟨?_,rowWeight_le hp (by norm_num) U,rowNorm_le_weight hp 6 U⟩
  intro i
  apply (floor hk).trans
  exact div_le_div_of_nonneg_right
    (log_le_log (by have : 0 < M k := by rw [M_eq]; linarith only [hk]
                    positivity) (le_max_left _ _)) (log_growthBase_pos k hp).le

theorem ae_regular (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    ∀ᵐ U ∂OAI.StandardMapEntropy.area, Regular (log (M k)) (productDistance k U)
      (rowWeight 6 k U) (full k U) (clipped k U) (peaks k U) (extras k U) := by
  filter_upwards [Trail.full_bound hk hu,Trail.cut_bound hk hu] with U hf hc
  have hd := (process hk).path U
  have hp : ∀ a b, seg (plain k U) a b ≤ seg (steps (productDistance k U)) a b :=
    fun _ _ => seg_le fun i _ _ => High.log_le_step (kick_pos hk).le _ _
  have he : ∀ i, 0 ≤ clipped k U i := fun _ => Trail.cut_nn _ _
  refine ⟨hd,rows_bound hk U,fun _ => Trail.full_nn _ _,he,peaks_nn _ _,
    fun i => add_nonneg (he i) (Bond.physical_nn hk),fun h => by rw [mul_comm]; exact (hf _ _ h).trans (hp _ _),?_,?_⟩
  · intro a b hab
    have hh : (a:ℝ) ≤ b := by exact_mod_cast hab
    unfold clipped
    linarith only [hh,hc a b hab,hp a b]
  intro a b hab hn ht
  have hh : (a:ℝ) ≤ b := by exact_mod_cast hab.le
  have hm := (Bridge.clear hk hab hn ht).trans (Short.detLog_le hk (hd.nonneg a b))
  unfold extras clipped
  rw [seg_add]
  linarith only [hc a b hab.le,hm,hh]

end StandardMapModerateThreshold.Balance
