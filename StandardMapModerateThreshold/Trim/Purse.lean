module

public import StandardMapModerateThreshold.Balance.Purse
public import StandardMapModerateThreshold.Trim.Cost

/-!
# The improved payment in a short prefix
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Balance

open Real MeasureTheory Set Filter Long OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k : ℝ} {g : ℤ → ℝ}
variable {i : ℕ} {a b : ℤ}

def shortExtras (k : ℝ) (U : Torus) (i : ℤ) := clipped k U i + Trim.debit k U i

def shortPurse (k : ℝ) (U : Torus) (i : ℤ) :=
  Trail.smallPart k U i + Trim.debit k U i

theorem ae_shortPurse (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    ∀ᵐ U ∂OAI.StandardMapEntropy.area, Purse (productDistance k U)
      (rowWeight 6 k U) (peaks k U) (shortExtras k U) (shortPurse k U) 0.00682 false := by
  filter_upwards [Trail.small_bound hk hu] with U hc
  have hd := (process hk).path U
  have hw := rows_bound hk U
  have hn : ∀ i, 0 ≤ Trim.debit k U i := fun _ => Trim.effective_nn hk
  refine ⟨hw,fun i => add_nonneg (le_max_left ..) (hn i),peaks_nn _ _,
    fun i => add_nonneg (Trail.cut_nn _ _) (hn i),?_,fun h => forced hk h hw,?_⟩
  · intro a b hab
    unfold shortPurse shortExtras clipped
    rw [seg_add,seg_add,ite_eq_right Bool.false_ne_true]
    linarith only [hc a b hab]
  intro a b hab hn ht h
  have hh : (a:ℝ)+1 ≤ b := by exact_mod_cast (by omega : a+1 ≤ b)
  have hl : 0.756 ≤ seg (rowWeight 6 k U) a b := by linarith only [hw.lower hab.le,hh]
  simp only [prefixRate,missingRate,Bool.false_eq_true,ite_false] at h ⊢
  rcases eq_or_ne b (a+1) with rfl|he
  · rw [ite_eq_left rfl,seg_one,seg_one]
    rw [seg_one] at h
    have hs := High.log_le_step (kick_pos hk).le U a
    change plain k U a ≤ productDistance k U a (a+1) at hs
    unfold shortPurse
    linarith only [hw.floor a,hs,h,Trail.b_le hk U a,show 0 ≤ Trim.debit k U a from Trim.effective_nn hk]
  rw [ite_eq_right he]
  have hm := Trim.clear hk hab hn ht
  unfold shortPurse
  rw [seg_add]
  have hu' := seg_le (a:=a) (b:=b) (g:=fun i => plain k U i+Trail.smallPart k U i+0.001053)
    (fun i _ _ => Trail.b_le hk U i)
  rw [seg_add,seg_add,seg_const _ hab.le] at hu'
  linarith only [hu',hm,det_cut_loose (i:=(b-a).toNat) hk hl (hd.nonneg a b) h.le,hw.lower hab.le,hh]

end StandardMapModerateThreshold.Balance
