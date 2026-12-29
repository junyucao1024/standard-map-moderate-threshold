module

public import StandardMapModerateThreshold.Certificate.Region
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Area of a measurable subregion

Apply Tonelli to the actual measurable subset of the chart. The proof
does not require measurability of a chosen field or a measurable choice
of the extremal centers on a horizontal line.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Cert

open Set MeasureTheory Metric
open scoped ENNReal

def cost (n : ℕ) := ENNReal.ofReal (n / (B:ℝ))

theorem cost_add (n k : ℕ) : cost (n+k) = cost n + cost k := by
  have h := B_pos
  rw [cost,Nat.cast_add,add_div,ENNReal.ofReal_add (by positivity) (by positivity)]
  rfl

def span (i : ℤ) := (max 0 i:ℤ) / (B:ℝ)

theorem span_nonneg (i : ℤ) : 0 ≤ span i :=
  div_nonneg (by exact_mod_cast (le_max_left (0:ℤ) i)) B_pos.le

theorem pay_ge (w h : ℤ) : ENNReal.ofReal (span w) * ENNReal.ofReal (span h) ≤
    cost (pay w h) := by
  rw [← ENNReal.ofReal_mul (span_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h₀ : (0:ℤ) < B := by decide
  have hw := le_up_div (max 0 w * max 0 h) B h₀
  have hq : (up (max 0 w * max 0 h) B : ℝ) ≤ (pay w h:ℝ) := by
    unfold pay
    exact_mod_cast Int.self_le_toNat _
  rw [Int.cast_mul] at hw
  apply le_trans _ (div_le_div_of_nonneg_right (hw.trans hq) B_pos.le)
  unfold span
  rw [mul_div_assoc', div_mul_eq_mul_div]

theorem vol_fits (Y : Iv) :
    volume {y | Fits Y y} ≤ ENNReal.ofReal (span Y.len) := by
  have he : {y | Fits Y y} = Icc (Y.lo / (B:ℝ)) (Y.hi / (B:ℝ)) := by
    ext y
    simp only [mem_ofPred_eq,Fits,Box,mem_Icc,div_le_iff₀ B_pos,le_div_iff₀ B_pos,mul_comm y]
  rw [he,Real.volume_Icc,← sub_div]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ B_pos.le
  rw [Iv.len,Int.cast_max,Int.cast_max,Int.cast_sub]
  exact le_max_of_le_right (le_max_right _ _)

theorem area_by_width {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (Y : Iv) (w : ℤ)
    (hy : ∀ p ∈ S, Fits Y p.2)
    (hw : ∀ x y z : ℝ, (x,y) ∈ S → (z,y) ∈ S → B*|z-x| ≤ (w:ℝ)) :
    volume S ≤ cost (pay w Y.len) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS]
  refine le_trans (b := ∫⁻ y : ℝ, {u | Fits Y u}.indicator
    (fun _ => ENNReal.ofReal (span w)) y) (lintegral_mono ?_) ?_
  · intro y
    by_cases h : Fits Y y
    · rw [indicator_of_mem h]
      apply (Real.volume_le_diam _).trans
      rw [ediam_le_iff]
      intro z hz x hx
      rw [edist_dist,Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      rw [span,le_div_iff₀ B_pos,mul_comm]
      exact (hw x y z hx hz).trans (Int.cast_le.mpr (le_max_right _ _))
    rw [indicator_of_notMem h]
    have he : (fun x => (x,y)) ⁻¹' S = ∅ := eq_empty_iff_forall_notMem.mpr
      fun x hx => h (hy (x,y) hx)
    dsimp only
    rw [he,measure_empty]
  · exact (lintegral_indicator_const_le _ _).trans
      ((mul_le_mul_right (vol_fits Y) _).trans (pay_ge _ _))

theorem area_rectangle {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {X Y : Iv}
    (hx : ∀ p ∈ S, Fits X p.1) (hy : ∀ p ∈ S, Fits Y p.2) :
    volume S ≤ cost (pay X.len Y.len) :=
  area_by_width hS _ _ hy fun x y z hp hq => (hx (z,y) hq).le_of_len (hx (x,y) hp)

end StandardMapModerateThreshold.Cert
