module

public import StandardMapModerateThreshold.Determinant.Projection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Deletion at a least column distance and a second round of arbitrary deletions
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Det

open Matrix
open scoped ComplexConjugate
open Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {C : Matrix ι ι ℂ} {S T : Finset ι} {i : ι}

structure Pivot (C : Matrix ι ι ℂ) (i : ι) (δ : ℝ) (x : ι → ℂ) : Prop where
  pos : 0 < δ
  normalized : x i = 1
  cap : ∀ j, ‖x j‖ ≤ 1
  residual : energy (C *ᵥ x) = δ^2

def Stable (C : Matrix ι ι ℂ) (S : Finset ι) (ρ : ℝ) := ∀ i ∈ S, ρ ≤ height C S i

theorem least_pivot (hc : IsUnit C) (hi : i ∈ S)
    (hl : ∀ j ∈ S, height C S i ≤ height C S j) :
    Pivot C i (height C S i) (candidate C S i) := by
  have hu := candidate_active (C := C) hi
  refine ⟨height_pos hc _ _,candidate_eq (normal_ne hc _),?_,(Real.sq_sqrt (energy_nonneg _)).symm⟩
  intro j
  by_cases hj : j ∈ S
  · apply le_of_mul_le_mul_right _ (height_pos hc S j)
    rw [one_mul]
    exact (height_le hc hj hu).trans (hl j hj)
  simp [hu _ hj]

theorem exists_pivot (hc : IsUnit C) {ρ : ℝ} (h : ¬ Stable C S ρ) :
    ∃ i ∈ S, height C S i < ρ ∧ Pivot C i (height C S i) (candidate C S i) := by
  unfold Stable at h
  push Not at h
  obtain ⟨j,hj,h⟩ := h
  obtain ⟨i,hi,hl⟩ := Finset.exists_min_image S (height C S) ⟨j,hj⟩
  exact ⟨i,hi,(hl j hj).trans_lt h,least_pivot hc hi hl⟩

/-- Work in an arbitrary logarithmic base by dividing all log volumes by a
positive scale. The `price` includes all charges used for the first round. -/
theorem delete_small (hc : IsUnit C) {ρ L B : ℝ} (price : ι → ℝ)
    (hp : ∀ i δ x, Pivot C i δ x → δ < ρ → price i ≤ log δ / L)
    (h : ∀ S, Stable C S ρ → ∑ i ∈ S, price i ≤ log (vol C S) / L + B) :
    ∑ i, price i ≤ log ‖C.det‖ / L + B := by
  rw [← vol_univ]
  suffices ∀ S : Finset ι, ∑ i ∈ S, price i ≤ log (vol C S) / L + B from this _
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : Stable C S ρ
    · exact h S he
    obtain ⟨i,hi,hδ,hw⟩ := exists_pivot hc he
    have ht := ih _ (Finset.erase_ssubset hi)
    rw [← Finset.add_sum_erase S price hi,vol_erase hc hi,
      log_mul (height_pos hc _ _).ne' (vol_pos hc _).ne',add_div,add_assoc]
    exact add_le_add (hp _ _ _ hw hδ) ht

theorem Stable.mono (hc : IsUnit C) {ρ : ℝ} (hs : Stable C S ρ) (ht : T ⊆ S) :
    Stable C T ρ :=
  fun i hi => (hs i (ht hi)).trans (height_mono hc hi ht)

theorem delete_more (hc : IsUnit C) {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hs : Stable C S ρ) (ht : T ⊆ S) :
    (∑ _i ∈ S \ T, log ρ / L) + log (vol C T) / L ≤ log (vol C S) / L := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S = T
    · simp [he]
    obtain ⟨i,hi,hj⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne ht (Ne.symm he))
    have ht' : T ⊆ S.erase i := Finset.subset_erase.mpr ⟨ht,hj⟩
    have h := ih _ (Finset.erase_ssubset hi) (hs.mono hc (Finset.erase_subset _ _)) ht'
    have hi' : i ∈ S \ T := Finset.mem_sdiff.mpr ⟨hi,hj⟩
    have he' : (S \ T).erase i = S.erase i \ T := by ext; simp [and_assoc]
    rw [← Finset.add_sum_erase _ _ hi',he',add_assoc,vol_erase hc hi,
      log_mul (height_pos hc _ _).ne' (vol_pos hc _).ne',add_div]
    exact add_le_add (div_le_div_of_nonneg_right (log_le_log hρ (hs i hi)) hL.le) h

end StandardMapModerateThreshold.Det
