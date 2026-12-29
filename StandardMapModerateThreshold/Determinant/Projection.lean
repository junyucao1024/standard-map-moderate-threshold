module

public import StandardMapModerateThreshold.Determinant.Gram
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Projection onto the surviving principal minor
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Det

open Matrix
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {C D : Matrix ι ι ℂ} {S T : Finset ι} {i : ι}

theorem height_compare (hc : IsUnit C) (hd : IsUnit D) (hi : i ∈ S)
    (h : ∀ x, active S x → energy (D *ᵥ x) ≤ energy (C *ᵥ x)) :
    height D S i ≤ height C S i := by
  have hx := candidate_active (C := C) hi
  have he := height_le hd hi hx
  rw [candidate_eq (normal_ne hc _),norm_one,one_mul] at he
  exact he.trans (Real.sqrt_le_sqrt (h _ hx))

theorem vol_compare (hc : IsUnit C) (hd : IsUnit D) (S : Finset ι)
    (h : ∀ x, active S x → energy (D *ᵥ x) ≤ energy (C *ᵥ x)) :
    vol D S ≤ vol C S := by
  induction S using Finset.induction_on with
  | empty => simp [vol,normal_empty]
  | @insert i S hi ih =>
    have he := height_compare hc hd (Finset.mem_insert_self i S) h
    have hs := ih (fun x hx => h x (hx.mono (Finset.subset_insert i S)))
    rw [vol_erase hc (Finset.mem_insert_self i S),vol_erase hd (Finset.mem_insert_self i S),
      Finset.erase_insert hi]
    exact mul_le_mul he hs (vol_pos hd _).le (height_pos hc _ _).le

/-- Keep the principal minor and use identity rows elsewhere. -/
def cut (C : Matrix ι ι ℂ) (S : Finset ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if i ∈ S ∧ j ∈ S then C i j else (1 : Matrix ι ι ℂ) i j

theorem cut_active {x : ι → ℂ} (hx : active S x) (j : ι) :
    (cut C S *ᵥ x) j = if j ∈ S then (C *ᵥ x) j else 0 := by
  by_cases h : j ∈ S
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l ∈ S
    · simp [cut,h,hl]
    simp [hx l hl]
  rw [ite_eq_right h]
  have he : cut C S j = (1 : Matrix ι ι ℂ) j := by ext l; simp [cut,h]
  change cut C S j ⬝ᵥ x = 0
  rw [he]
  exact (congrFun (one_mulVec x) j).trans (hx j h)

theorem cut_energy (C : Matrix ι ι ℂ) {x : ι → ℂ} (hx : active S x) :
    energy (cut C S *ᵥ x) ≤ energy (C *ᵥ x) := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [cut_active hx]
  split
  · exact le_rfl
  simp

theorem height_orthogonal (hc : IsUnit (cut C S)) (hi : i ∉ S) (ht : i ∈ T) :
    height (cut C S) T i = 1 := by
  let D := cut C S
  let x := candidate D T i
  have he : D i = (1 : Matrix ι ι ℂ) i := by ext j; simp [D,cut,hi]
  have hl : (D *ᵥ x) i = 1 := by
    change D i ⬝ᵥ x = 1
    rw [he]
    apply (congrFun (one_mulVec x) i).trans
    exact candidate_eq (normal_ne hc _)
  have hu : (D *ᵥ (Pi.single i 1)) = Pi.single i 1 := by
    ext j
    rw [mulVec_single,Pi.smul_apply,MulOpposite.smul_eq_mul_unop]
    simp [D,cut,hi,Pi.single_apply,Matrix.one_apply]
  have hsup : active T (Pi.single i 1 : ι → ℂ) := fun j hj =>
    by simp [show j ≠ i from fun h => hj (h.symm ▸ ht)]
  have hh := height_le hc ht hsup
  change _ ≤ √(energy (D *ᵥ Pi.single i 1)) at hh
  rw [hu] at hh
  have h1 : energy (Pi.single i 1 : ι → ℂ) = 1 := by
    apply Complex.ofReal_injective
    rw [← energy_dot,dotProduct_single]
    simp
  apply le_antisymm
  · simpa [h1] using hh
  have h2 := Real.sqrt_le_sqrt (energy_ge (D *ᵥ x) i)
  rw [hl,norm_one,one_pow,Real.sqrt_one] at h2
  exact h2

theorem cut_volume (hc : IsUnit (cut C S)) (ht : S ⊆ T) :
    vol (cut C S) T = vol (cut C S) S := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : T = S
    · rw [he]
    obtain ⟨i,hi,hj⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne ht (Ne.symm he))
    rw [vol_erase hc hi,height_orthogonal hc hj hi,one_mul]
    exact ih _ (Finset.erase_ssubset hi) (Finset.subset_erase.mpr ⟨ht,hj⟩)

theorem principal_le (hc : IsUnit C) (S : Finset ι) :
    ‖(cut C S).det‖ ≤ vol C S := by
  by_cases hd : IsUnit (cut C S)
  · rw [← vol_univ,cut_volume hd (Finset.subset_univ S)]
    exact vol_compare hc hd _ (fun _ => cut_energy _)
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,not_not] at hd
  rw [hd,norm_zero]
  exact (vol_pos hc _).le

end StandardMapModerateThreshold.Det
