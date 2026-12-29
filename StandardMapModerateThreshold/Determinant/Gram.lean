module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Complex.Basic

/-!
# Column distance via a row of the adjugate

The inactive rows of the normal equations are replaced by unit rows.
This keeps a fixed matrix size throughout the deletion argument.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Det

open Matrix
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

def energy (x : ι → ℂ) : ℝ := ∑ j, ‖x j‖^2

theorem energy_nonneg (x : ι → ℂ) : 0 ≤ energy x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_ge (x : ι → ℂ) (j : ι) : ‖x j‖^2 ≤ energy x :=
  Finset.single_le_sum (f := fun i => ‖x i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem energy_pos {x : ι → ℂ} (hx : x ≠ 0) : 0 < energy x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi)) (energy_ge _ i)

theorem energy_dot (x : ι → ℂ) : star x ⬝ᵥ x = (energy x : ℂ) := by
  simp [dotProduct,energy,Complex.conj_mul']

variable [DecidableEq ι]

def normal (C : Matrix ι ι ℂ) (S : Finset ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if i ∈ S then (Cᴴ * C) i j else (Pi.single i 1 : ι → ℂ) j

variable {C : Matrix ι ι ℂ} {S T : Finset ι} {i : ι}

theorem normal_erase (C : Matrix ι ι ℂ) (S : Finset ι) (i : ι) :
    normal C (S.erase i) = (normal C S).updateRow i (Pi.single i 1) := by
  ext j l
  by_cases h : j = i
  · subst j
    simp [normal]
  simp [normal,h]

theorem normal_univ (C : Matrix ι ι ℂ) : normal C Finset.univ = Cᴴ * C := by
  ext i j
  simp [normal]

theorem normal_empty (C : Matrix ι ι ℂ) : normal C ∅ = 1 := by
  ext i j
  simp [normal,Pi.single_apply,Matrix.one_apply,eq_comm]

def active (S : Finset ι) (x : ι → ℂ) := ∀ i ∉ S, x i = 0

omit [DecidableEq ι] [Fintype ι] in
theorem active.mono {x : ι → ℂ} (h : active T x) (ht : T ⊆ S) : active S x :=
  fun i hi => h i (fun he => hi (ht he))

theorem normal_in {j : ι} (hj : j ∈ S) (x : ι → ℂ) :
    (normal C S *ᵥ x) j = ((Cᴴ * C) *ᵥ x) j := by
  simp [normal,mulVec,hj]

theorem normal_out {j : ι} (hj : j ∉ S) (x : ι → ℂ) : (normal C S *ᵥ x) j = x j := by
  simp [normal,mulVec,hj]

theorem normal_dot {x : ι → ℂ} (hx : active S x) (y : ι → ℂ) :
    star x ⬝ᵥ (normal C S *ᵥ y) = star (C *ᵥ x) ⬝ᵥ (C *ᵥ y) := by
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S
  · rw [normal_in hj]
  simp [hx j hj]

def candidate (C : Matrix ι ι ℂ) (S : Finset ι) (i : ι) : ι → ℂ :=
  (normal C (S.erase i)).det⁻¹ • (normal C S).adjugate.col i

theorem candidate_eq (ht : (normal C (S.erase i)).det ≠ 0) : candidate C S i i = 1 := by
  rw [candidate,Pi.smul_apply,smul_eq_mul,col_apply,adjugate_apply,← normal_erase,inv_mul_cancel₀ ht]

theorem candidate_equation (C : Matrix ι ι ℂ) (S : Finset ι) (i : ι) :
    normal C S *ᵥ candidate C S i =
      Pi.single i ((normal C S).det / (normal C (S.erase i)).det) := by
  rw [candidate,mulVec_smul]
  ext j
  rw [Pi.smul_apply,smul_eq_mul,show (normal C S *ᵥ (normal C S).adjugate.col i) j =
    (normal C S * (normal C S).adjugate) j i by rfl,mul_adjugate]
  simp [Pi.single_apply,Matrix.one_apply,div_eq_mul_inv,mul_comm]

theorem candidate_active (hi : i ∈ S) : active S (candidate C S i) := by
  intro j hj
  have he : j ≠ i := fun h => hj (h.symm ▸ hi)
  rw [← normal_out (C := C) hj (candidate C S i),candidate_equation,Pi.single_eq_of_ne he]

theorem candidate_value (hi : i ∈ S) (ht : (normal C (S.erase i)).det ≠ 0) :
    (energy (C *ᵥ candidate C S i) : ℂ) = (normal C S).det / (normal C (S.erase i)).det := by
  rw [← energy_dot,← normal_dot (candidate_active hi),candidate_equation,dotProduct_single,
    Pi.star_apply,candidate_eq ht,star_one,one_mul]

theorem candidate_energy_pos (hc : IsUnit C) (ht : (normal C (S.erase i)).det ≠ 0) :
    0 < energy (C *ᵥ candidate C S i) := by
  apply energy_pos
  intro h
  rw [← C.mulVec_zero] at h
  have he := Matrix.mulVec_injective_of_isUnit hc h
  have hi := candidate_eq ht
  rw [he] at hi
  exact zero_ne_one hi

theorem normal_ne (hc : IsUnit C) (S : Finset ι) : (normal C S).det ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => simp [normal_empty]
  | @insert i S hi ih =>
    have ht : (normal C ((insert i S).erase i)).det ≠ 0 := by simpa [hi] using ih
    have he := candidate_value (Finset.mem_insert_self i S) ht
    exact (div_ne_zero_iff.mp (he ▸ Complex.ofReal_ne_zero.mpr
      (candidate_energy_pos hc ht).ne' : (normal C (insert i S)).det /
        (normal C ((insert i S).erase i)).det ≠ 0)).1

omit [DecidableEq ι] in
theorem energy_orthogonal {x y : ι → ℂ} (h : star x ⬝ᵥ y = 0) :
    energy (x+y) = energy x + energy y := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← energy_dot,← energy_dot,← energy_dot,star_add,
    add_dotProduct,dotProduct_add,dotProduct_add,h,star_dotProduct y x,h,star_zero,
    add_zero,zero_add]

omit [DecidableEq ι] in
theorem energy_smul (c : ℂ) (x : ι → ℂ) : energy (c • x) = ‖c‖^2 * energy x := by
  simp [energy,mul_pow,Finset.mul_sum]

theorem candidate_min (hc : IsUnit C) (hi : i ∈ S) {x : ι → ℂ} (hx : active S x) :
    ‖x i‖^2 * energy (C *ᵥ candidate C S i) ≤ energy (C *ᵥ x) := by
  let w := candidate C S i
  let y := x - x i • w
  have he : y i = 0 := by simp [y,w,candidate_eq (normal_ne hc _)]
  have hs : active S y := fun j hj => by
    rw [show y j = x j-x i*w j from rfl,hx j hj,
      show w j = 0 from candidate_active hi j hj,mul_zero,sub_zero]
  have ho : star (C *ᵥ y) ⬝ᵥ (C *ᵥ (x i • w)) = 0 := by
    rw [← normal_dot hs,mulVec_smul,dotProduct_smul,candidate_equation,dotProduct_single,
      Pi.star_apply,he,star_zero,zero_mul,smul_zero]
  have ht := energy_orthogonal ho
  rw [← mulVec_add,sub_add_cancel,mulVec_smul,energy_smul] at ht
  rw [ht]
  exact le_add_of_nonneg_left (energy_nonneg _)

def height (C : Matrix ι ι ℂ) (S : Finset ι) (i : ι) := √(energy (C *ᵥ candidate C S i))

def vol (C : Matrix ι ι ℂ) (S : Finset ι) := √‖(normal C S).det‖

theorem height_pos (hc : IsUnit C) (S : Finset ι) (i : ι) : 0 < height C S i :=
  Real.sqrt_pos.mpr (candidate_energy_pos hc (normal_ne hc _))

theorem vol_pos (hc : IsUnit C) (S : Finset ι) : 0 < vol C S :=
  Real.sqrt_pos.mpr (norm_pos_iff.mpr (normal_ne hc _))

theorem height_le (hc : IsUnit C) (hi : i ∈ S) {x : ι → ℂ} (hx : active S x) :
    ‖x i‖ * height C S i ≤ √(energy (C *ᵥ x)) := by
  have h := Real.sqrt_le_sqrt (candidate_min hc hi hx)
  rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)] at h

theorem vol_erase (hc : IsUnit C) (hi : i ∈ S) :
    vol C S = height C S i * vol C (S.erase i) := by
  have he := (eq_div_iff (normal_ne hc _)).mp (candidate_value hi (normal_ne hc _))
  rw [vol,← he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (energy_nonneg _),
    Real.sqrt_mul (energy_nonneg _)]
  rfl

theorem height_mono (hc : IsUnit C) (hi : i ∈ T) (ht : T ⊆ S) :
    height C S i ≤ height C T i := by
  have h := height_le hc (ht hi) ((candidate_active (C := C) hi).mono ht)
  rwa [candidate_eq (normal_ne hc _),norm_one,one_mul] at h

theorem vol_univ (C : Matrix ι ι ℂ) : vol C Finset.univ = ‖C.det‖ := by
  rw [vol,normal_univ,det_mul,det_conjTranspose,norm_mul,norm_star,← sq,
    Real.sqrt_sq (norm_nonneg _)]

end StandardMapModerateThreshold.Det
