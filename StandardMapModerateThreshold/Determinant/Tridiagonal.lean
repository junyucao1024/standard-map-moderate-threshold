module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Continuant recurrence, with variable bonds and a complex diagonal
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Det

open Matrix
open scoped ComplexConjugate

def tri (d a : ℕ → ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i.val = j.val then d i.val
    else if j.val+1 = i.val then a j.val else if i.val+1 = j.val then a i.val else 0

variable (d a : ℕ → ℂ) (n : ℕ)

theorem tri_leading : (tri d a (n+1)).submatrix Fin.castSucc Fin.castSucc = tri d a n := rfl

theorem tri_diag (i : Fin n) : tri d a n i i = d i.val := by simp [tri]

theorem tri_lower (j : Fin (n+1)) :
    tri d a (n+2) (Fin.last (n+1)) j.castSucc = if j = Fin.last n then a n else 0 := by
  by_cases h : j = Fin.last n
  · subst j; simp [tri]
  have hj : j.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun he => h (Fin.ext he))
  simp [tri,h,show n+1 ≠ j.val by omega,show j.val ≠ n by omega,show n+2 ≠ j.val by omega]

theorem tri_upper (j : Fin (n+1)) :
    tri d a (n+2) j.castSucc (Fin.last (n+1)) = if j = Fin.last n then a n else 0 := by
  by_cases h : j = Fin.last n
  · subst j; simp [tri,show n+1+1 ≠ n by omega]
  have hj : j.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun he => h (Fin.ext he))
  simp [tri,h,show j.val ≠ n+1 by omega,show j.val ≠ n by omega,show n+2 ≠ j.val by omega]

def corner : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  (tri d a (n+2)).submatrix Fin.castSucc (Fin.last n).castSucc.succAbove

theorem corner_column (j : Fin (n+1)) :
    corner d a n j (Fin.last n) = if j = Fin.last n then a n else 0 := by
  rw [corner,submatrix_apply,Fin.succAbove_castSucc_self,Fin.succ_last]
  exact tri_upper _ _ _ _

theorem corner_leading :
    (corner d a n).submatrix Fin.castSucc Fin.castSucc = tri d a n := by
  ext i j
  rw [corner,submatrix_apply,submatrix_apply,Fin.succAbove_of_castSucc_lt _ _
    (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last j))]
  rfl

theorem corner_det :
    (corner d a n).det = a n * (tri d a n).det := by
  rw [det_succ_column _ (Fin.last n),Finset.sum_eq_single (Fin.last n)]
  · rw [corner_column,ite_eq_left rfl,Fin.succAbove_last,corner_leading,
      (show Even ((Fin.last n).val+(Fin.last n).val) from ⟨_,rfl⟩).neg_one_pow,
      one_mul]
  · intro i _ hi
    rw [corner_column,ite_eq_right hi,mul_zero,zero_mul]
  simp

theorem tri_zero : (tri d a 0).det = 1 := by simp

theorem tri_one : (tri d a 1).det = d 0 := by simp [tri_diag]

theorem tri_step :
    (tri d a (n+2)).det =
      d (n+1) * (tri d a (n+1)).det - (a n)^2 * (tri d a n).det := by
  rw [det_succ_row _ (Fin.last (n+1)),Fin.sum_univ_castSucc,
    Finset.sum_eq_single (Fin.last n)]
  · rw [tri_lower,ite_eq_left rfl,tri_diag,Fin.succAbove_last,tri_leading,← corner,corner_det,
      Fin.val_last,Fin.val_castSucc,Fin.val_last,
      (show Even (n+1+(n+1)) from ⟨_,rfl⟩).neg_one_pow,
      (show Odd (n+1+n) from ⟨n,by omega⟩).neg_one_pow]
    ring
  · intro i _ hi
    rw [tri_lower,ite_eq_right hi,mul_zero,zero_mul]
  simp

end StandardMapModerateThreshold.Det
