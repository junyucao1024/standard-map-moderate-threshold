module

public import StandardMapModerateThreshold.Determinant.Tridiagonal
public import OAI.Dynamics.StandardMap.TransferCore

/-!
# Two imaginary boundary terms and the exact product norm
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Det

open Matrix
open scoped ComplexConjugate
open OAI.StandardMapEntropy Complex

def first (T : ℂ →L[ℝ] ℂ) : ℂ := ⟨(T 1).re,(T I).re⟩
def second (T : ℂ →L[ℝ] ℂ) : ℂ := ⟨(T 1).im,(T I).im⟩
def ends (T : ℂ →L[ℝ] ℂ) : ℂ := first T - I*second T

theorem ends_sq (T : ℂ →L[ℝ] ℂ) :
    ‖ends T‖^2 = ‖T 1‖^2 + ‖T I‖^2 + 2*wedge (T 1) (T I) := by
  simp [ends,first,second,Complex.sq_norm,normSq_apply,wedge]
  ring

theorem frobenius_sq {T : ℂ →L[ℝ] ℂ} (h : PlaneAreaPreserving T) :
    ‖T 1‖^2 + ‖T I‖^2 = ‖T‖^2 + ‖T‖⁻¹^2 := by
  obtain ⟨u,hu,ht,_⟩ := h.singular_pair
  rw [h.norm_map_sq u hu ht,h.norm_map_sq u hu ht]
  have he : u.re^2+u.im^2 = 1 := by
    rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hu,one_pow]
  simp only [dot,wedge,one_re,one_im,I_re,I_im]
  linear_combination (‖T‖^2+‖T‖⁻¹^2)*he

theorem ends_norm {T : ℂ →L[ℝ] ℂ} (h : PlaneAreaPreserving T) :
    ‖ends T‖ = ‖T‖+‖T‖⁻¹ := by
  have hp : 0 < ‖T‖ := zero_lt_one.trans_le h.singular_pair.choose_spec.2.2.2.2
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [ends_sq,frobenius_sq h,h,show wedge 1 I = 1 by simp [wedge],add_sq]
  linear_combination -2*mul_inv_cancel₀ hp.ne'

variable (v : ℕ → ℝ) (n : ℕ)

def leftDiag (i : ℕ) : ℂ := v (i+1) - (if i = 0 then I else 0)
def diag (i : ℕ) : ℂ := leftDiag v i - (if i+1 = n then I else 0)
def segment := tri (diag v n) (fun _ => -1) n

theorem first_step :
    first (transferProduct v (n+1)) =
      (↑(v (n+1)) : ℂ) * first (transferProduct v n) - second (transferProduct v n) := by
  apply Complex.ext <;> simp [first,second,transferProduct]

theorem second_step :
    second (transferProduct v (n+1)) = first (transferProduct v n) := rfl

theorem left_det : (tri (leftDiag v) (fun _ => -1) n).det = first (transferProduct v n) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [tri_zero]; rfl
  | one =>
    rw [tri_one,first_step]
    change (v 1:ℂ) - I = (v 1:ℂ) * 1 - I
    rw [mul_one]
  | more n ha hb =>
    rw [tri_step,ha,hb,first_step v (n+1),second_step]
    simp [leftDiag]

theorem initial (m : ℕ) (hm : m < n) :
    tri (diag v n) (fun _ => -1) m = tri (leftDiag v) (fun _ => -1) m := by
  ext i j
  simp [tri,diag,show i.val+1 ≠ n by omega]

theorem det_segment (hn : 0 < n) :
    (segment v n).det = ends (transferProduct v n) := by
  obtain _|m := n
  · omega
  rw [ends,second_step,← left_det,← left_det,segment]
  cases m with
  | zero => rw [tri_one,tri_zero,tri_one,diag,ite_eq_left rfl,mul_one]
  | succ m =>
    rw [tri_step,tri_step,initial _ _ _ (by omega),initial _ _ _ (by omega),diag,ite_eq_left rfl]
    ring

theorem det_norm (hn : 0 < n) :
    ‖(segment v n).det‖ = ‖transferProduct v n‖+‖transferProduct v n‖⁻¹ := by
  rw [det_segment _ _ hn,ends_norm (transferProduct_area _ _)]

end StandardMapModerateThreshold.Det
