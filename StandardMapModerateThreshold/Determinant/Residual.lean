module

public import StandardMapModerateThreshold.Determinant.Identity

/-!
# A residual on every row, including previously deleted rows
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Det

open Matrix
open scoped ComplexConjugate
open Complex

variable {n : ℕ} (u : Fin n → ℂ)

def pad (j : ℤ) : ℂ := if h : 0 ≤ j ∧ j < n then u ⟨j.toNat,by omega⟩ else 0

def extend (j : ℤ) : ℂ :=
  if j = -1 then I * pad u 0 else if j = n then I * pad u (n-1) else pad u j

theorem pad_fin (i : Fin n) : pad u i.val = u i := by simp [pad,i.isLt]

theorem pad_off {j : ℤ} (hj : j < 0 ∨ n ≤ j) : pad u j = 0 :=
  dite_eq_right (by omega)

theorem extend_fin (i : Fin n) : extend u i.val = u i := by
  rw [extend,ite_eq_right (by omega),ite_eq_right (by omega),pad_fin]

theorem extend_pred (i : Fin n) :
    extend u (i.val-1) = pad u (i.val-1)+(if i.val = 0 then I else 0)*u i := by
  rw [extend,ite_eq_right (show (i.val:ℤ)-1 ≠ n by omega)]
  by_cases h : i.val = 0
  · rw [ite_eq_left h,ite_eq_left (by omega),pad_off _ (j := i.val-1) (.inl (by omega)),
      ← pad_fin u i,h,Nat.cast_zero,zero_add]
  rw [ite_eq_right h,ite_eq_right (by omega),zero_mul,add_zero]

theorem extend_next (i : Fin n) :
    extend u (i.val+1) = pad u (i.val+1)+(if i.val+1 = n then I else 0)*u i := by
  rw [extend,ite_eq_right (by omega : (i.val:ℤ)+1 ≠ -1)]
  by_cases h : i.val+1 = n
  · rw [ite_eq_left h,ite_eq_left (by omega),pad_off _ (j := i.val+1) (.inr (by omega)),
      show (n:ℤ)-1 = i.val by omega,pad_fin,zero_add]
  rw [ite_eq_right h,ite_eq_right (by omega),zero_mul,add_zero]

theorem sum_pad (j : ℤ) :
    (∑ l : Fin n, if (l.val:ℤ) = j then u l else 0) = pad u j := by
  by_cases h : 0 ≤ j ∧ j < n
  · let i : Fin n := ⟨j.toNat,by omega⟩
    have hi : (i.val:ℤ) = j := Int.toNat_of_nonneg h.1
    rw [← hi,pad_fin]
    simp [Fin.val_inj]
  rw [pad,dite_eq_right h]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

theorem entry_split (w : ℕ → ℝ) (i j : Fin n) :
    segment w n i j * u j =
    (if j = i then diag w n i.val*u j else 0) -
      (if (j.val:ℤ) = i.val-1 then u j else 0) -
      (if (j.val:ℤ) = i.val+1 then u j else 0) := by
  unfold segment tri
  rw [of_apply]
  by_cases he : i.val = j.val
  · rw [ite_eq_left he,ite_eq_left (Fin.ext he.symm),ite_eq_right (by omega),
      ite_eq_right (by omega),sub_zero,sub_zero]
  rw [ite_eq_right he,ite_eq_right (show j ≠ i by omega)]
  split
  · rw [ite_eq_left (by omega),ite_eq_right (by omega),neg_one_mul,zero_sub,sub_zero]
  split
  · rw [ite_eq_right (by omega),ite_eq_left (by omega),neg_one_mul,sub_zero,zero_sub]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),zero_mul,sub_zero,sub_zero]

theorem equation (w : ℕ → ℝ) (i : Fin n) :
    (segment w n *ᵥ u) i =
    w (i.val+1)*extend u i.val - extend u (i.val-1) - extend u (i.val+1) := by
  change (∑ j : Fin n, segment w n i j * u j) = _
  simp_rw [entry_split,Finset.sum_sub_distrib,sum_pad]
  rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),extend_fin,extend_pred,extend_next,
    diag,leftDiag]
  ring

def flux (j : ℕ) : ℝ := (conj (extend u j) * extend u (j-1)).im

theorem flux_step (w : ℕ → ℝ) (i : Fin n) :
    flux u (i.val+1)-flux u i.val = (conj (u i) * (segment w n *ᵥ u) i).im := by
  rw [equation,flux,flux,Nat.cast_succ,add_sub_cancel_right,extend_fin]
  simp only [mul_im,sub_im,conj_im,conj_re,ofReal_im,mul_re,sub_re]
  ring

theorem flux_start (hn : 0 < n) : flux u 0 = ‖pad u 0‖^2 := by
  have he : extend u 0 = pad u 0 := by rw [extend,ite_eq_right (by decide),ite_eq_right (by omega)]
  rw [flux,Nat.cast_zero,he,zero_sub,extend,ite_eq_left rfl,mul_left_comm,conj_mul']
  simp [← Complex.ofReal_pow]

theorem flux_end (hn : 0 < n) : flux u n = -‖pad u (n-1)‖^2 := by
  have he : extend u (n-1) = pad u (n-1) := by
    rw [extend,ite_eq_right (by omega),ite_eq_right (by omega)]
  rw [flux,he,extend,ite_eq_right (by omega),ite_eq_left rfl,map_mul,conj_I,mul_assoc,conj_mul']
  simp [← Complex.ofReal_pow]

theorem boundary_sum (w : ℕ → ℝ) (hn : 0 < n) :
    ‖pad u 0‖^2+‖pad u (n-1)‖^2 = -∑ i, (conj (u i) * (segment w n *ᵥ u) i).im := by
  simp_rw [← flux_step]
  rw [Fin.sum_univ_eq_sum_range (fun j => flux u (j+1)-flux u j),Finset.sum_range_sub,
    flux_start u hn,flux_end u hn]
  ring

variable {u} {w : ℕ → ℝ} {i : Fin n} {δ : ℝ}

theorem Pivot.row (h : Pivot (segment w n) i δ u) (j : Fin n) :
    ‖(segment w n *ᵥ u) j‖ ≤ δ :=
  le_of_sq_le_sq ((energy_ge _ j).trans_eq h.residual) h.pos.le

theorem Pivot.boundary (h : Pivot (segment w n) i δ u) :
    ‖pad u 0‖^2 + ‖pad u (n-1)‖^2 ≤ √(n:ℝ) * δ := by
  rw [boundary_sum _ _ (Nat.zero_lt_of_lt i.isLt)]
  apply (neg_le_abs _).trans
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ j, ‖(segment w n *ᵥ u) j‖)
  · refine Finset.sum_le_sum fun j _ => (abs_im_le_norm _).trans ?_
    rw [norm_mul,norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (h.cap _)
  have he := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ))
    (fun j => ‖(segment w n *ᵥ u) j‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at he
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) h.pos.le)
  rw [mul_pow,Real.sq_sqrt (by positivity),← h.residual]
  exact he

theorem Pivot.extended_cap (h : Pivot (segment w n) i δ u) (j : ℤ) :
    ‖extend u j‖ ≤ 1 := by
  have hh (t : ℤ) : ‖pad u t‖ ≤ 1 := by
    unfold pad
    split
    · exact h.cap _
    simp
  unfold extend
  split
  · rw [norm_mul,norm_I,one_mul]; exact hh _
  split
  · rw [norm_mul,norm_I,one_mul]; exact hh _
  exact hh _

theorem index {j : ℤ} (h : 0 ≤ j) (h' : j < n) : ∃ l : Fin n, (l.val:ℤ) = j :=
  ⟨⟨j.toNat,by omega⟩,Int.toNat_of_nonneg h⟩

end StandardMapModerateThreshold.Det
