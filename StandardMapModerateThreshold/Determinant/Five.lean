module

public import StandardMapModerateThreshold.Determinant.Fee

/-!
# A single continuation beyond the two imaginary end rows
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Det

open Matrix
open scoped ComplexConjugate
open Real OAI.StandardMapEntropy

variable {k δ : ℝ} {z : Torus} {n : ℕ} {i : Fin n} {X : ℤ → ℂ}

def continueOne (k : ℝ) (z : Torus) (n : ℕ) (X : ℤ → ℂ) (j : ℤ) :=
  if j = -2 then v k z (-1)*(X (-1)).re - (X 0).re
  else if j = n+1 then v k z n*(X n).re - (X (n-1)).re
  else (X j).re

theorem continue_in {j : ℤ} (hl : -1 ≤ j) (hr : j ≤ n) :
    continueOne k z n X j = (X j).re := by
  rw [continueOne,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem edge_five (h : Chain k z n i δ X) (hk : 1550 ≤ K k) (hd : δ < (M k^5)⁻¹)
    (t : ℤ) (ht : t = -1 ∨ t = 0 ∨ t = n-1 ∨ t = n) :
    |(X t).re| ≤ (M k^2)⁻¹ := by
  have hm := zero_lt_one.trans (base_one hk)
  apply (Complex.abs_re_le_norm _).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [inv_pow,← pow_mul]
  apply (h.edge t ht).trans
  have hh : 762 ≤ M k := by linarith only [base_lower hk]
  apply (mul_le_mul_of_nonneg_right hh h.pos.le).trans
  apply (mul_le_mul_of_nonneg_left hd.le hm.le).trans_eq
  rw [show (5:ℕ) = 2*2+1 by rfl,pow_succ, _root_.mul_inv_rev,mul_inv_cancel_left₀ hm.ne']

theorem continue_cap (h : Chain k z n i δ X) (hk : 1550 ≤ K k) (hd : δ < (M k^5)⁻¹)
    (j : ℤ) : |continueOne k z n X j| ≤ 1 := by
  have hm := zero_lt_one.trans (base_one hk)
  have hu : (M k+1) * (M k^2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    nlinarith only [base_lower hk]
  have hc (s t : ℤ) (hs : s = -1 ∨ s = n) (ht : t = 0 ∨ t = n-1) :
      |v k z s*(X s).re - (X t).re| ≤ 1 := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    apply le_trans _ hu
    rw [add_mul,one_mul]
    exact add_le_add (mul_le_mul (v_le_M hk z _) (edge_five h hk hd _ (by omega))
      (abs_nonneg _) hm.le) (edge_five h hk hd _ (by omega))
  rw [continueOne]
  split
  · exact hc _ _ (Or.inl rfl) (Or.inl rfl)
  split
  · exact hc _ _ (Or.inr rfl) (Or.inr rfl)
  exact (Complex.abs_re_le_norm _).trans (h.cap _)

theorem continue_error (h : Chain k z n i δ X) {j : ℤ} (hl : -1 ≤ j) (hr : j ≤ n) :
    |residual k z (continueOne k z n X) j| ≤ δ := by
  rw [residual,continue_in hl hr]
  rcases hl.eq_or_lt with he|he
  · subst j
    rw [show (-1:ℤ)-1 = -2 by rfl,show (-1:ℤ)+1 = 0 by rfl,
      continue_in (by decide : (-1:ℤ) ≤ 0) (by omega),continueOne,ite_eq_left rfl,
      sub_sub_cancel,sub_self,abs_zero]
    exact h.pos.le
  rcases hr.eq_or_lt with hv|hv
  · subst j
    rw [continue_in (by omega : -1 ≤ (n:ℤ)-1) (by omega),continueOne,
      ite_eq_right (by omega),ite_eq_left rfl,sub_self,abs_zero]
    exact h.pos.le
  rw [continue_in (by omega : -1 ≤ j-1) (by omega),continue_in (by omega) (by omega)]
  exact h.real_error (by omega) hv

theorem Chain.five (h : Chain k z n i δ X) (hk : 1550 ≤ K k) (hd : δ < (M k^5)⁻¹) :
    torusIter k i.val z ∈ R5 k := by
  have ht := h.deep hk (r := 2) hd
  unfold depth at ht
  have hm := base_one hk
  have hδ : δ ≤ (M k^4)⁻¹ :=
    hd.le.trans (inv_anti₀ (pow_pos (zero_lt_one.trans hm) _)
      (pow_le_pow_right₀ hm.le (by decide)))
  refine ⟨fun j => continueOne k z n X (j+i.val),?_,fun j _ _ => continue_cap h hk hd _,?_⟩
  · dsimp only
    rw [zero_add,continue_in (by omega) (by omega),h.center,Complex.one_re]
  intro j hl hr
  rw [residual,v_shift,show (j-1)+(i.val:ℤ) = j+i.val-1 by omega,
    show (j+1)+(i.val:ℤ) = j+i.val+1 by omega]
  exact (continue_error h (j := j+i.val) (by omega) (by omega)).trans hδ

end StandardMapModerateThreshold.Det
