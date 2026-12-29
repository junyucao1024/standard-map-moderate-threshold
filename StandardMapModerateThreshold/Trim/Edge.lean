module

public import StandardMapModerateThreshold.Bond.Price

/-!
# An endpoint estimate at the short observation horizon
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Trim

open Real MeasureTheory Set Filter Det
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y d r δ P : ℝ} {j n : ℕ} {Z : Torus} {I : Fin n} {U : Fin n → ℂ} {c e : ℤ}

def tolerance (k : ℝ) := (18*M k)⁻¹

def strength (k : ℝ) := exp (-1.4 * log (M k))

def wide (k : ℝ) := peak k 3 3 (fun _ => tolerance k)

theorem tolerant (hk : 1550 ≤ K k) : strength k ≤ tolerance k := by
  have hm := zero_lt_one.trans (base_one hk)
  rw [strength, tolerance, ← exp_log (show 0 < (18*M k)⁻¹ by positivity), exp_le_exp,
    log_inv, log_mul (by norm_num) hm.ne']
  have hu : log 18 ≤ 2.9 := by
    rw [show (18:ℝ) = 2*3^2 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
    push_cast
    linarith only [log_two_lt_d9,log_three_lt_d9]
  linarith only [Sharp.log_lower hk,hu]

theorem tolerance_cap (hk : 1550 ≤ K k) : tolerance k ≤ 0.000036 := by
  unfold tolerance
  rw [← one_div,div_le_iff₀ (by linarith only [base_lower hk] : 0 < 18*M k)]
  linarith only [base_lower hk]

theorem edge (h : Pivot (block k Z n) I δ U) (hn : n ≤ 304) (he : c = 0 ∨ c = n-1) :
    ‖Det.extend U c‖^2 ≤ 17.44*δ := by
  have he' : √(n:ℝ) ≤ 17.44 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, (show (n:ℝ) ≤ 304 by exact_mod_cast hn).trans (by norm_num)⟩
  have hb := h.boundary.trans (mul_le_mul_of_nonneg_right he' h.pos.le)
  have hi := I.isLt
  rcases he with rfl|rfl
  · rw [Det.extend,ite_eq_right (by decide),ite_eq_right (by omega)]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hb
  rw [Det.extend,ite_eq_right (by omega),ite_eq_right (by omega)]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans hb

section

open scoped ComplexConjugate
open Complex

private theorem bound_im (x y : ℝ) (P : ℂ) (hx : ‖P‖ ≤ 0.027)
    (h : ‖((x:ℂ) - y*Complex.I)*P - 1‖ ≤ d) :
    |P.im| ≤ |y| * ‖P‖^2 + d*0.027 := by
  have hb := Complex.abs_im_le_norm ((((x:ℂ) - y*Complex.I)*P - 1) * conj P)
  rw [norm_mul, Complex.norm_conj] at hb
  have hi := hb.trans (mul_le_mul h hx (norm_nonneg _) ((norm_nonneg _).trans h))
  rw [sub_mul,mul_assoc,mul_conj,one_mul,sub_im,mul_im,ofReal_im,mul_zero,zero_add,
    sub_im,ofReal_im,mul_im,ofReal_re,I_im,mul_one,ofReal_im,zero_mul,add_zero,
    zero_sub,ofReal_re,conj_im,neg_mul,sub_neg_eq_add,neg_add_eq_sub] at hi
  have hm := abs_sub_le P.im (y*normSq P) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (Complex.normSq_nonneg _)] at hm
  rw [Complex.sq_norm,add_comm]
  exact hm.trans (add_le_add hi le_rfl)

theorem im_first {P : ℂ} (hx : ‖P‖ ≤ 0.027) (he : ‖P‖^2 ≤ 17.44*d)
    (h : ‖(x : ℂ)*P - Complex.I*P - 1‖ ≤ d) : |P.im| ≤ 17.467*d := by
  have ht := bound_im x 1 P hx (d := d) (by simpa [sub_mul] using h)
  rw [abs_one,one_mul] at ht
  linarith only [he,ht]

end

open Bond (EndAt beyond beyond_in beyond_error inside)

theorem first (h : EndAt n c e) (hk : 1550 ≤ K k)
    (hp : Pivot (block k Z n) I δ U) (hn : n ≤ 304) (hd : δ ≤ tolerance k)
    (hi : c+e = I.val) : |beyond k Z n (Det.extend U) (c-e-e)| ≤ 1 := by
  have hc := hp.chain (by omega)
  have hx := h.head hc
  rw [hi,hc.center] at hx
  have hb := edge hp hn (c := c) (by unfold EndAt at h; omega)
  have hw : ‖Det.extend U c‖ ≤ 0.027 := le_of_sq_le_sq
    (by linarith only [hb,hd,tolerance_cap hk]) (by norm_num)
  have ht := im_first hw hb hx
  have hm := zero_lt_one.trans (base_one hk)
  rw [tolerance,← one_div,le_div_iff₀ (by positivity)] at hd
  exact (h.next_le hk hc).trans
    (by linarith only [hd,hw,mul_le_mul_of_nonneg_left ht hm.le])

variable {X : ℤ → ℂ}
private theorem peak_of_cap (h : Chain k Z n I δ X) {r : ℕ}
    (hl : (r:ℤ) ≤ I.val+3) (hr : (I.val:ℤ)+r ≤ n+2)
    (cap : ∀ j : ℤ, (I.val:ℤ) - r ≤ j → j ≤ (I.val:ℤ)+r → |beyond k Z n X j| ≤ 1)
    (ha : δ ≤ x) :
    torusIter k I.val Z ∈ peak k r r (fun _ => x) := by
  refine ⟨fun j => beyond k Z n X (j+I.val),?_,fun j hj hj' => cap _ (by omega) (by omega),?_⟩
  · dsimp only
    rw [zero_add,beyond_in (by omega) (by omega),h.center,Complex.one_re]
  intro j hj hj'
  rw [residual,v_shift,show (j-1)+(I.val:ℤ) = j+I.val-1 by omega,
    show (j+1)+(I.val:ℤ) = j+I.val+1 by omega]
  exact (beyond_error h (c := j+I.val) (by omega) (by omega)).trans ha

/-- A pivot supported away from the two next-to-extreme sites requires
no extension beyond the first ghost row. -/
theorem interior_wide (hk : 1550 ≤ K k) (hp : Pivot (block k Z n) I δ U)
    (hn : n ≤ 580000) (hd : δ ≤ tolerance k)
    (hi : I.val ≠ 1) (hi' : I.val ≠ n-2) : torusIter k I.val Z ∈ wide k := by
  have h := hp.chain (by omega)
  have hh : (I.val:ℤ) ≠ 0 ∧ (I.val:ℤ) ≠ n-1 := by
    have he : √(n:ℝ) ≤ 762 := Real.sqrt_le_iff.mpr
      ⟨by norm_num, (show (n:ℝ) ≤ 580000 by exact_mod_cast hn).trans (by norm_num)⟩
    have hb := hp.boundary.trans (mul_le_mul_of_nonneg_right he hp.pos.le)
    rw [← not_or]
    intro ht'
    have ht : ‖Det.extend U I.val‖ ^ 2 ≤ 762 * δ := by
      rcases ht' with ht'|ht'
      · rw [ht',Det.extend,ite_eq_right (by decide),ite_eq_right (by omega)]
        exact (le_add_of_nonneg_right (sq_nonneg _)).trans hb
      rw [ht',Det.extend,ite_eq_right (by omega),ite_eq_right (by omega)]
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans hb
    rw [h.center,norm_one] at ht
    linarith only [ht,hd,tolerance_cap hk]
  apply peak_of_cap h (by omega) (by omega) _ hd
  intro j hl hr
  exact inside h (by omega) (by omega)

theorem three (hk : 1550 ≤ K k) (hp : Pivot (block k Z n) I δ U) (hn : n ≤ 304)
    (hd : δ ≤ tolerance k) : torusIter k I.val Z ∈ wide k := by
  have h := hp.chain (by omega)
  have hh : (I.val:ℤ) ≠ 0 ∧ (I.val:ℤ) ≠ n-1 := by
    rw [← not_or]
    intro he
    have hb := edge hp hn he
    rw [h.center,norm_one] at hb
    linarith only [hb,hd,tolerance_cap hk]
  apply peak_of_cap h (by omega) (by omega) _ hd
  intro j hl hr
  have h₀ : EndAt n 0 1 := .inl ⟨rfl,rfl⟩
  have h₁ : EndAt n (n-1) (-1) := .inr ⟨rfl,rfl⟩
  rcases lt_or_ge j (-1) with he|he
  · rw [show j = 0-1-1 by omega]
    exact first h₀ hk hp hn hd (by omega)
  rcases le_or_gt j n with hs|hs
  · exact inside h he hs
  rw [show j = n-1-(-1)-(-1) by omega]
  exact first h₁ hk hp hn hd (by omega)

end StandardMapModerateThreshold.Trim
