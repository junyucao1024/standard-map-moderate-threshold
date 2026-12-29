module

public import StandardMapModerateThreshold.Bond.Deletion
public import StandardMapModerateThreshold.Determinant.Reduced

/-!
# Real continuation at the two ends of a tridiagonal block
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Bond

open Real Det Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k : ℝ} {j n : ℕ}
variable {δ : ℝ} {Z : Torus} {I : Fin n} {U : Fin n → ℂ} {X : ℤ → ℂ} {c e : ℤ}

def beyond (k : ℝ) (Z : Torus) (n : ℕ) (X : ℤ → ℂ) (j : ℤ) :=
  if j = -3 ∨ j = n+2 then
    let e : ℤ := if j = -3 then -1 else 1
    v k Z (j-e)*continueOne k Z n X (j-e) - continueOne k Z n X (j-e-e)
  else continueOne k Z n X j

theorem beyond_mid (hl : -2 ≤ c) (hr : c ≤ n+1) :
    beyond k Z n X c = continueOne k Z n X c := ite_eq_right (by omega)

theorem beyond_in (hl : -1 ≤ c) (hr : c ≤ n) :
    beyond k Z n X c = (X c).re := (beyond_mid (by omega) (by omega)).trans (continue_in hl hr)

theorem beyond_error (h : Chain k Z n I δ X) (hl : -2 ≤ c) (hr : c ≤ n+1) :
    |residual k Z (beyond k Z n X) c| ≤ δ := by
  rcases hl.eq_or_lt with he|he
  · subst c
    rw [residual,beyond_mid (by omega) (by omega),beyond_mid (c := -2+1) (by omega) (by omega),
      beyond,ite_eq_left (show (-2:ℤ)-1 = -3 ∨ _ from .inl rfl),ite_eq_left (show (-2:ℤ)-1 = -3 by rfl)]
    change |v k Z (-2)*_ - (v k Z (-2)*_ - continueOne k Z n X (-1)) - _| ≤ δ
    rw [show (-2:ℤ)-1-(-1) = -2 by rfl,show (-2:ℤ)+1 = -1 by rfl,sub_sub_cancel,sub_self,abs_zero]
    exact h.pos.le
  rcases hr.eq_or_lt with hh|hh
  · subst c
    rw [residual,beyond_mid (by omega) (by omega),beyond_mid (c := n+1-1) (by omega) (by omega),
      beyond,ite_eq_left (show (n:ℤ)+1+1 = -3 ∨ (n:ℤ)+1+1 = n+2 from .inr rfl),ite_eq_right (by omega)]
    dsimp only
    rw [show (n:ℤ)+1+1-1 = n+1 by omega,sub_self,abs_zero]
    exact h.pos.le
  rw [residual,beyond_mid (by omega) (by omega),beyond_mid (by omega) (by omega),
    beyond_mid (by omega) (by omega)]
  exact continue_error h (by omega) (by omega)

/-- The orientation `e` points into the block. -/
def EndAt (n : ℕ) (c e : ℤ) := c = 0 ∧ e = 1 ∨ c = n-1 ∧ e = -1

theorem EndAt.out (h : EndAt n c e) (hn : 0 < n) :
    extend U (c-e) = Complex.I * extend U c := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [extend,ite_eq_left (by omega),extend,ite_eq_right (by omega),ite_eq_right (by omega)]
  rw [show (n:ℤ)-1-(-1) = n by omega,extend,ite_eq_right (by omega),ite_eq_left rfl,
    extend,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem EndAt.next (h : EndAt n c e) :
    beyond k Z n X (c-e-e) = v k Z (c-e)*(X (c-e)).re - (X c).re := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [beyond_mid (by omega) (by omega),continueOne,ite_eq_left (by omega)]; rfl
  rw [show (n:ℤ)-1-(-1) = n by omega,show (n:ℤ)-(-1) = n+1 by omega,
    beyond_mid (by omega) (by omega),continueOne,ite_eq_right (by omega),ite_eq_left rfl]

theorem EndAt.last (h : EndAt n c e) :
    beyond k Z n X (c-e-e-e) =
      v k Z (c-e-e) * beyond k Z n X (c-e-e) - (X (c-e)).re := by
  rw [beyond_mid (c := c-e-e) (by unfold EndAt at h; omega) (by unfold EndAt at h; omega),beyond]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [ite_eq_left (show (0:ℤ)-1-1-1 = -3 ∨ _ from .inl rfl),ite_eq_left (by omega)]
    dsimp only
    rw [continue_in (j := 0-1-1-1-(-1)-(-1)) (by omega) (by omega)]
    rfl
  rw [ite_eq_left (show (n:ℤ)-1-(-1)-(-1)-(-1) = -3 ∨ (n:ℤ)-1-(-1)-(-1)-(-1) = n+2
    from .inr (by omega)),ite_eq_right (by omega)]
  dsimp only
  rw [show (n:ℤ)-1-(-1)-(-1)-(-1)-1 = n-1-(-1)-(-1) by omega,
    show (n:ℤ)-1-(-1)-(-1)-1 = n-1-(-1) by omega,continue_in (j := n-1-(-1)) (by omega) (by omega)]

theorem row_dir (h : Chain k Z n I δ X) (he : e = 1 ∨ e = -1)
    (hl : 0 ≤ c) (hr : c < n) :
    ‖(v k Z c:ℂ)*X c-X (c-e)-X (c+e)‖ ≤ δ := by
  rcases he with rfl|rfl
  · exact h.row c hl hr
  rw [sub_neg_eq_add,← sub_eq_add_neg,sub_right_comm]
  exact h.row c hl hr

theorem EndAt.head (h : EndAt n c e) (hc : Chain k Z n I δ (Det.extend U)) :
    ‖(v k Z c : ℂ)*Det.extend U c - Complex.I*Det.extend U c - Det.extend U (c+e)‖ ≤ δ := by
  have hn : 0 < n := Nat.zero_lt_of_lt I.isLt
  rw [← h.out hn]
  unfold EndAt at h
  exact row_dir hc (by omega) (by omega) (by omega)

end StandardMapModerateThreshold.Bond

/-!
## Bounds for continuation using the nearest one or two rows
-/

namespace StandardMapModerateThreshold.Bond

open Real Det MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x L : ℝ} {n : ℕ}
variable {δ : ℝ} {Z : Torus} {I : Fin n} {U : Fin n → ℂ} {X : ℤ → ℂ} {c e : ℤ}

private theorem norm_cap (hd : δ < (L^2)⁻¹) (hl : 0 < L) (he : x^2 ≤ 762*δ) :
    L*x ≤ 28 := by
  rw [← one_div,lt_div_iff₀ (by positivity)] at hd
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 28)
  rw [mul_pow]
  linarith only [hd,mul_le_mul_of_nonneg_left he (sq_nonneg L)]

private theorem scale (hm : 1554 ≤ L) (hx : L*x ≤ 28) : x ≤ 0.02 := by
  by_cases hp : 0 ≤ x
  · linarith only [mul_le_mul_of_nonneg_right hm hp,hx]
  linarith only [le_of_not_ge hp]

theorem EndAt.next_le (h : EndAt n c e) (hk : 1550 ≤ K k)
    (_hc : Chain k Z n I δ (Det.extend U)) :
    |beyond k Z n (Det.extend U) (c-e-e)| ≤
      M k * |(Det.extend U c).im| + ‖Det.extend U c‖ := by
  rw [h.next,h.out (Nat.zero_lt_of_lt I.isLt),Complex.I_mul_re]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_neg]
  exact add_le_add (mul_le_mul_of_nonneg_right (v_le_M hk Z _) (abs_nonneg _))
    (Complex.abs_re_le_norm _)

theorem EndAt.squared (h : EndAt n c e) (hc : Chain k Z n I δ X) :
    ‖X c‖^2 ≤ 762*δ := hc.edge _ (by unfold EndAt at h; omega)

theorem EndAt.first (h : EndAt n c e) (hk : 1550 ≤ K k)
    (hc : Chain k Z n I δ (Det.extend U)) (hd : δ < (M k^2)⁻¹)
    (hi : c+e = I.val) : |beyond k Z n (Det.extend U) (c-e-e)| ≤ 1 := by
  have hm := zero_lt_one.trans (base_one hk)
  have hx := h.head hc
  rw [hi,hc.center] at hx
  have ht := im_first (hc.cap _) (h.squared hc) hx
  have hw := scale (base_lower hk) (norm_cap hd hm (h.squared hc))
  rw [← one_div,lt_div_iff₀ (by positivity)] at hd
  have ha : M k * |(Det.extend U c).im| ≤ 0.5 := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [hd, mul_le_mul_of_nonneg_left ht (sq_nonneg (M k)), base_lower hk]
  exact (h.next_le hk hc).trans (by linarith only [ha,hw])

theorem EndAt.step_small (h : EndAt n c e) (hk : 1550 ≤ K k)
    (hc : Chain k Z n I δ (Det.extend U)) (hd : δ < (M k^4)⁻¹) :
    M k * ‖Det.extend U c‖ ≤ 0.02 := by
  rw [show (4 : ℕ) = 2*2 by rfl,pow_mul] at hd
  have ht := norm_cap hd (pow_pos (zero_lt_one.trans (base_one hk)) 2) (h.squared hc)
  rw [sq,mul_assoc] at ht
  exact scale (base_lower hk) ht

theorem EndAt.second (h : EndAt n c e) (hk : 1550 ≤ K k)
    (hc : Chain k Z n I δ (Det.extend U)) (hd : δ < (M k^4)⁻¹) :
    |beyond k Z n (Det.extend U) (c-e-e)| ≤ 1 := by
  have ht := h.step_small hk hc hd
  have hm := zero_lt_one.trans (base_one hk)
  have hu := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (Det.extend U c)) hm.le
  exact (h.next_le hk hc).trans (by
    linarith only [ht,hu,mul_le_mul_of_nonneg_right (base_lower hk) (norm_nonneg (Det.extend U c))])

theorem EndAt.third (h : EndAt n c e) (hk : 1550 ≤ K k)
    (hc : Chain k Z n I δ (Det.extend U)) (hd : δ < (M k^4)⁻¹)
    (hi : c+e+e = I.val) :
    |beyond k Z n (Det.extend U) (c-e-e-e)| ≤ 1 := by
  have hm := zero_lt_one.trans (base_one hk)
  have h' := h
  unfold EndAt at h'
  have hx := row_dir (c := c+e) (e := e) hc (by omega) (by omega) (by omega)
  rw [add_sub_cancel_right,hi,hc.center] at hx
  have ht := im_second (hc.cap _) (h.squared hc) (h.head hc) hx (v_le_M hk Z _) (base_one hk).le
  have hw := h.step_small hk hc hd
  have hi' : M k^2 * |(Det.extend U c).im| ≤ 0.5 := by
    rw [← one_div,lt_div_iff₀ (by positivity)] at hd
    apply le_of_mul_le_mul_left _ hm
    linarith only [hd,mul_le_mul_of_nonneg_left ht (pow_nonneg hm.le 3),base_lower hk]
  rw [h.last,h.out (Nat.zero_lt_of_lt I.isLt),Complex.I_mul_re]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_neg]
  apply (add_le_add (mul_le_mul (v_le_M hk Z _) (h.next_le hk hc) (abs_nonneg _) hm.le)
    (Complex.abs_im_le_norm _)).trans
  linarith only [hi',hw,mul_le_mul_of_nonneg_right (base_lower hk) (norm_nonneg (Det.extend U c))]

end StandardMapModerateThreshold.Bond

/-!
## Radius-three and radius-five witnesses at the sharpened thresholds
-/

namespace StandardMapModerateThreshold.Bond

open Real Det MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x r : ℝ} {j n : ℕ}
variable {δ : ℝ} {Z : Torus} {I : Fin n} {U : Fin n → ℂ} {X : ℤ → ℂ} {c : ℤ}

theorem inside (h : Chain k Z n I δ X) (hl : -1 ≤ c) (hr : c ≤ n) :
    |beyond k Z n X c| ≤ 1 := by
  rw [beyond_in hl hr]
  exact (Complex.abs_re_le_norm _).trans (h.cap _)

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

private theorem depth_bound (h : Chain k Z n I δ X) (hk : 1550 ≤ K k)
    {r : ℕ} (hd : δ < (M k ^ (2*r+2))⁻¹) : r < depth I :=
  h.deep hk (hd.trans_le (inv_anti₀ (pow_pos (zero_lt_one.trans (base_one hk)) _)
    (pow_le_pow_right₀ (base_one hk).le (by omega))))

theorem three (h : Chain k Z n I δ (Det.extend U)) (hk : 1550 ≤ K k)
    (hd : δ < (M k^2)⁻¹) : torusIter k I.val Z ∈ R3 k := by
  have hh := depth_bound (r := 0) h hk hd
  unfold depth at hh
  apply peak_of_cap h (by omega) (by omega) _ hd.le
  intro j hl hr
  have h₀ : EndAt n 0 1 := .inl ⟨rfl,rfl⟩
  have h₁ : EndAt n (n-1) (-1) := .inr ⟨rfl,rfl⟩
  rcases lt_or_ge j (-1) with he|he
  · rw [show j = 0-1-1 by omega]
    exact h₀.first hk h hd (by omega)
  rcases le_or_gt j n with hn|hn
  · exact inside h he hn
  rw [show j = n-1-(-1)-(-1) by omega]
  exact h₁.first hk h hd (by omega)

theorem five (h : Chain k Z n I δ (Det.extend U)) (hk : 1550 ≤ K k)
    (hd : δ < (M k^4)⁻¹) : torusIter k I.val Z ∈ R5 k := by
  have hh := depth_bound (r := 1) h hk hd
  unfold depth at hh
  apply peak_of_cap h (by omega) (by omega) _ hd.le
  intro j hl hr
  have h₀ : EndAt n 0 1 := .inl ⟨rfl,rfl⟩
  have h₁ : EndAt n (n-1) (-1) := .inr ⟨rfl,rfl⟩
  rcases lt_or_ge j (-1) with he|he
  · rcases lt_or_ge j (-2) with ht|ht
    · rw [show j = 0-1-1-1 by omega]
      exact h₀.third hk h hd (by omega)
    rw [show j = 0-1-1 by omega]
    exact h₀.second hk h hd
  rcases le_or_gt j n with hn|hn
  · exact inside h he hn
  rcases le_or_gt j (n+1) with ht|ht
  · rw [show j = n-1-(-1)-(-1) by omega]
    exact h₁.second hk h hd
  rw [show j = n-1-(-1)-(-1)-(-1) by omega]
  exact h₁.third hk h hd (by omega)

end StandardMapModerateThreshold.Bond
