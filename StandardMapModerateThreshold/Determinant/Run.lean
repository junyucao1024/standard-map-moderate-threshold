module

public import StandardMapModerateThreshold.Determinant.Tridiagonal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic lower bound along the retained tridiagonal runs
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Det

open Matrix
open scoped ComplexConjugate
open Real

theorem pivot_log {s t x L g b : ℝ} (hL : 0 < L) (hs : 0 < s) (ht : 0 < t)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hx : t*s*(1-b) ≤ x)
    (hg : g+2*b/L ≤ log t / L) :
    0 < x ∧ t*s ≤ 2*x ∧ log s / L + g ≤ log x / L := by
  have hp : 0 < 1-b := by linarith
  have ht' := mul_pos ht hs
  have hi := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hi
  have he : (1-b)⁻¹ ≤ 2*b+1 := by
    rw [← one_div,div_le_iff₀ hp]
    nlinarith only [hb,hb']
  have hl : 2*b/L + log (1-b)/L ≥ 0 := by
    rw [← add_div]
    exact div_nonneg (by linarith only [he,hi]) hL.le
  have hh := div_le_div_of_nonneg_right (log_le_log (mul_pos ht' hp) hx) hL.le
  rw [log_mul ht'.ne' hp.ne',log_mul ht.ne' hs.ne',add_div,add_div] at hh
  refine ⟨lt_of_lt_of_le (mul_pos ht' hp) hx,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hb' ht'.le,hx]
  linarith only [hl,hh,hg]

variable {L : ℝ} {d a : ℕ → ℂ} {t g : ℕ → ℝ} {n : ℕ}

structure Run (L : ℝ) (d a : ℕ → ℂ) (t g : ℕ → ℝ) (n : ℕ) : Prop where
  scale : 0 < L
  pos : ∀ j < n, 0 < t j
  lower : ∀ j < n, t j ≤ ‖d j‖
  single : ∀ j < n, g j ≤ log (t j) / L
  pair : ∀ j, j+1 < n → a j ≠ 0 →
    ‖a j‖ ≤ 1 ∧ 4 ≤ t j * t (j+1) ∧
      g (j+1) + 4/(t j*t (j+1))/L ≤ log (t (j+1)) / L

theorem Run.advance (h : Run L d a t g n) (j : ℕ) (hj : j+1 < n)
    (hs : 0 < ‖(tri d a (j+1)).det‖)
    (hc : t j*‖(tri d a j).det‖ ≤ 2*‖(tri d a (j+1)).det‖) :
    0 < ‖(tri d a (j+2)).det‖ ∧
    t (j+1)*‖(tri d a (j+1)).det‖ ≤ 2*‖(tri d a (j+2)).det‖ ∧
    log ‖(tri d a (j+1)).det‖ / L + g (j+1) ≤ log ‖(tri d a (j+2)).det‖ / L := by
  have ht := h.pos _ hj
  have ht' := h.pos j (by omega)
  have hd := mul_le_mul_of_nonneg_right (h.lower _ hj) hs.le
  rw [tri_step]
  by_cases ha : a j = 0
  · rw [ha,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero,norm_mul]
    exact pivot_log h.scale hs ht (le_refl 0) (by norm_num)
      (by simpa using hd) (by simpa using h.single _ hj)
  obtain ⟨hw,hb,hg⟩ := h.pair j hj ha
  let b := 2/(t j*t (j+1))
  have hb' : b ≤ 1/2 := by
    unfold b
    rw [div_le_iff₀ (by positivity : 0 < t j*t (j+1))]
    linarith only [hb]
  apply pivot_log h.scale hs ht (show 0 ≤ b by unfold b; positivity) hb'
  · apply le_trans _ (norm_sub_norm_le _ _)
    rw [norm_mul,norm_mul,norm_pow]
    have he : (t (j+1)*‖(tri d a (j+1)).det‖)*b =
        (2*‖(tri d a (j+1)).det‖) / t j := by unfold b; field_simp
    rw [mul_sub,mul_one,he]
    apply sub_le_sub hd
    apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)).trans
    rw [le_div_iff₀ ht',mul_comm]
    exact hc
  rw [show 2*b=4/(t j*t (j+1)) by unfold b; ring]
  exact hg

theorem Run.prefix (h : Run L d a t g n) (m : ℕ) (hm : m < n) :
    0 < ‖(tri d a (m+1)).det‖ ∧
    t m*‖(tri d a m).det‖ ≤ 2*‖(tri d a (m+1)).det‖ ∧
    (∑ j ∈ Finset.range (m+1), g j) ≤ log ‖(tri d a (m+1)).det‖ / L := by
  induction m with
  | zero =>
    have ht := h.pos _ hm
    have hu := h.lower _ hm
    rw [tri_one,tri_zero,norm_one,Finset.sum_range_one]
    exact ⟨ht.trans_le hu,by linarith only [ht,hu],
      (h.single _ hm).trans (div_le_div_of_nonneg_right (log_le_log ht hu) h.scale.le)⟩
  | succ m ih =>
    obtain ⟨hs,hc,hg⟩ := ih (by omega)
    obtain ⟨hp,hl,ht⟩ := h.advance m hm hs hc
    rw [Finset.sum_range_succ]
    exact ⟨hp,hl,(add_le_add_left hg _).trans ht⟩

theorem Run.paid (h : Run L d a t g n) :
    0 < ‖(tri d a n).det‖ ∧ (∑ j ∈ Finset.range n, g j) ≤ log ‖(tri d a n).det‖ / L := by
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨hp,_,ht⟩ := h.prefix n (Nat.lt_succ_self _)
    exact ⟨hp,ht⟩

end StandardMapModerateThreshold.Det
