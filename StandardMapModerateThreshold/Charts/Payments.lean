module

public import StandardMapModerateThreshold.Charts.OddAreas
public import StandardMapModerateThreshold.Certificate.Uniform

/-!
# Real cost of the uniform receipts

The entire positive odd sector uses the same height interval. For
the even label we charge the negative pair by the integral of the
positive part of a parabola at four possible lower endpoints.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Charts

open MeasureTheory Set Real Low Cert Cert.Uniform OAI.StandardMapEntropy

variable {k u s r d b : ℝ} {j : ℕ} {t w : Bool} {D : Iv} {a n : ℕ}

theorem fits_lower {i : ℤ} (hd : Fits D d) (hi : i ≤ D.lo) : (i:ℝ) ≤ B*d :=
  (Int.cast_le.mpr hi).trans hd.1

theorem fits_upper {i : ℤ} (hd : Fits D d) (hi : D.hi ≤ i) : (B:ℝ)*d ≤ i :=
  hd.2.trans (Int.cast_le.mpr hi)

theorem range_valid (hd : Fits D d) (hv : valid t w D = true) : EvenRange t w d := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  have hl := fits_lower hd hv.1.1
  have hr := fits_upper hd hv.1.2
  norm_num [B] at hl hr
  refine ⟨⟨by linarith only [hl],by linarith only [hr]⟩,?_⟩
  cases w
  · cases t
    · have h := fits_lower (i := 20000) hd (of_decide_eq_true hv.2)
      norm_num [B] at h
      change 2 ≤ d
      linarith only [h]
    have h := fits_upper (i := 0) hd (of_decide_eq_true hv.2)
    norm_num [B] at h
    change d ≤ 0
    linarith only [h]
  have ht : t = false ∧ 0 ≤ D.lo := by simpa using hv.2
  have h := fits_lower hd ht.2
  norm_num [B] at h
  exact ⟨ht.1,by linarith only [h]⟩

theorem negative_price (hd : Fits D d) (hv : valid t w D = true) :
    volume.real (negSet w d) ≤ (supplement w D:ℝ)/B := by
  cases w
  · simp [negSet_empty,supplement]
  have h := negSet_negative true d
  have hl : 0 ≤ d := (range_valid hd hv).2.2
  simp only [supplement,ite_true]
  split
  · next hb =>
    have he := fits_lower hd hb
    norm_num [B] at he
    have h₁ := h.area (by norm_num : (0:ℝ) ≤ 9/8) (by norm_num) (by linarith only [he])
    rw [show √(2*(9/8:ℝ)) = 3/2 by
      rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at h₁
    norm_num [B]
    linarith only [h₁]
  split
  · next hb =>
    have he := fits_lower hd hb
    norm_num [B] at he
    have h₁ := h.area (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by linarith only [he])
    norm_num [B] at h₁ ⊢
    linarith only [h₁]
  split
  · next hb =>
    have he := fits_lower hd hb
    norm_num [B] at he
    have h₁ := h.area (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) (by linarith only [he])
    rw [show √(2*(1/8:ℝ)) = 1/2 by
      rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at h₁
    norm_num [B]
    linarith only [h₁]
  have h₁ := h.area le_rfl (by norm_num) hl
  norm_num [B] at h₁ ⊢
  linarith only [h₁]

theorem Turn.twin_cost (e : Turn k j u s r d b) (hk : 1550 ≤ K k) (hp : parity j = 1)
    (hb : b = sgn t) (hd : Fits D d) (hv : valid t w D = true)
    (h₁ : Receipt (.even t true w) D a) (h₂ : Receipt (.even t false w) D n) :
    cost k (evenSet t w k u s r d (parity j) b) ≤
      ((a+n+supplement w D : ℕ):ℝ)/B + 0.0018 := by
  have h := (e.sector hk (m := .even t true w) ⟨hp,hb⟩).area hk hd h₁
  have g := (e.sector hk (m := .even t false w) ⟨hp,hb⟩).area hk hd h₂
  apply (e.even_cost _ _).trans
  rw [evenBill,Nat.cast_add,Nat.cast_add,add_div,add_div]
  exact add_le_add_left (add_le_add (add_le_add h g) (negative_price hd hv)) _

theorem Turn.full_paid (e : Turn k j u s r d 1) (hk : 1550 ≤ K k) (hp : parity j = -1)
    (hd : Fits D d) (h : Receipt .same D n) :
    volume.real (full k u s r d (parity j)) ≤ (n:ℝ)/B := by
  apply Paid.real h hk (by rw [abs_mul,e.orientation.abs]; norm_num : |2*u| ≤ 2)
    hd (full_meas e.K_pos _ _ _ _ _) (e.full_feasible hk hp)
    (fun _ h => Mode.fitX (m := .same) h.1)
  intro p h
  have hy := h.2.1
  norm_num [tall,Fits,Box,B]
  constructor <;> linarith only [hy.1,hy.2]

theorem Turn.odd_paid (e : Turn k j u s r d 1) (hk : 1550 ≤ K k) (hp : parity j = -1)
    (hd : Fits D d) (h : Uniform.odd D) : oddBill k u s r d (parity j) ≤ 2.7618 := by
  obtain ⟨p,x,y,h₀,h₁,h₂,hn⟩ := h
  have hl := e.full_paid hk hp hd h₀
  have ha := (e.sector hk (m := .opposite true) ⟨hp,rfl⟩).area hk hd h₁
  have hb := (e.sector hk (m := .opposite false) ⟨hp,rfl⟩).area hk hd h₂
  unfold oddBill
  apply (add_le_add_left (add_le_add (add_le_add hl ha) hb) _).trans
  rw [← add_div,← add_div,← Nat.cast_add,← Nat.cast_add]
  exact (add_le_add_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) B_pos.le) _).trans
    (by norm_num [B])

end StandardMapModerateThreshold.Charts
