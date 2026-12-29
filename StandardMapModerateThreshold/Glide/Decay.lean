module

public import StandardMapModerateThreshold.Glide.Base

/-!
# Prior row bounds for the first two changes of direction
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Glide

open Real Finset OAI.StandardMapEntropy Motion
open Complex (I)

variable {L s t r x : ℝ} {c b w : ℕ → ℝ} {i j p n : ℕ}

def headRate (p : ℕ) : ℝ := if p ≤ 1 then 0.703 else if p = 2 then 0.6 else if p = 3 then 0.45 else 0.545

theorem Base.dist1 (h : Base L) : pw L (-0.292) ≤ 0.118 :=
  h.cert 7 24 59 500 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)
theorem Base.dist2 (h : Base L) : pw L (-0.0297) ≤ 0.805 :=
  h.cert 4 135 161 200 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)
theorem Base.dist3 (h : Base L) : pw L (-0.584) ≤ 0.014 :=
  h.cert 7 12 7 500 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)
theorem Base.pay1 (h : Base L) : pw L (-0.004) ≤ 0.972 :=
  h.cert 1 250 243 250 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)
theorem Base.pay2 (h : Base L) : pw L (-0.08) ≤ 0.556 :=
  h.cert 2 25 139 250 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

private theorem Growth.offset_bound (h : Growth L c w n) (he : acc w p ≤ r + spanSize L c j)
    (hr : pw L r ≤ x) : ‖F c p‖ ≤ x*‖A c j‖ := by
  apply (F_le c p).trans ((h.bound p).trans ((h.mono he).trans ?_))
  rw [pw_add,h.pw_size]
  exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)

theorem Base.unitInv (h : Base L) : pw L (-0.55) ≤ 0.018 :=
  h.cert 11 20 9 500 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

private theorem front_square (c : ℕ → ℝ) (p : ℕ) :
    ‖A c (p+1)‖^2 = ‖F c (p+1)‖^2 + ‖F c p‖^2 + 2 := by
  rw [← P_succ c p]
  have hh := Det.ends_sq (T c (p+1))
  rw [Motion.area c (p+1),show wedge 1 I = 1 by simp [wedge]] at hh
  change ‖Det.ends _‖^2 = _
  rw [hh]
  simp only [F,P,Det.first,Det.second,Complex.sq_norm,Complex.normSq_apply]
  ring

private theorem Growth.head_row (h : Growth L c w n) (hp : p ≤ 2) (hx : pw L x ≤ s)
    (h₁ : ‖F c p‖ ≤ t*‖A c (p+1)‖)
    (h₂ : ‖F c p‖ ≤ 0.014*‖A c (p+2)‖) (ht : (1.014*s)^2+t^2 ≤ 0.999) :
    |c (p+1)| *‖A c (p+1)‖ ≤ pw L (-x)*‖A c (p+2)‖ := by
  have ha : 0.55 ≤ spanSize L c (p+1) := by
    have hh := h.head (i:=p+1) (by omega)
    push_cast at hh
    linarith only [h.relaxed (i:=p+1) (by omega),hh,Nat.cast_nonneg (α:=ℝ) p]
  have ht' := (h.mono (neg_le_neg ha)).trans h.unitInv
  rw [pw_neg,h.pw_size,inv_le_iff_one_le_mul₀ (A_pos ..)] at ht'
  have hb : |c (p+1)| *‖F c (p+1)‖ ≤ 1.014*‖A c (p+2)‖ := by
    have hn := norm_add_le (F c (p+2)) (P c (p+1))
    rw [F_succ,sub_add_cancel,norm_mul,Complex.norm_real,Real.norm_eq_abs,P_succ] at hn
    have hh := (F_le c (p+2)).trans (below_A c (p+2))
    rw [F_succ,P_succ] at hh
    linarith only [hn,h₂,hh]
  rw [pw_neg,le_inv_mul_iff₀ (pw_pos _ _)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<1.014 by norm_num)
  have hc : 1.014*pw L x*‖A c (p+1)‖ ≤ ‖F c (p+1)‖ := by
    have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx
      (by norm_num : (0:ℝ) ≤ 1.014)) (norm_nonneg (A c (p+1)))
    refine hw.trans (le_of_sq_le_sq ?_ (norm_nonneg _))
    have h₃ := pow_le_pow_left₀ zero_le_one ht' 2
    have h₄ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    rw [mul_pow] at h₃ h₄ ⊢
    linarith only [h₃,h₄,front_square c p,mul_le_mul_of_nonneg_right ht (sq_nonneg ‖A c (p+1)‖)]
  linarith only [hb,mul_le_mul_of_nonneg_left hc (abs_nonneg (c (p+1)))]

theorem Growth.frontratio (h : Growth L c w n) (hp : p ≤ 2) :
    ‖F c p‖ * ‖ratio c (p+1) - ratio c (p+2)‖ ≤
      pw L (-headRate p-0.001-0.5*acc w (p+1)) := by
  have hv : acc w p + 0.756 ≤ acc w (p+1) := by
    rw [acc_succ]; exact add_le_add_right (h.first _ (by omega)) _
  have ha : 0.7365*acc w (p+1) ≤ spanSize L c (p+1) + (if p = 0 then 0.0065 else 0) := by
    split
    · linarith only [h.relaxed (i:=p+1) (by omega),h.max (p+1),show ((p+1:ℕ):ℝ) = 1 by simp [*]]
    rw [add_zero]
    exact h.faster (by omega) (by omega)
  have hb := h.faster (i:=p+2) (by omega) (by omega)
  have hh : acc w (p+1) + 0.756 ≤ acc w (p+2) := by
    rw [acc_succ w (p+1)]; exact add_le_add_right (h.first _ (by omega)) _
  have hu : acc w p ≤ 2 := (h.max p).trans (by exact_mod_cast hp)
  have h₂ := h.offset_bound (p:=p) (j:=p+2) (by linarith only [hb,hh,hu,hv]) h.dist3
  let b := if p ≤ 1 then (0.004:ℝ) else 0.08
  have hd : |c (p+1)| *‖A c (p+1)‖ ≤ pw L b * ‖A c (p+2)‖ ∧
      acc w p + b - 2*spanSize L c (p+1) ≤ -headRate p-0.001-0.5*acc w (p+1) := by
    unfold b headRate
    by_cases hs : p ≤ 1
    · simp only [ite_eq_left hs]
      have hv' : acc w p ≤ 1 := (h.max p).trans (by exact_mod_cast hs)
      split at ha
      · have hv' : acc w p = 0 := by simp [*]
        exact ⟨by simpa only [neg_neg] using h.head_row hp h.pay1 (h.offset_bound (p:=p) (j:=p+1) (by linarith only [ha,hv,hv']) h.dist1) h₂ (by norm_num),by linarith only [hv',hv,h.relaxed (i:=p+1) (by omega)]⟩
      exact ⟨by simpa only [neg_neg] using h.head_row hp h.pay1 (h.offset_bound (p:=p) (j:=p+1) (by linarith only [ha,hv,hv']) h.dist1) h₂ (by norm_num),by linarith only [hv',hv,ha]⟩
    simp only [ite_eq_right hs,ite_eq_left (show p = 2 by omega)]
    rw [ite_eq_right (by omega : p ≠ 0)] at ha
    exact ⟨by simpa only [neg_neg] using h.head_row hp h.pay2 (h.offset_bound (p:=p) (j:=p+1) (by linarith only [ha,hv,hu]) h.dist2) h₂ (by norm_num),by linarith only [hu,hv,ha]⟩
  apply le_trans _ (h.mono hd.2)
  rw [two_mul,pw_sub,pw_add,pw_add,h.pw_size,ratio_step_norm,← mul_div_assoc,
    div_le_div_iff₀ (mul_pos (A_pos ..) (A_pos ..)) (mul_pos (A_pos ..) (A_pos ..))]
  have ht := mul_le_mul_of_nonneg_left hd.1 (norm_nonneg (F c p))
  have hs := mul_le_mul_of_nonneg_right ((F_le c p).trans (h.bound p))
    (mul_nonneg (pw_pos L b).le (norm_nonneg (A c (p+2))))
  have hd' := mul_le_mul_of_nonneg_right (ht.trans hs) (norm_nonneg (A c (p+1)))
  linarith only [hd']

end StandardMapModerateThreshold.Glide

/-!
## Change of the contracting direction before and after the initial 36 rows
-/

namespace StandardMapModerateThreshold.Glide

open Real Finset OAI.StandardMapEntropy Motion

variable {L x y : ℝ} {c b w : ℕ → ℝ} {i j p n : ℕ}

theorem Growth.step_cost (h : Growth L c w n) (j : ℕ) :
    ‖ratio c j - ratio c (j+1)‖ ≤
      pw L (w j-spanSize L c j-spanSize L c (j+1)) := by
  rw [ratio_step_norm,pw_sub,pw_sub,h.pw_size,h.pw_size,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (h.entry _) (norm_nonneg _)) (norm_nonneg _)

theorem Growth.one_row (h : Growth L c w n) (hp : p+1 ≤ j) :
    ‖F c p‖ ≤ pw L (min (acc w j - acc w (p+1)+spanSize L c j) (acc w p)) := by
  rw [h.mono.map_min,pw_add,h.pw_size]
  exact le_min ((F_le_next c p).trans ((h.backward hp).trans
    (mul_le_mul_of_nonneg_left (below_A _ _) (pw_pos _ _).le)))
    ((F_le c p).trans (h.bound p))

def charge (c : ℕ → ℝ) (p j : ℕ) :=
  ‖F c p‖ * ‖ratio c j - ratio c (j+1)‖

private theorem first_power {a b v x y z d : ℝ}
    (hv : v+0.756 ≤ x) (hy : x+0.756*d ≤ y) (hz : z ≤ 1)
    (ha : 0.73*y ≤ a) (hb : 0.73*(y+z) ≤ b) (hd : 0 ≤ d) :
    min (y-x+a) v + (z-a-b) ≤ (-0.486-0.46*x) + -1.103*d ∧
    min (y-x+a) v + (z-a-b) ≤ (0.0175-0.6395*x) + -0.23*d := by
  have hr := min_le_right (y-x+a) v
  constructor
  · linarith only [hv,hy,hz,ha,hb,hd,hr]
  linarith only [hv,hy,hz,ha,hb,hd,hr,min_le_left (y-x+a) v]

theorem Growth.quick (h : Growth L c w n) (hp : p+1 ≤ j) (hj : j < 36) :
    charge c p j ≤ pw L (-headRate p-0.001-0.5*acc w (p+1)) *
      pw L (-0.73*((j:ℝ)-(p+1:ℕ))) ∧
    charge c p j ≤ pw L (0.0175-0.6395*acc w (p+1)) *
      pw L (-0.23*((j:ℝ)-(p+1:ℕ))) := by
  have hb := h.relaxed (i:=j+1) hj
  rw [acc_succ] at hb
  have he : acc w p + 0.756 ≤ acc w (p+1) := by
    rw [acc_succ]; exact add_le_add_right (h.first _ (by omega)) _
  have hd := sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr hp)
  obtain ⟨h₁,h₂⟩ := first_power he (h.gap hp hj.le) (h.high j) (h.relaxed (i:=j) hj.le) hb hd
  have hh := mul_le_mul (h.one_row hp) (h.step_cost j) (norm_nonneg _) (pw_pos _ _).le
  rw [← pw_add] at hh
  rw [← pw_add,← pw_add]
  refine ⟨?_,hh.trans (h.mono h₂)⟩
  by_cases hs : p ≤ 2
  · rcases hp.eq_or_lt with rfl|hp
    · rw [sub_self,mul_zero,add_zero]
      exact h.frontratio hs
    have hv : acc w (p+1) ≤ 3 := (h.max (p+1)).trans (by exact_mod_cast (by omega : p+1 ≤ 3))
    have hu : ((p+1:ℕ):ℝ)+1 ≤ j := by exact_mod_cast hp
    have ht : headRate p ≤ 0.703 := by unfold headRate; split_ifs <;> norm_num
    exact hh.trans (h.mono (by linarith only [h₁,hv,hu,ht]))
  have ht : headRate p ≤ 0.545 := by
    rw [headRate,ite_eq_right (by omega : ¬p ≤ 1),ite_eq_right (by omega : p ≠ 2)]
    split <;> norm_num
  refine hh.trans (h.mono ?_)
  have h₃ := h.head (show p+1 ≤ 36 by omega)
  rcases hp.eq_or_lt with rfl|hp
  · have hm := min_le_left (acc w (p+1)-acc w (p+1)+spanSize L c (p+1)) (acc w p)
    by_cases h₀ : p = 3
    · subst p
      have h₅ := h.faster (i:=5) (by decide) (by decide)
      rw [show 5 = 4+1 by rfl,acc_succ] at h₅
      norm_num [headRate] at h₃ hm ⊢
      linarith only [min_le_left (spanSize L c 4) (acc w 3),h₃,h₅,h.high 4]
    have hl : (5:ℝ) ≤ ↑(p+1:ℕ) := by exact_mod_cast (show 5 ≤ p+1 by omega)
    linarith only [ht,hm,h₃,hl,hb,h.high (p+1)]
  have hu : ((p+1:ℕ):ℝ)+1 ≤ j := by exact_mod_cast hp
  linarith only [ht,h₁,h₂,hu]

private theorem last_power {a b v x y z j : ℝ}
    (hv : v ≤ x) (hy : 0.454*j ≤ y) (ha : 0.601*y+3.25 ≤ a)
    (hb : 0.601*(y+z)+3.25 ≤ b) (hj : 0 ≤ j) :
    min (y-x+a) v + (z-a-b) ≤ -0.5*x-4.062+0.399*z-0.00055*j := by
  linarith only [hv,hy,ha,hb,hj,min_le_right (y-x+a) v,min_le_left (y-x+a) v]

def slow (w : ℕ → ℝ) (p : ℕ) :=
  -0.5 * acc w (p+1)-0.00055*(p+1:ℕ)

theorem Growth.slow (h : Growth L c w n) (hp : p+1 ≤ j) (hj : 36 ≤ j) (hn : j < n) :
    charge c p j ≤ pw L (-3.663+Glide.slow w p) * pw L (-0.00055*((j:ℝ)-(p+1:ℕ))) := by
  have hb := h.large (i:=j+1) (by omega) hn
  rw [acc_succ] at hb
  have he := last_power (h.increasing (Nat.le_succ p)) (h.tail j) (h.large hj hn.le) hb
    (Nat.cast_nonneg j)
  apply (mul_le_mul (h.one_row hp) (h.step_cost j) (norm_nonneg _) (pw_pos _ _).le).trans
  rw [← pw_add,← pw_add]
  unfold Glide.slow
  exact h.mono (by linarith only [he,h.high j])

theorem Growth.remainder (h : Growth L c w n) (hp : p+1 ≤ j) (hj : 36 ≤ j) (hn : j ≤ n) :
    ‖F c p‖ * (‖A c j‖⁻¹)^2 ≤ pw L (-4.062+Glide.slow w p) := by
  have ha := h.large hj hn
  have he := last_power (z:=0) (b:=spanSize L c j) (h.increasing (Nat.le_succ p))
    (h.tail j) ha (by rw [add_zero]; exact ha) (Nat.cast_nonneg j)
  apply (mul_le_mul_of_nonneg_right (h.one_row hp) (sq_nonneg _)).trans
  rw [← h.pw_size,← pw_neg,pw_sq,← pw_add]
  unfold Glide.slow
  exact h.mono (by linarith only [he,Nat.cast_le (α:=ℝ) |>.mpr hp])

end StandardMapModerateThreshold.Glide
