module

public import StandardMapModerateThreshold.Glide.Decay
public import StandardMapModerateThreshold.Glide.Numbers

/-!
# Uniform tail bound for the complex solutions
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Glide

open Real Finset OAI.StandardMapEntropy Motion

variable {L u : ℝ} {c w : ℕ → ℝ} {i j p n : ℕ}

def center (p : ℕ) (u : ℝ) := min (-headRate p-0.5*u) (0.04742-0.6395*u)

def cap (L : ℝ) (w : ℕ → ℝ) (p : ℕ) :=
  pw L (-startRate (p+1)*acc w (p+1)) + pw L (center p (acc w (p+1))) + pw L (-2.83+Glide.slow w p)

theorem cap_pos (L : ℝ) (w : ℕ → ℝ) (p : ℕ) : 0 < cap L w p :=
  add_pos (add_pos (pw_pos _ _) (pw_pos _ _)) (pw_pos _ _)

theorem Growth.first_cost (h : Growth L c w n) (hp : p+1 ≤ n) :
    ‖A c (p+1)‖⁻¹ ≤ pw L (-startRate (p+1)*acc w (p+1)) + 0.074*pw L (-2.83+Glide.slow w p) := by
  rw [← h.pw_size,← pw_neg]
  by_cases hh : p+1 ≤ 36
  · exact le_add_of_le_of_nonneg (h.mono (by linarith only [h.early _ hh]))
      (mul_nonneg (by norm_num) (pw_pos _ _).le)
  refine le_add_of_nonneg_of_le (pw_pos _ _).le
    (le_trans ?_ (mul_le_mul_of_nonneg_right h.gapH (pw_pos _ _).le))
  rw [← pw_add]
  unfold Glide.slow
  exact h.mono (by linarith only [h.large (show 36 ≤ p+1 by omega) hp,h.tail (p+1),
    Nat.cast_nonneg (α:=ℝ) (p+1)])

private theorem head_sum (h : Growth L c w n) (p j : ℕ) :
    ∑ i ∈ Ico (p+1) (min 36 j), charge c p i ≤ pw L (center p (acc w (p+1))) := by
  rw [center,h.mono.map_min]
  apply le_min
  · refine (sum_le_sum (fun i hi => (h.quick (mem_Ico.mp hi).1
      (lt_of_lt_of_le (mem_Ico.mp hi).2 (min_le_left ..))).1)).trans
      ((sum_decay (pw_pos _ _).le h.earlyA (by norm_num) _ _).trans ?_)
    rw [show -headRate p-0.001-0.5*acc w (p+1) = (-headRate p-0.5*acc w (p+1)) + -0.001 by ring,
      pw_add,mul_assoc]
    exact mul_le_of_le_one_right (pw_pos _ _).le (by linarith only [h.gapA])
  refine (sum_le_sum (fun i hi => (h.quick (mem_Ico.mp hi).1
    (lt_of_lt_of_le (mem_Ico.mp hi).2 (min_le_left ..))).2)).trans
    ((sum_decay (pw_pos _ _).le h.earlyB (by norm_num) _ _).trans ?_)
  rw [show 0.0175-0.6395*acc w (p+1) = (0.04742-0.6395*acc w (p+1)) + -0.02992 by ring,
    pw_add,mul_assoc]
  exact mul_le_of_le_one_right (pw_pos _ _).le (by linarith only [h.gapB])

private theorem tail_sum (h : Growth L c w n) (hp : p < j) (hj : 36 ≤ j) (hn : j ≤ n) :
    ∑ i ∈ Ico (p+1) j, charge c p i ≤
      pw L (center p (acc w (p+1))) + 0.55*pw L (-2.83+slow w p) := by
  let a := max (p+1) 36
  rw [← sum_Ico_consecutive _ (show p+1 ≤ a by unfold a; omega) (show a ≤ j by unfold a; omega)]
  apply add_le_add
  · rcases max_choice (p+1) 36 with hl|hl
    · rw [show a=p+1 from hl,Ico_self,sum_empty]
      exact (pw_pos _ _).le
    rw [show a=36 from hl]
    exact head_sum h p 36
  refine (sum_le_sum (fun i hi => h.slow (le_trans (le_max_left ..) (mem_Ico.mp hi).1)
    (le_trans (le_max_right ..) (mem_Ico.mp hi).1) ((mem_Ico.mp hi).2.trans_le hn))).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg
    (Ico_subset_Ico_left (show p+1 ≤ a from le_max_left ..))
    (fun _ _ _ => mul_nonneg (pw_pos _ _).le (pw_pos _ _).le)).trans
    ((sum_decay (pw_pos _ _).le h.lateQ (by norm_num) _ _).trans ?_)
  rw [show -3.663+slow w p = -0.833+(-2.83+slow w p) by ring,pw_add,
    mul_right_comm,mul_assoc]
  linarith only [mul_le_mul_of_nonneg_right h.gapL (pw_pos L (-2.83+slow w p)).le]

theorem Growth.cost (h : Growth L c w n) (hp : p < j) (hj : 36 ≤ j) (hn : j ≤ n) :
    ‖wave c (ratio c j) p‖ + 3000*(‖F c p‖ * (‖A c j‖⁻¹)^2) ≤ cap L w p := by
  have hh := tail_sum h hp hj hn
  unfold charge at hh
  have hr := h.remainder hp hj hn
  rw [show -4.062+Glide.slow w p = -1.232+(-2.83+Glide.slow w p) by ring,pw_add] at hr
  have hf := hr.trans (mul_le_mul_of_nonneg_right h.gapR (pw_pos _ _).le)
  unfold cap
  linarith only [wave_sum c hp,h.first_cost (hp.trans_le hn),hh,hf,pw_pos L (-2.83+Glide.slow w p)]

theorem Growth.wave_le (h : Growth L c w n) (hp : p < j) (hj : 36 ≤ j) (hn : j ≤ n) :
    ‖wave c (ratio c j) p‖ ≤ cap L w p :=
  (le_add_of_nonneg_right (show 0 ≤ 3000*(‖F c p‖ * (‖A c j‖⁻¹)^2) by positivity)).trans
    (h.cost hp hj hn)

end StandardMapModerateThreshold.Glide

/-!
## A decreasing scale for the Green kernel
-/

namespace StandardMapModerateThreshold.Glide

open Real Finset OAI.StandardMapEntropy Motion

variable {L : ℝ} {c b w : ℕ → ℝ} {i j p n : ℕ}

def width (L : ℝ) (w : ℕ → ℝ) (i : ℕ) := 1.017 * cap L w i
def mass (L : ℝ) (w : ℕ → ℝ) (i : ℕ) := exp L * pw L (acc w i) * width L w i^2

theorem width_pos (L : ℝ) (w : ℕ → ℝ) (p : ℕ) : 0 < width L w p :=
  mul_pos (by norm_num) (cap_pos _ _ _)
theorem mass_pos (L : ℝ) (w : ℕ → ℝ) (p : ℕ) : 0 < mass L w p :=
  mul_pos (mul_pos (exp_pos _) (pw_pos _ _)) (pow_pos (width_pos _ _ _) _)
theorem cap_le (L : ℝ) (w : ℕ → ℝ) (p : ℕ) : cap L w p ≤ width L w p :=
  le_mul_of_one_le_left (cap_pos _ _ _).le (by norm_num)

theorem headRange (i : ℕ) : 0.45 ≤ headRate i ∧ headRate i ≤ 0.703 := by
  unfold headRate; split_ifs <;> norm_num

theorem Base.decreasing (h : Base L) (hw : Pace w) : Antitone (width L w) := by
  intro i j hij
  have he := hw.increasing (Nat.succ_le_succ hij)
  have hn : ((i+1:ℕ):ℝ) ≤ (j+1:ℕ) := by exact_mod_cast Nat.succ_le_succ hij
  have ht : headRate i + 0.5*acc w (i+1) ≤ headRate j + 0.5*acc w (j+1) := by
    rcases hij.eq_or_lt with rfl|hij
    · exact le_rfl
    rcases le_or_gt i 3 with hi|hi
    · have hu := hw.gap (show i+1 ≤ i+2 by omega) (show i+2 ≤ 36 by omega)
      push_cast at hu
      linarith only [hu,hw.increasing (by omega : i+2 ≤ j+1),(headRange i).2,(headRange j).1]
    have hj : ∀ i : ℕ, 3 < i → headRate i = 0.545 := by
      intro n h; unfold headRate; split_ifs <;> first | rfl | omega
    rw [hj i hi,hj j (by omega)]; linarith only [he]
  have hf : startRate (i+1) * acc w (i+1) ≤ startRate (j+1) * acc w (j+1) := by
    rcases hij.eq_or_lt with rfl|hlt
    · exact le_rfl
    unfold startRate
    have h₀ := hw.nn (i+1)
    split_ifs with h₁ _ _
    · linarith only [he]
    · have hu := hw.gap (show i+1 ≤ i+2 by omega) (by omega)
      have hb : acc w (i+1) ≤ 5 := (hw.max _).trans (by exact_mod_cast h₁.2)
      push_cast at hu
      linarith only [hu,hb,hw.increasing (show i+2 ≤ j+1 by omega)]
    all_goals linarith only [he,h₀]
  unfold width cap slow center
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (h.mono ?_) (h.mono
    (min_le_min ?_ ?_))) (h.mono ?_)) (by norm_num) <;> linarith only [he,hn,ht,hf]

theorem Base.minor (h : Base L) : pw L (-2.83) ≤ 0.000000001 :=
  h.cert 48 17 1 1000000000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.secondA (h : Base L) : pw L (-1.113588) ≤ 0.00028 :=
  h.cert 108 97 7 25000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.secondB (h : Base L) : pw L (-1.459) ≤ 2.21e-05 :=
  h.cert 124 85 221 10000000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

private theorem cap_small (h : Base L) (hw : Pace w) {a b d : ℝ} (hd : d ≤ acc w (i+1))
    (ha : pw L (-startRate (i+1)*d) ≤ a) (hb : pw L (-headRate i-0.5*d) ≤ b) :
    cap L w i ≤ a+b+0.000000001 := by
  refine add_le_add (add_le_add ((h.mono ?_).trans ha) ((h.mono ?_).trans hb))
    ((h.mono ?_).trans h.minor)
  · linarith only [mul_le_mul_of_nonneg_left hd (le_trans (by norm_num : (0:ℝ) ≤ 0.73)
      (startRate_bounds (i+1)).1)]
  · exact (min_le_left _ _).trans (by linarith only [hd])
  unfold slow
  linarith only [hw.nn (i+1),Nat.cast_nonneg (α:=ℝ) (i+1)]

theorem Base.init (h : Base L) (hw : Pace w) : cap L w 0 ≤ 0.0177 := by
  refine (cap_small h hw (a:=0.01734) (b:=0.000355) (hw.head (by decide : 1 ≤ 36))
    ?_ ?_).trans (by norm_num)
  · convert h.hZero using 2; norm_num [startRate]
  exact le_trans (h.mono (by norm_num [headRate])) h.headB
theorem Base.second (h : Base L) (hw : Pace w) : width L w 1 ≤ 0.000310 := by
  have he := cap_small h hw (a:=0.00028) (b:=0.0000221) (hw.head (by decide : 2 ≤ 36))
    (by convert h.secondA using 2; norm_num [startRate]) (by exact le_trans (h.mono (by norm_num [headRate])) h.secondB)
  unfold width
  linarith only [he]

theorem Base.width_bound (h : Base L) (hw : Pace w) (i : ℕ) :
    width L w i ≤ 3.051 * pw L (-0.227*(i+1:ℕ)) := by
  have he (a : ℝ) (ha : a ≤ -0.5*acc w (i+1)) :
      pw L a ≤ pw L (-0.227*(i+1:ℕ)) := h.mono (by linarith only [ha,hw.tail (i+1)])
  unfold width cap
  have h₁ := he (-startRate (i+1)*acc w (i+1)) (by linarith only [mul_le_mul_of_nonneg_right (startRate_bounds (i+1)).1 (hw.nn (i+1)),hw.nn (i+1)])
  have h₂ := he (center i (acc w (i+1))) ((min_le_left ..).trans
    (by linarith only [(headRange i).1]))
  have h₃ := he (-2.83+slow w i) (by unfold slow
                                     linarith only [Nat.cast_nonneg (α:=ℝ) (i+1)])
  linarith only [h₁,h₂,h₃,pw_pos L (-0.227*(i+1:ℕ))]

theorem Growth.ratio_small (h : Growth L c w n) (hj : 36 ≤ j) (hn : j ≤ n) :
    ‖ratio c j‖ ≤ 0.0177 := by
  rw [← wave_zero c (ratio c j)]
  exact (h.wave_le (by omega) hj hn).trans (h.init h.toPace)

end StandardMapModerateThreshold.Glide

/-!
## Real terminal conditions in the moderate range
-/

namespace StandardMapModerateThreshold.Glide

open Real Finset OAI.StandardMapEntropy Motion
open Complex (I)

variable {L s t r : ℝ} {c w : ℕ → ℝ} {i j p n : ℕ}

private theorem column_sq (c : ℕ → ℝ) (n : ℕ) :
    (‖1+ratio c n*I‖ * ‖A c n‖)^2 + (‖ratio c n‖*‖A c n‖)^2 + 2 = ‖A c n‖^2 := by
  have hh := Det.ends_sq (T c n)
  rw [Motion.area c n,show wedge 1 I = 1 by simp [wedge]] at hh
  rw [← column_norm,← norm_mul,ratio,div_mul_cancel₀ _ (A_ne c n),norm_neg]
  change _ = ‖Det.ends (T c n)‖^2
  rw [hh]
  simp [Motion.column,F,P,Det.first,Det.second,Complex.sq_norm,Complex.normSq_apply]

theorem Growth.small (h : Growth L c w n) : 0.999 ≤ ‖1+ratio c n*I‖ := by
  have hl := h.large h.long (le_refl n)
  have he : 1554 ≤ ‖A c n‖ := calc
    _ ≤ exp L := h.size
    _ = pw L 1 := (pw_one L).symm
    _ ≤ pw L (spanSize L c n) := h.mono (by linarith only [hl,h.nn n])
    _ = _ := h.pw_size c n
  have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1554) he 2
  have ht := pow_le_pow_left₀ (norm_nonneg _) (h.ratio_small h.long (le_refl n)) 2
  have hs := column_sq c n
  rw [mul_pow,mul_pow] at hs
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (pow_pos (A_pos c n) 2)
  linarith only [hu,hs,mul_le_mul_of_nonneg_right ht (sq_nonneg ‖A c n‖)]

theorem Growth.column (h : Growth L c w n) :
    0.999 * ‖A c n‖ ≤ |(F c n).re| + |(P c n).re| := by
  have h₁ := Complex.norm_le_abs_re_add_abs_im (Motion.column c n)
  rw [column_norm] at h₁
  exact (mul_le_mul_of_nonneg_right h.small (norm_nonneg _)).trans h₁

theorem Growth.unique_rejection (h : Growth L c w n)
    (hs : |s| ≤ 1) (hs' : ¬ Retained c s n)
    (ht : |t| ≤ 1) (ht' : ¬ Retained c t n) : |s-t| < 0.0041 := by
  have h₁ : |B c s n| < 0.00099 * ‖A c n‖ := lt_of_not_ge fun h₁ => hs' ⟨hs,h₁⟩
  have h₂ : |B c t n| < 0.00099 * ‖A c n‖ := lt_of_not_ge fun h₂ => ht' ⟨ht,h₂⟩
  have h₃ : |(F c n).re| ≤ |B c s n| + |(P c n).re| := by
    have he := abs_sub (B c s n) (s*(P c n).re)
    rw [abs_mul] at he
    unfold B at he ⊢
    rw [add_sub_cancel_right] at he
    exact he.trans (add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) hs) _)
  have h₄ : |s-t| * |(P c n).re| ≤ |B c s n| + |B c t n| := by
    rw [← abs_mul,show (s-t)*(P c n).re = B c s n - B c t n by unfold B; ring]
    exact abs_sub _ _
  by_contra! hf
  linarith only [h₁,h₂,h₃,h₄,h.column,mul_le_mul_of_nonneg_right hf (abs_nonneg (P c n).re),
    A_pos c n]

theorem Growth.line_bound (h : Growth L c w n) (ht : Retained c t n) (hp : p < n) :
    |line c (slope c t n) p| ≤ width L w p := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 0.999 by norm_num)
  refine (mul_le_mul_of_nonneg_right h.small (abs_nonneg _)).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,line_eq_wave]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add_right (mul_le_mul ht.correct (Complex.abs_re_le_norm _) (abs_nonneg _)
    (by positivity)) _).trans ?_
  rw [mul_assoc,mul_comm ((‖A c n‖⁻¹)^2)]
  refine ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (3000:ℝ) ≤ 3000)
    (by positivity : 0 ≤ ‖F c p‖ * (‖A c n‖⁻¹)^2)) _).trans
    (h.cost hp h.long le_rfl)).trans ?_
  unfold width
  linarith only [cap_pos L w p]

theorem Growth.kernel_bound (h : Growth L c w n) (ht : Retained c t n) (hi : i < n)
    (hj : j < n) :
    |kernel c (slope c t n) i j| ≤ width L w i * pw L (acc w j) := by
  have hf (p : ℕ) : |(F c p).re| ≤ pw L (acc w p) :=
    (Complex.abs_re_le_norm _).trans ((F_le _ _).trans (h.bound _))
  unfold kernel
  split_ifs with hij
  · rw [abs_mul,mul_comm]
    exact mul_le_mul ((h.line_bound ht hj).trans (h.decreasing h.toPace hij))
      ((hf i).trans (h.mono (h.increasing hij))) (abs_nonneg _) (width_pos _ _ _).le
  rw [abs_mul,mul_comm]
  exact mul_le_mul (h.line_bound ht hi) (hf j) (abs_nonneg _) (width_pos _ _ _).le

def lead (L : ℝ) (c : ℕ → ℝ) := min 0.588168 (spanSize L c 1)

def pivot (L : ℝ) (c : ℕ → ℝ) := 1.001 * pw L (-lead L c)

def reachSize (L : ℝ) (c : ℕ → ℝ) := min 0.575 (0.1578 / (exp L * pivot L c ^ 2))

theorem pivot_pos (L : ℝ) (c : ℕ → ℝ) : 0 < pivot L c := mul_pos (by norm_num) (pw_pos _ _)

theorem reachSize_pos (L : ℝ) (c : ℕ → ℝ) : 0 < reachSize L c :=
  lt_min (by norm_num) (div_pos (by norm_num) (mul_pos (exp_pos _) (pow_pos (pivot_pos _ _) _)))

theorem reachSize_le (L : ℝ) (c : ℕ → ℝ) : reachSize L c ≤ 0.575 := min_le_left _ _

theorem within {r : ℝ} (h : r ≤ reachSize L c) : exp L * pivot L c ^ 2 * r ≤ 0.1578 :=
  (le_div_iff₀' (mul_pos (exp_pos _) (pow_pos (pivot_pos _ _) _))).mp
    (h.trans (min_le_right ..))

theorem Growth.lead_ge (h : Growth L c w n) : 0.55188 ≤ lead L c := by
  have hy := h.relaxed (i:=1) (by decide)
  have ht := h.head (by decide : 1 ≤ 36)
  rw [Nat.cast_one] at ht
  exact le_min (by norm_num) (by linarith only [hy,ht])

theorem Growth.head_small (h : Growth L c w n) : pw L (-lead L c) ≤ 0.01734 :=
  (h.mono (neg_le_neg h.lead_ge)).trans h.hZero

theorem Growth.pivot_small (h : Growth L c w n) : pivot L c ≤ 0.01736 := by
  unfold pivot
  linarith only [h.head_small]

theorem Base.headExp (h : Base L) : pw L (-0.10376) ≤ 0.467 :=
  h.cert 14 135 467 1000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Growth.pivot_mass (h : Growth L c w n) : exp L * pivot L c^2 ≤ 0.468 := by
  rw [pivot,mul_pow,mul_left_comm,pw_sq,← pw_one L,← pw_add]
  have he := (h.mono (show 1+2*(-lead L c) ≤ -0.10376 by linarith only [h.lead_ge])).trans h.headExp
  linarith only [he]

theorem Growth.reach_ge (h : Growth L c w n) : 0.337 ≤ reachSize L c :=
  le_min (by norm_num) ((le_div_iff₀' (mul_pos (exp_pos _) (pow_pos (pivot_pos _ _) _))).mpr
    (by linarith only [h.pivot_mass]))

theorem Base.fullExp (h : Base L) : pw L (-0.176336) ≤ 0.2737 :=
  h.cert 73 414 2737 10000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.pivot_full (h : Base L) (hc : 0.588168 ≤ spanSize L c 1) :
    exp L * pivot L c^2 ≤ 0.2743 := by
  rw [pivot,lead,min_eq_left hc,mul_pow,mul_left_comm,pw_sq,← pw_one L,← pw_add,
    show (1:ℝ)+2*(-0.588168) = -0.176336 by norm_num]
  linarith only [h.fullExp]

theorem Base.full_reach (h : Base L) (hc : 0.588168 ≤ spanSize L c 1) :
    reachSize L c = 0.575 :=
  min_eq_left ((le_div_iff₀' (mul_pos (exp_pos _) (pow_pos (pivot_pos _ _) _))).mpr
    (by linarith only [h.pivot_full hc]))

theorem A_one (c : ℕ → ℝ) : ‖A c 1‖^2 = |c 0|^2+4 := by
  rw [A,F_succ,P_succ,P_zero,F_zero,Complex.sq_norm,Complex.normSq_apply,sq_abs]
  simp
  ring

theorem Growth.entry₀ (h : Growth L c w n) :
    0.99939 ≤ |c 0| * pw L (-lead L c) := by
  have he := h.mono (show lead L c ≤ spanSize L c 1 from min_le_right ..)
  rw [h.pw_size] at he
  have hu : 1 ≤ ‖A c 1‖ * pw L (-lead L c) := by
    rw [pw_neg,← div_eq_mul_inv,one_le_div (pw_pos _ _)]
    exact he
  have hs := pow_le_pow_left₀ zero_le_one hu 2
  rw [mul_pow,A_one] at hs
  have hf := pow_le_pow_left₀ (pw_pos _ _).le h.head_small 2
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (mul_nonneg (abs_nonneg _) (pw_pos _ _).le)
  rw [mul_pow]
  linarith only [hf,hs]

theorem Growth.slope_bound (h : Growth L c w n) (ht : Retained c t n) :
    |slope c t n| ≤ pivot L c := by
  have he := (h.line_bound ht (show 1 < n by have := h.long; omega)).trans (h.second h.toPace)
  rw [line_succ,line_zero,lag_zero] at he
  have hi : |c 0*slope c t n| ≤ 1.000310 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]
  rw [abs_mul] at hi
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 0.99939 by norm_num)
  refine (mul_le_mul_of_nonneg_right h.entry₀ (abs_nonneg _)).trans ?_
  rw [mul_right_comm,pivot,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hi]) (pw_pos _ _).le

end StandardMapModerateThreshold.Glide
