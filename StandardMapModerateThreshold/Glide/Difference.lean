module

public import StandardMapModerateThreshold.Glide.Perturb

/-!
# Comparison of prefix products
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Glide

open Real Finset OAI.StandardMapEntropy Motion

variable {L s x : ℝ} {c b w : ℕ → ℝ} {i j n : ℕ}

private def extra (L : ℝ) (i : ℕ) := 0.01804 * ∑ j ∈ Ico 1 i, decay L j

private theorem extra_rate (h : Base L) (i : ℕ) : extra L i ≤ 0.02811 := by
  have he := sum_decay zero_le_one h.rate (by norm_num) 1 i
  simp only [Nat.cast_one,one_mul] at he
  unfold extra decay
  linarith only [he]

private theorem short_bound (h : Change L c b w s n) (ha : x * |s| ≤ 0.325)
    (hd : ‖T b i-T c i‖ ≤ pw L (acc w i)*((x+extra L i)*|s|)) :
    ‖T b i‖ ≤ 1.35*pw L (acc w i) := by
  have hr : (x+extra L i)*|s| ≤ 0.35 := by
    linarith only [ha,mul_le_mul (extra_rate h.toBase i) h.shift (abs_nonneg _) (by norm_num)]
  linarith only [hd,h.bound i,norm_sub_norm_le (T b i) (T c i),
    mul_le_mul_of_nonneg_left hr (pw_pos L (acc w i)).le,pw_pos L (acc w i)]

private theorem error_bound (h : Change L c b w s n) (hx : 0 ≤ x) (ha : x * |s| ≤ 0.325)
    (h₀ : |b 0-c 0| ≤ pw L (w 0)*(x*|s|)) (hi : i ≤ n) :
    ‖T b i-T c i‖ ≤ pw L (acc w i)*((x+extra L i)*|s|) := by
  induction i with
  | zero =>
    rw [show T b 0 = T c 0 from rfl,sub_self,norm_zero,extra,Ico_eq_empty_of_le
      (by decide : 0 ≤ 1),sum_empty,mul_zero,add_zero]
    exact mul_nonneg (pw_pos _ _).le (by positivity)
  | succ i ih =>
    have hb := ih (by omega)
    have ht := short_bound h ha hb
    have he : T b (i+1)-T c (i+1) =
        (transferStep (b i)-transferStep (c i)).comp (T b i) +
        (transferStep (c i)).comp (T b i-T c i) := by
      apply ContinuousLinearMap.ext
      intro z
      simp only [T_step,sub_apply,add_apply,
        ContinuousLinearMap.comp_apply,map_sub]
      abel
    rcases i.eq_zero_or_pos with h₁|h₁
    · subst i
      have hu : T b 1 - T c 1 = transferStep (b 0)-transferStep (c 0) := by
        ext; rfl
      rw [hu,acc_succ,acc_zero,zero_add,extra,Ico_self,sum_empty,mul_zero,add_zero]
      exact (transferStep_difference_bound _ _).trans h₀
    rw [he,acc_succ,pw_add,show extra L (i+1) = extra L i + 0.01804*decay L i by
      rw [extra,extra,sum_Ico_succ_top h₁,mul_add]]
    apply (norm_add_le _ _).trans
    apply (add_le_add (((_ : ℂ →L[ℝ] ℂ).opNorm_comp_le _).trans
        (mul_le_mul ((transferStep_difference_bound _ _).trans (h.relative_diff h₁ hi)) ht
          (norm_nonneg _) (by have := pw_pos L (w i); have := decay_pos L i; positivity)))
      (((transferStep _).opNorm_comp_le _).trans (mul_le_mul (h.ctrl _) hb
        (norm_nonneg _) (pw_pos _ _).le))).trans
    have := pw_pos L (w i)
    have := decay_pos L i
    linarith only [show 0 ≤ pw L (w i) * pw L (acc w i) * decay L i * |s|
      by have := pw_pos L (acc w i); have := pw_pos L (w i); positivity]

theorem Change.growth (h : Change L c b w s n) (hi : i ≤ n) :
    ‖F b i‖ ≤ 1.35 * pw L (acc w i) :=
  by
    obtain ⟨x,hx,ha,he⟩ := h.first_row
    exact (F_le b i).trans (short_bound h ha (error_bound h hx ha he hi))

theorem Change.close (h : Change L c b w s n) (h₀ : b 0 = c 0) (hi : i ≤ n) :
    ‖F b i-F c i‖ ≤ pw L (acc w i)*(0.02811*|s|) := by
  have hh : |b 0-c 0| ≤ pw L (w 0)*(0*|s|) := by simp [h₀]
  have ht := error_bound h le_rfl (by norm_num) hh hi
  have he : F b i-F c i = Det.first (T b i-T c i) := by
    simp [F,Det.first]
    rfl
  rw [he]
  refine (first_norm _).trans (ht.trans ?_)
  rw [zero_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (extra_rate h.toBase _) (abs_nonneg _)) (pw_pos _ _).le

theorem Change.small (h : Change L c b w s n) (h₀ : b 0 = c 0) (hi : i ≤ n) :
    ‖F b i‖ ≤ 1.0162 * pw L (acc w i) := by
  have he := (F_le c i).trans (h.bound i)
  have hf := mul_le_mul_of_nonneg_left h.shift (pw_pos L (acc w i)).le
  linarith only [he,hf,h.close h₀ hi,norm_sub_norm_le (F b i) (F c i),pw_pos L (acc w i)]

end StandardMapModerateThreshold.Glide

/-!
## Recovering the first row in the real determinant
-/

namespace StandardMapModerateThreshold.Glide

open Real Finset OAI.StandardMapEntropy Motion

variable {L s t x y : ℝ} {c b w : ℕ → ℝ} {i j n : ℕ}

theorem Change.base_bound (h : Change L c b w s n) (h₀ : b 0 = c 0)
    (ht : Retained c t n) :
    |B b t n / B c t n - 1| ≤ 0.43325 * |s| := by
  have hn : 0 < n := by have := h.long; omega
  rw [B_change b ht.ne,add_sub_cancel_left]
  have he : ∑ j ∈ Ico 1 n, (b j-c j)*(F b j).re*line c (slope c t n) j =
      ∑ j ∈ range n, (b j-c j)*(F b j).re*line c (slope c t n) j := by
    rw [sum_Ico_eq_sub _ hn,sum_range_one,h₀,sub_self,zero_mul,zero_mul,sub_zero]
  rw [← he]
  have hb : ∑ j ∈ Ico 1 n, 7.281*|s| *mass L w j ≤ 0.43325*|s| := by
    rw [← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (h.toBase.cost h.toPace n) (abs_nonneg s),
      abs_nonneg s]
  apply le_trans _ hb
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  obtain ⟨hp,hq⟩ := mem_Ico.mp hi
  have hw := width_pos L w i
  have ha := pw_pos L (acc w i)
  rw [abs_mul,abs_mul]
  apply (mul_le_mul (mul_le_mul (h.diff i hp hq) ((Complex.abs_re_le_norm _).trans
    (h.small h₀ hq.le)) (abs_nonneg _) (by positivity))
    (h.line_bound ht hq) (abs_nonneg _) (by positivity)).trans
  unfold mass
  linarith only [show 0 ≤ exp L * width L w i^2 * pw L (acc w i)*|s| by positivity]

theorem Change.base_pos (h : Change L c b w s n) (h₀ : b 0 = c 0) (ht : Retained c t n) :
    0.75 ≤ B b t n / B c t n := by
  linarith only [(abs_le.mp (h.base_bound h₀ ht)).1,h.shift]

theorem Change.base_ne (h : Change L c b w s n) (h₀ : b 0 = c 0) (ht : Retained c t n) :
    B b t n ≠ 0 := by
  intro he
  have hh := h.base_pos h₀ ht
  rw [he,zero_div] at hh
  norm_num at hh

@[simp] theorem center_zero (c b : ℕ → ℝ) : centerOnly c b 0 = c 0 := ite_eq_left rfl

theorem ratio_factor (hb : B (centerOnly c b) t n ≠ 0) (hn : 0 < n) :
    B b t n / B (centerOnly c b) t n =
    1 + (b 0-c 0)*slope (centerOnly c b) t n := by
  rw [B_change b hb]
  apply congrArg (1+·)
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)]
  · rw [center_zero,F_zero,Complex.one_re,mul_one,line_zero]
  intro i _ hi
  rw [centerOnly,ite_eq_right hi,sub_self,zero_mul,zero_mul]

theorem Change.factor_lower (h : Change L c b w s n) (ht : Retained c t n) :
    0.008 ≤ B b t n / B (centerOnly c b) t n := by
  have hb := h.fixed_head.base_ne (center_zero c b) ht
  rw [ratio_factor hb (by have := h.long; omega)]
  linarith only [(abs_le.mp (h.first_control (h.fixed_head.new_slope (center_zero c b) ht hb))).1]

theorem Change.total_lower (h : Change L c b w s n) (ht : Retained c t n) :
    0.006 ≤ B b t n / B c t n := by
  have hh := mul_le_mul (h.factor_lower ht) (h.fixed_head.base_pos (center_zero c b) ht)
    (by norm_num) (by linarith only [h.factor_lower ht])
  rw [div_mul_div_cancel₀ (h.fixed_head.base_ne (center_zero c b) ht)] at hh
  exact le_trans (by norm_num) hh

theorem Change.ne (h : Change L c b w s n) (ht : Retained c t n) :
    B b t n ≠ 0 := by
  intro he
  have hh := h.total_lower ht
  rw [he,zero_div] at hh
  norm_num at hh

private theorem abs_choice (x y : ℝ) :
    ∃ t : ℝ, |t| ≤ 1 ∧ |x|+|y| ≤ |x+t*y| := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · exact ⟨1,by norm_num,by rw [one_mul,abs_of_nonneg hx,abs_of_nonneg hy,
      abs_of_nonneg (add_nonneg hx hy)]⟩
  · exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonneg hx,abs_of_nonpos hy,
      abs_of_nonneg (add_nonneg hx (neg_nonneg.mpr hy))]⟩
  · exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos hx,abs_of_nonneg hy,
      abs_of_nonpos (add_nonpos hx (neg_nonpos.mpr hy))]; linarith only⟩
  exact ⟨1,by norm_num,by rw [one_mul,abs_of_nonpos hx,abs_of_nonpos hy,
    abs_of_nonpos (add_nonpos hx hy)]; linarith only⟩

theorem B_bound (hu : |t| ≤ 1) (c : ℕ → ℝ) (n : ℕ) : |B c t n| ≤ 2*‖A c n‖ := by
  have he : ‖P c n‖ ≤ ‖T c n‖ := second_norm _
  rw [B]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith only [Complex.abs_re_le_norm (F c n),Complex.abs_re_le_norm (P c n),
    mul_le_of_le_one_left (abs_nonneg (P c n).re) hu,he,F_le c n,below_A c n]

theorem Change.A_lower (h : Change L c b w s n) (hj : 36 ≤ j) (hn : j ≤ n) :
    0.002995 ≤ ‖A b j / A c j‖ := by
  have g := h.less hj hn
  obtain ⟨t,ht,hb⟩ := abs_choice (F c j).re (P c j).re
  have he : 0.999 * ‖A c j‖ ≤ |B c t j| := g.column.trans hb
  have hr : Retained c t j := ⟨ht,by linarith only [he,A_pos c j]⟩
  have hu := (g.total_lower hr).trans (le_abs_self _)
  rw [abs_div,le_div_iff₀ (abs_pos.mpr hr.ne)] at hu
  rw [norm_div,le_div_iff₀ (A_pos _ _)]
  linarith only [hu,B_bound ht b j,he,A_pos c j]

end StandardMapModerateThreshold.Glide

/-!
## Cancellation in the ratio of the two determinants
-/

namespace StandardMapModerateThreshold.Glide

open Real Finset OAI.StandardMapEntropy Motion

variable {L s : ℝ} {c b w : ℕ → ℝ} {i j n m : ℕ}

def tail (m : ℕ) : ℝ := 0.9964^(m-40)
theorem tail_pos (m : ℕ) : 0 < tail m := by unfold tail; positivity

theorem Base.tailRate (h : Base L) : pw L (-0.0005) ≤ 0.9964 :=
  h.cert 1 2000 2491 2500 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.tailHead (h : Base L) : pw L (-5) ≤ 0.000000000000000112 :=
  h.cert 5 1 7 62500000000000000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.tailGap (h : Base L) : pw L (-0.03) ≤ 0.803 :=
  h.cert 3 100 803 1000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.tail_le (h : Base L) (hm : 40 ≤ m) :
    pw L (-0.0005*((m:ℝ)-40)) ≤ tail m := by
  rw [show (m:ℝ)-40 = ((m-40:ℕ):ℝ) by rw [Nat.cast_sub hm]; norm_num,mul_comm,pw_nat]
  exact pow_le_pow_left₀ (pw_pos _ _).le h.tailRate _

theorem Base.end08 (h : Base L) : pw L (-0.08) ≤ 0.56 :=
  h.cert 2 25 14 25 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Growth.difference (h : Growth L c w n) (hm : 36 ≤ m) (hmj : m ≤ j) (hn : j ≤ n) :
    ‖ratio c m-ratio c j‖ ≤ pw L (-5.87-0.908*m) := by
  have hb : ‖ratio c m - ratio c j‖ ≤
      pw L (-5.95-0.908*m) * (1/(1-0.00135)) := by
    refine (ratio_sum _ hmj).trans (le_trans ?_
      (sum_decay (pw_pos _ _).le h.endQ (by norm_num) m j))
    apply sum_le_sum
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    apply (h.step_cost i).trans
    rw [← pw_add]
    have h₃ := h.high_floor (i:=i+1) (by omega) (by omega)
    rw [Nat.cast_succ] at h₃
    exact h.mono (by linarith only [h.high_floor (hm.trans h₁) (by omega),h₃,h.high i,
      show (m:ℝ) ≤ i by exact_mod_cast h₁])
  apply hb.trans
  rw [show -5.95-0.908*(m:ℝ) = -5.87-0.908*m + -0.08 by ring,pw_add,mul_assoc]
  exact mul_le_of_le_one_right (pw_pos _ _).le (by linarith only [h.end08])

theorem Change.small_diff (h : Change L c b w s n) (hi : i < n) :
    |b i-c i| ≤ 13 * pw L (1-0.227*(i+1:ℕ)) := by
  rw [sub_eq_add_neg (1:ℝ),pw_add,pw_one,← neg_mul]
  rcases i.eq_zero_or_pos with h₁|h₁
  · subst i
    apply h.first_diff.trans
    have he : pivot L c ≤ 1.001*pw L (-0.227*(0+1:ℕ)) := by
      unfold pivot
      exact mul_le_mul_of_nonneg_left (h.mono (by push_cast; linarith only [h.lead_ge])) (by norm_num)
    have he' := mul_le_mul he h.shift (abs_nonneg _) (mul_nonneg (by norm_num) (pw_pos _ _).le)
    linarith only [mul_le_mul_of_nonneg_left he' (exp_pos L).le,
      mul_nonneg (exp_pos L).le (pw_pos L (-0.227*(0+1:ℕ))).le]
  apply (h.diff i h₁ hi).trans
  have he := mul_le_mul (h.width_bound h.toPace i) h.shift (abs_nonneg _)
    (mul_nonneg (by norm_num) (pw_pos _ _).le)
  linarith only [mul_le_mul_of_nonneg_left he (exp_pos L).le,
    mul_nonneg (exp_pos L).le (pw_pos L (-0.227*(i+1:ℕ))).le]

theorem Change.common_item (h : Change L c b w s n) (hm : 40 ≤ m) (hmj : m ≤ j)
    (hn : j ≤ n) (hi : i < splitAt m) :
    ‖item c b j i - item c b m i‖ ≤
      0.000000000000002 * tail m * pw L (-0.03*i) := by
  have hp : 2*(i:ℝ) ≤ m := by
    exact_mod_cast (show 2*i ≤ m by unfold splitAt at hi; omega)
  have hi' : i < n := by unfold splitAt at hi; omega
  have he := (F_le c i).trans ((h.bound i).trans (h.mono (h.max i)))
  have hb := (h.growth hi'.le).trans
    (mul_le_mul_of_nonneg_left (h.mono (h.max i)) (by norm_num))
  rw [item,item,← mul_sub,norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    wave,wave,add_sub_add_left_eq_sub,← sub_mul,norm_mul,norm_sub_rev (ratio c j)]
  apply (mul_le_mul (mul_le_mul (h.small_diff hi') hb (norm_nonneg _)
    (mul_nonneg (by norm_num) (pw_pos _ _).le))
    (mul_le_mul (h.difference (by omega) hmj hn) he (norm_nonneg _) (pw_pos _ _).le)
    (by positivity) (mul_nonneg (mul_nonneg (by norm_num) (pw_pos _ _).le)
      (mul_nonneg (by norm_num) (pw_pos _ _).le))).trans
  have hh : pw L (1-0.227*(i+1:ℕ))*pw L i*(pw L (-5.87-0.908*m)*pw L i) ≤
      0.000000000000000112 * tail m * pw L (-0.03*i) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul h.tailHead
      (h.tail_le hm) (pw_pos _ _).le (by norm_num)) (pw_pos _ _).le)
    rw [← pw_add,← pw_add,← pw_add,← pw_add,← pw_add,Nat.cast_succ]
    exact h.mono (by linarith only [hp,Nat.cast_nonneg (α:=ℝ) i])
  linarith only [hh,mul_nonneg (tail_pos m).le (pw_pos L (-0.03*i)).le]

theorem Change.shared (h : Change L c b w s n) (hm : 40 ≤ m) (hmj : m ≤ j)
    (hn : j ≤ n) :
    ‖(∑ i ∈ range (splitAt m), item c b j i) - ∑ i ∈ range (splitAt m), item c b m i‖ ≤
      0.000000000000011 * tail m := by
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun i hi => h.common_item hm hmj hn (mem_range.mp hi))).trans
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (geometric (splitAt m)
    h.tailGap (by norm_num)) (tail_pos m).le,tail_pos m]

end StandardMapModerateThreshold.Glide

/-!
## Change in logarithmic determinant differences
-/

namespace StandardMapModerateThreshold.Glide

open Real Finset OAI.StandardMapEntropy Motion

variable {L s : ℝ} {b c w : ℕ → ℝ} {i j k n : ℕ}

theorem Change.far (h : Change L c b w s n) (hk : 51 ≤ k) (hkj : k ≤ j)
    (hn : j ≤ n) : ‖∑ i ∈ Ico (splitAt k) j, item c b j i‖ ≤
      0.000000000001671 * tail k := by
  have hm : 25 ≤ splitAt k := by unfold splitAt; omega
  have he : (k:ℝ) ≤ 2*(splitAt k:ℝ)+2 := by
    exact_mod_cast (show k ≤ 2*splitAt k + 2 by unfold splitAt; omega)
  have hd := (h.remote h.toPace hm j).trans (mul_le_mul_of_nonneg_left
    ((h.mono (by linarith only [he])).trans (h.tail_le (by omega : 40 ≤ k))) (by norm_num))
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=5.57 * ∑ i ∈ Ico (splitAt k) j, mass L w i) _ (by
    linarith only [hd,tail_pos k])
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨hp,hq⟩ := mem_Ico.mp hi
  have hw := width_pos L w i
  have ha := pw_pos L (acc w i)
  rw [item,norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul (mul_le_mul (h.diff i (by omega) (hq.trans_le hn)) (h.growth
    (hq.le.trans hn)) (norm_nonneg _) (by positivity))
    ((h.wave_le hq (by omega) hn).trans (cap_le _ _ _)) (norm_nonneg _) (by positivity)).trans
  have hr : 0 ≤ exp L * width L w i^2 * pw L (acc w i) := by positivity
  unfold mass
  linarith only [mul_le_mul_of_nonneg_right h.shift hr,hr]

private theorem diff_estimate {a b c d : ℂ} :
    ‖(a+b)-(c+d)‖ ≤ ‖a-c‖+‖b‖+‖d‖ := by
  rw [add_sub_add_comm,add_assoc]
  exact (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)

theorem Change.quotients (h : Change L c b w s n) (hk : 51 ≤ k) (hkj : k ≤ j)
    (hn : j ≤ n) :
    ‖A b j/A c j - A b k/A c k‖ ≤ 0.0000000000034 * tail k := by
  have hm : splitAt k ≤ k := by unfold splitAt; omega
  rw [A_change,A_change,add_sub_add_left_eq_sub]
  change ‖(∑ i ∈ range j, item c b j i) - ∑ i ∈ range k, item c b k i‖ ≤ _
  rw [← sum_range_add_sum_Ico _ (hm.trans hkj),← sum_range_add_sum_Ico _ hm]
  apply diff_estimate.trans
  linarith only [h.shared (by omega : 40 ≤ k) hkj hn,h.far hk hkj hn,h.far hk le_rfl (hkj.trans hn),tail_pos k]

theorem Change.size_diff (h : Change L c b w s n) (hk : 51 ≤ k) (hkj : k ≤ j)
    (hn : j ≤ n) :
    |(spanSize L b j - spanSize L b k) - (spanSize L c j - spanSize L c k)| ≤
      0.000000000155 * tail k := by
  have hh := (log_diff (by norm_num : (0:ℝ) < 0.002995) (h.A_lower (by omega) hn)
    (h.A_lower (by omega) (hkj.trans hn))).trans
      ((abs_norm_sub_norm_le _ _).trans (h.quotients hk hkj hn))
  rw [norm_div,norm_div,log_div (A_pos _ _).ne' (A_pos _ _).ne',
    log_div (A_pos _ _).ne' (A_pos _ _).ne'] at hh
  unfold spanSize
  rw [sub_sub_sub_comm,← sub_div,← sub_div,← sub_div,abs_div,abs_of_pos h.pos,div_le_iff₀ h.pos]
  linarith only [hh,mul_le_mul_of_nonneg_left h.log.le (tail_pos k).le,tail_pos k]

theorem Growth.big_A (h : Growth L c w n) (hk : 51 ≤ k) (hkj : k ≤ j)
    (hn : j ≤ n) : 1 ≤ 0.000000000000000112 * tail k * ‖A c j‖ := by
  apply (inv_le_iff_one_le_mul₀ (A_pos c j)).mp
  rw [← h.pw_size,← pw_neg]
  apply le_trans _ (mul_le_mul h.tailHead (h.tail_le (by omega : 40 ≤ k)) (pw_pos _ _).le (by norm_num))
  rw [← pw_add]
  have hv : (40:ℝ) ≤ k := by exact_mod_cast (by omega : 40 ≤ k)
  have hm : (k:ℝ) ≤ j := by exact_mod_cast hkj
  exact h.mono (by linarith only [hv,hm,h.high_floor (i:=j) (by omega) hn])

private theorem log_aux {z u L : ℝ} (hL : 7 ≤ L)
    (hu : 1 ≤ u) (hz : 1 ≤ z * (u+u⁻¹)) :
    |log (u+u⁻¹)/L-log u/L| ≤ 2*z := by
  have hl : 0 < L := by linarith only [hL]
  have hv : 0 < u := by linarith only [hu]
  have hi := inv_le_one_of_one_le₀ hu
  have hp : 0 ≤ z := nonneg_of_mul_nonneg_left (by linarith only [hz] : 0 ≤ z*(u+u⁻¹))
    (by positivity)
  have hh : u⁻¹ ≤ 2*z := by
    rw [inv_le_iff_one_le_mul₀ hv]
    linarith only [hz,mul_le_mul_of_nonneg_left (hi.trans hu) hp]
  have he := log_diff zero_lt_one (hu.trans (le_add_of_nonneg_right (inv_pos.mpr hv).le)) hu
  rw [add_sub_cancel_left,abs_of_pos (inv_pos.mpr hv),mul_one] at he
  rw [← sub_div,abs_div,abs_of_pos hl,div_le_iff₀ hl]
  linarith only [he,hh,hp,mul_le_mul_of_nonneg_left hL hp]

private theorem close_size (h : Base L) (hh : 1 ≤ 0.0000000000001 * tail k * ‖A c j‖) :
    |spanSize L c j - Motion.height L c j| ≤ 0.00000000000021*tail k := by
  rw [spanSize,Motion.height,A_norm]
  rw [A_norm] at hh
  apply le_trans (log_aux (by linarith only [h.log] : 7 ≤ L) (Motion.norm_one c j)
    hh)
  linarith only [tail_pos k]

theorem Change.height_diff (h : Change L c b w s n) (hk : 51 ≤ k) (hkj : k ≤ j)
    (hn : j ≤ n) :
    |(Motion.height L b j - Motion.height L b k) -
      (Motion.height L c j - Motion.height L c k)| ≤ 0.000000000156 * tail k := by
  have hh (p : ℕ) (hp : k ≤ p) (hq : p ≤ n) :
      |spanSize L c p - Motion.height L c p| ≤ 0.00000000000021 * tail k ∧
      |spanSize L b p - Motion.height L b p| ≤ 0.00000000000021 * tail k := by
    have he := h.big_A hk hp hq
    have hd := h.A_lower (by omega : 36 ≤ p) hq
    rw [norm_div,le_div_iff₀ (A_pos _ _)] at hd
    have hp' := mul_nonneg (tail_pos k).le (A_pos c p).le
    constructor <;> apply close_size h.toBase <;>
      linarith only [he,hp',mul_le_mul_of_nonneg_left hd (tail_pos k).le]
  obtain ⟨a₁,a₂⟩ := hh j hkj hn
  obtain ⟨b₁,b₂⟩ := hh k le_rfl (hkj.trans hn)
  have he := h.size_diff hk hkj hn
  rw [abs_le] at *
  constructor <;> linarith only [a₁,a₂,b₁,b₂,he,tail_pos k]

end StandardMapModerateThreshold.Glide
