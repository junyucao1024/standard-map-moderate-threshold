module

public import StandardMapModerateThreshold.Motion.Distortion

/-!
# Stability of a difference of two prefix sizes
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy

def tail (k : ℕ) : ℝ := 0.964^(k-32)

def item (c b : ℕ → ℝ) (j i : ℕ) :=
  ((b i:ℂ) - c i) * F b i * wave c (ratio c j) i

variable {L s : ℝ} {b c w : ℕ → ℝ} {i j k n : ℕ}

theorem tail_pos (k : ℕ) : 0 < tail k := by unfold tail; positivity

theorem Regime.tail (r : Regime L) (hk : 32 ≤ k) :
    pw L (-0.004125*((k:ℝ)-32)) ≤ Motion.tail k := by
  rw [show (k:ℝ)-32 = ((k-32:ℕ):ℝ) by rw [Nat.cast_sub hk]; norm_num,
    mul_comm,pw_nat]
  exact pow_le_pow_left₀ (pw_pos _ _).le r.late _

theorem Growth.wave_sub (h : Growth L c w n) (hk : 32 ≤ k) (hkj : k ≤ j)
    (hn : j ≤ n) (hi : i < splitAt k) :
    ‖wave c (ratio c j) i - wave c (ratio c k) i‖ ≤
      0.000000000001 * tail k * width L w i := by
  rw [wave,wave,add_sub_add_left_eq_sub,← sub_mul,norm_mul,norm_sub_rev]
  have ht : pw L (-0.77*acc w (i+1)) ≤ width L w i := by
    refine le_trans ?_ (le_mul_of_one_le_left (core_pos _ _).le (by norm_num : (1:ℝ) ≤ 1.01))
    unfold core
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (pw_pos _ _).le) (pw_pos _ _).le
  refine (mul_le_mul (h.difference hk hkj hn) ((F_le _ _).trans (h.bound _))
    (norm_nonneg _) (pw_pos _ _).le).trans ?_
  refine le_trans ?_ (mul_le_mul (mul_le_mul h.earlyDiff (h.toRegime.tail hk)
    (pw_pos _ _).le (by norm_num)) ht (pw_pos _ _).le (by have := tail_pos k; positivity))
  rw [← pw_add,← pw_add,← pw_add]
  have hi' : 2*(i:ℝ) ≤ k := by
    exact_mod_cast (show 2*i ≤ k by unfold splitAt at hi; omega)
  have hh := h.max (i+1)
  rw [Nat.cast_succ] at hh
  exact h.mono (by linarith only [h.min k,h.max i,hh,hi',Nat.cast_nonneg (α := ℝ) k])

theorem Perturbed.part (h : Perturbed L c b w s n)
    (hj : 32 ≤ j) (hn : j ≤ n) (a : Finset ℕ) (ha : a ⊆ range j) :
    ‖∑ i ∈ a, item c b j i‖ ≤ 4.25 * ∑ i ∈ a, mass L w i := by
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp (ha hi)
  rw [item,norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (h.wave_bound hi' hj hn) (by positivity)).trans ?_
  exact (h.atom (hi'.trans_le hn)).trans (mul_le_mul_of_nonneg_right
    (by linarith only [h.shift]) (mass_pos _ _ _).le)

theorem Perturbed.A_nonzero (h : Perturbed L c b w s n) (hj : 32 ≤ j) (hn : j ≤ n) :
    0.59 ≤ ‖A b j / A c j‖ := by
  have ht := h.part hj hn (range j) (Subset.refl _)
  have hh := norm_le_norm_add_norm_sub (A b j / A c j) (1:ℂ)
  rw [show ‖(1:ℂ)‖ = 1 by simp,A_change,add_sub_cancel_left] at hh
  rw [A_change]
  unfold item at ht
  linarith only [hh,ht,h.whole h.toWeights j]

theorem Perturbed.shared (h : Perturbed L c b w s n) (hk : 32 ≤ k) (hkj : k ≤ j)
    (hn : j ≤ n) :
    ‖(∑ i ∈ range (splitAt k), item c b j i) - ∑ i ∈ range (splitAt k), item c b k i‖ ≤
      0.000000000001 * tail k := by
  have hp := tail_pos k
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := 0.000000000001 * tail k * (4.25 * ∑ i ∈ range (splitAt k), mass L w i))
    ?_ (mul_le_of_le_one_right (by positivity) (by linarith only [h.whole h.toWeights (splitAt k)]))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have hi'' : i < n := by unfold splitAt at hi'; omega
  rw [item,item,← mul_sub,norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (h.wave_sub hk hkj hn hi') (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((h.atom hi'').trans (mul_le_mul_of_nonneg_right
    (by linarith only [h.shift]) (mass_pos _ _ _).le)) (by positivity)

theorem Perturbed.far (h : Perturbed L c b w s n) (hk : 32 ≤ k) (hkj : k ≤ j)
    (hn : j ≤ n) : ‖∑ i ∈ Ico (splitAt k) j, item c b j i‖ ≤ 0.000000064 * tail k := by
  refine (h.part (hk.trans hkj) hn _ (fun _ hi => mem_range.mpr (mem_Ico.mp hi).2)).trans ?_
  have hh := (h.remote h.toWeights hk j).trans
    (mul_le_mul_of_nonneg_left (h.toRegime.tail hk) (by norm_num))
  linarith only [hh,tail_pos k]

private theorem diff_estimate {a b c d : ℂ} :
    ‖(a+b)-(c+d)‖ ≤ ‖a-c‖+‖b‖+‖d‖ := by
  rw [add_sub_add_comm,add_assoc]
  exact (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)

theorem Perturbed.quotients (h : Perturbed L c b w s n) (hk : 32 ≤ k) (hkj : k ≤ j)
    (hn : j ≤ n) :
    ‖A b j/A c j - A b k/A c k‖ ≤ 0.00000013 * tail k := by
  have hm : splitAt k ≤ k := by unfold splitAt; omega
  rw [A_change,A_change,add_sub_add_left_eq_sub]
  change ‖(∑ i ∈ range j, item c b j i) - ∑ i ∈ range k, item c b k i‖ ≤ _
  rw [← sum_range_add_sum_Ico _ (hm.trans hkj),← sum_range_add_sum_Ico _ hm]
  apply diff_estimate.trans
  linarith only [h.shared hk hkj hn,h.far hk hkj hn,h.far hk le_rfl (hkj.trans hn),tail_pos k]

private theorem log_upper {x y r : ℝ} (hr : 0 < r) (hx : r ≤ x) (hy : r ≤ y) :
    (log x-log y)*r ≤ |x-y| := by
  by_cases hl : log x ≤ log y
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) hr.le).trans (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr (le_of_not_ge hl))).trans ?_
  have hp := hr.trans_le hx
  have hq := hr.trans_le hy
  have ht := log_le_sub_one_of_pos (div_pos hp hq)
  rw [log_div hp.ne' hq.ne'] at ht
  refine (mul_le_mul_of_nonneg_right ht hq.le).trans ?_
  rw [sub_mul,div_mul_cancel₀ _ hq.ne',one_mul]
  exact le_abs_self _

theorem log_diff {x y r : ℝ} (hr : 0 < r) (hx : r ≤ x) (hy : r ≤ y) :
    |log x-log y| *r ≤ |x-y| := by
  have h₁ := log_upper hr hx hy
  have h₂ := log_upper hr hy hx
  rw [abs_sub_comm y] at h₂
  rw [← abs_of_pos hr,← abs_mul,abs_le]
  constructor
  · linarith only [h₂]
  exact h₁

theorem Perturbed.size_diff (h : Perturbed L c b w s n) (hk : 32 ≤ k) (hkj : k ≤ j)
    (hn : j ≤ n) :
    |(spanSize L b j - spanSize L b k) - (spanSize L c j - spanSize L c k)| ≤
      0.000000025 * tail k := by
  have hh := (log_diff (by norm_num : (0:ℝ) < 0.59) (h.A_nonzero (hk.trans hkj) hn)
    (h.A_nonzero hk (hkj.trans hn))).trans
      ((abs_norm_sub_norm_le _ _).trans (h.quotients hk hkj hn))
  rw [norm_div,norm_div,log_div (A_pos _ _).ne' (A_pos _ _).ne',
    log_div (A_pos _ _).ne' (A_pos _ _).ne'] at hh
  unfold spanSize
  rw [sub_sub_sub_comm,← sub_div,← sub_div,← sub_div,abs_div,abs_of_pos h.pos,div_le_iff₀ h.pos]
  linarith only [hh,mul_le_mul_of_nonneg_left h.base.le (tail_pos k).le,tail_pos k]

end StandardMapModerateThreshold.Motion

/-!
## Stability of the clipped length away from the initial row
-/

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy

variable {L s : ℝ} {b c w : ℕ → ℝ} {i j k n : ℕ}

theorem Perturbed.clip_diff (h : Perturbed L c b w s n) (hi : i < n) :
    |clip L b i - clip L c i| ≤ 3 * width L w i := by
  have he := log_diff (by positivity : 0 < exp L/5) (le_max_left _ (|b i|+2))
    (le_max_left _ (|c i|+2))
  have hmax := abs_max_sub_max_le_max (exp L/5) (|b i|+2) (exp L/5) (|c i|+2)
  rw [sub_self,abs_zero,add_sub_add_right_eq_sub,max_eq_right (abs_nonneg (|b i|-|c i|))] at hmax
  have hh := (he.trans (hmax.trans (abs_abs_sub_abs_le_abs_sub _ _))).trans (h.diff i hi)
  apply le_of_mul_le_mul_right _ (exp_pos L)
  rw [clip,clip,← sub_div,abs_div,abs_of_pos h.pos,div_mul_eq_mul_div,div_le_iff₀ h.pos]
  have hw := width_pos L w i
  have hp : 0 ≤ exp L * width L w i := by positivity
  linarith only [hh,mul_le_mul_of_nonneg_right h.base.le hp,
    mul_le_mul_of_nonneg_left h.shift hp,hp]

theorem Regime.far_width (r : Regime L) (h : Weights w) (hk : 32 ≤ k) :
    width L w k ≤ 0.000000000001 * Motion.tail k := by
  refine (r.wmax h k).trans ?_
  refine le_trans ?_ (mul_le_mul r.earlyDiff (r.tail hk) (pw_pos _ _).le (by norm_num))
  rw [← pw_add]
  exact (mul_le_of_le_one_left (pw_pos _ _).le (by norm_num)).trans (r.mono
    (by linarith only [show 32 ≤ (k:ℝ) by exact_mod_cast hk]))

theorem Perturbed.acc_diff (h : Perturbed L c b w s n) (hk : 32 ≤ k) (hkj : k ≤ j)
    (hn : j ≤ n) :
    |(acc (clip L b) j - acc (clip L b) k) - (acc (clip L c) j - acc (clip L c) k)| ≤
      0.00000000001 * Motion.tail k := by
  unfold acc
  rw [← sum_Ico_eq_sub _ hkj,← sum_Ico_eq_sub _ hkj,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ht := sum_decay (width_pos L w k).le h.contraction (by norm_num) k j
  refine le_trans (b := 3 * ∑ i ∈ Ico k j, width L w k * pw L (-0.416625*((i:ℝ)-k))) ?_ ?_
  · rw [mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    exact (h.clip_diff (h₂.trans_le hn)).trans
      (mul_le_mul_of_nonneg_left (h.rate h.toWeights h₁) (by norm_num))
  linarith only [ht,h.far_width h.toWeights hk,tail_pos k]

end StandardMapModerateThreshold.Motion
