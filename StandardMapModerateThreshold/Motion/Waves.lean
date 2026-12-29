module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import StandardMapModerateThreshold.Motion.Numbers

/-!
# Rescaled growth along finite prefixes
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy

def acc (w : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, w j

structure Weights (w : ℕ → ℝ) : Prop where
  lo : ∀ j, 0.825 ≤ w j
  hi : ∀ j, w j ≤ 1

structure Rows (L : ℝ) (c w : ℕ → ℝ) : Prop extends Regime L, Weights w where
  ctrl : ∀ j, |c j|+1 ≤ pw L (w j)

variable {L : ℝ} {c w : ℕ → ℝ} {n i j : ℕ}

@[simp] theorem acc_zero (w : ℕ → ℝ) : acc w 0 = 0 := by simp [acc]
theorem acc_succ (w : ℕ → ℝ) (i : ℕ) : acc w (i+1) = acc w i + w i := sum_range_succ _ _

theorem Weights.min (h : Weights w) (i : ℕ) : 0.825*i ≤ acc w i := by
  simpa [mul_comm,acc] using sum_le_sum (s := range i) (fun j _ => h.lo j)

theorem Weights.max (h : Weights w) (i : ℕ) : acc w i ≤ i := by
  simpa [acc] using sum_le_sum (s := range i) (fun j _ => h.hi j)

theorem Weights.gap (h : Weights w) (hij : i ≤ j) :
    acc w i + 0.825*((j:ℝ)-i) ≤ acc w j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [acc_succ,Nat.cast_succ]
    linarith only [h.lo j,ih]

theorem Weights.increasing (h : Weights w) : Monotone (acc w) :=
  monotone_nat_of_le_succ (fun j => by
    rw [acc_succ]
    exact le_add_of_nonneg_right ((by norm_num : (0:ℝ) ≤ 0.825).trans (h.lo j)))

theorem Weights.nn (h : Weights w) (i : ℕ) : 0 ≤ acc w i :=
  (show 0 ≤ 0.825*(i:ℝ) by positivity).trans (h.min i)

theorem T_step (c : ℕ → ℝ) (n : ℕ) :
    T c (n+1) = (transferStep (c n)).comp (T c n) := rfl

theorem T_upper (c : ℕ → ℝ) (n : ℕ) : ‖T c (n+1)‖ ≤ (|c n|+1)*‖T c n‖ := by
  rw [T_step]
  exact ((transferStep (c n)).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_right (transferStep_norm _) (norm_nonneg _))

theorem T_lower (c : ℕ → ℝ) (n : ℕ) : ‖T c n‖ ≤ (|c n|+1)*‖T c (n+1)‖ := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (transferStepInv_norm (c n)) (norm_nonneg _))
  exact (area _ _).norm_le_product (fun z => transferStepInv_inv _ _)

theorem Rows.bound (h : Rows L c w) (n : ℕ) : ‖T c n‖ ≤ pw L (acc w n) := by
  induction n with
  | zero =>
    rw [acc_zero,pw_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [acc_succ,pw_add,mul_comm]
    exact (T_upper c n).trans (mul_le_mul (h.ctrl _) ih (norm_nonneg _) (pw_pos _ _).le)

theorem Rows.backward (h : Rows L c w) (hij : i ≤ j) :
    ‖T c i‖ ≤ pw L (acc w j-acc w i)*‖T c j‖ := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [acc_succ,add_sub_right_comm,pw_add,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left ((T_lower c j).trans
      (mul_le_mul_of_nonneg_right (h.ctrl _) (norm_nonneg _))) (pw_pos _ _).le)

def spanSize (L : ℝ) (c : ℕ → ℝ) (n : ℕ) := log ‖A c n‖ / L
def height (L : ℝ) (c : ℕ → ℝ) (n : ℕ) := log ‖T c n‖ / L

theorem Regime.pw_size (h : Regime L) (c : ℕ → ℝ) (n : ℕ) :
    pw L (spanSize L c n) = ‖A c n‖ := by
  rw [pw,spanSize,mul_div_cancel₀ _ h.pos.ne',exp_log (A_pos _ _)]

theorem Regime.pw_height (h : Regime L) (c : ℕ → ℝ) (n : ℕ) :
    pw L (height L c n) = ‖T c n‖ := by
  rw [pw,height,mul_div_cancel₀ _ h.pos.ne',exp_log (positive _ _)]

theorem Regime.sandwich (h : Regime L) (c : ℕ → ℝ) (n : ℕ) :
    height L c n ≤ spanSize L c n ∧ spanSize L c n ≤ height L c n + 0.1 := by
  have ht : 2 ≤ pw L 0.1 := by
    rw [pw]
    rw [← log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)]
    linarith only [Real.log_two_lt_d9,h.base]
  constructor
  · rw [← h.iff,h.pw_height,h.pw_size]
    exact below_A _ _
  rw [← h.iff,h.pw_size,pw_add,h.pw_height,A_norm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  linarith only [inv_le_one_of_one_le₀ (norm_one c n),norm_one c n]

theorem Rows.step (h : Rows L c w) (n : ℕ) :
    spanSize L c n ≤ spanSize L c (n+1) + w n + 0.1 := by
  refine le_trans (h.sandwich c n).2 (add_le_add_left ?_ _)
  rw [← h.iff,h.pw_height,pw_add,h.pw_size,mul_comm]
  exact (T_lower c n).trans (mul_le_mul (h.ctrl _) (below_A _ _)
    (norm_nonneg _) (pw_pos _ _).le)

structure Growth (L : ℝ) (c w : ℕ → ℝ) (n : ℕ) : Prop extends Rows L c w where
  long : 200 ≤ n
  early : ∀ i, i ≤ 200 → 0.77*acc w i ≤ spanSize L c i
  late : ∀ i, 32 ≤ i → i ≤ n → 0.605*acc w i+2.5 ≤ spanSize L c i

end StandardMapModerateThreshold.Motion

/-!
## A decreasing envelope for real and complex endpoint solutions
-/

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy

def core (L u : ℝ) := pw L (-0.77*u) + pw L (-0.59-0.54*u) + pw L (-2-0.505*u)

def width (L : ℝ) (w : ℕ → ℝ) (p : ℕ) := 1.01 * core L (acc w (p+1))

def mass (L : ℝ) (w : ℕ → ℝ) (p : ℕ) := exp L * pw L (acc w p) * width L w p ^ 2

variable {L u v : ℝ} {w : ℕ → ℝ} {p i j : ℕ}

theorem core_pos (L u : ℝ) : 0 < core L u :=
  add_pos (add_pos (pw_pos _ _) (pw_pos _ _)) (pw_pos _ _)

theorem width_pos (L : ℝ) (w : ℕ → ℝ) (p : ℕ) : 0 < width L w p :=
  mul_pos (by norm_num) (core_pos _ _)

theorem mass_pos (L : ℝ) (w : ℕ → ℝ) (p : ℕ) : 0 < mass L w p :=
  mul_pos (mul_pos (exp_pos _) (pw_pos _ _)) (pow_pos (width_pos _ _ _) _)

theorem Regime.decay (r : Regime L) {d : ℝ} (hd : 0 ≤ d) (hu : v+d ≤ u) :
    core L u ≤ core L v * pw L (-0.505*d) := by
  unfold core
  rw [add_mul,add_mul,← pw_add,← pw_add,← pw_add]
  exact add_le_add (add_le_add (r.mono (by linarith only [hu,hd]))
    (r.mono (by linarith only [hu,hd]))) (r.mono (by linarith only [hu]))

theorem Regime.w0 (r : Regime L) (h : Weights w) : width L w 0 ≤ 0.003 := by
  have h₀ : core L 0.825 ≤ 0.002889+0.000073+0.000000001 := by
    unfold core
    convert add_le_add (add_le_add r.hStart r.hMid) r.hEnd using 1
    norm_num
  have h₁ := r.decay (d := 0) (v := 0.825) (u := acc w (0+1)) le_rfl
    (by rw [acc_succ,acc_zero,zero_add,add_zero]; exact h.lo _)
  simp only [mul_zero,pw_zero,mul_one] at h₁
  unfold width
  linarith only [h₀,h₁]

theorem Regime.rate (r : Regime L) (h : Weights w) (hij : i ≤ j) :
    width L w j ≤ width L w i * pw L (-0.416625 * ((j:ℝ)-i)) := by
  have hi : (i:ℝ) ≤ j := by exact_mod_cast hij
  have hf := h.gap (Nat.succ_le_succ hij)
  push_cast at hf
  unfold width
  rw [mul_assoc,show -0.416625 * ((j:ℝ)-i) = -0.505*(0.825*(j-i)) by ring]
  exact mul_le_mul_of_nonneg_left (r.decay (by linarith only [hi]) (by linarith only [hf]))
    (by norm_num)

theorem Regime.wmax (r : Regime L) (h : Weights w) (p : ℕ) :
    width L w p ≤ 0.003 * pw L (-0.416625 * p) := by
  have ht := r.rate h (Nat.zero_le p)
  rw [Nat.cast_zero,sub_zero] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (r.w0 h) (pw_pos _ _).le)

theorem Regime.decreasing (r : Regime L) (h : Weights w) : Antitone (width L w) := by
  intro i j hij
  have hi : (i:ℝ) ≤ j := by exact_mod_cast hij
  refine (r.rate h hij).trans (mul_le_of_le_one_right (width_pos _ _ _).le ?_)
  rw [← pw_zero L]
  exact r.mono (by linarith only [hi])

theorem Regime.width_bound (r : Regime L) (h : Weights w) (p : ℕ) :
    width L w p ≤ 0.003 :=
  (r.decreasing h (Nat.zero_le p)).trans (r.w0 h)

theorem Regime.sum_width (r : Regime L) (h : Weights w) (n : ℕ) :
    ∑ p ∈ range n, width L w p ≤ 0.0031 := by
  refine (sum_le_sum (fun p _ => r.wmax h p)).trans ?_
  rw [← mul_sum]
  linarith only [geometric n r.contraction (by norm_num)]

def combined (a b c d : ℝ) := 1.01^2 * (1.001 * (a + 2*b + c) + 1001*d)

theorem combined_le {a b c d e f g h : ℝ}
    (ha : a ≤ e) (hb : b ≤ f) (hc : c ≤ g) (hd : d ≤ h) :
    combined a b c d ≤ combined e f g h := by
  unfold combined
  gcongr

private theorem split_mass (a b c x : ℝ) (hx : 0 ≤ x) :
    x * (1.01*(a+b+c))^2 ≤ combined (x*a^2) (x*(a*b)) (x*b^2) (x*c^2) := by
  unfold combined
  linarith only [mul_nonneg hx (sq_nonneg (a+b-1000*c))]

def major (L u : ℝ) := combined
    (pw L (-0.2705 + -0.4455*u)) (pw L (-0.67075 + -0.25575*u))
    (pw L (-1.071 + -0.066*u)) (pw L (-3.83325 + -0.00825*u))

theorem Regime.major (r : Regime L) (h : Weights w) (p : ℕ) : mass L w p ≤ major L p := by
  unfold mass width core
  refine (split_mass _ _ _ _ (mul_nonneg (exp_pos _).le (pw_pos _ _).le)).trans ?_
  rw [← pw_one L,← pw_add,pw_sq,pw_sq,pw_sq,← pw_add L (-0.77 * _),
    ← pw_add,← pw_add,← pw_add,← pw_add,acc_succ]
  apply combined_le <;> apply r.mono <;> linarith only [h.min p,h.lo p]

end StandardMapModerateThreshold.Motion

/-!
## Three uniform summability bounds for endpoint motion
-/

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy

variable {L a d c q u : ℝ} {m n j : ℕ} {w : ℕ → ℝ}

theorem Regime.shifted (r : Regime L) (hd : 0.00825 ≤ d)
    (ha : pw L (-a) ≤ c) (hq : pw L (-d) ≤ q) (hq' : q < 1)
    (hu : 0 ≤ u) (hm : (j:ℝ)+u ≤ m) (n : ℕ) :
    ∑ p ∈ Ico m n, pw L (-a + -d*p) ≤ c*q^j*(1/(1-q))*pw L (-0.00825*u) := by
  rw [sum_Ico_eq_sum_range,mul_right_comm (c*q^j)]
  have hp := pw_pos L (-0.00825*u)
  have hc : 0 < c := lt_of_lt_of_le (pw_pos _ _) ha
  have hq₀ := (pw_pos _ _).trans_le hq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (geometric (n-m) hq hq') (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have h₀ : pw L (-a + -d*↑(m+i)) ≤
      pw L (-a) * pw L (-d)^j * pw L (-0.00825*u) * pw L (-d*i) := by
    rw [← pw_nat,← pw_add,← pw_add,← pw_add,Nat.cast_add]
    exact r.mono (by linarith only [mul_le_mul_of_nonneg_right hd hu,
      mul_le_mul_of_nonneg_left hm (by linarith only [hd] : 0 ≤ d)])
  exact h₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul ha (pow_le_pow_left₀ (pw_pos _ _).le hq j)
      (pow_nonneg (pw_pos _ _).le _) hc.le) hp.le) (pw_pos _ _).le)

def tariff (j : ℕ) := combined
    (0.0831*0.0167^j*(1/(1-0.0167))) (0.0021*0.096^j*(1/(1-0.096)))
    (0.000053*0.546^j*(1/(1-0.546))) (0.000000000000001*0.93^j*(1/(1-0.93)))

theorem sum_combined (s : Finset ℕ) (a b c d : ℕ → ℝ) :
    ∑ i ∈ s, combined (a i) (b i) (c i) (d i) =
    combined (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) (∑ i ∈ s, d i) := by
  unfold combined
  simp only [sum_add_distrib,← mul_sum]

theorem combined_mul (a b c d x : ℝ) :
    combined a b c d * x = combined (a*x) (b*x) (c*x) (d*x) := by
  unfold combined
  simp only [add_mul,mul_assoc]

theorem Regime.interval (r : Regime L) (h : Weights w)
    (hu : 0 ≤ u) (hm : (j:ℝ)+u ≤ m) (n : ℕ) :
    ∑ p ∈ Ico m n, mass L w p ≤ tariff j * pw L (-0.00825*u) := by
  refine (sum_le_sum (fun p _ => r.major h p)).trans ?_
  unfold Motion.major tariff
  rw [sum_combined,combined_mul]
  exact combined_le
    (r.shifted (by norm_num) r.head0 r.headRate (by norm_num) hu hm n)
    (r.shifted (by norm_num) r.mixed0 r.mixedRate (by norm_num) hu hm n)
    (r.shifted (by norm_num) r.middle0 r.middleRate (by norm_num) hu hm n)
    (r.shifted (by norm_num) r.last0 r.lastRate (by norm_num) hu hm n)

theorem Regime.whole (r : Regime L) (h : Weights w) (n : ℕ) :
    ∑ p ∈ range n, mass L w p ≤ 0.095 := by
  have h₁ := r.interval h (u := 0) (m := 0) (j := 0) le_rfl (by norm_num) n
  rw [mul_zero,pw_zero,mul_one,Nat.Ico_zero_eq_range] at h₁
  exact h₁.trans (by norm_num [tariff,combined])

theorem Regime.omit (r : Regime L) (h : Weights w) (n : ℕ) :
    ∑ p ∈ Ico 1 n, mass L w p ≤ 0.002 := by
  have h₁ := r.interval h (u := 0) (m := 1) (j := 1) le_rfl (by norm_num) n
  rw [mul_zero,pw_zero,mul_one] at h₁
  exact h₁.trans (by norm_num [tariff,combined])

def splitAt (k : ℕ) := (k-1)/2

theorem Regime.remote (r : Regime L) (h : Weights w) {k : ℕ} (hk : 32 ≤ k) (n : ℕ) :
    ∑ p ∈ Ico (splitAt k) n, mass L w p ≤
      0.000000015 * pw L (-0.004125*((k:ℝ)-32)) := by
  have hk' : (32:ℝ) ≤ k := by exact_mod_cast hk
  have hs : (k:ℝ) ≤ 2*(splitAt k:ℝ)+2 := by
    exact_mod_cast (show k ≤ 2*splitAt k + 2 by unfold splitAt; omega)
  have h₁ := r.interval h (u := ((k:ℝ)-32)/2) (m := splitAt k) (j := 15)
    (by linarith only [hk']) (by push_cast; linarith only [hs]) n
  rw [show -0.00825*(((k:ℝ)-32)/2) = -0.004125*((k:ℝ)-32) by ring] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (by norm_num [tariff,combined]) (pw_pos _ _).le)

end StandardMapModerateThreshold.Motion

/-!
## Bounds for the change of the contracting solution at each step
-/

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy

variable {L : ℝ} {c w : ℕ → ℝ} {n j p : ℕ}

theorem Growth.early_cost (h : Growth L c w n) (hp' : p+1 ≤ n) :
    ‖A c (p+1)‖⁻¹ ≤ pw L (-0.77*acc w (p+1)) +
        0.01 * pw L (-2-0.505*acc w (p+1)) := by
  rw [← h.pw_size,← pw_neg]
  by_cases hp : p+1 ≤ 200
  · exact le_add_of_le_of_nonneg (h.mono (by linarith only [h.early _ hp]))
      (mul_nonneg (by norm_num) (pw_pos _ _).le)
  have he := h.late (p+1) (by omega) hp'
  refine le_add_of_nonneg_of_le (pw_pos _ _).le
    (le_trans ?_ (mul_le_mul_of_nonneg_right h.toRegime.prior (pw_pos _ _).le))
  rw [← pw_add]
  exact h.mono (by linarith only [he,h.nn (p+1)])

theorem Rows.step_cost (h : Rows L c w) (j : ℕ) :
    ‖ratio c j - ratio c (j+1)‖ ≤
      pw L (w j-spanSize L c j-spanSize L c (j+1)) := by
  rw [ratio_step_norm,pw_sub,pw_sub,h.pw_size,h.pw_size,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (by linarith only [h.ctrl j]) (norm_nonneg _)) (norm_nonneg _)

theorem Growth.quick (h : Growth L c w n) (hp : p+1 ≤ j) (hj : j < 32) :
    ‖F c p‖ * ‖ratio c j - ratio c (j+1)‖ ≤
      pw L (-0.595-0.54*acc w (p+1)) * pw L (-1.2705*((j:ℝ)-(p+1:ℕ))) := by
  refine (mul_le_mul ((F_le c p).trans (h.bound p)) (h.step_cost j) (norm_nonneg _)
    (pw_pos _ _).le).trans ?_
  rw [← pw_add,← pw_add]
  have he := h.early (j+1) (by omega)
  rw [acc_succ] at he
  have hg := h.toWeights.gap hp
  rw [acc_succ] at hg ⊢
  exact h.mono (by linarith only [h.early j (by omega),he,hg,h.lo p,h.hi j])

private theorem late_exponent {x y z a b d : ℝ} (_hx : 0 ≤ x)
    (hy : x + 0.825*d ≤ y) (hd : 0 ≤ d) (hz : z ≤ 1)
    (ha : 0.605*y+2.5 ≤ a) (hb : 0.605*(y+z)+2.5 ≤ b) :
    min (y-x+a) (x-0.825) + (z-a-b) ≤ -2.9-0.505*x + -0.004125*d := by
  linarith only [_hx,hy,hd,hz,ha,hb,min_le_left (y-x+a) (x-0.825),min_le_right (y-x+a) (x-0.825)]

theorem Rows.one_row (h : Rows L c w) (hp : p+1 ≤ j) :
    ‖F c p‖ ≤ pw L (min (acc w j - acc w (p+1)+spanSize L c j) (acc w (p+1)-0.825)) := by
  rw [h.mono.map_min,pw_add,h.pw_size]
  refine le_min ((F_le_next c p).trans ((h.backward hp).trans
    (mul_le_mul_of_nonneg_left (below_A _ _) (pw_pos _ _).le))) ?_
  exact (F_le c p).trans ((h.bound p).trans (h.mono (by rw [acc_succ]; linarith only [h.lo p])))

theorem Growth.slow (h : Growth L c w n) (hp : p+1 ≤ j) (hj : 32 ≤ j) (hn : j < n) :
    ‖F c p‖ * ‖ratio c j - ratio c (j+1)‖ ≤
      pw L (-2.9-0.505*acc w (p+1)) * pw L (-0.004125*((j:ℝ)-(p+1:ℕ))) := by
  refine (mul_le_mul (h.one_row hp) (h.step_cost j) (norm_nonneg _) (pw_pos _ _).le).trans ?_
  rw [← pw_add,← pw_add]
  have hb := h.late (j+1) (by omega) hn
  rw [acc_succ] at hb
  exact h.mono (late_exponent (h.nn _) (h.toWeights.gap hp)
    (sub_nonneg.mpr (Nat.cast_le.mpr hp)) (h.hi j) (h.late j hj hn.le) hb)

theorem Growth.remainder (h : Growth L c w n) (hp : p+1 ≤ j) (hj : 32 ≤ j) (hn : j ≤ n) :
    ‖F c p‖ * (‖A c j‖⁻¹)^2 ≤ pw L (-2.9-0.505*acc w (p+1)) := by
  refine (mul_le_mul_of_nonneg_right (h.one_row hp) (sq_nonneg _)).trans ?_
  rw [← h.pw_size,← pw_neg,pw_sq,← pw_add]
  have ha := h.late j hj hn
  have hr := late_exponent (b := spanSize L c j) (h.nn (p+1)) (h.toWeights.gap hp)
    (sub_nonneg.mpr (Nat.cast_le.mpr hp)) (show (0:ℝ) ≤ 1 by norm_num) ha
    (by rw [add_zero]; exact ha)
  exact h.mono (by linarith only [hr,Nat.cast_le (α := ℝ) |>.mpr hp])

end StandardMapModerateThreshold.Motion

/-!
## Telescoping the endpoint estimates
-/

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy

variable {L a b q : ℝ} {c w : ℕ → ℝ} {n i j p : ℕ}

theorem sum_decay (ha : 0 ≤ a) (hq : pw L (-b) ≤ q) (hq' : q < 1) (i j : ℕ) :
    ∑ l ∈ Ico i j, a * pw L (-b*((l:ℝ)-i)) ≤ a * (1/(1-q)) := by
  rw [sum_Ico_eq_sum_range,← mul_sum]
  simp only [Nat.cast_add,add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (geometric _ hq hq') ha

theorem ratio_sum (c : ℕ → ℝ) (hij : i ≤ j) :
    ‖ratio c i - ratio c j‖ ≤ ∑ l ∈ Ico i j, ‖ratio c l - ratio c (l+1)‖ := by
  simpa only [dist_eq_norm] using dist_le_Ico_sum_dist (ratio c) hij

theorem wave_sum (c : ℕ → ℝ) (hp : p < j) :
    ‖wave c (ratio c j) p‖ ≤ ‖A c (p+1)‖⁻¹ +
      ∑ l ∈ Ico (p+1) j, ‖F c p‖ * ‖ratio c l - ratio c (l+1)‖ := by
  have he : wave c (ratio c j) p = (A c (p+1))⁻¹ +
      F c p * (ratio c j - ratio c (p+1)) := by
    rw [← prior_end,prior_succ,wave,wave]
    ring
  rw [he,← mul_sum]
  refine (norm_add_le _ _).trans ?_
  rw [norm_inv,norm_mul,norm_sub_rev (ratio c j)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (ratio_sum _ hp) (norm_nonneg _)) _

private theorem Regime.charges (r : Regime L) (x : ℝ) :
    pw L (-0.595-0.54*x) * (1/(1-0.00001)) ≤ pw L (-0.59-0.54*x) ∧
    pw L (-2.9-0.505*x) * (1/(1-0.964)) + 3000 * pw L (-2.9-0.505*x) ≤
      0.8 * pw L (-2-0.505*x) := by
  constructor
  · rw [show -0.595-0.54*x = -0.59-0.54*x + -0.005 by ring,pw_add,mul_assoc]
    exact mul_le_of_le_one_right (pw_pos _ _).le (by linarith only [r.gap])
  rw [show -2.9-0.505*x = -0.9 + (-2-0.505*x) by ring,pw_add,mul_right_comm,
    ← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [r.margin]) (pw_pos _ _).le

theorem Growth.cost (h : Growth L c w n) (hp : p < j) (hj : 32 ≤ j) (hn : j ≤ n) :
    ‖wave c (ratio c j) p‖ + 3000*(‖F c p‖ * (‖A c j‖⁻¹)^2) ≤ core L (acc w (p+1)) := by
  let x := acc w (p+1)
  have hsum : ∑ l ∈ Ico (p+1) j, ‖F c p‖ * ‖ratio c l - ratio c (l+1)‖ ≤
      pw L (-0.595-0.54*x) * (1/(1-0.00001)) +
      pw L (-2.9-0.505*x) * (1/(1-0.964)) := by
    refine le_trans ?_ (add_le_add
      (sum_decay (pw_pos _ _).le h.toRegime.early (by norm_num) (p+1) j)
      (sum_decay (pw_pos _ _).le h.toRegime.late (by norm_num) (p+1) j))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro l hl
    obtain ⟨hl₁,hl₂⟩ := mem_Ico.mp hl
    rcases lt_or_ge l 32 with h₀|h₀
    · exact le_add_of_le_of_nonneg (h.quick hl₁ h₀) (mul_nonneg (pw_pos _ _).le (pw_pos _ _).le)
    exact le_add_of_nonneg_of_le (mul_nonneg (pw_pos _ _).le (pw_pos _ _).le)
      (h.slow hl₁ h₀ (hl₂.trans_le hn))
  obtain ⟨h₁,h₂⟩ := h.charges x
  unfold core
  linarith only [wave_sum c hp,h.early_cost (Nat.le_trans hp hn),h.remainder hp hj hn,
    hsum,h₁,h₂,pw_pos L (-2-0.505*x)]

theorem Growth.wave_bound (h : Growth L c w n) (hp : p < j) (hj : 32 ≤ j) (hn : j ≤ n) :
    ‖wave c (ratio c j) p‖ ≤ width L w p := by
  exact (le_add_of_nonneg_right (show 0 ≤ 3000*(‖F c p‖ * (‖A c j‖⁻¹)^2) by positivity)).trans
    ((h.cost hp hj hn).trans (le_mul_of_one_le_left (core_pos _ _).le (by norm_num)))

theorem Growth.ratio_small (h : Growth L c w n) (hj : 32 ≤ j) (hn : j ≤ n) :
    ‖ratio c j‖ ≤ 0.003 := by
  rw [← wave_zero c (ratio c j)]
  exact (h.wave_bound (by omega) hj hn).trans (h.w0 h.toWeights)

theorem Growth.difference (h : Growth L c w n) (hi : 32 ≤ i) (hij : i ≤ j) (hn : j ≤ n) :
    ‖ratio c i - ratio c j‖ ≤ pw L (-4-1.2*acc w i) := by
  have hb : ‖ratio c i - ratio c j‖ ≤
      pw L (-4.5-1.2*acc w i) * (1/(1-0.00012)) := by
    refine (ratio_sum _ hij).trans (le_trans ?_
      (sum_decay (pw_pos _ _).le h.endRate (by norm_num) i j))
    apply sum_le_sum
    intro l hl
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hl
    refine (h.step_cost l).trans ?_
    rw [← pw_add]
    have h₃ := h.late (l+1) (by omega) (by omega)
    rw [acc_succ] at h₃
    exact h.mono (by linarith only [h.late l (by omega) (by omega),h₃,h.hi l,
      h.toWeights.gap h₁,h.nn l])
  refine hb.trans ?_
  rw [show -4.5-1.2*acc w i = -4-1.2*acc w i + -0.5 by ring,pw_add,mul_assoc]
  exact mul_le_of_le_one_right (pw_pos _ _).le (by linarith only [h.prior])

end StandardMapModerateThreshold.Motion
