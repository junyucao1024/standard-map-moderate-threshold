module

public import StandardMapModerateThreshold.Zoom.Scan

/-!
# The four small and seven large early cutoffs
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Zoom

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Decay
open scoped Topology ENNReal

variable {k x y : ℝ} {i j n : ℕ} {hk : 10000 ≤ K k}

open Flow
variable {F : Point → ℝ} {C R d : ℝ}

def scan (k q : ℝ) (n : ℕ) (F : Point → ℝ) := (hit k q)^[n] F

def check (k : ℝ) := scan k 6.01 4 (scan k 16.01 7 (fun _ => 0))

theorem scan_succ (k q : ℝ) (n : ℕ) (F : Point → ℝ) :
    scan k q (n+1) F = hit k q (scan k q n F) := Function.iterate_succ_apply' _ _ _

theorem seven (hk : 10000 ≤ K k) (hn : n ≤ 7) :
    Trace 0.25 (scan k 16.01 n (fun _ => 0)) (n*0.0012) 0.000603 := by
  induction n with
  | zero => exact (trace_zero _).mono le_rfl (by norm_num) (by norm_num)
  | succ n ih =>
    rw [scan_succ]
    have hl := ih (by omega)
    apply Trace.mono (hl.hit hk (s := 0.25) (d := 0.0012) (by norm_num) le_rfl
      (by norm_num) (by norm_num) (by norm_num) ?_) le_rfl
      (by rw [Nat.cast_succ]; linarith only) (by norm_num)
    have he : (n:ℝ) ≤ 6 := by exact_mod_cast (show n ≤ 6 by omega)
    norm_num
    linarith only [he]

theorem small (hk : 10000 ≤ K k) (h : Trace 0.25 F C R)
    (he : 0.00038464 + C*0.0005 + (25/36)*R ≤ d) :
    Trace 0.25 (hit k 6.01 F) (C+d) (0.502*d) := by
  exact h.hit hk (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by
    norm_num; linarith only [he])

theorem trace_check (hk : 10000 ≤ K k) :
    Trace 0.15 (check k) 0.01113 0.000308 := by
  have h₀ := seven hk (by decide : 7 ≤ 7)
  have h₁ := small hk (d := 0.000811) h₀ (by norm_num)
  have h₂ := small hk (d := 0.000675) h₁ (by norm_num)
  have h₃ := small hk (d := 0.000628) h₂ (by norm_num)
  have h₄ := small hk (d := 0.000612) h₃ (by norm_num)
  exact h₄.mono (by norm_num) (by norm_num) (by norm_num)

theorem next (k x y : ℝ) (j : ℕ) :
    advance k (state k x y j) = state k x y (j+1) := rfl

theorem read (k x y : ℝ) (j : ℕ) :
    U k (state k x y j) = value k (coeff k x y) j := by
  rw [value,coeff_eq]; rfl

theorem scan_cost (k x y q : ℝ) (j n : ℕ) (F : Point → ℝ)
    (h : 1 ≤ F (state k x y (j+n)) ∨ ∃ i < n, U k (state k x y (j+i)) ≤ q) :
    1 ≤ scan k q n F (state k x y j) := by
  induction n generalizing j with
  | zero =>
    rcases h with h|⟨i,hi,_⟩
    · exact h
    omega
  | succ n ih =>
    rw [scan_succ,hit,next]
    split
    · exact le_rfl
    rename_i hn
    apply ih
    rcases h with h|⟨_|i,hi,he⟩
    · left; rwa [show j+1+n = j+(n+1) by omega]
    · exact (hn he).elim
    exact Or.inr ⟨i,by omega,by rwa [show j+1+i = j+(i+1) by omega]⟩

theorem check_of_hit (k x y : ℝ) (j : ℕ) (hi : i < 11)
    (h : value k (coeff k x y) (j+i) ≤ Decay.gate i + 0.01) :
    1 ≤ check k (state k x y j) := by
  unfold Decay.gate at h
  apply scan_cost
  split at h
  · right; exact ⟨i,by assumption,by rw [read]; linarith only [h]⟩
  left
  apply scan_cost
  right
  exact ⟨i-4,by omega,by rw [show j+4+(i-4) = j+i by omega,read]; linarith only [h]⟩

end StandardMapModerateThreshold.Zoom

/-!
## Comparing readings in the retained part of a test interval
-/

namespace StandardMapModerateThreshold.Zoom

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Decay
open scoped Topology ENNReal

variable {k x y z t u a b r : ℝ} {i j : ℕ} {hk : 10000 ≤ K k}

theorem Patch.upper (h : Patch hk x t a b j) (hy : y ∈ Icc a b) :
    speedAt k x y j ≤ 1.9*speedAt k x t j := by
  have hh := speed_change_up h.record le_rfl ((h.dist hy).trans h.small)
  rw [env_last,one_pow,mul_one] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left ((h.dist hy).trans h.small)
    (speedAt_pos k x t j).le]

theorem Patch.close (h : Patch hk x t a b j) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) :
    Dist.dist (state k x y j) (state k x z j) ≤ 1.9*speedAt k x t j * |y-z| := by
  rw [state,state,Prod.dist_eq,dist_eq_norm,dist_eq_norm,← Real.norm_eq_abs]
  apply max_le
  · exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (derivs k x u j).1.hasDerivAt.hasDerivWithinAt)
      (fun u hu => by rw [Real.norm_eq_abs]; exact (le_max_left _ _).trans (h.upper hu)) hz hy
  exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (derivs k x u j).2.hasDerivAt.hasDerivWithinAt)
    (fun u hu => by rw [Real.norm_eq_abs]; exact (le_max_right _ _).trans (h.upper hu)) hz hy

theorem state_dist (hk : 10000 ≤ K k) (x y z : ℝ) (j i : ℕ) :
    Dist.dist (state k x y (j+i)) (state k x z (j+i)) ≤
      M k^i * Dist.dist (state k x y j) (state k x z j) := by
  induction i with
  | zero => rw [pow_zero,one_mul,add_zero]
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    have hl : 1550 ≤ K k := by linarith only [hk]
    have hh := (liftStep_lipschitz k (kick_pos hl).le).dist_le_mul
      (state k x y (j+i)) (state k x z (j+i))
    exact hh.trans (mul_le_mul_of_nonneg_left ih (by change 0 ≤ M k; rw [M_eq]; linarith only [hk]))

theorem value_dist (hk : 10000 ≤ K k) (x y z : ℝ) (j i : ℕ) :
    |value k (coeff k x y) (j+i) - value k (coeff k x z) (j+i)| ≤
      62840*(M k^i * Dist.dist (state k x y j) (state k x z j)) := by
  have hh := state_dist hk x y z j i
  have ht := second hk (qn k x z (j+i)) (qn k x y (j+i))
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  rw [state,state,Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hh
  rw [value,value,coeff_eq,coeff_eq,← sub_div,abs_div,abs_of_pos (by positivity : 0 < M k/10000),
    div_le_iff₀ (by positivity)]
  apply (abs_abs_sub_abs_le _ _).trans
  exact ht.trans ((mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hh)
    (by positivity)).trans_eq (by ring))

theorem Patch.small_change (h : Patch hk x t a b j)
    (hy : y ∈ Icc a b) (hz : z ∈ Icc a b)
    (hd : speedAt k x t j * |y-z| ≤ pw (base k) (-(i:ℝ)-r)) :
    |value k (coeff k x y) (j+i) - value k (coeff k x z) (j+i)| ≤
      120000*pw (base k) (-r) := by
  have he := h.close hy hz
  rw [mul_assoc] at he
  apply (value_dist hk x y z j i).trans
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  have ht : M k^i*pw (base k) (-(i:ℝ)-r) = pw (base k) (-r) := by
    rw [show M k^i = pw (base k) (i:ℝ) by
      rw [pw,mul_comm,exp_natCast_mul,exp_base hk],← pw_add,show (i:ℝ) + (-↑i-r) = -r by abel]
  have hv := mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hd (by norm_num)))
    (show 0 ≤ M k ^ i by positivity)
  rw [mul_left_comm _ 1.9,ht] at hv
  linarith only [hv,pw_pos (base k) (-r)]

def radius (k x t : ℝ) (j : ℕ) := 0.04/speedAt k x t j
def ratio (k : ℝ) := 2*pw (base k) (-12)

theorem radius_scale (k x t : ℝ) (j : ℕ) :
    speedAt k x t j*radius k x t j = 0.04 :=
  mul_div_cancel₀ _ (speedAt_pos _ _ _ _).ne'

theorem ratio_small (hk : 10000 ≤ K k) : ratio k ≤ 0.000001 := by
  have hh := (regime hk).pow_cert (x := -12) (y := 0.0000005)
    2 1 1 2000000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)
  rw [ratio]
  linarith only [hh]

theorem eta (hk : 10000 ≤ K k) {r : ℝ} (hr : 2 ≤ r) :
    120000 * pw (base k) (-r) ≤ 0.01 := by
  have ht := (regime hk).pow_cert (x := -r) (y := 0.00000001)
    2 1 1 100000000 (by decide) (by decide) (by decide +kernel)
    (by push_cast; linarith only [hr]) (by norm_num)
  linarith only [ht]

theorem Patch.hits (h : Patch hk x t a b j)
    (hy : y ∈ Icc a b) (hz : z ∈ Icc a b)
    (hd : |y-z| ≤ ratio k*radius k x t j)
    (hf : Fail k (coeff k x z) j) : 1 ≤ check k (state k x y j) := by
  obtain ⟨i,hi,hu⟩ := hf
  have he : speedAt k x t j * |y-z| ≤ pw (base k) (-(i:ℝ)-2) := by
    apply (mul_le_mul_of_nonneg_left hd (speedAt_pos _ _ _ _).le).trans
    rw [mul_left_comm,radius_scale,ratio]
    refine le_trans ?_ ((regime hk).mono (show -12 ≤ -(i:ℝ)-2 by
      linarith only [show (i:ℝ) ≤ 10 by exact_mod_cast (show i ≤ 10 by omega)]))
    linarith only [pw_pos (base k) (-12)]
  apply check_of_hit k x y j hi
  linarith only [hu,(abs_le.mp ((h.small_change hy hz he).trans (eta hk le_rfl))).2]

theorem Patch.kept (h : Patch hk x t a b j) (hz : z ∈ Icc a b)
    (hd : |y-z| ≤ ratio k*radius k x t j)
    (hr : (tr hk x z).Record 0.56 j)
    (hw : radius k x z j ≤ 1.0001 * radius k x t j) :
    speedAt k x t j ≤ 1.001 * |speed (coeff k x y) j| := by
  have ht := speedAt_pos k x t j
  have hs := speedAt_pos k x z j
  have hh := (mul_le_mul (h.upper hz) hd (abs_nonneg _) (by positivity))
  rw [mul_assoc,mul_left_comm (speedAt _ _ _ _),radius_scale] at hh
  have he : size k x z y j ≤ 0.000001 := hh.trans (by linarith only [ratio_small hk])
  have hv := speed_change hr (he.trans (by norm_num))
  have hu := abs_sub_abs_le_abs_sub (speed (coeff k x z) j) (speed (coeff k x y) j)
  rw [speed_record hr h.positive,abs_sub_comm] at hu
  rw [radius,radius,← mul_div_assoc,div_le_div_iff₀ hs ht] at hw
  linarith only [hw,hu,hv,mul_le_mul_of_nonneg_right he hs.le,hs]

end StandardMapModerateThreshold.Zoom
