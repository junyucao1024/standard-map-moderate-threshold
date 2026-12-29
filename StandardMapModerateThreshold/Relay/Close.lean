module

public import StandardMapModerateThreshold.Relay.Credit

/-!
# Robustness of the first stopping test
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Relay

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y u : ℝ} {j n m : ℕ} {hk : 1550 ≤ K k}
variable {P : Set ℝ} {F : Point → ℝ}

open Zoom (coeff state)
open Motion Glide Lens Slope
open scoped Classical
variable {c d : ℕ → ℝ}

def low (u : ℝ) : Prop := 5.8 < u ∧ u < 199.99
def high (u : ℝ) : Prop := 200.01 < u

def Fail (k : ℝ) (c : ℕ → ℝ) (j : ℕ) : ℕ → Prop
  | 0 => False
  | m+1 => ¬(low (value k c j) ∨ high (value k c j)) ∨
      (low (value k c j) ∧ Fail k c (j+1) m) ∨
      (high (value k c j) ∧ Fail k c (j+1) (m-Relay.skip m))

theorem fail_step (h : ¬ Fail k c j (m+1)) :
    low (value k c j) ∧ ¬ Fail k c (j+1) m ∨
    high (value k c j) ∧ ¬ Fail k c (j+1) (m-Relay.skip m) := by
  rw [Fail] at h
  tauto

theorem fail_meas {v : ℝ → ℕ → ℝ} (hv : ∀ j, Continuous (fun y => v y j)) (k : ℝ) (j n : ℕ) :
    MeasurableSet {y | Fail k (v y) j n} := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    cases n with
    | zero => simp [Fail]
    | succ n =>
      have hm : Continuous (fun y => value k (v y) j) := (hv _).abs.div_const _
      have hl : MeasurableSet {y | low (value k (v y) j)} :=
        hm.measurable measurableSet_Ioo
      have hh : MeasurableSet {y | high (value k (v y) j)} :=
        hm.measurable measurableSet_Ioi
      simp only [Fail,ofPred_or,ofPred_and]
      exact ((hl.union hh).compl).union ((hl.inter (ih n (by omega) _)).union
        (hh.inter (ih (n-Relay.skip n) (by omega) _)))

theorem gate_nn (k : ℝ) (P : Set ℝ) (x : ℝ) : 0 ≤ gate k (unit k) P x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem enter (k : ℝ) (p : Point) (P : Set ℝ) (F : Point → ℝ) :
    applyGate k P F p = if val k p ∈ P then F (Zoom.advance k p) else 0 := by
  unfold applyGate val send Zoom.advance
  simp only [indicator]
  split <;> simp

theorem enter_nn (k : ℝ) (p : Point) (P : Set ℝ) (h : Pay F) :
    0 ≤ applyGate k P F p := by rw [enter]; exact ite_nonneg (h.nn _) le_rfl

/-- Only the continuation selected on the reference orbit has to be shadowed. -/
def Shadows (k : ℝ) (d c : ℕ → ℝ) (j : ℕ) : ℕ → Prop
  | 0 => True
  | m+1 => |value k d j - value k c j| ≤ 0.001 ∧
    (low (value k c j) → Shadows k d c (j+1) m) ∧
    (high (value k c j) → Shadows k d c (j+1) (m-Relay.skip m))

theorem fail_charge (hk : 1550 ≤ K k) (hn : n ≤ 20) (h : Fail k c j n)
    (hc : Shadows k (coeff k x y) c j n) :
    1 ≤ audit k n (state k x y j) := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    cases n with
    | zero => simp [Fail] at h
    | succ n =>
      rw [Shadows] at hc
      have h₁ := (priced hk (by omega : n ≤ 20)).pay
      have h₂ := (priced hk (by omega : n-Relay.skip n ≤ 20)).pay
      let p := state k x y j
      have hp := gate_nn k cheap p.1
      have hg := gate_nn k guardBand p.1
      have hs := enter_nn k p shortBand h₁
      have hf := enter_nn k p fastBand h₂
      have hd : |val k p - value k c j| ≤ 0.001 := by
        rw [show val k p = _ from read k x y j]
        exact hc.1
      have hh := abs_le.mp hd
      rw [Fail] at h
      rw [audit,test]
      change _ ≤ (gate _ _ _ p.1 + gate _ _ _ p.1) + _
      rcases h with h|⟨hl,he⟩|⟨hu,he⟩
      · have hj : val k p ∈ cheap ∨ val k p ∈ guardBand := by
          simp only [cheap,guardBand,mem_Iic,mem_Ioc]
          unfold low high at h
          push Not at h
          exact or_iff_not_imp_left.mpr fun ha => by
            constructor <;> linarith only [hh.1,hh.2,h.1 (by linarith only [ha,hh.2]),h.2]
        rcases hj with hj|hj
        · unfold val at hj
          rw [gate,indicator_of_mem hj]
          exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hg) (add_nonneg hs hf)
        unfold val at hj
        unfold gate
        rw [indicator_of_mem hj]
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_left hp) (add_nonneg hs hf)
      · have hm : val k p ∈ shortBand := by
          constructor <;> linarith only [hh.1,hh.2,hl.1,hl.2]
        rw [enter,ite_eq_left hm]
        exact le_add_of_nonneg_of_le (add_nonneg hp hg) (le_add_of_le_of_nonneg (ih n (by omega) (by omega) he (hc.2.1 hl)) hf)
      have hm : val k p ∈ fastBand := by
        change 200 < _
        unfold high at hu
        linarith only [hh.1,hu]
      rw [enter _ _ fastBand,ite_eq_left hm]
      exact le_add_of_nonneg_of_le (add_nonneg hp hg)
        (le_add_of_nonneg_of_le hs (ih _ (by omega) (by omega) he (hc.2.2 hu)))

end StandardMapModerateThreshold.Relay

/-!
## Variation during the first stopping test
-/

namespace StandardMapModerateThreshold.Relay

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z t u a b r D : ℝ} {i j n : ℕ} {hk : 1550 ≤ K k}

open Zoom (speedAt speedAt_pos coeff coeff_eq qn state size derivs ds)
open Decay (speed)
open Motion Glide Lens Slope
open Steer (base_rule base_exp)
open scoped Classical

theorem upper (h : Patch hk x t a b j) (hy : y ∈ Icc a b) :
    speedAt k x y j ≤ 1.9*speedAt k x t j := by
  have he := h.velocity hy
  have hl := h.slow hy
  rw [ds] at he hl
  have hh := abs_sub_abs_le_abs_sub (speed (coeff k x y) j) (speed (coeff k x t) j)
  rw [speed_record h.record h.positive] at hh
  exact max_le (by linarith only [he,hh,speedAt_pos k x t j])
    (by linarith only [he,hh,hl,speedAt_pos k x t j])

theorem close (h : Patch hk x t a b j) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) :
    Dist.dist (state k x y j) (state k x z j) ≤ 1.9*speedAt k x t j * |y-z| := by
  rw [state,state,Prod.dist_eq,dist_eq_norm,dist_eq_norm,← Real.norm_eq_abs]
  apply max_le
  · exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (derivs k x u j).1.hasDerivAt.hasDerivWithinAt)
      (fun u hu => by rw [Real.norm_eq_abs]; exact (le_max_left _ _).trans (upper h hu)) hz hy
  exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (derivs k x u j).2.hasDerivAt.hasDerivWithinAt)
    (fun u hu => by rw [Real.norm_eq_abs]; exact (le_max_right _ _).trans (upper h hu)) hz hy

theorem state_dist (hk : 1550 ≤ K k) (x y z : ℝ) (j i : ℕ) :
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

theorem value_dist (hk : 1550 ≤ K k) (x y z : ℝ) (j i : ℕ) :
    |value k (coeff k x y) (j+i) - value k (coeff k x z) (j+i)| ≤
      9766*(M k^i * Dist.dist (state k x y j) (state k x z j)) := by
  have hh := state_dist hk x y z j i
  have ht := second hk (qn k x z (j+i)) (qn k x y (j+i))
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  rw [state,state,Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hh
  rw [value,value,coeff_eq,coeff_eq,← sub_div,abs_div,abs_of_pos (unit_pos hk),
    div_le_iff₀ (unit_pos hk)]
  apply (abs_abs_sub_abs_le _ _).trans
  apply ht.trans
  apply le_trans (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hh) (by positivity))
  have hn := mul_nonneg hm.le ((abs_nonneg _).trans ((le_max_left _ _).trans hh))
  rw [unit]
  linarith only [hn]

theorem small_change (h : Patch hk x t a b j)
    (hy : y ∈ Icc a b) (hz : z ∈ Icc a b)
    (hd : speedAt k x t j * |y-z| ≤ pw (base k) (-(i:ℝ)-r)) :
    |value k (coeff k x y) (j+i) - value k (coeff k x z) (j+i)| ≤
      19000*pw (base k) (-r) := by
  have he := close h hy hz
  rw [mul_assoc] at he
  apply (value_dist hk x y z j i).trans
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  have ht : M k^i*pw (base k) (-(i:ℝ)-r) = pw (base k) (-r) := by
    rw [show M k^i = pw (base k) (i:ℝ) by
      rw [pw,mul_comm,exp_natCast_mul,base_exp hk],← pw_add,show (i:ℝ) + (-↑i-r) = -r by abel]
  have hv := mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hd (by norm_num)))
    (show 0 ≤ M k ^ i by positivity)
  rw [mul_left_comm _ 1.9,ht] at hv
  linarith only [hv,pw_pos (base k) (-r)]

private theorem subpower (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    0.13*M k ≤ pw (base k) 0.78 := by
  have h : pw (base k) 0.22 ≤ 100/13 := by
    apply le_of_pow_le_pow_left₀ (n:=50) (by decide) (by norm_num)
    rw [← pw_nat,show ((50:ℕ):ℝ)*0.22 = (11:ℕ)* (1:ℝ) by norm_num,
      pw_nat,pw_one,base_exp hk]
    have hm : M k ∈ Set.Icc (0:ℝ) 10004 := by rw [M_eq]; constructor <;> linarith only [hk,hu]
    exact (pow_le_pow_left₀ hm.1 hm.2 11).trans (by norm_num)
  have hh := mul_le_mul_of_nonneg_left h (pw_pos (base k) 0.78).le
  rw [← pw_add,show (0.78:ℝ)+0.22=1 by norm_num,pw_one,base_exp hk] at hh
  linarith only [hh]

private theorem slow_phase (hk : 1550 ≤ K k) (he : |potential k z| ≤ 200*unit k)
    (hd : |y-z| ≤ D) (hu : D ≤ 0.0000001) :
    |phi k y - phi k z| + D ≤ 0.13*M k * D := by
  have hm : 1554 ≤ M k := by rw [M_eq]; linarith only [hk]
  have hn := (abs_nonneg _).trans hd
  have hp := mul_le_mul hd (hd.trans hu) (abs_nonneg _) hn
  have hr := rem_bound (kick_pos hk).le z (y-z)
  rw [rem,add_sub_cancel] at hr
  have hv := (abs_sub_le (phi k y - phi k z) (potential k z * (y-z)) 0)
  rw [sub_zero,sub_zero,abs_mul] at hv
  have ht := mul_le_mul he hd (abs_nonneg _) (by have := unit_pos hk; positivity)
  have hq := mul_le_mul_of_nonneg_left hp (show 0 ≤ 3.142 * M k by linarith only [hm])
  change _ ≤ 3.142 * M k * _ at hr
  rw [unit] at ht
  linarith only [hr,hv,ht,hq,mul_le_mul_of_nonneg_right hm hn,hn]

theorem slow_step (hk : 1550 ≤ K k) (hu : K k ≤ 10000)
    (hl : low (value k (coeff k x z) j))
    (hd : Dist.dist (state k x y j) (state k x z j) ≤ D) (hs : D ≤ 0.0000001) :
    Dist.dist (state k x y (j+1)) (state k x z (j+1)) ≤ pw (base k) 0.78 * D := by
  have he : |potential k (qn k x z j)| ≤ 200*unit k := by
    have h := hl.2
    rw [value,coeff_eq] at h
    exact (div_le_iff₀ (unit_pos hk)).mp (h.le.trans (by norm_num))
  rw [state,state,Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hd ⊢
  have h₁ := (le_max_left _ _).trans hd
  have h₂ := (le_max_right _ _).trans hd
  have hh := (slow_phase hk he h₁ hs).trans
    (mul_le_mul_of_nonneg_right (subpower hk hu) ((abs_nonneg _).trans h₁))
  rw [Zoom.qn_succ,Zoom.qn_succ,Zoom.last_succ,Zoom.last_succ,sub_sub_sub_comm]
  exact max_le (((abs_sub ..).trans (add_le_add le_rfl h₂)).trans hh)
    (h₁.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hh))

def radius (hk : 1550 ≤ K k) (x : ℝ) (j : ℕ) (t : ℝ) :=
  aperture ((tr hk x t).quota j) / speedAt k x t j
def scale (k : ℝ) := pw (base k) (-17.25)

theorem radius_pos (hk : 1550 ≤ K k) (x t : ℝ) (j : ℕ) : 0 < radius hk x j t :=
  div_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.01025)
    (aperture_bounds ((tr hk x t).le_quota j) ((tr hk x t).quota_le j)).1)
    (speedAt_pos _ _ _ _)

theorem scaled (hk : 1550 ≤ K k) (x t : ℝ) (j : ℕ) :
    speedAt k x t j * radius hk x j t = aperture ((tr hk x t).quota j) :=
  mul_div_cancel₀ _ (speedAt_pos _ _ _ _).ne'

theorem radius_le (hk : 1550 ≤ K k) (x t : ℝ) (j : ℕ) :
    speedAt k x t j * radius hk x j t ≤ 0.44 := by
  rw [scaled]
  exact (aperture_bounds ((tr hk x t).le_quota j) ((tr hk x t).quota_le j)).2.1

theorem scale_small (hk : 1550 ≤ K k) : scale k ≤ 0.000001 :=
  (base_rule hk).cert 2 1 1 1000000 (by decide) (by decide)
    (by decide +kernel) (by norm_num) (by norm_num)

theorem shadows (hk : 1550 ≤ K k) (hu : K k ≤ 10000)
    (hd : Dist.dist (state k x y j) (state k x z j) ≤ pw (base k) (-0.78*n-1.47)) :
    Shadows k (coeff k x y) (coeff k x z) j n := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    cases n with
    | zero => simp only [Shadows]
    | succ n =>
      rw [Nat.cast_succ] at hd
      have h₀ : pw (base k) (-2.25) ≤ 0.0000001 := (base_rule hk).cert 9 4 1 10000000
        (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)
      have hs := ((base_rule hk).mono (show -0.78*((n:ℝ)+1)-1.47 ≤ -2.25 by
        linarith only [Nat.cast_nonneg (α:=ℝ) n])).trans h₀
      rw [Shadows]
      refine ⟨?_,fun hl => ih n (by omega) ?_,fun _ => ?_⟩
      · have he := value_dist hk x y z j 0
        rw [pow_zero,one_mul,Nat.add_zero] at he
        linarith only [he,hd,hs]
      · apply (slow_step hk hu hl hd hs).trans
        rw [← pw_add]
        exact (base_rule hk).mono (by linarith)
      have hu₁ := skip_min n
      by_cases hn : skip n ≤ n
      · apply ih (n-Relay.skip n) (by omega)
        have he := state_dist hk x y z j 1
        rw [pow_one] at he
        apply he.trans
        apply (mul_le_mul_of_nonneg_left hd (show 0 ≤ M k by rw [M_eq]; linarith only [hk])).trans
        rw [← base_exp hk,← pw_one,← pw_add,Nat.cast_sub hn]
        exact (base_rule hk).mono (by linarith only [show (1:ℝ) ≤ skip n by exact_mod_cast hu₁])
      rw [Nat.sub_eq_zero_of_le (by omega : n ≤ skip n),Shadows]
      trivial

theorem hits (hu : K k ≤ 10000) (h : Patch hk x t a b j) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b)
    (hd : |y-z| ≤ scale k*radius hk x j t) (hf : Fail k (coeff k x z) j 20) :
    1 ≤ audit k 20 (state k x y j) := by
  apply fail_charge hk le_rfl hf
  apply shadows hk hu
  have he := close h hy hz
  rw [mul_assoc] at he
  have hb := mul_le_mul_of_nonneg_left hd (speedAt_pos k x t j).le
  rw [mul_left_comm] at hb
  have hw := (radius_le hk x t j)
  apply he.trans
  apply (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hw (pw_pos _ _).le))
    (by norm_num : (0:ℝ) ≤ 1.9)).trans
  exact le_trans (by unfold scale; linarith only [pw_pos (base k) (-17.25)] :
    _ ≤ pw (base k) (-17.25)) ((base_rule hk).mono (by norm_num))

theorem kept (h : Patch hk x t a b j) (hz : z ∈ Icc a b)
    (hd : |y-z| ≤ scale k*radius hk x j t)
    (hr : (tr hk x z).Record 0.511 j)
    (hw : radius hk x j z ≤ 1.0001*radius hk x j t) :
    (tr hk x z).quota j ≤ 1.001*radius hk x j t/divisor ((tr hk x t).quota j) * |speed (coeff k x y) j| := by
  have ht := speedAt_pos k x t j
  have hp := radius_pos hk x t j
  have hs := speedAt_pos k x z j
  have hh := mul_le_mul (upper h hz) hd (abs_nonneg _) (by positivity)
  rw [mul_assoc,mul_left_comm (speedAt _ _ _ _)] at hh
  have he : size k x z y j ≤ 0.000001 := by
    exact hh.trans (by linarith only [mul_le_mul (scale_small hk) (radius_le hk x t j) (mul_nonneg ht.le hp.le) (by norm_num)])
  have hv := speed_change hr (he.trans (by norm_num))
  have hu := abs_sub_abs_le_abs_sub (speed (coeff k x z) j) (speed (coeff k x y) j)
  rw [speed_record hr h.positive,abs_sub_comm] at hu
  have hq : 1.0001*speedAt k x z j ≤ 1.001*|speed (coeff k x y) j| := by
    linarith only [hv,hu,mul_le_mul_of_nonneg_right he hs.le,hs]
  rw [div_mul_eq_mul_div,le_div_iff₀ (divisor_pos _),mul_comm ((tr hk x z).quota j)]
  have h₀ := mul_le_mul_of_nonneg_left hq hp.le
  rcases Lens.ready ((tr hk x z).quota_le j) ((tr hk x t).quota j) with ha|ha
  · rw [← scaled] at ha
    linarith only [ha,h₀,mul_le_mul_of_nonneg_right hw hs.le]
  rw [← scaled] at ha
  linarith only [ha,h₀,mul_le_mul_of_nonneg_right (h.speed_floor hz) hp.le,mul_pos hp hs]

end StandardMapModerateThreshold.Relay
