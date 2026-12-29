module

public import StandardMapModerateThreshold.Lens.Final
public import StandardMapModerateThreshold.Zoom.Window

/-!
# Local windows adapted to the recorded increment
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Lens

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Glide Slope
open scoped Topology ENNReal

variable {k x y z t : ℝ} {j : ℕ} {hk : 1550 ≤ K k}

open Steer (base_rule)
open Flow

/-- Above each break the inverse expansion has an improved upper bound. -/
def aperture (p : ℝ) := if p ≤ 0.67 then 0.205*p else if p ≤ 0.85 then 0.226 else 0.44

def divisor (p : ℝ) : ℝ := if p ≤ 0.67 then 0.205 else if p ≤ 0.85 then 0.264 else 0.44

def spread (p : ℝ) := if p ≤ 0.67 then (0.612:ℝ) else if p ≤ 0.85 then 0.18 else 0.094

def reach (p : ℝ) := if p ≤ 0.67 then (0.159:ℝ) else if p ≤ 0.85 then 0.247 else 0.461

theorem aperture_bounds (hp : 0.05 ≤ x) (hp' : x ≤ 1) :
    0.01025 ≤ aperture x ∧ aperture x ≤ 0.44 ∧ 0.205*x ≤ aperture x := by
  unfold aperture
  split_ifs <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem divisor_pos (p : ℝ) : 0 < divisor p := by unfold divisor; split_ifs <;> norm_num

theorem spread_le (p : ℝ) : spread p ≤ 0.612 := by unfold spread; split_ifs <;> norm_num

theorem reach_le (p : ℝ) : reach p ≤ 0.461 := by unfold reach; split_ifs <;> norm_num

theorem ready (hq' : y ≤ 1) (x : ℝ) :
    divisor x * y ≤ aperture y ∨ divisor x*y ≤ (1-spread x)*aperture x := by
  unfold divisor spread aperture
  split_ifs <;> first | left; linarith | right; linarith

theorem narrow (hk : 1550 ≤ K k) (x t : ℝ) (j : ℕ) :
    (0.67 < (tr hk x t).quota j → weightAt hk x t j ≤ 0.095) ∧
    (0.85 < (tr hk x t).quota j → weightAt hk x t j ≤ 0.05) := by
  have h := base_rule hk
  constructor <;> intro hh <;>
    have hn := hh.trans_le (min_le_right _ _) <;>
    have he := (lt_max_iff.mp hn).resolve_left (by norm_num) <;>
    unfold weightAt factor
  · exact h.cert 9 28 95 1000 (by decide) (by decide) (by decide +kernel)
      (by push_cast; linarith only [he]) (by norm_num)
  exact h.cert 20 49 1 20 (by decide) (by decide) (by decide +kernel)
    (by push_cast; linarith only [he]) (by norm_num)

theorem aperture_shrink {p d z : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ d) (ht : z ≤ aperture p)
    (hl : d*p ≤ 0.108) (hu : d^2*p ≤ 0.054)
    (hs : (0.67 < p → d ≤ 0.095) ∧ (0.85 < p → d ≤ 0.05)) :
    d*z ≤ 0.0222 ∧ 54*d^2*z ≤ spread p ∧ (d ≤ 0.25 → 84*d^2*z ≤ spread p) := by
  have h₀ := mul_nonneg hd hz
  rw [aperture] at ht
  unfold spread
  split_ifs at ht ⊢ with h h'
  · have hw : d*z ≤ 0.0222 := by linarith only [mul_le_mul_of_nonneg_left ht hd,hl]
    refine ⟨hw,?_,fun ha => ?_⟩
    · linarith only [hu,mul_le_mul_of_nonneg_left ht (sq_nonneg d)]
    linarith only [mul_le_mul ha hw h₀ (by norm_num)]
  · have ha := hs.1 (lt_of_not_ge h)
    have hw := mul_le_mul ha ht hz (by norm_num)
    have hx := mul_le_mul ha hw h₀ (by norm_num)
    exact ⟨by linarith only [hw],by linarith only [hx],fun _ => by linarith only [hx]⟩
  have ha := hs.2 (lt_of_not_ge h')
  have hw := mul_le_mul ha ht hz (by norm_num)
  have hx := mul_le_mul ha hw h₀ (by norm_num)
  exact ⟨by linarith only [hw],by linarith only [hx],fun _ => by linarith only [hx]⟩

theorem aperture_reach {p d z : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ d) (ht : z ≤ aperture p)
    (he : d*z ≤ 0.0222) : (1+42*d^2*z)*z ≤ reach p := by
  have hh : z ≤ reach p - 0.0207 := by
    unfold aperture at ht
    unfold reach
    split_ifs at ht ⊢ <;> linarith
  linarith only [hh,pow_le_pow_left₀ (mul_nonneg hd hz) he 2]

end StandardMapModerateThreshold.Lens

/-!
## Variable chart widths and velocity bounds
-/

namespace StandardMapModerateThreshold.Lens

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Glide Slope
open scoped Topology ENNReal

variable {k x y t a b : ℝ} {i j : ℕ} {hk : 1550 ≤ K k}

open Decay (speed old old_succ)
open Zoom (speedAt speedAt_pos coeff)
open Zoom (dx dv size size_nn)
open Flow
open Zoom (phase continuous_phase ds diff)

structure Patch (hk : 1550 ≤ K k) (x t a b : ℝ) (j : ℕ) : Prop where
  positive : 0 < j
  record : (tr hk x t).Record 0.511 j
  loc : t ∈ Icc a b
  small : speedAt k x t j*(b-a) ≤ aperture ((tr hk x t).quota j)

theorem Patch.ab (h : Patch hk x t a b j) : a ≤ b := h.loc.1.trans h.loc.2

theorem Patch.dist (h : Patch hk x t a b j) (hy : y ∈ Icc a b) :
    size k x t y j ≤ speedAt k x t j*(b-a) :=
  mul_le_mul_of_nonneg_left (abs_le.mpr (by
    constructor <;> linarith only [h.loc.1,h.loc.2,hy.1,hy.2])) (speedAt_pos _ _ _ _).le

theorem Patch.exact_shrink (h : Patch hk x t a b j) (hy : y ∈ Icc a b) :
    speedAt k x t j*weightAt hk x t j * |y-t| ≤ 0.0222 ∧
    rate (speedAt k x t j*weightAt hk x t j) (speedAt k x t j) *
      weightAt hk x t j^2*size k x t y j ≤ spread ((tr hk x t).quota j) := by
  have he := weightAt_pos hk x t j
  obtain ⟨_,hl,hu⟩ := quota_bounds hk x t j
  obtain ⟨hx,ha,hb⟩ := aperture_shrink (size_nn _ _ _ _ _) he.le ((h.dist hy).trans h.small)
    hl hu (narrow hk x t j)
  refine ⟨?_,?_⟩
  · rw [mul_comm (speedAt _ _ _ _),mul_assoc]; exact hx
  unfold rate
  split
  · exact ha
  next ht => exact hb (le_of_not_ge fun h' => ht
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h' (speedAt_pos _ _ _ _).le))

theorem Patch.shrink (h : Patch hk x t a b j) (hy : y ∈ Icc a b) :
    speedAt k x t j*weightAt hk x t j * |y-t| ≤ 0.0222 ∧
    rate (speedAt k x t j*weightAt hk x t j) (speedAt k x t j) *
      weightAt hk x t j^2*size k x t y j ≤ 0.612 :=
  ⟨(h.exact_shrink hy).1,(h.exact_shrink hy).2.trans (spread_le _)⟩

theorem Patch.errors' (h : Patch hk x t a b j) (hy : y ∈ Icc a b) :
    |dx k x t y j| ≤ 0.306*size k x t y j ∧
    |dv k x t y j| ≤ spread ((tr hk x t).quota j)*speedAt k x t j := by
  have hj := h.positive
  have hr := h.record
  obtain ⟨hs,he⟩ := h.exact_shrink hy
  rcases j with _|i
  · omega
  have hv := speedAt_pos k x t (i+1)
  have ha := mul_pos hv (weightAt_pos hk x t (i+1))
  have hu := weighted_control hr (Nat.lt_succ_self _)
  have ht := final_x hk ha hu (Nat.lt_succ_self i) hr hs
  have hf := final_v hk ha hu (Nat.lt_succ_self i) hr hs
  rw [env_last,one_pow,mul_one] at ht hf
  have hn := size_nn k x t y (i+1)
  unfold size at *
  exact ⟨ht.trans (by linarith only [hn,mul_le_mul_of_nonneg_right (he.trans (spread_le _)) hn]),
    hf.trans (by linarith only [hv,mul_le_mul_of_nonneg_right he hv.le])⟩

theorem Patch.errors (h : Patch hk x t a b j) (hy : y ∈ Icc a b) :
    |dx k x t y j| ≤ 0.306*size k x t y j ∧
    |dv k x t y j| ≤ 0.612*speedAt k x t j :=
  ⟨(h.errors' hy).1,(h.errors' hy).2.trans
    (mul_le_mul_of_nonneg_right (spread_le _) (speedAt_pos _ _ _ _).le)⟩

theorem Patch.speed_floor (h : Patch hk x t a b j) (hy : y ∈ Icc a b) :
    (1-spread ((tr hk x t).quota j))*speedAt k x t j ≤ speedAt k x y j := by
  have he := abs_sub_abs_le_abs_sub (speed (coeff k x t) j) (speed (coeff k x y) j)
  rw [speed_record h.record h.positive,abs_sub_comm] at he
  have ht : |speed (coeff k x y) j| ≤ speedAt k x y j := le_max_left ..
  have hh := (h.errors' hy).2
  rw [dv] at hh
  linarith only [he,ht,hh]

theorem Patch.velocity (h : Patch hk x t a b j) (hy : y ∈ Icc a b) :
    |deriv (phase k x j) y - speed (coeff k x t) j| ≤ 0.612*speedAt k x t j := by
  rw [ds]
  exact (h.errors hy).2

theorem Patch.fast (h : Patch hk x t a b j) (hy : y ∈ Icc a b) :
    0.388*speedAt k x t j ≤ |deriv (phase k x j) y| := by
  have hh := abs_sub_abs_le_abs_sub (speed (coeff k x t) j) (deriv (phase k x j) y)
  rw [speed_record h.record h.positive,abs_sub_comm] at hh
  linarith only [hh,h.velocity hy]

theorem Patch.injective (h : Patch hk x t a b j) : InjOn (phase k x j) (Ioo a b) :=
  nonzero_inj (window_Ioo _ _) (fun _ _ => diff _ _ _ _)
    fun _ hy => abs_pos.mp ((mul_pos (by norm_num) (speedAt_pos _ _ _ _)).trans_le
      (h.fast (Ioo_subset_Icc_self hy)))

theorem Patch.image (h : Patch hk x t a b j) : Window (phase k x j '' Ioo a b) :=
  image_window (window_Ioo _ _) (fun _ _ => diff _ _ _ _)
    (fun _ hy => abs_pos.mp ((mul_pos (by norm_num) (speedAt_pos _ _ _ _)).trans_le
      (h.fast (Ioo_subset_Icc_self hy))))
    ((isCompact_Icc.image (continuous_phase k x j)).isBounded.subset
      (image_mono Ioo_subset_Icc_self))

theorem Patch.sub (h : Patch hk x t a b j) :
    phase k x j '' Ioo a b ⊆ uIcc (phase k x j a) (phase k x j b) := by
  have hd : DifferentiableOn ℝ (phase k x j) (interior (Icc a b)) :=
    fun _ _ => (diff _ _ _ _).hasDerivAt.differentiableAt.differentiableWithinAt
  apply Subset.trans (image_mono Ioo_subset_Icc_self)
  have ht := speed_record h.record h.positive
  have hp := speedAt_pos k x t j
  rcases le_total 0 (speed (coeff k x t) j) with hl|hl
  · rw [abs_of_nonneg hl] at ht
    have hf := monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (continuous_phase _ _ _).continuousOn hd fun y hy => by
        linarith only [(abs_le.mp (h.velocity (interior_subset hy))).1,ht,hp]
    rw [← uIcc_of_le h.ab] at hf ⊢
    exact hf.image_uIcc_subset
  rw [abs_of_nonpos hl] at ht
  have hf := antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (continuous_phase _ _ _).continuousOn hd fun y hy => by
      linarith only [(abs_le.mp (h.velocity (interior_subset hy))).2,ht,hp]
  rw [← uIcc_of_le h.ab] at hf ⊢
  exact hf.image_uIcc_subset

theorem Patch.slow (h : Patch hk x t a b j) (hy : y ∈ Icc a b) :
    |old (coeff k x y) j| ≤ 0.17*|deriv (phase k x j) y| := by
  have hh := h.positive
  have hr := h.record
  have hs := (h.shrink hy).1
  have hf := h.fast hy
  rcases j with _|i
  · omega
  have hp := speedAt_pos k x t (i+1)
  have ha := mul_pos hp (weightAt_pos hk x t (i+1))
  have ht := (both hk ha (Nat.lt_succ_self i)
    (weighted_control hr (Nat.lt_succ_self i)) hs).2
  rw [old_succ]
  linarith only [hf,ht,hp,mul_le_mul_of_nonneg_left (env_small hk x t (Nat.lt_succ_self i)) ha.le,
    mul_le_mul_of_nonneg_left (quota_bounds hk x t (i+1)).1 hp.le]

end StandardMapModerateThreshold.Lens
