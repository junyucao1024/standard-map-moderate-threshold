module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import StandardMapModerateThreshold.Expansion.Complex

/-!
# Disk estimates for the frequency and the lifted coordinates
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z t b r : ℝ} {i h : ℕ} {hk : 10000 ≤ K k}

open Metric

variable {Z Y : ℂ}

theorem sin_size (z : ℂ) : ‖Complex.sin z‖ ≤ cosh z.im := by
  rw [Complex.sin,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat,cosh_eq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (norm_sub_le _ _).trans (by simp [Complex.norm_exp])

theorem cos_size (z : ℂ) : ‖Complex.cos z‖ ≤ cosh z.im := by
  rw [Complex.cos,norm_div,Complex.norm_ofNat,cosh_eq,add_comm (exp z.im)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (norm_add_le _ _).trans (by simp [Complex.norm_exp])

theorem imag_angle (h : ‖Z - (t:ℂ)‖ ≤ r) : |((↑(2*π:ℝ) : ℂ)*Z).im| ≤ 6.284*r := by
  have hj := (Complex.abs_im_le_norm (Z - (t:ℂ))).trans h
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at hj
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul,
    abs_of_pos (show (0:ℝ) < 2*π by positivity)]
  exact mul_le_mul (by linarith only [pi_lt_d4]) hj (abs_nonneg _) (by norm_num)

theorem norm_angle : ‖(↑(2*π:ℝ) : ℂ)‖ ≤ 6.284 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  linarith only [pi_lt_d4]

theorem along_disk {F G : ℂ → ℂ} (hd : ∀ z, HasDerivAt F (G z) z)
    (hG : ∀ z, ‖z-Y‖ ≤ r → ‖G z‖ ≤ b) (hZ : ‖Z-Y‖ ≤ r) :
    ‖F Z - F Y‖ ≤ b*‖Z-Y‖ := by
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hd z).hasDerivWithinAt) _ (convex_closedBall Y r)
  · exact mem_closedBall_self (le_trans (norm_nonneg _) hZ)
  · rwa [mem_closedBall,dist_eq_norm]
  intro z hz
  rw [mem_closedBall,dist_eq_norm] at hz
  exact hG z hz

theorem norm_K (hk : 10000 ≤ K k) : ‖(K k:ℂ)‖ ≤ M k := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith only [hk]),M_eq]
  linarith only

theorem freq_change (hk : 10000 ≤ K k) (hc : ∀ y : ℝ, |y| ≤ 6.284*r → cosh y ≤ b)
    (hZ : ‖Z-(t:ℂ)‖ ≤ r) :
    ‖freq k Z - freq k (t:ℂ)‖ ≤ M k * b * 6.284 * ‖Z-(t:ℂ)‖ := by
  apply along_disk (freq_deriv k) _ hZ
  intro z hz
  have hs := (sin_size _).trans (hc _ (imag_angle hz))
  rw [norm_mul,norm_mul,norm_neg,← mul_assoc]
  exact mul_le_mul (mul_le_mul (norm_K hk) hs (norm_nonneg _) (sizeP hk).le)
    norm_angle (norm_nonneg _) (mul_nonneg (sizeP hk).le ((norm_nonneg _).trans hs))

theorem small_cosh (h : |x| ≤ 0.008) : cosh x ≤ 1.001 := by
  have he : 0 ≤ x^2/2 := by positivity
  have hs : x^2/2 ≤ 0.000032 := by linarith only [sq_le_sq.mpr (h.trans (le_abs_self _))]
  apply (cosh_le_exp_half_sq _).trans
  apply (exp_bound_div_one_sub_of_interval he (by linarith only [hs])).trans
  rw [div_le_iff₀ (by linarith only [hs] : 0 < 1 - x^2/2)]
  linarith only [hs]

theorem freq_close (hk : 10000 ≤ K k) (hZ : ‖Z-(t:ℂ)‖ ≤ 0.0012) :
    ‖freq k Z - freq k (t:ℂ)‖ ≤ 6.4 * M k * ‖Z-(t:ℂ)‖ := by
  apply (freq_change hk (fun _ h => small_cosh (h.trans (by norm_num))) hZ).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [sizeP hk]) (norm_nonneg _)

theorem displacement (k x : ℝ) (i : ℕ) (hv : ∀ z, ‖z-(y:ℂ)‖ ≤ r →
    ‖vel (tapeC k x z) i‖ ≤ b) (hZ : ‖Z-(y:ℂ)‖ ≤ r) :
    ‖pos k x Z i - (qn k x y i:ℂ)‖ ≤ b * ‖Z-(y:ℂ)‖ := by
  rw [← (tracks_real k x i y).1]
  exact along_disk (fun z => (pos_deriv k x z i).1) hv hZ

end StandardMapModerateThreshold.Expansion

/-!
## Paired errors for the complex Jacobi recurrence
-/

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y a : ℝ} {i m : ℕ}
variable {C D : ℕ → ℂ} {Z : ℂ}

def err (C D : ℕ → ℂ) (i : ℕ) :=
  max ‖vel C i-vel D i‖ ‖prev C i-prev D i‖

@[simp] theorem err_zero (C D : ℕ → ℂ) : err C D 0 = 0 := by simp [err,vel,prev,seqC]

theorem err_nn (C D : ℕ → ℂ) (i : ℕ) : 0 ≤ err C D i :=
  le_max_of_le_left (norm_nonneg _)

theorem vel_le (C D : ℕ → ℂ) (i : ℕ) :
    ‖vel C i‖ ≤ ‖vel D i‖ + err C D i :=
  (norm_le_insert' _ _).trans (add_le_add_right (le_max_left _ _) _)

theorem advance (C D : ℕ → ℂ) (hw : ‖D i‖ + 1 ≤ a) :
    err C D (i+1) ≤ a * err C D i + ‖C i - D i‖ * ‖vel C i‖ := by
  have hp := err_nn C D i
  have hb : 1 ≤ a := by linarith only [norm_nonneg (D i),hw]
  have h₁ : ‖vel C i - vel D i‖ ≤ err C D i := le_max_left _ _
  have h₂ : ‖prev C i - prev D i‖ ≤ err C D i := le_max_right _ _
  refine max_le ?_ ((h₁.trans (le_mul_of_one_le_left hp hb)).trans
    (le_add_of_nonneg_right (by positivity)))
  have he : vel C (i+1) - vel D (i+1) = D i * (vel C i - vel D i) -
      (prev C i - prev D i) + (C i-D i)*vel C i := by
    rw [vel_step,vel_step]; ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  refine add_le_add_left ((norm_sub_le _ _).trans ?_) _
  rw [norm_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)) h₂).trans
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hw hp

theorem tape_wall (k x y : ℝ) (i : ℕ) : ‖tapeC k x (y:ℂ) i‖+1 ≤ wall k x y i := by
  rw [tapeC_real,Complex.norm_real,Real.norm_eq_abs]
  exact wall_coeff _ _ _ _

def scale0 (k x y : ℝ) (m : ℕ) := |speed (coeff k x y) m|
def slope (k x y : ℝ) (m i : ℕ) := scale0 k x y m * amp k x y m i

theorem vel_norm (k x y : ℝ) (i : ℕ) : ‖vel (tapeC k x (y:ℂ)) i‖ = scale0 k x y i := by
  rw [(vel_real k x i y).1,Complex.norm_real,Real.norm_eq_abs]; rfl

variable (H : Entry k x y m)
include H

theorem Entry_base : 0 < scale0 k x y m := H.nz

theorem slope_pos (i : ℕ) : 0 < slope k x y m i :=
  mul_pos H.nz (amp_pos H.hi _ _ _ _)

theorem slope_step (i : ℕ) :
    wall k x y (i+1) * slope k x y m i ^ 2 ≤ 0.404 * slope k x y m (i+1) ^ 2 := by
  rw [slope,slope,mul_pow,mul_pow,mul_left_comm,mul_left_comm (0.404:ℝ)]
  exact mul_le_mul_of_nonneg_left (amp_step H.hi x y m i) (sq_nonneg _)

theorem slope_tiny (hi : i < m)
    (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ M k / 14000 * radiusFactor k x y m i) :
    slope k x y m i * ‖Z-(y:ℂ)‖ ≤ 16/14000 := by
  rw [slope,mul_comm (scale0 _ _ _ _),mul_assoc]
  exact (mul_le_mul_of_nonneg_left hZ (amp_pos H.hi x y m i).le).trans (amp_distance H.hi _ _ hi)

theorem slope_scale (hi : i < m)
    (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ M k / 14000 * radiusFactor k x y m i)
    (he : wall k x y i * err (tapeC k x Z) (tapeC k x (y:ℂ)) i ≤
      0.404 * (12*M k * (slope k x y m i)^2 * ‖Z-(y:ℂ)‖)) :
    ‖vel (tapeC k x Z) i‖ ≤ 1.03*slope k x y m i := by
  have hp := slope_pos H i
  have hb : _ ≤ slope k x y m i := H.before i hi
  have hs := mul_le_mul_of_nonneg_left (slope_tiny H hi hZ) hp.le
  have ht : err (tapeC k x Z) (tapeC k x (y:ℂ)) i ≤ 0.03*slope k x y m i := by
    apply le_of_mul_le_mul_left _ (wall_pos k x y i)
    apply he.trans
    have hm := mul_le_mul_of_nonneg_right (wall_base k x y i)
      (mul_nonneg (sq_nonneg (slope k x y m i)) (norm_nonneg (Z-(y:ℂ))))
    linarith only [hm,mul_le_mul_of_nonneg_left hs (wall_pos k x y i).le,
      mul_pos (wall_pos k x y i) hp]
  have hv := vel_le (tapeC k x Z) (tapeC k x (y:ℂ)) i
  rw [vel_norm,scale0] at hv
  linarith only [hv,hb,ht]

theorem local_step (hi : i < m)
    (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ M k / 14000 * radiusFactor k x y m i)
    (he : ∀ U : ℂ, ‖U-(y:ℂ)‖ ≤ ‖Z-(y:ℂ)‖ →
      wall k x y i * err (tapeC k x U) (tapeC k x (y:ℂ)) i ≤
        0.404 * (12*M k * (slope k x y m i)^2 * ‖U-(y:ℂ)‖)) :
    err (tapeC k x Z) (tapeC k x (y:ℂ)) (i+1) ≤
      12*M k * (slope k x y m i)^2 * ‖Z-(y:ℂ)‖ := by
  have hs (U : ℂ) (hu : ‖U-(y:ℂ)‖ ≤ ‖Z-(y:ℂ)‖) :
      ‖vel (tapeC k x U) i‖ ≤ 1.03*slope k x y m i :=
    slope_scale H hi ((mul_le_mul_of_nonneg_left hu (Entry_base H).le).trans hZ) (he U hu)
  have hd := displacement k x i hs (le_refl ‖Z-(y:ℂ)‖)
  have hc : ‖tapeC k x Z i - tapeC k x (y:ℂ) i‖ ≤
      6.4 * M k * (1.03*slope k x y m i * ‖Z-(y:ℂ)‖) := by
    rw [tapeC,tapeC,(tracks_real k x i y).1]
    exact (freq_close H.hi (hd.trans (by linarith only [slope_tiny H hi hZ]))).trans
      (mul_le_mul_of_nonneg_left hd (by have := sizeP H.hi; positivity))
  apply (advance _ _ (tape_wall k x y i)).trans
  have ht := mul_le_mul hc (hs Z le_rfl) (norm_nonneg _) (by
    exact le_trans (norm_nonneg _) hc)
  have hp := mul_nonneg (mul_nonneg (sizeP H.hi).le
    (sq_nonneg (slope k x y m i))) (norm_nonneg (Z-(y:ℂ)))
  linarith only [hp,he Z le_rfl,ht]

theorem local_bound (hi : i < m) (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤
    M k / 14000 * radiusFactor k x y m i) :
    err (tapeC k x Z) (tapeC k x (y:ℂ)) (i+1) ≤
      12*M k * (slope k x y m i)^2 * ‖Z-(y:ℂ)‖ := by
  induction i generalizing Z with
  | zero =>
    apply local_step H hi hZ
    intro U _
    rw [err_zero,mul_zero]
    have := sizeP H.hi
    positivity
  | succ i ih =>
    apply local_step H hi hZ
    intro U hu
    have ha := ((mul_le_mul_of_nonneg_left hu (Entry_base H).le).trans hZ).trans
      (mul_le_mul_of_nonneg_left (radius_mono H.hi x y m (Nat.le_succ i))
        (div_nonneg (sizeP H.hi).le (by norm_num)))
    have hl := mul_le_mul_of_nonneg_left (ih (by omega) ha) (wall_pos k x y (i+1)).le
    have ht := mul_le_mul_of_nonneg_right (slope_step H i)
      (mul_nonneg (sizeP H.hi).le (norm_nonneg (U-(y:ℂ))))
    linarith only [hl,ht]

theorem local_velocity (hi : i < m) (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤
    M k / 14000 * radiusFactor k x y m i) :
    ‖vel (tapeC k x Z) i‖ ≤ 1.03*slope k x y m i := by
  apply slope_scale H hi hZ
  cases i with
  | zero =>
    rw [err_zero,mul_zero]
    have := sizeP H.hi
    positivity
  | succ i =>
    have ha := hZ.trans (mul_le_mul_of_nonneg_left (radius_mono H.hi x y m (Nat.le_succ i))
      (div_nonneg (sizeP H.hi).le (by norm_num)))
    have hl := mul_le_mul_of_nonneg_left (local_bound H (by omega) ha) (wall_pos k x y (i+1)).le
    have ht := mul_le_mul_of_nonneg_right (slope_step H i)
      (mul_nonneg (sizeP H.hi).le (norm_nonneg (Z-(y:ℂ))))
    linarith only [hl,ht]

theorem local_coeff (hi : i < m) (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤
    M k / 14000 * radiusFactor k x y m i) :
    ‖tapeC k x Z i - tapeC k x (y:ℂ) i‖ ≤ 0.008 * M k := by
  have hd := displacement k x i (fun U hu => local_velocity H hi
    ((mul_le_mul_of_nonneg_left hu (Entry_base H).le).trans hZ)) (le_refl ‖Z-(y:ℂ)‖)
  have hc : ‖pos k x Z i - (qn k x y i:ℂ)‖ ≤ 0.0012 :=
    hd.trans (by linarith only [slope_tiny H hi hZ])
  rw [tapeC,tapeC,(tracks_real k x i y).1]
  exact (freq_close H.hi hc).trans (by
    linarith only [mul_le_mul_of_nonneg_left hc (sizeP H.hi).le,sizeP H.hi])

end StandardMapModerateThreshold.Expansion

/-!
## Varying a prefix and keeping the remaining coefficients fixed
-/

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y : ℝ} {i j m n h : ℕ} {hk : 10000 ≤ K k}

def splice (C D : ℕ → ℂ) (n : ℕ) (i : ℕ) := if i < n then C i else D i

variable {C D : ℕ → ℂ} {Z : ℂ}

theorem prefix_same (C D : ℕ → ℂ) (hi : i ≤ n) :
    vel (splice C D n) i = vel C i ∧ prev (splice C D n) i = prev C i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    rw [vel_step,prev_step,h₁,h₂,splice,ite_eq_left (show i < n from hi),vel_step,prev_step]
    exact ⟨rfl,rfl⟩

theorem error_cost (hk : 10000 ≤ K k) (x y : ℝ) (hi : i < m)
    (hf : ∀ j, i < j → C j = tapeC k x (y:ℂ) j) :
    err C (tapeC k x (y:ℂ)) m ≤ prod k x y m i * err C (tapeC k x (y:ℂ)) (i+1) := by
  have hm : i ≤ m - 1 := by omega
  induction hm using Nat.decreasingInduction with
  | self =>
    rw [prod,Match.row,show m-1+1=m by omega,sub_self,pw_zero,one_mul]
  | of_succ i h ih =>
    apply (ih (by omega) (fun j hj => hf j (by omega))).trans
    have he := advance C _ (tape_wall k x y (i+1))
    rw [hf _ (Nat.lt_succ_self _),sub_self,norm_zero,zero_mul,add_zero] at he
    rw [prod_step hk x y m i,mul_comm (wall _ _ _ _),mul_assoc]
    exact mul_le_mul_of_nonneg_left he (pw_pos _ _).le

def switch (k x y : ℝ) (Z : ℂ) (n : ℕ) :=
  splice (tapeC k x Z) (tapeC k x (y:ℂ)) n

theorem switch_zero (k x y : ℝ) (Z : ℂ) : switch k x y Z 0 = tapeC k x (y:ℂ) := by
  ext1; simp [switch,splice]

variable (H : Entry k x y m)
include H

theorem prefix_err (hi : i < m) (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤
    M k / 14000 * radiusFactor k x y m i) :
    err (switch k x y Z (i+1)) (tapeC k x (y:ℂ)) m ≤
      prod k x y m i * (12*M k * (slope k x y m i)^2 * ‖Z-(y:ℂ)‖) := by
  apply (error_cost (C := switch k x y Z (i+1)) H.hi x y hi (fun j hj => ite_eq_right (Nat.not_lt.mpr hj))).trans
  apply mul_le_mul_of_nonneg_left _ (pw_pos _ _).le
  obtain ⟨h₁,h₂⟩ := prefix_same (tapeC k x Z) (tapeC k x (y:ℂ)) (le_refl (i+1))
  rw [switch,err,h₁,h₂]
  exact local_bound H hi hZ

theorem prefix_small (hi : i < m) (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤
    M k / 14000 * radiusFactor k x y m i) :
    err (switch k x y Z (i+1)) (tapeC k x (y:ℂ)) m ≤ 0.22 * scale0 k x y m := by
  apply (prefix_err H hi hZ).trans
  rw [slope]
  have hp := sizeP H.hi
  calc
    _ = 12 * M k * scale0 k x y m * (prod k x y m i * (amp k x y m i)^2) *
        (scale0 k x y m * ‖Z-(y:ℂ)‖) := by ring
    _ ≤ 12 * M k * scale0 k x y m * (prod k x y m i * (amp k x y m i)^2) *
        (M k / 14000 * radiusFactor k x y m i) :=
      mul_le_mul_of_nonneg_left hZ (by have := Entry_base H; have : 0 < prod k x y m i := pw_pos _ _; positivity)
    _ = 12*M k*scale0 k x y m*(M k/14000)*(16/M k)^2 := by
      rw [← weighted_amp x y m i]; ring
    _ ≤ _ := by
      rw [show 12*M k*scale0 k x y m*(M k/14000)*(16/M k)^2 = 3072/14000 * scale0 k x y m by
        field_simp; ring]
      linarith only [Entry_base H]

theorem prefix_lower (hi : i < m) (hj : j ≤ i+1)
    (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ M k / 14000 * radiusFactor k x y m i) :
    0.78 * scale0 k x y m ≤ ‖vel (switch k x y Z j) m‖ := by
  cases j with
  | zero =>
    rw [switch_zero,vel_norm]
    linarith only [Entry_base H]
  | succ j =>
    have hp := Nat.le_of_succ_le_succ hj
    have he := prefix_small H (hp.trans_lt hi) (hZ.trans
      (mul_le_mul_of_nonneg_left (radius_mono H.hi x y m hp) (by have := sizeP H.hi; positivity)))
    have hv := norm_sub_norm_le (vel (tapeC k x (y:ℂ)) m) (vel (switch k x y Z (j+1)) m)
    rw [vel_norm,norm_sub_rev] at hv
    linarith only [hv,(show ‖vel (switch k x y Z (j+1)) m - vel (tapeC k x (y:ℂ)) m‖ ≤ _
      from (le_max_left _ _).trans he)]

theorem prefix_ne (hi : i < m) (hj : j ≤ i+1)
    (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ M k / 14000 * radiusFactor k x y m i) :
    vel (switch k x y Z j) m ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (by norm_num) (Entry_base H)) (prefix_lower H hi hj hZ))

end StandardMapModerateThreshold.Expansion

/-!
## Dependence of the Dirichlet data on a single varying diagonal
-/

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y s r : ℝ} {i j m h : ℕ} {hk : 10000 ≤ K k}
variable {C D : ℕ → ℂ}

def lead (C : ℕ → ℂ) (r : ℂ) (i : ℕ) := (seqC C r 1 i).1
def prior (C : ℕ → ℂ) (r : ℂ) (i : ℕ) := (seqC C r 1 i).2

def start (C : ℕ → ℂ) (m : ℕ) := -lead C 0 m / vel C m

theorem lead_step (C : ℕ → ℂ) (r : ℂ) (i : ℕ) :
    lead C r (i+1) = C i * lead C r i - prior C r i := rfl
@[simp] theorem prior_step (C : ℕ → ℂ) (r : ℂ) (i : ℕ) : prior C r (i+1) = lead C r i := rfl

theorem affine (C : ℕ → ℂ) (r : ℂ) (i : ℕ) :
    lead C r i = lead C 0 i + vel C i * r ∧ prior C r i = prior C 0 i + prev C i * r := by
  induction i with
  | zero =>
    change r = 0+1*r ∧ (1:ℂ) = 1+0*r
    simp
  | succ i ih =>
    rw [lead_step,lead_step,prior_step,prior_step,vel_step,prev_step,ih.1,ih.2]
    exact ⟨by ring,rfl⟩

theorem start_end (h : vel C m ≠ 0) : lead C (start C m) m = 0 := by
  rw [(affine _ _ _).1,start,mul_div_cancel₀ _ h,add_neg_cancel]

theorem wronskian (C : ℕ → ℂ) (r : ℂ) (i : ℕ) :
    vel C i * prior C r i - prev C i * lead C r i = 1 := by
  induction i with
  | zero =>
    change (1:ℂ) * 1 - 0 * r = 1
    ring
  | succ i ih =>
    rw [vel_step,lead_step,prior_step,prev_step]
    linear_combination ih

theorem start_prior (h : vel C m ≠ 0) : prior C (start C m) m = (vel C m)⁻¹ := by
  have he := wronskian C (start C m) m
  rw [start_end h,mul_zero,sub_zero] at he
  exact eq_inv_of_mul_eq_one_right he

theorem start_next (h : vel C m ≠ 0) (h' : vel C (m+1) ≠ 0) :
    start C (m+1) = start C m + 1/(vel C (m+1)*vel C m) := by
  have ht := (affine C (start C m) (m+1)).1
  rw [lead_step C (start C m),start_end h,mul_zero,zero_sub,start_prior h] at ht
  apply mul_right_cancel₀ h'
  rw [add_mul,show start C (m+1) * vel C (m+1) = -lead C 0 (m+1) by
    rw [start, div_mul_cancel₀ _ h'],← div_div,div_right_comm,
    div_mul_cancel₀ _ h',one_div]
  linear_combination ht

def cross (C D : ℕ → ℂ) (r s : ℂ) (i : ℕ) :=
  lead C r i * prior D s i - prior C r i * lead D s i

theorem cross_step (C D : ℕ → ℂ) (r s : ℂ) (i : ℕ) :
    cross C D r s (i+1) = cross C D r s i + (C i - D i) * lead C r i * lead D s i := by
  rw [cross,cross,lead_step,lead_step,prior_step,prior_step]
  ring

theorem start_sub (h : vel C m ≠ 0) (h' : vel D m ≠ 0) (hi : i < m)
    (he : ∀ j, j ≠ i → C j = D j) :
    start C m - start D m = (D i - C i) * lead C (start C m) i * lead D (start D m) i := by
  have ht (j : ℕ) (hj : j ≠ i) : cross C D (start C m) (start D m) (j+1) =
      cross C D (start C m) (start D m) j := by
    rw [cross_step,he j hj,sub_self,zero_mul,zero_mul,add_zero]
  have hp (j : ℕ) (hj : j ≤ i) :
      cross C D (start C m) (start D m) j = start C m - start D m := by
    induction j with
    | zero =>
      change start C m * 1 - 1 * start D m = _
      rw [mul_one,one_mul]
    | succ j ih => rw [ht j (by omega),ih (by omega)]
  have hq (j : ℕ) (hj : i+1 ≤ j) :
      cross C D (start C m) (start D m) j = cross C D (start C m) (start D m) (i+1) := by
    induction j,hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih => rw [ht j (by omega),ih]
  have hz := hq m hi
  rw [cross_step,hp i le_rfl,cross,start_end h,start_end h'] at hz
  linear_combination -hz

theorem backward_size (hk : 10000 ≤ K k) (x y : ℝ)
    (h : vel C m ≠ 0) (hi : i < m) (hf : ∀ j, i < j → C j = tapeC k x (y:ℂ) j) :
    max ‖lead C (start C m) i‖ ‖lead C (start C m) (i+1)‖ ≤
      prod k x y m i * ‖vel C m‖⁻¹ := by
  have hm : i ≤ m-1 := by omega
  induction hm using Nat.decreasingInduction with
  | self =>
    have ht := start_prior h
    rw [← show m-1+1=m by omega] at ht
    rw [prior_step,show m-1+1=m by omega] at ht
    rw [prod,Match.row,show m-1+1=m by omega,start_end h,ht,norm_zero,norm_inv,
      sub_self,pw_zero,one_mul]
    exact max_le le_rfl (by positivity)
  | of_succ i h' ih =>
    have ht := ih (by omega) (fun j hj => hf j (by omega))
    generalize he : prod k x y m (i+1) * ‖vel C m‖⁻¹ = r at ht
    have ha := (max_le_iff.mp ht).1
    have hb := (max_le_iff.mp ht).2
    have hh := tape_wall k x y (i+1)
    have hr := (norm_nonneg _).trans ha
    rw [prod_step hk x y m i,mul_assoc,he]
    refine max_le ?_ (ha.trans (le_mul_of_one_le_left hr
      (by linarith only [hh,norm_nonneg (tapeC k x (y:ℂ) (i+1))])))
    have hv : lead C (start C m) i = tapeC k x (y:ℂ) (i+1) * lead C (start C m) (i+1) -
        lead C (start C m) (i+1+1) := by
      rw [lead_step C _ (i+1),prior_step,hf _ (Nat.lt_succ_self i),sub_sub_cancel]
    rw [hv]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    apply (add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg _)) hb).trans
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hh hr

end StandardMapModerateThreshold.Expansion
