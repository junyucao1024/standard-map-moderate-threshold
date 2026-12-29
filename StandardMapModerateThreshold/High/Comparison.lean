module

public import StandardMapModerateThreshold.High.Averaging
public import StandardMapModerateThreshold.High.Local
public import StandardMapModerateThreshold.Motion.Coupling

/-!
# Closing the high-parameter removal inequality
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long

variable {k : ℝ} {N : ℕ}

theorem small_error (hk : 10000 ≤ K k) {R : ℕ} (hr : R ≤ 1500) :
    10^8 * err (log (M k)) R ≤ 0.001 := by
  have hm : 10000 ≤ M k := by rw [M_eq]; linarith only [hk]
  have hl := high_log hk
  have ht : (R:ℝ) ≤ 1500 := by exact_mod_cast hr
  have he : exp (-4*log (M k)) ≤ 1/(10000^4) := by
    rw [neg_mul,exp_neg,show (4:ℝ) = ↑(4:ℕ) by norm_num,exp_natCast_mul,
      exp_log (by linarith only [hm] : 0 < M k),one_div]
    exact inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hm _)
  have hp := mul_le_mul ht he (exp_pos _).le (by norm_num)
  rw [err,← mul_div_assoc,div_le_iff₀ (by linarith only [hl] : 0 < log (M k))]
  linarith only [hp,hl]

theorem Errors.base_limit (h : Errors k) (hk : 10000 ≤ K k) :
    10^8*baseMean k ≤ 3915 := by
  have hl : 1550 ≤ K k := by linarith only [hk]
  have h₁ : 10^8*totalLoss k 1799 ≤ 1800*2390 := by
    apply (mul_le_mul_of_nonneg_left (total_mono hl (by decide : 1799 ≤ 1800))
      (by norm_num : (0:ℝ) ≤ 10^8)).trans
    unfold totalLoss
    rw [Nat.cast_ofNat,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.first_window hk) (by norm_num)
  have h₂ : 10^8*totalLoss k 2999 ≤ 3000*2840 := by
    apply (mul_le_mul_of_nonneg_left (total_mono hl (by decide : 2999 ≤ 3000))
      (by norm_num : (0:ℝ) ≤ 10^8)).trans
    unfold totalLoss
    rw [Nat.cast_ofNat,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.second_window hk) (by norm_num)
  unfold baseMean
  linarith only [h₁,h₂,total_nn (kick_pos hl).le 1499,
    small_error hk (by decide : 900 ≤ 1500),small_error hk le_rfl]

theorem Errors.fixed_limit (h : Errors k) (hk : 10000 ≤ K k) :
    10^8*h.rate.fixed ≤ 1467 := by
  simp only [Rates.fixed,Errors.rate]
  linarith only [h.hy,h.hz,peak_mass hk]

theorem Errors.unit_limit (h : Errors k) (hk : 10000 ≤ K k) :
    10^8*h.rate.unitCost ≤ 4136 := by
  simp only [Rates.unitCost,Errors.rate]
  linarith only [h.hz,reduced_high hk,peak_mass hk]

private theorem normalized {n β s u m f c p d : ℝ} (hn : 300000 < n) (hs : 10^8*s ≤ 2840)
    (hu : 10^8*u ≤ 4136) (hm : 10^8*m ≤ 3915) (hf : 10^8*f ≤ 1467)
    (hp : 10^8/n*d = p)
    (h : 0.10*(n*β) ≤ 0.10*(3000*s)+(d+2*((n+401)*u))+n*(m+(f+1.4*(c/10^8)))) :
    0.10*(10^8*β) ≤ 13800 + 1.4*c + p := by
  have hn' : 0 < n := by linarith only [hn]
  rw [div_mul_eq_mul_div,div_eq_iff hn'.ne'] at hp
  apply le_of_mul_le_mul_left _ hn'
  linarith only [h,hp,hn,hs,mul_le_mul_of_nonneg_left hu (by linarith only [hn] : 0 ≤ n+401),
    mul_le_mul_of_nonneg_left hm hn'.le,mul_le_mul_of_nonneg_left hf hn'.le]

theorem Errors.removal (h : Errors k) (hk : 10000 ≤ K k) (hk' : 0 ≤ k) (hn : 300000 < N) :
    0.10*x k N ≤ 13800 + 1.4*C hk' N + simultaneous k N := by
  have hh := h.average hk hk' N
  unfold totalLoss at hh
  rw [Nat.cast_ofNat] at hh
  exact normalized (by exact_mod_cast hn : (300000:ℝ) < N)
    (h.second_window hk) (h.unit_limit hk) (h.base_limit hk) (h.fixed_limit hk)
    (integral_count hk' N) hh

def Scalar (hk : 0 ≤ k) : Prop :=
  ∀ a b, 3 ≤ a → 3 ≤ b → charge hk (caps 3 a b) ≤ 6200

theorem Errors.inputs (h : Errors k) (hk : 10000 ≤ K k) (hk' : 0 ≤ k)
    (hs : Scalar hk') : Inputs k hk' := by
  have h₀ := (ray_start hk).trans (by norm_num : (300000:ℝ) < 400000)
  refine ⟨h₀,hs,?_,fun _ hn _ => by rw [show (0.1:ℝ) = 0.10 by norm_num]; exact h.removal hk hk' hn⟩
  intro n hn
  apply h.joint_bound hk (Motion.coupling hk)
  exact hn.1.lt_of_ne (by
    intro hh
    subst n
    exact h₀.not_ge hn.2.1)

theorem Errors.control (h : Errors k) (hk : 10000 ≤ K k)
    (hk' : 0 ≤ k) (hs : Scalar hk') : LossControl k :=
  High.control hk (h.inputs hk hk' hs).estimates

end StandardMapModerateThreshold.High
