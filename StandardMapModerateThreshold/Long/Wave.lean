module

public import StandardMapModerateThreshold.Long.Budget

/-!
# A real recurrence from the expanding unit vector
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Long

open Real Finset OAI.StandardMapEntropy

variable {k : ℝ} {z : Torus} {a b i e : ℤ} {x : ℂ}

def wave (k : ℝ) (z : Torus) (a : ℤ) (x : ℂ) (i : ℤ) :=
  torusTransfer k z a i x

def field (k : ℝ) (z : Torus) (a : ℤ) (x : ℂ) (i : ℤ) := (wave k z a x i).re

theorem wave_self (k : ℝ) (z : Torus) (a : ℤ) (x : ℂ) : wave k z a x a = x := by
  change (torusTransfer k z a a).toContinuousLinearMap x = x
  rw [torusTransfer_self]
  rfl

theorem step_transfer (k : ℝ) (z : Torus) (i : ℤ) :
    (torusTransfer k z i (i+1)).toContinuousLinearMap = transferStep (v k z i) := by
  have hh := torusTransfer_forward k z i 1
  rw [Nat.cast_one] at hh
  rw [hh]
  ext x; simp [torusSegmentTransfer,transferProduct,torusSegmentCoefficient,v,q]

theorem wave_succ (k : ℝ) (z : Torus) (a : ℤ) (x : ℂ) (i : ℤ) :
    wave k z a x (i+1) = transferStep (v k z i) (wave k z a x i) := by
  rw [← step_transfer]
  exact (torusTransfer_comp ..).symm

theorem wave_im (k : ℝ) (z : Torus) (a : ℤ) (x : ℂ) (i : ℤ) :
    (wave k z a x i).im = field k z a x (i-1) := by
  nth_rw 1 [← sub_add_cancel i 1]
  rw [wave_succ]
  rfl

theorem field_step (k : ℝ) (z : Torus) (a : ℤ) (x : ℂ) (i : ℤ) :
    v k z i * field k z a x i - field k z a x (i-1) = field k z a x (i+1) := by
  rw [field,field,field,wave_succ,transferStep_re,wave_im]
  rfl

theorem fields_le (k : ℝ) (z : Torus) (a : ℤ) (x : ℂ) (i : ℤ) :
    max |field k z a x i| |field k z a x (i-1)| ≤ ‖wave k z a x i‖ := by
  rw [← wave_im]
  exact max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)

theorem wave_norm (hx : ‖x‖ = 1) (k : ℝ) (z : Torus) (a i : ℤ) :
    ‖wave k z a x i‖ ≤ edge k z a i := by
  have h := (torusTransfer k z a i).toContinuousLinearMap.le_opNorm x
  rw [hx,mul_one] at h
  exact h

theorem wave_peak (k : ℝ) (z : Torus) (ha : a ≤ e) (hb : e ≤ b) :
    ∃ x : ℂ, ‖x‖ = 1 ∧ ∃ i, a-1 ≤ i ∧ i ≤ b ∧
      edge k z a e ≤ 2*|field k z a x i| ∧
      ∀ j, a-1 ≤ j → j ≤ b → |field k z a x j| ≤ |field k z a x i| := by
  obtain ⟨x,hx,he,_⟩ := (torusTransfer_area k z a e).singular_pair
  obtain ⟨i,hi,hm⟩ := exists_max_image (Icc (a-1) b) (fun j => |field k z a x j|)
    ⟨e,mem_Icc.mpr ⟨by omega,hb⟩⟩
  have hl (j : ℤ) (h₁ : a-1 ≤ j) (h₂ : j ≤ b) := hm j (mem_Icc.mpr ⟨h₁,h₂⟩)
  refine ⟨x,hx,i,(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,?_,hl⟩
  have hu := Complex.norm_le_abs_re_add_abs_im (wave k z a x e)
  rw [wave_im] at hu
  rw [edge,← he,two_mul]
  exact hu.trans (add_le_add (hl e (by omega) hb) (hl (e-1) (by omega) (by omega)))

theorem edge_log (hk : 0 ≤ k) (z : Torus) (a b : ℤ) :
    log (edge k z a b) = log (M k)*productDistance k z a b := by
  rw [← edge_exp hk,log_exp]

theorem field_positive (h : edge k z a e ≤ 2*|field k z a x i|) :
    0 < |field k z a x i| := by
  have hp : 0 < edge k z a e := torusTransfer_norm_pos ..
  linarith only [h,hp]

theorem near_peak (hk : 1550 ≤ K k) (hx : ‖x‖ = 1)
    (h : edge k z a e ≤ 2*|field k z a x i|) :
    productDistance k z a e ≤ productDistance k z a i + 0.1 := by
  have hp := (kick_pos hk).le
  have ht := (le_max_left _ _).trans ((fields_le k z a x i).trans (wave_norm hx k z a i))
  have hm := log_le_log (torusTransfer_norm_pos k z a e)
    (h.trans (mul_le_mul_of_nonneg_left ht (by norm_num)))
  change log (edge k z a e) ≤ log (2*edge k z a i) at hm
  have hi : 0 < edge k z a i := torusTransfer_norm_pos ..
  rw [log_mul (by norm_num) hi.ne',edge_log hp,edge_log hp] at hm
  apply le_of_mul_le_mul_left _ (log_growthBase_pos _ hp)
  linarith only [hm,log_M_gt hk,log_two_lt_d9]

theorem room {D : ℝ} (hk : 1550 ≤ K k)
    (ha : a-1 ≤ i) (hb : i ≤ b)
    (hd : productDistance k z a b ≤ D) (ht : D + 16 < productDistance k z a e)
    (hi : productDistance k z a e ≤ productDistance k z a i + 0.1) :
    a+12 ≤ i ∧ i+12 ≤ b := by
  have hp := (kick_pos hk).le
  have h₁ := productDistance_le k hp z a i
  have h₂ := productDistance_le k hp z b i
  have h₃ := productDistance_triangle k hp z a b i
  have h₄ := productDistance_nonneg k hp z a b
  have hb' : (i:ℝ) ≤ b := by exact_mod_cast hb
  rw [abs_of_nonpos (sub_nonpos.mpr hb')] at h₂
  have ha' : (a:ℝ)-1 ≤ i := by exact_mod_cast ha
  have h₅ : (a:ℝ)+12 ≤ i := by
    rcases abs_choice ((i:ℝ)-a) with he|he <;>
      rw [he] at h₁ <;> linarith only [ha',hd,ht,hi,h₁,h₄]
  have h₆ : (i:ℝ)+12 ≤ b := by linarith only [hd,ht,hi,h₂,h₃]
  exact ⟨by exact_mod_cast h₅,by exact_mod_cast h₆⟩

end StandardMapModerateThreshold.Long
