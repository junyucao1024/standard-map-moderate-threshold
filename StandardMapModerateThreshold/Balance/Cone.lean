module

public import StandardMapModerateThreshold.High.Weights
public import StandardMapModerateThreshold.Motion.Fundamental
public import StandardMapModerateThreshold.Sharp.Mean

/-!
# A short failed test must lose at least one clipped row
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Balance

open Real MeasureTheory Set Filter Long OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x : ℝ} {w y z f : ℤ → ℝ}
variable {i j n : ℕ} {a b r : ℤ}

open Motion

variable {U : Torus}

private structure Cone (r e : ℝ) : Prop where
  ok : ∀ x : ℝ, 0 ≤ x → 2^((if 0.35 < r then 4 else if 0.25 < r then 3 else 2) : ℕ) ≤ x →
    ∀ y : ℝ, 0 ≤ y → x^2 ≤ y^2 + 2 → 2 ≤ y ∧ x ≤ (1+e*7.3485)*(y-1)
  large : ((if 0.35 < r then 4 else if 0.25 < r then 3 else 2 : ℕ) : ℝ) * 0.693148 ≤ r*7.3485
  pos : 0 ≤ r
  fee : 0 ≤ e

private theorem rates {r e c : ℝ} {n : ℕ}
    (hz : n = if 0.35 < r then 4 else if 0.25 < r then 3 else 2)
    (hr : 0 ≤ r) (he : 0 ≤ e) (hl : n*0.693148 ≤ r*7.3485)
    (h₀ : 2 ≤ c) (h₁ : c^2 + 2 ≤ (2^n:ℝ)^2)
    (ha : 1 ≤ c*(e*7.3485)-e*7.3485)
    (hb : 2 ≤ 2*c*(c*(e*7.3485)-e*7.3485-1)) : Cone r e := by
  subst n
  refine ⟨?_,hl,hr,he⟩
  intro x _ hx y hy h
  have hz := (h₁.trans (pow_le_pow_left₀ (by positivity) hx 2)).trans h
  have hc := le_of_sq_le_sq (by linarith only [hz] : c^2 ≤ y^2) hy
  refine ⟨h₀.trans hc,?_⟩
  have ht : (1+e*7.3485)*(y-1) ≥ 0 :=
    mul_nonneg (by positivity) (by linarith only [h₀,hc])
  apply le_of_sq_le_sq _ ht
  let z := e*7.3485*(c-1)-1
  have hs : z ≤ (1+e*7.3485)*(y-1)-y := by
    unfold z
    linarith only [mul_le_mul_of_nonneg_left hc he]
  have hd : 2 ≤ 2*y*((1+e*7.3485)*(y-1)-y) :=
    le_trans (by unfold z; linarith only [hb] : 2 ≤ 2*c*z)
      (mul_le_mul (by linarith only [hc] : 2*c ≤ 2*y) hs
        (by unfold z; linarith only [ha]) (by positivity))
  linarith only [sq_nonneg ((1+e*7.3485)*(y-1)-y),h,hd]

private theorem cone_row {r e : ℝ} {i : ℤ} (hk : 1550 ≤ K k) (hc : Cone r e)
    (hs : r ≤ rowNorm k U i) :
    2 ≤ |v k U i| ∧ rowNorm k U i - e ≤ log (|v k U i|-1) / log (M k) := by
  have hl := Sharp.log_lower hk
  have hp : 0 < log (M k) := by linarith only [hl]
  have ht := zero_lt_one.trans_le (transferStep_area (v k U i)).singular_pair.choose_spec.2.2.2.2
  rw [rowNorm_eq] at hs ⊢
  let n : ℕ := if 0.35 < r then 4 else if 0.25 < r then 3 else 2
  have hu : 2^n ≤ ‖transferStep (v k U i)‖ := by
    rw [← log_le_log_iff (by positivity) ht,log_pow]
    refine (mul_le_mul_of_nonneg_left (by linarith only [log_two_lt_d9] :
      log 2 ≤ 0.693148) (Nat.cast_nonneg n)).trans ?_
    exact hc.large.trans ((mul_le_mul_of_nonneg_left hl.le hc.pos).trans ((le_div_iff₀ hp).mp hs))
  have hv := transferStep_frobenius (v k U i)
  obtain ⟨ha,hb⟩ := hc.ok _ ht.le hu _ (abs_nonneg (v k U i)) (by
    rw [sq_abs]
    exact (pow_le_pow_left₀ ht.le hv 2).trans_eq (Real.sq_sqrt (by positivity)))
  refine ⟨ha,?_⟩
  have hx : 0 < |v k U i|-1 := by linarith only [ha]
  have hh := log_le_sub_one_of_pos (div_pos ht hx)
  rw [log_div ht.ne' hx.ne'] at hh
  have he := (div_le_iff₀ hx).mpr hb
  rw [sub_le_iff_le_add,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [hh,he,mul_le_mul_of_nonneg_left hl.le hc.fee]

private theorem cone_transfer {r e : ℝ} (hk : 1550 ≤ K k) (hc : Cone r e) (n : ℕ)
    (hs : ∀ i, a ≤ i → i < a+n → r ≤ rowNorm k U i) :
    ‖Det.second (torusSegmentTransfer k U a n)‖ ≤ ‖Det.first (torusSegmentTransfer k U a n)‖ ∧
    0 < ‖Det.first (torusSegmentTransfer k U a n)‖ ∧
    seg (fun i => rowNorm k U i - e) a (a+n) ≤
      log ‖Det.first (torusSegmentTransfer k U a n)‖ / log (M k) := by
  induction n with
  | zero =>
    change ‖Complex.I‖ ≤ ‖(1 : ℂ)‖ ∧ 0 < ‖(1 : ℂ)‖ ∧ _ ≤ log ‖(1 : ℂ)‖ / _
    simp [seg_empty]
  | succ n ih =>
    obtain ⟨hd,hp,hb⟩ := ih fun i hi hi' => hs i hi (by omega)
    obtain ⟨hu,ht⟩ := cone_row hk hc (hs (a+n) (by omega) (by omega))
    have he : torusSegmentCoefficient k U a (n+1) = v k U (a+n) := by
      rw [torusSegmentCoefficient,Nat.cast_succ,← add_assoc,add_sub_cancel_right]; rfl
    have h₁ : (|v k U (a+n)|-1) * ‖Det.first (torusSegmentTransfer k U a n)‖ ≤
        ‖Det.first (torusSegmentTransfer k U a (n+1))‖ := by
      rw [torusSegmentTransfer,torusSegmentTransfer,Det.first_step,he]
      apply le_trans _ (norm_sub_norm_le ..)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,sub_mul,one_mul]
      exact sub_le_sub_left hd _
    have hx : 1 ≤ |v k U (a+n)|-1 := by linarith only [hu]
    have hi := (le_mul_of_one_le_left hp.le hx).trans h₁
    refine ⟨hi,hp.trans_le hi,?_⟩
    have hh := log_le_log (mul_pos (zero_lt_one.trans_le hx) hp) h₁
    rw [log_mul (zero_lt_one.trans_le hx).ne' hp.ne'] at hh
    rw [Nat.cast_succ,← add_assoc,seg_succ _ (by omega),add_comm]
    apply (add_le_add ht hb).trans
    rw [← add_div]
    exact div_le_div_of_nonneg_right hh (log_growthBase_pos k (kick_pos hk).le).le

private theorem cone_sum {r e : ℝ} (hk : 1550 ≤ K k) (hc : Cone r e) (hab : a ≤ b)
    (hs : ∀ i, a ≤ i → i < b → r ≤ rowNorm k U i) :
    seg (steps (productDistance k U)) a b - e*((b:ℝ)-a) ≤ productDistance k U a b := by
  let n := (b-a).toNat
  have he : b = a+n := by unfold n; omega
  have h := cone_transfer (a:=a) (U:=U) hk hc n (by simpa only [← he] using hs)
  have ht := h.2.2.trans (div_le_div_of_nonneg_right
    (log_le_log h.2.1 (first_norm _)) (log_growthBase_pos k (kick_pos hk).le).le)
  rw [seg_sub,seg_const _ (by omega : a ≤ a+n),mul_comm _ (e:ℝ)] at ht
  rw [he,productDistance_forward]
  exact ht

private theorem drop_of_cone {r e : ℝ} (hk : 1550 ≤ K k) (hab : a+2 ≤ b)
    (hw : Budget (productDistance k U) w 0.756)
    (h : productDistance k U a b < 0.746*seg w a b)
    (hc : Cone r e) (he : 0.756-r ≤ (0.254*0.756-e)*((b:ℝ)-a)) :
    seg (steps (productDistance k U)) a b + (0.756-r) ≤ seg w a b := by
  by_contra! ht
  have hs : ∀ i, a ≤ i → i < b → r ≤ rowNorm k U i := by
    intro i hi hi'
    have h₁ := seg_point (f:=fun j => w j-steps (productDistance k U) j)
      (fun j => sub_nonneg.mpr (hw.step j)) hi hi'
    rw [seg_sub] at h₁
    change _ ≤ steps (productDistance k U) i
    linarith only [h₁,ht,hw.floor i]
  linarith only [cone_sum hk hc (by omega) hs,hw.lower (by omega : a ≤ b),h,ht,he]

def reduction (n : ℕ) : ℝ := if n ≤ 2 then 0.36 else if n ≤ 4 then 0.472 else 0.532

theorem forced (hk : 1550 ≤ K k) (hab : a+2 ≤ b)
    (hw : Budget (productDistance k U) w 0.756)
    (h : productDistance k U a b < 0.746*seg w a b) :
    seg (steps (productDistance k U)) a b + reduction (b-a).toNat ≤ seg w a b := by
  unfold reduction
  split_ifs
  · have hc : Cone 0.396 0.011 := by apply rates (n:=4) (c:=15) <;> norm_num
    convert drop_of_cone hk hab hw h hc (by
      linarith only [show (a:ℝ)+2 ≤ b by exact_mod_cast hab]) using 2
    norm_num
  · have hc : Cone 0.284 0.028 := by apply rates (n:=3) (c:=7) <;> norm_num
    convert drop_of_cone hk hab hw h hc (by
      linarith only [show (a:ℝ)+3 ≤ b by exact_mod_cast (show a+3 ≤ b by omega)]) using 2
    norm_num
  have hc : Cone 0.224 0.067 := by apply rates (n:=2) (c:=3.7) <;> norm_num
  convert drop_of_cone hk hab hw h hc (by
    linarith only [show (a:ℝ)+5 ≤ b by exact_mod_cast (show a+5 ≤ b by omega)]) using 2
  norm_num

end StandardMapModerateThreshold.Balance
