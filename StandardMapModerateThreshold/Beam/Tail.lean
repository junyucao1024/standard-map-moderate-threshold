module

public import StandardMapModerateThreshold.Beam.Local

/-!
# Control of partial replacements and the reverse solution
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z r C : ℝ} {i j n m : ℕ} {hk : 1550 ≤ K k}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Expansion (tapeC vel err vel_norm scale0)

variable {h : ℕ} {Z : ℂ}
open Expansion (prefix_same switch switch_zero splice lead start lead_step prior_step start_prior
  start_end start_sub change splice_step start_diff switch_diff Disk)

variable {C : ℕ → ℂ}

theorem error_cost (hk : 1550 ≤ K k) (x y : ℝ) (hi : i < m)
    (hf : ∀ j, i < j → C j = tapeC k x (y:ℂ) j) :
    err C (tapeC k x (y:ℂ)) m ≤ prod k x y m i * err C (tapeC k x (y:ℂ)) (i+1) := by
  have hm : i ≤ m - 1 := by omega
  induction hm using Nat.decreasingInduction with
  | self =>
    rw [prod,Rhythm.row,show m-1+1=m by omega,sub_self,pw_zero,one_mul]
  | of_succ i h ih =>
    apply (ih (by omega) (fun j hj => hf j (by omega))).trans
    have he := Expansion.advance C _ (tape_wall k x y (i+1))
    rw [hf _ (Nat.lt_succ_self _),sub_self,norm_zero,zero_mul,add_zero] at he
    rw [prod_step hk x y m i,mul_comm (wall _ _ _ _),mul_assoc]
    exact mul_le_mul_of_nonneg_left he (pw_pos _ _).le

theorem backward_size (hk : 1550 ≤ K k) (x y : ℝ)
    (h : vel C m ≠ 0) (hi : i < m) (hf : ∀ j, i < j → C j = tapeC k x (y:ℂ) j) :
    max ‖lead C (start C m) i‖ ‖lead C (start C m) (i+1)‖ ≤
      prod k x y m i * ‖vel C m‖⁻¹ := by
  have hm : i ≤ m-1 := by omega
  induction hm using Nat.decreasingInduction with
  | self =>
    have ht := start_prior h
    rw [← show m-1+1=m by omega] at ht
    rw [prior_step,show m-1+1=m by omega] at ht
    rw [prod,Rhythm.row,show m-1+1=m by omega,start_end h,ht,norm_zero,norm_inv,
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

variable (H : Entry k x y m)
include H

theorem prefix_err (hi : i < m) (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤
    M k / 20000 * radiusFactor k x y m i) :
    err (switch k x y Z (i+1)) (tapeC k x (y:ℂ)) m ≤
      prod k x y m i * (38*M k * (slope k x y m i)^2 * ‖Z-(y:ℂ)‖) := by
  apply (error_cost (C := switch k x y Z (i+1)) H.hi x y hi (fun j hj => ite_eq_right (Nat.not_lt.mpr hj))).trans
  apply mul_le_mul_of_nonneg_left _ (pw_pos _ _).le
  obtain ⟨h₁,h₂⟩ := prefix_same (tapeC k x Z) (tapeC k x (y:ℂ)) (le_refl (i+1))
  rw [switch,err,h₁,h₂]
  have he := (local_bound H hi hZ).trans (mul_le_mul_of_nonneg_right (cost_max H.hi _ _ hi) (price_nn H i Z))
  unfold price at he
  exact he.trans_eq (by ring)

theorem prefix_small (hi : i < m) (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤
    M k / 20000 * radiusFactor k x y m i) :
    err (switch k x y Z (i+1)) (tapeC k x (y:ℂ)) m ≤ 0.76 * scale0 k x y m := by
  apply (prefix_err H hi hZ).trans
  rw [slope]
  have hp := sizeP H.hi
  calc
    _ = 38 * M k * scale0 k x y m * (prod k x y m i * (amp k x y m i)^2) *
        (scale0 k x y m * ‖Z-(y:ℂ)‖) := by ring
    _ ≤ 38 * M k * scale0 k x y m * (prod k x y m i * (amp k x y m i)^2) *
        (M k / 20000 * radiusFactor k x y m i) :=
      mul_le_mul_of_nonneg_left hZ (by have := Entry_base H; have : 0 < prod k x y m i := pw_pos _ _; positivity)
    _ = 38*M k*scale0 k x y m*(M k/20000)*(17.7/M k)^2 := by
      rw [← weighted_amp x y m i]; ring
    _ ≤ _ := by
      rw [show 38*M k*scale0 k x y m*(M k/20000)*(17.7/M k)^2 = 11905.02/20000 * scale0 k x y m by
        field_simp; ring]
      linarith only [Entry_base H]

theorem prefix_lower (hi : i < m) (hj : j ≤ i+1)
    (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ M k / 20000 * radiusFactor k x y m i) :
    0.24 * scale0 k x y m ≤ ‖vel (switch k x y Z j) m‖ := by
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
    (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ M k / 20000 * radiusFactor k x y m i) :
    vel (switch k x y Z j) m ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (by norm_num) (Entry_base H)) (prefix_lower H hi hj hZ))

def zone (k x y : ℝ) (m i : ℕ) := M k / 20000 * radiusFactor k x y m i / scale0 k x y m

theorem zone_pos (i : ℕ) : 0 < zone k x y m i :=
  div_pos (mul_pos (div_pos (sizeP H.hi) (by norm_num)) (pw_pos _ _)) (Entry_base H)

theorem in_zone (hZ : ‖Z-(y:ℂ)‖ ≤ zone k x y m i) :
    scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ M k / 20000 * radiusFactor k x y m i :=
  (le_div_iff₀' (Entry_base H)).mp hZ

theorem switch_size (hi : i < m) (hj : j ≤ i+1) (hZ : ‖Z-(y:ℂ)‖ ≤ zone k x y m i) :
    ‖lead (switch k x y Z j) (start (switch k x y Z j) m) i‖ ≤
      prod k x y m i / (0.24 * scale0 k x y m) := by
  have hl := in_zone H hZ
  have hf (n : ℕ) (hn : i < n) : switch k x y Z j n = tapeC k x (y:ℂ) n :=
    ite_eq_right (by omega : ¬ n < j)
  apply (le_max_left _ _).trans ((backward_size H.hi x y (prefix_ne H hi hj hl) hi hf).trans _)
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (pw_pos _ _).le (mul_pos (by norm_num) (Entry_base H))
    (prefix_lower H hi hj hl)

theorem change_size (hi : i < m) (hZ : ‖Z-(y:ℂ)‖ ≤ zone k x y m i) :
    ‖change k x y m i Z‖ ≤ 0.132 * M k * (prod k x y m i / scale0 k x y m)^2 := by
  have hz := in_zone H hZ
  have hm := sizeP H.hi
  have hs := Entry_base H
  have he := local_coeff H hi hz
  have hu := switch_size H hi (le_refl _) hZ
  have hv := switch_size H hi (Nat.le_succ _) hZ
  rw [change,start_sub (prefix_ne H hi le_rfl hz) (prefix_ne H hi (Nat.le_succ _) hz)
    hi (fun j hj => splice_step _ _ hj),norm_mul,norm_mul]
  have hh : ‖switch k x y Z i i - switch k x y Z (i+1) i‖ ≤ 0.00756*M k := by
    rw [switch,switch,splice,splice,ite_eq_right (lt_irrefl i),ite_eq_left (Nat.lt_succ_self _),
      norm_sub_rev]
    exact he
  apply (mul_le_mul (mul_le_mul hh hu (norm_nonneg _) (by positivity)) hv (norm_nonneg _)
    (by have : 0 < prod k x y m i := pw_pos _ _; positivity)).trans
  generalize prod k x y m i = p
  field_simp
  linarith only [sq_nonneg p]

theorem change_disk (hi : i < m) :
    Disk (change k x y m i) y (zone k x y m i) (0.132*M k*(prod k x y m i / scale0 k x y m)^2) := by
  refine ⟨zone_pos H i,by have := sizeP H.hi; positivity,?_,fun _ => change_size H hi⟩
  intro z hz
  have hd (j : ℕ) (hj : j ≤ i+1) :
      DifferentiableAt ℂ (fun z => start (switch k x y z j) m) z :=
    start_diff (C := fun z => switch k x y z j) (switch_diff k x y j) (prefix_ne H hi hj (in_zone H hz))
  exact (hd _ le_rfl).sub (hd _ (Nat.le_succ _))

end StandardMapModerateThreshold.Beam

/-!
## Summable tails for a fixed polynomial degree
-/

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y t C R : ℝ} {i j m : ℕ} {hk : 1550 ≤ K k}
variable {S : Set ℝ}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Steer (base_rule)
open Expansion (scale0)

variable {h : ℕ}
open Expansion (change trunc trunc_degree total_change)

variable {S p A w q : ℝ}

private theorem powers (hA : 1554 ≤ A) (hS : 0 < S) (hw : 0 < w) (hs : S*w ≤ 0.035)
    (hq : q = 20000*S*w/A) : 0 < q ∧ q ≤ 0.451 ∧ q^100 * A^2 ≤ 0.451^98 * 700^2 := by
  have hp : 0 < A := by linarith only [hA]
  have hq' : 0 < q := hq.symm ▸ div_pos (by positivity) hp
  have hr : q * A ≤ 700 := by
    rw [hq,div_mul_cancel₀ _ hp.ne']
    linarith only [hs]
  have ht : q ≤ 0.451 := le_of_mul_le_mul_right
    (hr.trans (by linarith only [hA] : 700 ≤ 0.451*A)) hp
  refine ⟨hq',ht,?_⟩
  rw [show q^100 = q^98*q^2 by ring,mul_assoc,← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ hq'.le ht _) (pow_le_pow_left₀ (by positivity) hr _)
    (by positivity) (by norm_num)

private theorem prefactor (hA : 1554 ≤ A) (hS : 0 < S) (hw : 0 < w) (hs : S*w ≤ 0.035)
    (hq : q = 20000*S*w/A) :
    0.132*A/S^2*q^102 ≤ 1e-20*w^2/A^3 * (1-0.451) := by
  have h := (powers hA hS hw hs hq).2.2
  have hp : 0 < A := by linarith only [hA]
  have he : 0.132*A/S^2*q^102 =
      (0.132*20000^2*(q^100*A^2))*w^2/A^3 := by
    rw [show q^102 = q^100*q^2 by ring]
    conv_lhs => rhs; rhs; rw [hq]
    field_simp
  rw [he]
  calc
    _ ≤ (0.132*20000^2*(0.451^98*700^2))*w^2/A^3 := by gcongr
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [mul_right_comm (1e-20:ℝ)]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

private theorem weighted_power (hr : 1 ≤ R) (he : p^2 ≤ R^101)
    (hA : 1554 ≤ A) (hS : 0 < S) (hw : 0 < w) (hs : S*w ≤ 0.035)
    (hq : q = 20000*S*w/A) :
    0.132*A*(p/S)^2*(q/R)^102/(1-q/R) ≤ 1e-20*w^2/A^3*R⁻¹ := by
  have h := powers hA hS hw hs hq
  have hn : 0 < R := lt_of_lt_of_le (by norm_num) hr
  have hq' := h.1
  have hl := (div_le_self hq'.le hr).trans h.2.1
  have hA' := (by linarith only [hA] : 0 < A)
  rw [div_pow,div_pow]
  calc
    _ ≤ 0.132*A*(R^101/S^2)*(q^102/R^102)/(1-0.451) := by
      apply div_le_div₀ (by positivity) _ (by norm_num) (by linarith only [hl])
      gcongr
    _ = (0.132*A/S^2*q^102) / (1-0.451) * R⁻¹ := by
      rw [div_eq_mul_inv _ (1-(0.451:ℝ)),div_eq_mul_inv _ (1-(0.451:ℝ))]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by norm_num : (0:ℝ)<1-0.451)).mpr (prefactor hA hS hw hs hq)) (by positivity)

open Finset

theorem stretch (hk : 1550 ≤ K k) (x y : ℝ) (hi : i < m) :
    (prod k x y m i)^2 ≤ (radiusFactor k x y m i)^101 := by
  rw [prod,pw_sq,radiusFactor,← pw_nat]
  apply (base_rule hk).mono
  push_cast
  linarith only [row_nn hk x y hi]

theorem stretch_down (hk : 1550 ≤ K k) (x y : ℝ) (m i : ℕ) :
    (radiusFactor k x y m i)⁻¹ ≤ 0.937 * (radiusFactor k x y m (i+1))⁻¹ := by
  have hu := decay_power (base_rule hk)
  rw [radiusFactor,radiusFactor,← pw_neg,← pw_neg]
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (pw_pos _ _).le)
  rw [← pw_add,Rhythm.row,Rhythm.row,acc_succ _ (i+1)]
  exact (base_rule hk).mono (by linarith only [gain hk x y (i+1)])

theorem stretch_total (hk : 1550 ≤ K k) (x y : ℝ) (m : ℕ) :
    (∑ i ∈ range m, (radiusFactor k x y m i)⁻¹) ≤ 16 := by
  have h₁ (i : ℕ) : 0 < (radiusFactor k x y m i)⁻¹ := inv_pos.mpr (pw_pos _ _)
  have h₂ (j : ℕ) : (∑ i ∈ range (j+1), (radiusFactor k x y m i)⁻¹) ≤
      16 * (radiusFactor k x y m j)⁻¹ := by
    induction j with
    | zero =>
      rw [sum_range_succ,sum_range_zero,zero_add]
      linarith only [h₁ 0]
    | succ j ih =>
      rw [sum_range_succ _ (j+1)]
      linarith only [ih,stretch_down hk x y m j,h₁ (j+1)]
  cases m with
  | zero => norm_num
  | succ m =>
    apply (h₂ m).trans
    rw [radiusFactor,Rhythm.row,sub_self,mul_zero,pw_zero,inv_one,mul_one]

theorem row_tail (H : Entry k x y m) (hi : i < m) (hw : 0 < w)
    (hs : scale0 k x y m*w ≤ 0.035) (ht : |t-y| ≤ w) :
    |(trunc (change k x y m i) y 102).eval t - (change k x y m i (t:ℂ)).re| ≤
      1e-20*w^2/(M k)^3 * (radiusFactor k x y m i)⁻¹ := by
  let q := 20000*scale0 k x y m*w/(M k)
  have hr := radius_ge H.hi x y hi
  have hq := powers (size_min H.hi) (Entry_base H) hw hs (show q = _ by rfl)
  have h₁ : q / radiusFactor k x y m i < 1 :=
    ((div_le_self hq.1.le hr).trans hq.2.1).trans_lt (by norm_num)
  have h₂ : |t-y| ≤ q / radiusFactor k x y m i * zone k x y m i := by
    apply ht.trans
    have hp := sizeP H.hi
    have hv := Entry_base H
    have hn : 0 < radiusFactor k x y m i := pw_pos _ _
    apply le_of_eq
    unfold zone q
    field_simp
  exact ((change_disk H hi).tail h₁ h₂ 102).trans
    (weighted_power hr (stretch H.hi x y hi) (size_min H.hi) (Entry_base H) hw hs rfl)

open Polynomial
open Expansion (root)
def firstPoly (k x y : ℝ) (m : ℕ) : ℝ[X] :=
  Polynomial.C (root k x y m) + ∑ i ∈ range m, trunc (change k x y m i) y 102

theorem first_degree (k x y : ℝ) (m : ℕ) :
    (firstPoly k x y m).natDegree ≤ 101 := by
  apply natDegree_add_le_of_degree_le
  · simp
  exact natDegree_sum_le_of_forall_le _ _ (fun _ _ => trunc_degree _ _ 102)

theorem first_error {w : ℝ} (H : Entry k x y m) (hw : 0 < w)
    (hs : scale0 k x y m * w ≤ 0.035) (ht : |t-y| ≤ w) :
    |(firstPoly k x y m).eval t - root k x t m| ≤ 16e-20*w^2/(M k)^3 := by
  have hp := sizeP H.hi
  have he := stretch_total H.hi x y m
  rw [firstPoly,eval_add,eval_C,eval_finsetSum,add_comm,add_sub_assoc,
    ← neg_sub (root k x t m),← total_change,← sub_eq_add_neg,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i hi => row_tail H (mem_range.mp hi) hw hs ht)).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
  rw [div_mul_eq_mul_div,mul_right_comm (1e-20:ℝ)]
  gcongr
  norm_num

end StandardMapModerateThreshold.Beam
