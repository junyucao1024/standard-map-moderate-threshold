module

public import StandardMapModerateThreshold.Expansion.Boundary
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville

/-!
# Real polynomial approximations from disk estimates
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {x y z b : ℝ} {i n : ℕ}

open Polynomial Metric Finset

variable {F : ℂ → ℂ} {R q : ℝ}

def series (F : ℂ → ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  (n.factorial:ℂ)⁻¹ * iteratedDeriv n F (x:ℂ)

def trunc (F : ℂ → ℂ) (x : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ i ∈ range n, C (series F x i).re * (X - C x)^i

theorem trunc_degree (F : ℂ → ℂ) (x : ℝ) (n : ℕ) :
    (trunc F x n).natDegree ≤ n-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  exact Nat.le_sub_one_of_lt (mem_range.mp hi)

theorem trunc_eval (F : ℂ → ℂ) (x y : ℝ) (n : ℕ) :
    (trunc F x n).eval y = (∑ i ∈ range n, series F x i * ((y:ℂ) - (x:ℂ))^i).re := by
  rw [trunc,eval_finsetSum,Complex.re_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [← Complex.ofReal_sub,← Complex.ofReal_pow]
  simp only [eval_mul,eval_C,eval_pow,eval_sub,eval_X,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]

structure Disk (F : ℂ → ℂ) (x R b : ℝ) : Prop where
  rad : 0 < R
  nn : 0 ≤ b
  diff : ∀ z, ‖z-(x:ℂ)‖ ≤ R → DifferentiableAt ℂ F z
  size : ∀ z, ‖z-(x:ℂ)‖ ≤ R → ‖F z‖ ≤ b

variable (D : Disk F x R b)
include D

theorem Disk.dc : DiffContOnCl ℂ F (ball (x:ℂ) R) :=
  DifferentiableOn.diffContOnCl_ball (U := closedBall (x:ℂ) R)
    (fun z hz => (D.diff z (mem_closedBall_iff_norm.mp hz)).differentiableWithinAt) Subset.rfl

theorem Disk.coeff (n : ℕ) : ‖series F x n‖ ≤ b / R^n := by
  have ht := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n D.rad D.dc
    (fun z hz => D.size z (mem_sphere_iff_norm.mp hz).le)
  rw [series,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity),
    ← mul_div_assoc]
  exact ht

theorem Disk.tail (hq : q < 1) (hy : |y - x| ≤ q*R) (n : ℕ) :
    |(trunc F x n).eval y - (F (y:ℂ)).re| ≤ b*q^n/(1-q) := by
  have hh : ‖(y:ℂ) - (x:ℂ)‖ ≤ q*R := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]; exact hy
  have hz : (y:ℂ) ∈ ball (x:ℂ) R := mem_ball_iff_norm.mpr (hh.trans_lt
    (mul_lt_of_lt_one_left D.rad hq))
  have hs : HasSum (fun i => series F x i * ((y:ℂ) - (x:ℂ))^i) (F (y:ℂ)) := by
    convert Complex.hasSum_taylorSeries_on_ball D.dc.differentiableOn hz using 1
    ext1 i
    rw [series,smul_eq_mul,smul_eq_mul,mul_assoc,mul_comm (iteratedDeriv _ _ _)]
  rw [trunc_eval,← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (norm_sub_le_of_geometric_bound_of_hasSum hq ?_ hs n)
  intro i
  rw [norm_mul,norm_pow]
  apply (mul_le_mul (D.coeff i) (pow_le_pow_left₀ (norm_nonneg _) hh i) (by positivity)
    (div_nonneg D.nn (pow_nonneg D.rad.le _))).trans
  have := D.rad
  rw [mul_pow,mul_comm (q^i),← mul_assoc,div_mul_cancel₀ _ (by positivity)]

end StandardMapModerateThreshold.Expansion

/-!
## Holomorphy and size of a single change in the initial slope
-/

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z u v : ℝ} {i j m n h : ℕ}
variable {C : ℂ → ℕ → ℂ} {Z : ℂ}

theorem seq_diff (hd : ∀ i, Differentiable ℂ (fun z => C z i)) (u v : ℂ) (n : ℕ) :
    Differentiable ℂ (fun z => (seqC (C z) u v n).1) ∧
    Differentiable ℂ (fun z => (seqC (C z) u v n).2) := by
  induction n with
  | zero => exact ⟨differentiable_const u,differentiable_const v⟩
  | succ n ih => exact ⟨((hd n).mul ih.1).sub ih.2,ih.1⟩

theorem switch_diff (k x y : ℝ) (n i : ℕ) :
    Differentiable ℂ (fun z => switch k x y z n i) := by
  by_cases h : i < n
  · simpa only [switch,splice,ite_eq_left h] using! tapeC_diff k x i
  simp only [switch,splice,ite_eq_right h]
  exact differentiable_const _

theorem start_diff (hd : ∀ i, Differentiable ℂ (fun z => C z i)) (h : vel (C Z) m ≠ 0) :
    DifferentiableAt ℂ (fun z => start (C z) m) Z :=
  ((seq_diff hd 0 1 m).1.neg Z).div ((seq_diff hd 1 0 m).1 Z) h

def change (k x y : ℝ) (m i : ℕ) (Z : ℂ) :=
  start (switch k x y Z (i+1)) m - start (switch k x y Z i) m

def zone (k x y : ℝ) (m i : ℕ) := M k / 14000 * radiusFactor k x y m i / scale0 k x y m

theorem splice_step (C D : ℕ → ℂ) (hne : j ≠ i) :
    splice C D (i+1) j = splice C D i j := by
  simp only [splice,show j < i+1 ↔ j < i by omega]

variable (H : Entry k x y m)
include H

theorem zone_pos (i : ℕ) : 0 < zone k x y m i :=
  div_pos (mul_pos (div_pos (sizeP H.hi) (by norm_num)) (pw_pos _ _)) (Entry_base H)

theorem in_zone (hZ : ‖Z-(y:ℂ)‖ ≤ zone k x y m i) :
    scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ M k / 14000 * radiusFactor k x y m i :=
  (le_div_iff₀' (Entry_base H)).mp hZ

theorem switch_size (hi : i < m) (hj : j ≤ i+1) (hZ : ‖Z-(y:ℂ)‖ ≤ zone k x y m i) :
    ‖lead (switch k x y Z j) (start (switch k x y Z j) m) i‖ ≤
      prod k x y m i / (0.78 * scale0 k x y m) := by
  have hl := in_zone H hZ
  have hf (n : ℕ) (hn : i < n) : switch k x y Z j n = tapeC k x (y:ℂ) n :=
    ite_eq_right (by omega : ¬ n < j)
  apply (le_max_left _ _).trans ((backward_size H.hi x y (prefix_ne H hi hj hl) hi hf).trans _)
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (pw_pos _ _).le (mul_pos (by norm_num) (Entry_base H))
    (prefix_lower H hi hj hl)

theorem change_size (hi : i < m) (hZ : ‖Z-(y:ℂ)‖ ≤ zone k x y m i) :
    ‖change k x y m i Z‖ ≤ 0.014 * M k * (prod k x y m i / scale0 k x y m)^2 := by
  have hz := in_zone H hZ
  have hm := sizeP H.hi
  have hs := Entry_base H
  have he := local_coeff H hi hz
  have hu := switch_size H hi (le_refl _) hZ
  have hv := switch_size H hi (Nat.le_succ _) hZ
  rw [change,start_sub (prefix_ne H hi le_rfl hz) (prefix_ne H hi (Nat.le_succ _) hz)
    hi (fun j hj => splice_step _ _ hj),norm_mul,norm_mul]
  have hh : ‖switch k x y Z i i - switch k x y Z (i+1) i‖ ≤ 0.008*M k := by
    rw [switch,switch,splice,splice,ite_eq_right (lt_irrefl i),ite_eq_left (Nat.lt_succ_self _),
      norm_sub_rev]
    exact he
  apply (mul_le_mul (mul_le_mul hh hu (norm_nonneg _) (by positivity)) hv (norm_nonneg _)
    (by have : 0 < prod k x y m i := pw_pos _ _; positivity)).trans
  generalize prod k x y m i = p
  field_simp
  linarith only [sq_nonneg p]

theorem change_disk (hi : i < m) :
    Disk (change k x y m i) y (zone k x y m i) (0.014*M k*(prod k x y m i / scale0 k x y m)^2) := by
  refine ⟨zone_pos H i,by have := sizeP H.hi; positivity,?_,fun _ => change_size H hi⟩
  intro z hz
  have hd (j : ℕ) (hj : j ≤ i+1) :
      DifferentiableAt ℂ (fun z => start (switch k x y z j) m) z :=
    start_diff (C := fun z => switch k x y z j) (switch_diff k x y j) (prefix_ne H hi hj (in_zone H hz))
  exact (hd _ le_rfl).sub (hd _ (Nat.le_succ _))

end StandardMapModerateThreshold.Expansion

/-!
## Dimension-free tail bound for a varying prefix
-/

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y t : ℝ} {i j m h : ℕ} {hk : 10000 ≤ K k}
variable {P R S A w q : ℝ}

private theorem powers (hA : 10000 ≤ A) (hS : 0 < S) (hw : 0 < w) (hs : S*w ≤ 0.023)
    (hq : q = 14000*S*w/A) : 0 < q ∧ q ≤ 0.033 ∧ q^16 * A^2 ≤ 0.033^14 * 322^2 := by
  have hp : 0 < A := by linarith only [hA]
  have hq' : 0 < q := hq.symm ▸ div_pos (by positivity) hp
  have hr : q * A ≤ 322 := by
    rw [hq,div_mul_cancel₀ _ hp.ne']
    linarith only [hs]
  have ht : q ≤ 0.033 := le_of_mul_le_mul_right
    (hr.trans (by linarith only [hA] : 322 ≤ 0.033*A)) hp
  refine ⟨hq',ht,?_⟩
  rw [show q^16 = q^14*q^2 by ring,mul_assoc,← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ hq'.le ht _) (pow_le_pow_left₀ (by positivity) hr _)
    (by positivity) (by norm_num)

private theorem prefactor (hA : 10000 ≤ A) (hS : 0 < S) (hw : 0 < w) (hs : S*w ≤ 0.023)
    (hq : q = 14000*S*w/A) :
    0.014*A/S^2*q^18 ≤ 0.000001*w^2/A^3 * (1-0.033) := by
  have h := (powers hA hS hw hs hq).2.2
  have hp : 0 < A := by linarith only [hA]
  have he : 0.014*A/S^2*q^18 =
      (0.014*14000^2*(q^16*A^2))*w^2/A^3 := by
    rw [show q^18 = q^16*q^2 by ring]
    conv_lhs => rhs; rhs; rw [hq]
    field_simp
  rw [he]
  calc
    _ ≤ (0.014*14000^2*(0.033^14*322^2))*w^2/A^3 := by gcongr
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [mul_right_comm (0.000001:ℝ)]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

private theorem weighted_power (hr : 1 ≤ R) (he : P^2 ≤ R^17)
    (hA : 10000 ≤ A) (hS : 0 < S) (hw : 0 < w) (hs : S*w ≤ 0.023)
    (hq : q = 14000*S*w/A) :
    0.014*A*(P/S)^2*(q/R)^18/(1-q/R) ≤ 0.000001*w^2/A^3*R⁻¹ := by
  have h := powers hA hS hw hs hq
  have hn : 0 < R := lt_of_lt_of_le (by norm_num) hr
  have hq' := h.1
  have hl := (div_le_self hq'.le hr).trans h.2.1
  have hA' := (by linarith only [hA] : 0 < A)
  rw [div_pow,div_pow]
  calc
    _ ≤ 0.014*A*(R^17/S^2)*(q^18/R^18)/(1-0.033) := by
      apply div_le_div₀ (by positivity) _ (by norm_num) (by linarith only [hl])
      gcongr
    _ = (0.014*A/S^2*q^18) / (1-0.033) * R⁻¹ := by
      rw [div_eq_mul_inv _ (1-(0.033:ℝ)),div_eq_mul_inv _ (1-(0.033:ℝ))]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by norm_num : (0:ℝ)<1-0.033)).mpr (prefactor hA hS hw hs hq)) (by positivity)

open Finset

theorem stretch (hk : 10000 ≤ K k) (x y : ℝ) (hi : i < m) :
    (prod k x y m i)^2 ≤ (radiusFactor k x y m i)^17 := by
  rw [prod,pw_sq,radiusFactor,← pw_nat]
  apply (regime hk).mono
  push_cast
  linarith only [row_nn hk x y hi]

theorem stretch_down (hk : 10000 ≤ K k) (x y : ℝ) (m i : ℕ) :
    (radiusFactor k x y m i)⁻¹ ≤ 0.404 * (radiusFactor k x y m (i+1))⁻¹ := by
  have hu := (regime hk).pow_cert (x := -0.099) (y := 0.404) 99 1000 101 250
    (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)
  rw [radiusFactor,radiusFactor,← pw_neg,← pw_neg]
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (pw_pos _ _).le)
  rw [← pw_add,Match.row,Match.row,acc_succ _ (i+1)]
  exact (regime hk).mono (by linarith only [gain hk x y (i+1)])

theorem stretch_total (hk : 10000 ≤ K k) (x y : ℝ) (m : ℕ) :
    (∑ i ∈ range m, (radiusFactor k x y m i)⁻¹) ≤ 1.7 := by
  have h₁ (i : ℕ) : 0 < (radiusFactor k x y m i)⁻¹ := inv_pos.mpr (pw_pos _ _)
  have h₂ (j : ℕ) : (∑ i ∈ range (j+1), (radiusFactor k x y m i)⁻¹) ≤
      1.7 * (radiusFactor k x y m j)⁻¹ := by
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
    rw [radiusFactor,Match.row,sub_self,mul_zero,pw_zero,inv_one,mul_one]

theorem row_tail (H : Entry k x y m) (hi : i < m) (hw : 0 < w)
    (hs : scale0 k x y m*w ≤ 0.023) (ht : |t-y| ≤ w) :
    |(trunc (change k x y m i) y 18).eval t - (change k x y m i (t:ℂ)).re| ≤
      0.000001*w^2/(M k)^3 * (radiusFactor k x y m i)⁻¹ := by
  let q := 14000*scale0 k x y m*w/(M k)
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
  exact ((change_disk H hi).tail h₁ h₂ 18).trans
    (weighted_power hr (stretch H.hi x y hi) (size_min H.hi) (Entry_base H) hw hs rfl)

end StandardMapModerateThreshold.Expansion

/-!
## A degree bound independent of the length of the two orbits
-/

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y t r : ℝ} {i j m : ℕ}

open Polynomial Finset

theorem splice_same (C D : ℕ → ℂ) (r : ℂ) (hi : i ≤ m) :
    lead (splice C D m) r i = lead C r i ∧ prior (splice C D m) r i = prior C r i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    rw [lead_step,prior_step,h₁,h₂,splice,ite_eq_left (show i < m from hi),lead_step,prior_step]
    exact ⟨rfl,rfl⟩

theorem splice_start (C D : ℕ → ℂ) (m : ℕ) : start (splice C D m) m = start C m := by
  rw [start,start,(splice_same _ _ _ le_rfl).1,(prefix_same _ _ le_rfl).1]

def root (k x y : ℝ) (m : ℕ) := (start (tapeC k x (y:ℂ)) m).re

theorem total_change (k x y t : ℝ) (m : ℕ) :
    (∑ i ∈ range m, (change k x y m i (t:ℂ)).re) = root k x t m - root k x y m := by
  rw [← Complex.re_sum,show (∑ i ∈ range m, change k x y m i (t:ℂ)) =
    start (switch k x y (t:ℂ) m) m - start (switch k x y (t:ℂ) 0) m from
    sum_range_sub (fun j => start (switch k x y (t:ℂ) j) m) m,
    switch_zero,switch,splice_start,Complex.sub_re]
  rfl

def firstPoly (k x y : ℝ) (m : ℕ) : ℝ[X] :=
  C (root k x y m) + ∑ i ∈ range m, trunc (change k x y m i) y 18

theorem first_degree (k x y : ℝ) (m : ℕ) :
    (firstPoly k x y m).natDegree ≤ 17 := by
  apply natDegree_add_le_of_degree_le
  · simp
  exact natDegree_sum_le_of_forall_le _ _ (fun _ _ => trunc_degree _ _ 18)

theorem first_error {w : ℝ} (H : Entry k x y m) (hw : 0 < w)
    (hs : scale0 k x y m * w ≤ 0.023) (ht : |t-y| ≤ w) :
    |(firstPoly k x y m).eval t - root k x t m| ≤ 0.000002*w^2/(M k)^3 := by
  have hp := sizeP H.hi
  have he := stretch_total H.hi x y m
  rw [firstPoly,eval_add,eval_C,eval_finsetSum,add_comm,add_sub_assoc,
    ← neg_sub (root k x t m),← total_change,← sub_eq_add_neg,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i hi => row_tail H (mem_range.mp hi) hw hs ht)).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
  rw [div_mul_eq_mul_div,mul_right_comm (0.000001:ℝ)]
  gcongr
  norm_num

end StandardMapModerateThreshold.Expansion
