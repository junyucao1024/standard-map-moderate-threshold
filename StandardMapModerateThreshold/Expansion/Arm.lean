module

public import StandardMapModerateThreshold.Expansion.Approximation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# A Chebyshev recurrence for uniform approximation on a real interval
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {s t b r : ℝ} {d : ℕ → ℝ} {i j m n h l : ℕ}

open Polynomial Polynomial.Chebyshev Finset

variable {A q : ℝ} {f : ℕ → ℝ}

def cheb (i : ℕ) := T ℝ i
def neighbor : ℕ → ℕ | 0 => 1 | i+1 => i

def shield (A : ℝ) (i : ℕ) := A^i + A⁻¹^i

theorem cheb_degree (i : ℕ) : (cheb i).natDegree = i := by
  rw [cheb,natDegree_T,Int.natAbs_natCast]

theorem cheb_small (i : ℕ) (ht : |t| ≤ 1) : |(cheb i).eval t| ≤ 1 := by
  have h := abs_le.mp ht
  rw [cheb,← cos_arccos h.1 h.2,T_real_cos]
  exact abs_cos_le_one _

theorem cheb_succ (i : ℕ) (t : ℝ) :
    (cheb i).eval t + (cheb (i+2)).eval t = 2*t*(cheb (i+1)).eval t := by
  simp only [cheb,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,T_add_two,eval_sub,eval_mul,
    eval_X,eval_ofNat,add_sub_cancel]

theorem shield_nn (h : 0 < A) (i : ℕ) : 0 ≤ shield A i := by unfold shield; positivity

theorem shield_succ (h : 0 < A) (i : ℕ) :
    shield A i + shield A (i+2) = (A + A⁻¹) * shield A (i+1) := by
  unfold shield
  rw [pow_succ,pow_succ,pow_succ,pow_succ]
  field_simp
  ring

def part (f : ℕ → ℝ) (q t : ℝ) (j n : ℕ) :=
  ∑ l ∈ range n, f (j+l)*(q*t)^l

theorem part_succ (f : ℕ → ℝ) (q t : ℝ) (j n : ℕ) :
    part f q t j (n+1) = f j + q*t * part f q t (j+1) n := by
  rw [part,part,sum_range_succ',pow_zero,mul_one,Nat.add_zero,add_comm,Finset.mul_sum]
  congr 1
  refine sum_congr rfl ?_
  intro l _
  rw [← Nat.add_assoc,show j+l+1=j+1+l by omega,pow_succ]
  ring

theorem part_le (hb : 0 ≤ b) (hf : ∀ i, |f i| ≤ b)
    (hq : q ∈ Set.Ico 0 1) (ht : |t| ≤ 1) (j n : ℕ) : |part f q t j n| ≤ b/(1-q) := by
  have hp : 0 < 1-q := sub_pos.mpr hq.2
  induction n generalizing j with
  | zero =>
    simp only [part,Finset.range_zero,sum_empty,abs_zero]
    positivity
  | succ n ih =>
    rw [part_succ]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hq.1]
    have hv := mul_le_mul (mul_le_mul_of_nonneg_left ht hq.1) (ih (j+1)) (abs_nonneg _)
      (mul_nonneg hq.1 zero_le_one)
    apply (add_le_add (hf j) hv).trans
    field_simp
    linarith only

theorem split_size {p r s d g e : ℝ} (hq : 0 ≤ q)
    (h1 : |p-s| ≤ d) (h2 : |r-g| ≤ e) :
    |q/2*(p+r) - q/2*(s+g)| ≤ q/2 * (d+e) := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ q/2),add_sub_add_comm]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) (by positivity)

theorem neighbor_eval (i : ℕ) (t : ℝ) :
    (cheb (neighbor i)).eval t + (cheb (i+1)).eval t = 2*t*(cheb i).eval t := by
  cases i with
  | zero => simp [neighbor,cheb,two_mul]
  | succ i => exact cheb_succ i t

theorem neighbor_shield (h : 0 < A) (i : ℕ) :
    shield A (neighbor i) + shield A (i+1) = (A + A⁻¹) * shield A i := by
  cases i with
  | zero => simp [neighbor,shield]; ring
  | succ i => exact shield_succ h i

theorem common_bound (ha : 1 ≤ A) (ht : q*(A+A⁻¹) ≤ 2)
    (hb : 0 ≤ b) (i n : ℕ) :
    q/2 * (b*(shield A (neighbor i)/A^n) + b*(shield A (i+1)/A^n)) ≤ b*(shield A i/A^n) := by
  have hp := zero_lt_one.trans_le ha
  rw [← mul_add,← add_div,neighbor_shield hp]
  have he := mul_le_mul_of_nonneg_right ht
    (mul_nonneg hb (div_nonneg (shield_nn hp i) (pow_nonneg hp.le n)))
  rw [mul_div_assoc]
  linarith only [he]

theorem finite_approx (ha : 1 ≤ A) (hq : q ∈ Set.Ico 0 1) (ht : q*(A+A⁻¹) ≤ 2)
    (hb : 0 ≤ b) (hf : ∀ i, |f i| ≤ b) (n j m i : ℕ) :
    ∃ P : ℝ[X], P.natDegree ≤ n-1 ∧ ∀ t : ℝ, |t| ≤ 1 →
      |P.eval t - part f q t j m * (cheb i).eval t| ≤ b/(1-q)*(shield A i/A^n) := by
  have hp := zero_lt_one.trans_le ha
  have hb' := div_nonneg hb (sub_pos.mpr hq.2).le
  induction m generalizing i j with
  | zero =>
    refine ⟨0,by simp,fun t _ => ?_⟩
    simp only [eval_zero,part,Finset.range_zero,sum_empty,zero_mul,sub_zero,abs_zero]
    exact mul_nonneg hb' (div_nonneg (shield_nn hp _) (pow_nonneg hp.le _))
  | succ m ih =>
    by_cases hi : n ≤ i
    · refine ⟨0,by simp,fun t h => ?_⟩
      rw [eval_zero,zero_sub,abs_neg,abs_mul]
      have hg : 1 ≤ shield A i / A^n := (one_le_div (by positivity)).mpr
        ((pow_le_pow_right₀ ha hi).trans (le_add_of_nonneg_right (by positivity)))
      exact mul_le_mul (part_le hb hf hq h j (m+1)) ((cheb_small i h).trans hg) (abs_nonneg _) hb'
    obtain ⟨P,hP,hp'⟩ := ih (j+1) (neighbor i)
    obtain ⟨Q,hQ,hq'⟩ := ih (j+1) (i+1)
    refine ⟨Polynomial.C (f j)*cheb i + Polynomial.C (q/2)*(P+Q),natDegree_add_le_of_degree_le
      ((natDegree_C_mul_le _ _).trans (by rw [cheb_degree]; omega))
      ((natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le hP hQ)),?_⟩
    intro t h
    rw [eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_add,part_succ]
    have he := (split_size hq.1 (hp' t h) (hq' t h)).trans (common_bound ha ht hb' i n)
    rw [← mul_add,neighbor_eval] at he
    convert he using 2
    ring

end StandardMapModerateThreshold.Expansion

/-!
## Cauchy estimates followed by Chebyshev approximation
-/

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {x y t b : ℝ} {i m n h : ℕ}

open Polynomial Finset

variable {F : ℂ → ℂ} {R A w : ℝ}

def Approx (n : ℕ) (f : ℝ → ℝ) (S : Set ℝ) (e : ℝ) :=
  ∃ P : ℝ[X], P.natDegree ≤ n ∧ ∀ y ∈ S, |P.eval y - f y| ≤ e

def data (F : ℂ → ℂ) (x R : ℝ) (i : ℕ) := (series F x i).re * R^i

theorem eval_part (F : ℂ → ℂ) (x t : ℝ) (hR : 0 < R) (hw : 0 < w) (n : ℕ) :
    (trunc F x n).eval t = part (data F x R) (w/R) ((t-x)/w) 0 n := by
  rw [trunc,eval_finsetSum,part]
  refine sum_congr rfl ?_
  intro i _
  rw [eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C,Nat.zero_add,data,mul_assoc,← mul_pow,
    ← mul_assoc R, mul_div_cancel₀ _ hR.ne',mul_div_cancel₀ _ hw.ne']

theorem approx_affine (P : ℝ[X]) (x w : ℝ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ P.natDegree ∧ ∀ t, Q.eval t = P.eval ((t-x)/w) := by
  refine ⟨P.comp (Polynomial.C w⁻¹ * (X-Polynomial.C x)),natDegree_comp_le.trans ?_,?_⟩
  · apply le_trans (Nat.mul_le_mul_left _ (natDegree_C_mul_le _ _))
    rw [natDegree_X_sub_C,mul_one]
  intro t
  rw [eval_comp,eval_mul,eval_C,eval_sub,eval_X,eval_C,div_eq_inv_mul]

variable (D : Disk F x R b)
include D

theorem Disk.data_le (i : ℕ) : |data F x R i| ≤ b := by
  rw [data,abs_mul,abs_of_nonneg (pow_nonneg D.rad.le _)]
  exact (le_div_iff₀ (pow_pos D.rad _)).mp ((Complex.abs_re_le_norm _).trans (D.coeff i))

theorem Disk.chebyshev (hw : 0 < w) (hr : w < R)
    (ha : 1 ≤ A) (ht : w*(A+A⁻¹) ≤ 2*R) (n : ℕ) :
    Approx (n-1) (fun t => (F (t:ℂ)).re) {t | |t-x| ≤ w}
      (b/(1-w/R) * (2.01 / A^n)) := by
  have hp := D.rad
  have hA := zero_lt_one.trans_le ha
  have hq : w/R ∈ Set.Ico (0:ℝ) 1 :=
    ⟨(div_pos hw hp).le,(div_lt_one hp).mpr hr⟩
  have h' : w/R * (A+A⁻¹) ≤ 2 := by rwa [div_mul_eq_mul_div,div_le_iff₀ hp]
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 0.01 / A^n by positivity) hq.2
  obtain ⟨P,hP,hv⟩ := finite_approx ha hq h' D.nn D.data_le n 0 m 0
  obtain ⟨Q,hQ,he⟩ := approx_affine P x w
  refine ⟨Q,hQ.trans hP,?_⟩
  intro t h
  have hu : |(t-x)/w| ≤ 1 := by
    rw [abs_div,abs_of_pos hw,div_le_one hw]
    exact h
  have hs := hv _ hu
  simp only [cheb,Nat.cast_zero,Chebyshev.T_zero,eval_one,mul_one,shield,pow_zero,one_add_one_eq_two] at hs
  rw [← eval_part F x t hp hw,← he] at hs
  have hl := D.tail hq.2 (show |t-x| ≤ w/R * R by rwa [div_mul_cancel₀ _ hp.ne']) m
  apply (abs_sub_le _ ((trunc F x m).eval t) _).trans
  apply (add_le_add hs hl).trans
  rw [mul_div_right_comm b,← mul_add]
  exact mul_le_mul_of_nonneg_left (by rw [show (2.01:ℝ) = 2 + 0.01 by norm_num,add_div]; exact add_le_add_right hm.le _) (div_nonneg D.nn (sub_pos.mpr hq.2).le)

end StandardMapModerateThreshold.Expansion

/-!
## The last two speeds on disks centered at the selected point
-/

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y t a b r : ℝ} {i m h : ℕ}
variable {Z : ℂ}

def rapid (k x y : ℝ) (m : ℕ) := scale0 k x y (m+1)

variable (H : Entry k x y m)
include H

theorem rapid_pos : 0 < rapid k x y m := by
  have h : M k * scale0 k x y m ≤ 2.25 * rapid k x y m := H.fast
  linarith only [h,mul_pos (sizeP H.hi) (Entry_base H)]

theorem rapid_ratio : rapid k x y m ≤ M k * scale0 k x y m ∧
    M k * scale0 k x y m ≤ 2.25 * rapid k x y m := ⟨H.lo,H.fast⟩

theorem prior_size (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ 0.68) :
    err (tapeC k x Z) (tapeC k x (y:ℂ)) m ≤
      3072/M k * (scale0 k x y m)^2 * ‖Z-(y:ℂ)‖ := by
  have hm := sizeP H.hi
  cases m with
  | zero =>
    rw [err_zero]
    positivity
  | succ m =>
    have hi := Nat.lt_succ_self m
    have hd : 0.68 ≤ M k / 14000 * radiusFactor k x y (m+1) m := by
      apply (le_mul_of_one_le_right (by positivity : 0 ≤ M k/14000) (radius_ge H.hi x y hi)).trans'
      linarith only [size_min H.hi]
    apply (local_bound H hi (hZ.trans hd)).trans
    rw [slope,amp,Match.row,sub_self,mul_zero,pw_zero,mul_one]
    apply le_of_eq
    field_simp
    ring

theorem prior_small (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ 0.68) :
    err (tapeC k x Z) (tapeC k x (y:ℂ)) m ≤
      0.3072 * scale0 k x y m * (scale0 k x y m * ‖Z-(y:ℂ)‖) := by
  have ht : 3072 / M k ≤ 0.3072 := (div_le_iff₀ (sizeP H.hi)).mpr (by
    linarith only [size_min H.hi])
  apply (prior_size H hZ).trans
  rw [← mul_assoc,mul_assoc (0.3072:ℝ),← sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) (norm_nonneg _)

theorem prior_dist (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ r) (hr : r ≤ 0.68) :
    ‖vel (tapeC k x Z) m - vel (tapeC k x (y:ℂ)) m‖ ≤
      0.3072 * scale0 k x y m * r :=
  (le_max_left _ _).trans ((prior_small H (hZ.trans hr)).trans
    (mul_le_mul_of_nonneg_left hZ (by have := Entry_base H; positivity)))

theorem prior_upper (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ r) (hr : r ≤ 0.68) :
    ‖vel (tapeC k x Z) m‖ ≤ (1+0.3072*r) * scale0 k x y m := by
  have hm := prior_dist H hZ hr
  have ht := norm_sub_norm_le (vel (tapeC k x Z) m) (vel (tapeC k x (y:ℂ)) m)
  rw [vel_norm] at ht
  linarith only [ht,hm]

theorem prior_lower (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ r) (hr : r ≤ 0.68) :
    (1-0.3072*r) * scale0 k x y m ≤ ‖vel (tapeC k x Z) m‖ := by
  have hm := prior_dist H hZ hr
  have ht := norm_sub_norm_le (vel (tapeC k x (y:ℂ)) m) (vel (tapeC k x Z) m)
  rw [vel_norm,norm_sub_rev] at ht
  linarith only [ht,hm]

theorem prior_change (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ r) (hr : r ≤ 0.68) :
    ‖pos k x Z m - (qn k x y m:ℂ)‖ ≤
      (1+0.3072*r) * scale0 k x y m * ‖Z-(y:ℂ)‖ :=
  displacement k x m (fun _ hz => prior_upper H
    ((mul_le_mul_of_nonneg_left hz (Entry_base H).le).trans hZ) hr) le_rfl

theorem base_freq (i : ℕ) : ‖tapeC k x (y:ℂ) i‖+1 ≤ M k := by
  rw [tapeC_real,Complex.norm_real,Real.norm_eq_abs,M_eq]
  have hh : |coeff k x y i| ≤ K k + 2 :=
    v_le (kick_pos (by linarith only [H.hi])).le _ _
  linarith only [hh]

theorem end_change (hZ : scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ r) (hr : r ≤ 0.68)
    (hb : ∀ t : ℝ, |t| ≤ 6.284*((1+0.3072*r)*r) → cosh t ≤ b) :
    ‖vel (tapeC k x Z) (m+1) - vel (tapeC k x (y:ℂ)) (m+1)‖ ≤
      (6.284*b*(1+0.3072*r)^2+0.3072) * M k * (scale0 k x y m)^2 * ‖Z-(y:ℂ)‖ := by
  have hm := sizeP H.hi
  have hs := Entry_base H
  have hv := prior_upper H hZ hr
  have hd := prior_change H hZ hr
  have hr' := le_trans (mul_nonneg hs.le (norm_nonneg _)) hZ
  have hu : 0 ≤ 1+0.3072*r := by positivity
  have h₁ : ‖pos k x Z m - (qn k x y m:ℂ)‖ ≤ (1+0.3072*r)*r := hd.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hZ hu)
  have hh : 0 ≤ b := (cosh_pos 0).le.trans (hb 0 (by rw [abs_zero]; positivity))
  have ht : ‖tapeC k x Z m - tapeC k x (y:ℂ) m‖ ≤ M k*b*6.284*
      ((1+0.3072*r) * scale0 k x y m * ‖Z-(y:ℂ)‖) := by
    rw [tapeC,tapeC,(tracks_real k x m y).1]
    exact (freq_change H.hi hb h₁).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  apply (le_max_left _ _).trans ((advance (tapeC k x Z) _ (base_freq H m)).trans _)
  apply (add_le_add (mul_le_mul_of_nonneg_left (prior_small H (hZ.trans hr)) hm.le)
    (mul_le_mul ht hv (norm_nonneg _) (by positivity))).trans
  exact le_of_eq (by ring)

theorem convert_radius (hZ : rapid k x y m * ‖Z-(y:ℂ)‖ ≤ r*M k) :
    scale0 k x y m * ‖Z-(y:ℂ)‖ ≤ 2.25*r := by
  apply le_of_mul_le_mul_left _ (sizeP H.hi)
  linarith only [mul_le_mul_of_nonneg_right (rapid_ratio H).2 (norm_nonneg (Z-(y:ℂ))),hZ]

theorem end_dist (hZ : rapid k x y m * ‖Z-(y:ℂ)‖ ≤ r*M k) (hr : 2.25*r ≤ 0.68)
    (hb : ∀ t : ℝ, |t| ≤ 6.284*((1+0.3072*(2.25*r))*(2.25*r)) → cosh t ≤ b)
    (he : (6.284*b*(1+0.3072*(2.25*r))^2+0.3072)*2.25^2 ≤ a) :
    ‖vel (tapeC k x Z) (m+1) - vel (tapeC k x (y:ℂ)) (m+1)‖ ≤
      a*(rapid k x y m)^2/M k * ‖Z-(y:ℂ)‖ := by
  have h := convert_radius H hZ
  apply (end_change H h hr hb).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [le_div_iff₀ (sizeP H.hi)]
  have hm := sizeP H.hi
  have hs := Entry_base H
  have hr' := (mul_nonneg hs.le (norm_nonneg _)).trans h
  have hn : 0 ≤ b := (cosh_pos 0).le.trans (hb 0 (by rw [abs_zero]; positivity))
  have hh := pow_le_pow_left₀ (mul_nonneg hm.le hs.le) (rapid_ratio H).2 2
  calc
    _ = (6.284*b*(1+0.3072*(2.25*r))^2+0.3072)*(M k*scale0 k x y m)^2 := by ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

end StandardMapModerateThreshold.Expansion

/-!
## Velocity bounds and two zero-free terminal factors
-/

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y t a b r : ℝ} {m : ℕ}
variable {Z : ℂ}

theorem cosh_estimate (_ha : 0 ≤ a) (he : a^2/2 < 1) (hb : 1 ≤ b*(1-a^2/2))
    (t : ℝ) (ht : |t| ≤ a) : cosh t ≤ b := by
  apply (cosh_le_exp_half_sq _).trans
  apply (exp_le_exp.mpr (div_le_div_of_nonneg_right (sq_le_sq.mpr (ht.trans (le_abs_self _)))
    (by norm_num : (0:ℝ) ≤ 2))).trans
  exact (exp_bound_div_one_sub_of_interval (by positivity) he).trans
    ((div_le_iff₀ (sub_pos.mpr he)).mpr hb)

theorem cosh_large {t : ℝ} (ht : |t| ≤ 5.2) : cosh t ≤ 250 := by
  have hh : exp 5.2 ≤ 250 := by
    rw [show (5.2:ℝ) = 5+0.2 by norm_num,exp_add,show (5:ℝ) = ↑(5:ℕ)*1 by norm_num,exp_natCast_mul]
    apply (mul_le_mul (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 5)
      (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num : (0.2:ℝ) < 1))
      (exp_pos _).le (by norm_num)).trans
    norm_num
  rw [cosh_eq]
  linarith only [(exp_le_exp.mpr (le_of_abs_le ht)).trans hh,
    (exp_le_exp.mpr (neg_le_abs _ |>.trans ht)).trans hh]

variable (H : Entry k x y m)
include H

theorem fast_step (hZ : rapid k x y m * ‖Z-(y:ℂ)‖ ≤ 0.025 * M k) :
    ‖vel (tapeC k x Z) (m+1) - vel (tapeC k x (y:ℂ)) (m+1)‖ ≤
      36.8 * rapid k x y m ^ 2 / M k * ‖Z-(y:ℂ)‖ :=
  end_dist H hZ (by norm_num) (cosh_estimate (b := 1.07) (by norm_num) (by norm_num)
    (by norm_num)) (by norm_num)

theorem fast_real (hZ : rapid k x y m * ‖Z-(y:ℂ)‖ ≤ 0.01001 * M k) :
    ‖vel (tapeC k x Z) (m+1) - vel (tapeC k x (y:ℂ)) (m+1)‖ ≤
      34.2 * rapid k x y m ^ 2 / M k * ‖Z-(y:ℂ)‖ :=
  end_dist H hZ (by norm_num) (cosh_estimate (b := 1.011) (by norm_num) (by norm_num)
    (by norm_num)) (by norm_num)

theorem velocity_rel {g : ℝ} (hg : 0 ≤ g) (hZ : rapid k x y m * ‖Z-(y:ℂ)‖ ≤ r * M k)
    (he : ‖vel (tapeC k x Z) (m+1) - vel (tapeC k x (y:ℂ)) (m+1)‖ ≤
      g * rapid k x y m ^ 2 / M k * ‖Z-(y:ℂ)‖) :
    ‖vel (tapeC k x Z) (m+1) - vel (tapeC k x (y:ℂ)) (m+1)‖ ≤ g*r*rapid k x y m := by
  apply he.trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (sizeP H.hi)]
  linarith only [mul_le_mul_of_nonneg_left hZ (mul_nonneg hg (rapid_pos H).le)]

theorem poles (hZ : rapid k x y m * ‖Z-(y:ℂ)‖ ≤ 0.025 * M k) :
    0.982 * scale0 k x y m ≤ ‖vel (tapeC k x Z) m‖ ∧
    0.08 * rapid k x y m ≤ ‖vel (tapeC k x Z) (m+1)‖ := by
  have hl := prior_lower H (convert_radius H hZ) (by norm_num)
  have hf := velocity_rel H (by norm_num) hZ (fast_step H hZ)
  have ht := norm_sub_norm_le (vel (tapeC k x (y:ℂ)) (m+1)) (vel (tapeC k x Z) (m+1))
  rw [vel_norm,norm_sub_rev] at ht
  change rapid k x y m - _ ≤ _ at ht
  exact ⟨by linarith only [hl,Entry_base H],by linarith only [ht,hf]⟩

theorem no_poles (hZ : rapid k x y m * ‖Z-(y:ℂ)‖ ≤ 0.025 * M k) :
    vel (tapeC k x Z) m ≠ 0 ∧ vel (tapeC k x Z) (m+1) ≠ 0 := by
  have he := poles H hZ
  exact ⟨norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (by norm_num) (Entry_base H)) he.1),
    norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (by norm_num) (rapid_pos H)) he.2)⟩

theorem fast_wide (hZ : rapid k x y m * ‖Z-(y:ℂ)‖ ≤ 0.30 * M k) :
    ‖vel (tapeC k x Z) (m+1)‖ ≤ 3600 * rapid k x y m := by
  have hd := end_dist H hZ (by norm_num)
    (fun _ ht => cosh_large (ht.trans (by norm_num))) (by norm_num :
      (6.284*250*(1+0.3072*(2.25*(0.30:ℝ)))^2+0.3072)*2.25^2 ≤ 11990)
  have he := velocity_rel H (by norm_num) hZ hd
  have ht := norm_sub_norm_le (vel (tapeC k x Z) (m+1)) (vel (tapeC k x (y:ℂ)) (m+1))
  rw [vel_norm] at ht
  change _ - rapid k x y m ≤ _ at ht
  linarith only [ht,he,rapid_pos H]

end StandardMapModerateThreshold.Expansion

/-!
## Normalized coordinates for either orientation of the varying orbit
-/

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z t : ℝ} {m h : ℕ} {hk : 10000 ≤ K k}

def turns (k : ℝ) := Real.sqrt (M k)

theorem turns_min (hk : 10000 ≤ K k) : 100 ≤ turns k := by
  rw [turns,le_sqrt (by norm_num) (sizeP hk).le]
  linarith only [size_min hk]

theorem turns_pos (hk : 10000 ≤ K k) : 0 < turns k := lt_of_lt_of_le (by norm_num) (turns_min hk)
theorem turns_sq (hk : 10000 ≤ K k) : turns k ^ 2 = M k := sq_sqrt (sizeP hk).le

theorem turns_factor (hk : 10000 ≤ K k) : turns k ≤ 0.01 * M k := by
  have ht := mul_le_mul_of_nonneg_right (turns_min hk) (turns_pos hk).le
  linarith only [ht,turns_sq hk]

structure Arm (k B : ℝ) where
  x : ℝ
  y : ℝ
  m : ℕ
  side : ℝ
  unit : |side| = 1
  entry : Entry k x y m
  max : rapid k x y m ≤ B
  min : B ≤ turns k * rapid k x y m

namespace Arm

variable {B : ℝ} (u : Arm k B) {Z : ℂ}

def S := scale0 k u.x u.y u.m
def V := rapid k u.x u.y u.m
def ρ := u.V / B
def realArg (h : ℝ) := u.y + u.side * h/B
def arg (z : ℂ) := (u.y:ℂ) + (u.side:ℂ)*z/(B:ℂ)
def tapeAt (h : ℝ) := coeff k u.x (u.realArg h)
def tapeZ (z : ℂ) := tapeC k u.x (u.arg z)
def slopeSign := if 0 ≤ speed (coeff k u.x u.y) (u.m+1) then (1:ℝ) else -1
def orientation := u.side*u.slopeSign
def phase (h : ℝ) := u.orientation * qn k u.x (u.realArg h) (u.m+1)
def phaseZ (z : ℂ) := (u.orientation:ℂ) * pos k u.x (u.arg z) (u.m+1)
def rate (h : ℝ) := u.slopeSign * speed (u.tapeAt h) (u.m+1) / B
def rateZ (z : ℂ) := (u.slopeSign:ℂ) * vel (u.tapeZ z) (u.m+1) / (B:ℂ)

include u

theorem hi : 10000 ≤ K k := u.entry.hi
theorem sp : 0 < u.S := Entry_base u.entry
theorem vp : 0 < u.V := rapid_pos u.entry
theorem bp : 0 < B := u.vp.trans_le u.max
theorem posρ : 0 < u.ρ := div_pos u.vp u.bp
theorem maxρ : u.ρ ≤ 1 := (div_le_one u.bp).mpr u.max
theorem minρ : 1 ≤ u.ρ * turns k := by
  rw [ρ,div_mul_eq_mul_div,one_le_div u.bp,mul_comm]
  exact u.min

theorem slopeSign_abs : |u.slopeSign| = 1 := by unfold slopeSign; split <;> norm_num

theorem orient_abs : |u.orientation| = 1 := by rw [orientation,abs_mul,u.unit,u.slopeSign_abs,mul_one]
theorem orient_side : u.orientation*u.side = u.slopeSign := by
  rw [orientation,mul_right_comm,← sq,← sq_abs,u.unit,one_pow,one_mul]

@[simp] theorem real_zero : u.realArg 0 = u.y := by simp [realArg]
@[simp] theorem arg_real (t : ℝ) : u.arg (t:ℂ) = (u.realArg t:ℂ) := by simp [arg,realArg]
@[simp] theorem arg_zero : u.arg 0 = (u.y:ℂ) := by simp [arg]
@[simp] theorem phase_real (t : ℝ) : u.phaseZ (t:ℂ) = (u.phase t:ℂ) := by
  rw [phaseZ,arg_real,(tracks_real _ _ _ _).1,phase,Complex.ofReal_mul]
@[simp] theorem rate_real (t : ℝ) : u.rateZ (t:ℂ) = (u.rate t:ℂ) := by
  rw [rateZ,tapeZ,arg_real,(vel_real _ _ _ _).1,rate,tapeAt,Complex.ofReal_div,Complex.ofReal_mul]
@[simp] theorem rate_zero : u.rate 0 = u.ρ := by
  rw [rate,tapeAt,real_zero,ρ,V,rapid,scale0,slopeSign]
  split
  next h => rw [abs_of_nonneg h,one_mul]
  next h => rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]

theorem norm_arg (z : ℂ) : ‖u.arg z - (u.y:ℂ)‖ = ‖z‖ / B := by
  rw [arg,add_sub_cancel_left,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,u.unit,one_mul,abs_of_pos u.bp]

theorem convert_norm (z : ℂ) : u.V * ‖u.arg z - (u.y:ℂ)‖ = u.ρ * ‖z‖ := by
  rw [norm_arg,ρ,div_mul_eq_mul_div,mul_div_assoc]

theorem real_size (h : ℝ) : u.S * |u.realArg h-u.y| = u.S * |h| / B := by
  rw [realArg,add_sub_cancel_left,abs_div,abs_mul,u.unit,one_mul,abs_of_pos u.bp,mul_div_assoc]

end Arm

end StandardMapModerateThreshold.Expansion
