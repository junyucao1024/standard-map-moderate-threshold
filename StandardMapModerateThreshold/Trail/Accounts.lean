module

public import StandardMapModerateThreshold.Sharp.Mean
public import StandardMapModerateThreshold.Trail.Day

/-!
# Logarithmic observables at the lower endpoint of the moderate range
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Trail

open Flow hiding level
open Long Runs Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y : ℝ} {T : Set ℝ}
variable {m : ℝ}
variable {i : ℕ} {u : Torus} {d t r v : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area

def tilt₁ : ℝ := 7.3485*0.05
def tilt₂ : ℝ := 7.3485*0.09

theorem rebate11 {γ ρ δ r : ℝ} (hg : 0 < γ) (hr : 0 ≤ ρ) (hd : 0 ≤ δ)
    (hx : 11 + 2*r ≤ γ*(ρ/2)) (h₁ : 0 ≤ r)
    (h₂ : 1550 ≤ δ * (2.718^11 * ((r+1)^2))) : Discount γ ρ δ := by
  refine ⟨hg,hr,?_⟩
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  refine h₂.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (exp_le_exp.mpr hx)) hd)
  rw [exp_add,show (11:ℝ) = (11:ℕ) * (1:ℝ) by norm_num,exp_natCast_mul,two_mul,exp_add,← sq]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
    (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _) (sq_nonneg _) (by positivity)

theorem off₁ : Discount tilt₁ 60 0.0255 :=
  rebate11 (r:=0.011) (by norm_num [tilt₁]) (by norm_num) (by norm_num)
    (by norm_num [tilt₁]) (by norm_num) (by norm_num)

theorem off₂ : Discount tilt₂ 35.15 0.0152 := by
  refine rebate11 (r:=0.31) (by norm_num [tilt₂]) (by norm_num) (by norm_num)
    (by norm_num [tilt₂]) (by norm_num) ?_
  norm_num

def smallPart (k : ℝ) (u : Torus) (i : ℤ) :=
  max 0 (log (M k/6)/log (M k) - plain k u i)

theorem fit (hk : 1550 ≤ K k) {m T τ d v : ℝ} (hτ : 0 ≤ τ)
    (hm : exp (7.3485 * τ * -d) ≤ m) (hx : x ≤ log (max 1 (T/v))/log (M k)) :
    exp (7.3485*τ * (x-d)) ≤ boost m T τ v := by
  let y := log (max 1 (T/v))
  have hy : 0 ≤ y := log_nonneg (le_max_left _ _)
  have h₁ : 7.3485*τ * x ≤ y*τ := by
    have hu := hx.trans (div_le_div_of_nonneg_left hy (by norm_num : (0:ℝ) < 7.3485)
      (Sharp.log_lower hk).le)
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 7.3485*τ)).trans ?_
    change 7.3485*τ * (y/7.3485) ≤ y*τ
    exact le_of_eq (by ring)
  rw [sub_eq_add_neg,mul_add,add_comm (7.3485*τ*x),exp_add,boost,rpow_def_of_pos
    (zero_lt_one.trans_le (le_max_left _ _))]
  exact mul_le_mul hm (exp_le_exp.mpr h₁) (exp_pos _).le ((exp_pos _).le.trans hm)

theorem log_fit (hk : 1550 ≤ K k) (hi : 0 < scale k u t) :
    exp (tilt₁ * (0.87-plain k u t)) ≤ wtA (scale k u t) := by
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  have ht : 0 < log (M k) := by linarith only [Sharp.log_lower hk]
  have hv : 0 < |v k u t| := by simpa using (lt_div_iff₀ (unit_pos hk)).mp hi
  have he : (1554:ℝ)/scale k u t = M k/|v k u t| := by
    unfold scale Flow.level unit; field_simp
  rw [show 0.87-plain k u t = (1-plain k u t)-0.13 by ring]
  apply fit hk (by norm_num) discountA
  rw [he,plain,observe,ell_shift]
  conv_lhs => lhs; rw [← div_self ht.ne']
  rw [← sub_div,← log_div hm.ne' hv.ne']
  exact div_le_div_of_nonneg_right (log_le_log (div_pos hm hv) (le_max_right _ _)) ht.le

theorem small_fit (hk : 1550 ≤ K k) (hi : 0 < scale k u t) :
    exp (tilt₂ * (smallPart k u t-0.031245)) ≤ wtB (scale k u t) := by
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  have ht : 0 < log (M k) := by linarith only [Sharp.log_lower hk]
  have hv : 0 < |v k u t| := by simpa using (lt_div_iff₀ (unit_pos hk)).mp hi
  have he : (259:ℝ)/scale k u t = (M k/6)/|v k u t| := by
    unfold scale Flow.level unit; field_simp; norm_num
  apply fit hk (by norm_num) discountB
  rw [he,smallPart,plain,observe,ell_shift,← sub_div,← log_div (by positivity) hv.ne']
  exact max_le (div_nonneg (log_nonneg (le_max_left _ _)) ht.le)
    (div_le_div_of_nonneg_right (log_le_log (by positivity) (le_max_right _ _)) ht.le)

theorem log_weight (hk : 1550 ≤ K k) :
    ∀ᵐ u ∂μ₀, Weight k u wtA (fun t => tilt₁ * (0.87-plain k u t)) :=
  (Row.level_pos hk (unit_pos hk)).mono fun _ hu => ⟨hu,fun _ => log_fit hk (hu _)⟩

theorem small_weight (hk : 1550 ≤ K k) :
    ∀ᵐ u ∂μ₀, Weight k u wtB (fun t => tilt₂ * (smallPart k u t-0.031245)) :=
  (Row.level_pos hk (unit_pos hk)).mono fun _ hu => ⟨hu,fun _ => small_fit hk (hu _)⟩

end StandardMapModerateThreshold.Trail

/-!
## Two stationary interval bounds at every moderate kick
-/

namespace StandardMapModerateThreshold.Trail

open Flow hiding level
open Long Runs Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x : ℝ} {g h : ℝ → ℝ}
variable {i : ℕ} {u : Torus} {a b t v : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area

def fullError (k : ℝ) := day planA k wtA tilt₁ 0.0255
def cutError (k : ℝ) := day planB k wtB tilt₂ 0.0152

theorem full_nn (k : ℝ) (u : Torus) : 0 ≤ fullError k u :=
  day_nn _ _ _ off₁.pos off₁.nonneg _
theorem cut_nn (k : ℝ) (u : Torus) : 0 ≤ cutError k u :=
  day_nn _ _ _ off₂.pos off₂.nonneg _

theorem full_mean (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    Integrable (fullError k) μ₀ ∧ 2000^2 * (∫ u, fullError k u ∂μ₀) ≤ 192.99 := by
  have h := quote (lawA hk hu) (return_cost (lawA hk hu)) off₁.pos off₁.nonneg
  exact ⟨h.int,(mul_le_mul_of_nonneg_left h.le (by norm_num : (0:ℝ) ≤ 2000^2)).trans
    (by norm_num [daily,rate,tilt₁,coin,gapPrice])⟩
theorem cut_mean (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    Integrable (cutError k) μ₀ ∧ 2000^2 * (∫ u, cutError k u ∂μ₀) ≤ 105.1 := by
  have h := quote (lawB hk hu) (return_cost (lawB hk hu)) off₂.pos off₂.nonneg
  exact ⟨h.int,(mul_le_mul_of_nonneg_left h.le (by norm_num : (0:ℝ) ≤ 2000^2)).trans
    (by norm_num [daily,rate,tilt₂,coin,gapPrice])⟩

theorem full_bound (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    ∀ᵐ u ∂μ₀, ∀ a b : ℤ, a ≤ b →
    ((b:ℝ)-a)*0.87 - 60 - seg (observe k (fullError k) u) a b ≤ seg (plain k u) a b := by
  have hh := paid (A:=fun u t => 0.87-plain k u t) (lawA hk hu) off₁ (log_weight hk)
  filter_upwards [hh] with u h a b hab
  have he := h a b hab
  rw [seg_sub (fun _ => 0.87) (plain k u),seg_const _ hab] at he
  unfold fullError
  linarith only [he]

theorem small_bound (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    ∀ᵐ u ∂μ₀, ∀ a b : ℤ, a ≤ b →
    seg (smallPart k u) a b ≤ ((b:ℝ)-a)*0.031245 + 35.15 + seg (observe k (cutError k) u) a b := by
  have hh := paid (A:=fun u t => smallPart k u t-0.031245) (lawB hk hu) off₂ (small_weight hk)
  filter_upwards [hh] with u h a b hab
  have he := h a b hab
  rw [seg_sub (smallPart k u) (fun _ => 0.031245),seg_const _ hab] at he
  unfold cutError
  linarith only [he]

theorem b_le (hk : 1550 ≤ K k) (u : Torus) (i : ℤ) :
    rowWeight 6 k u i ≤ plain k u i + smallPart k u i + 0.001053 := by
  let x := max (M k/6) |v k u i|
  have hx : 259 ≤ x := (show 259 ≤ M k/6 by
    rw [M_eq]; linarith only [hk]).trans (le_max_left _ _)
  have ht := Sharp.log_lower hk
  have hl : 0 < log (M k) := by linarith only [ht]
  have hu : max (M k/6) (|v k u i| + 2) ≤ x+2 := by
    refine max_le ?_ (add_le_add_left (le_max_right _ _) _)
    exact (le_max_left _ _).trans (le_add_of_nonneg_right (by norm_num))
  have hv := log_le_log ((show 0 < |v k u i| + 2 by positivity).trans_le (le_max_right _ _)) hu
  apply (div_le_div_of_nonneg_right hv hl.le).trans
  have hx' : 0 < x := by linarith only [hx]
  have he := log_le_sub_one_of_pos (show 0 < (x+2)/x by positivity)
  rw [log_div (by positivity) hx'.ne'] at he
  have hf : (x+2)/x ≤ 1.00773 := (div_le_iff₀ hx').mpr (by linarith only [hx])
  have hstep : log (x+2)/log (M k) ≤ log x/log (M k) + 0.001053 := by
    rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ hl]
    linarith only [he,hf,ht]
  apply hstep.trans
  apply add_le_add_left
  rcases max_choice (M k/6) |v k u i| with h|h
  · rw [show x = _ from h]
    exact sub_le_iff_le_add'.mp (le_max_right 0 _)
  rw [show x = _ from h,plain,observe,ell_shift]
  exact le_add_of_nonneg_right (le_max_left _ _)

theorem cut_bound (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    ∀ᵐ u ∂μ₀, ∀ a b : ℤ, a ≤ b →
    seg (rowWeight 6 k u) a b - seg (plain k u) a b ≤
      ((b:ℝ)-a)*0.032298 + 35.15 + seg (observe k (cutError k) u) a b := by
  filter_upwards [small_bound hk hu] with u h a b hab
  have hb := seg_le (a:=a) (b:=b) (g:=fun i => plain k u i+smallPart k u i+0.001053)
    (fun i _ _ => b_le hk u i)
  rw [seg_add,seg_add,seg_const _ hab] at hb
  linarith only [hb,h a b hab]

end StandardMapModerateThreshold.Trail
