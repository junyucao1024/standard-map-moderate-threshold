module

public import StandardMapModerateThreshold.Lens.Deviation

/-!
# Persistence of the record and its level under changes of the initial point
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Lens

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Glide Slope
open scoped Topology ENNReal

variable {k x y z t u a L : ℝ} {i j : ℕ} {hk : 1550 ≤ K k}

open Steer (base_rule)
open Decay (speed label slice)
open Zoom (speedAt speedAt_pos qn coeff coeff_eq)
open Zoom (size)

theorem weak (h : (tr hk x t).Record 0.515 j) : (tr hk x t).Record 0.511 j := by
  intro i hi
  have he := h i hi
  unfold Track.discount at he ⊢
  linarith only [he,(tr hk x t).B_mono hi]

theorem speed_change (h : (tr hk x t).Record 0.511 j) (hs : size k x t y j ≤ 0.0222) :
    |speed (coeff k x y) j-speed (coeff k x t) j| ≤
      46*size k x t y j*speedAt k x t j := by
  have he := (deviates h le_rfl hs).V
  rw [env_last,one_pow,mul_one,mul_comm (speedAt _ _ _ _),← mul_assoc] at he
  exact he

private theorem perturb {X Y R : ℝ} (h : |X - Y| ≤ R) : |X| ≤ |Y|+R := by
  linarith only [abs_sub_abs_le_abs_sub X Y,h]

theorem speed_change_up (h : (tr hk x t).Record 0.511 j) (hi : i ≤ j)
    (hs : size k x t y j ≤ 0.0222) :
    speedAt k x y i ≤ speedAt k x t i +
      46*(speedAt k x t j*size k x t y j)*envelope k x t j i^2 := by
  have hd := deviates h hi hs
  exact max_le ((perturb hd.V).trans (add_le_add_left (le_max_left _ _) _))
    ((perturb hd.W).trans (add_le_add_left (le_max_right _ _) _))

theorem speed_last (h : (tr hk x t).Record 0.511 j) (hj : 0 < j)
    (hs : size k x t y j ≤ 0.00036) :
    0.983*speedAt k x t j ≤ |speed (coeff k x y) j| ∧
    speedAt k x y j ≤ 1.017*speedAt k x t j := by
  have hs' := hs.trans (by norm_num : (0.00036:ℝ) ≤ 0.0222)
  have hh := speed_change_up h le_rfl hs'
  rw [env_last,one_pow,mul_one] at hh
  have he := abs_sub_abs_le_abs_sub (speed (coeff k x t) j) (speed (coeff k x y) j)
  rw [speed_record h hj,abs_sub_comm] at he
  have ht := speedAt_pos k x t j
  have hm := mul_le_mul_of_nonneg_right hs ht.le
  constructor <;> linarith only [he,hh,hm,ht,speed_change h hs']

theorem wall_change (h : (tr hk x t).Record 0.511 j) (hi : i < j)
    (hs : size k x t y j ≤ 0.00036) :
    wall k x y i ≤ 1.0009*wall k x t i := by
  have hl := (improved_both h hi (hs.trans (by norm_num)) (deviates h hi.le
    (hs.trans (by norm_num)))).1
  have ht : |qn k x y i-qn k x t i| ≤ 0.0000235 := by
    linarith only [hl,mul_le_mul hs (env_small hk x t hi) (env_pos _ _ _ _ _).le (by norm_num)]
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  have hc : |coeff k x y i - coeff k x t i| ≤ 6.284*M k*0.0000235 := by
    rw [coeff_eq,coeff_eq]
    exact (second hk _ _).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  apply max_le
  · linarith only [wall_base k x t i,hm]
  have hh : |coeff k x t i| + 2 ≤ wall k x t i := le_max_right _ _
  linarith only [hh,perturb hc,wall_base k x t i,hm]

theorem expense (h : (tr hk x t).Record 0.511 j) (hi : i < j)
    (hs : size k x t y j ≤ 0.00036) :
    weight k x y i ≤ weight k x t i + 0.00013 := by
  rw [← (base_rule hk).iff,pw_add,wall_eq hk,wall_eq hk]
  have ht : 1.0009 ≤ pw (base k) 0.00013 := by
    unfold pw
    linarith only [add_one_le_exp (base k*0.00013),(base_rule hk).log]
  rw [mul_comm]
  exact (wall_change h hi hs).trans (mul_le_mul_of_nonneg_right ht (wall_pos _ _ _ _).le)

theorem expense_gap (h : (tr hk x t).Record 0.511 j) (hi : i ≤ j)
    (hs : size k x t y j ≤ 0.00036) :
    (tr hk x y).B j - (tr hk x y).B i ≤
      1.0002*((tr hk x t).B j - (tr hk x t).B i) := by
  suffices aux : ∀ m, i ≤ m → m ≤ j → acc (weight k x y) m - acc (weight k x y) i ≤
      1.0002*(acc (weight k x t) m-acc (weight k x t) i) from aux j hi le_rfl
  intro m hm
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    intro h'
    rw [acc_succ,acc_succ]
    linarith only [expense h (show m < j from h') hs,gain hk x t m,
      ih (Nat.le_of_lt h')]

private theorem ratio_small (h : Base L) {a u v e : ℝ} (ha : a ≤ -0.756)
    (hu : u ≤ v*pw L (0.515*a)) (hv : 0 ≤ v) (he : 0 ≤ e) (he' : e ≤ 0.00036) :
    u + 46*(v*e)*pw L (0.511*a)^2 ≤ 1.0011*v*pw L (0.515*a) := by
  have hp := (h.mono (by linarith only [ha] : 0.507*a ≤ -0.373)).trans (step_power h)
  have ht := mul_le_mul hp he' he (by norm_num)
  rw [pw_sq,show 2*(0.511*a) = 0.507*a+0.515*a by ring,pw_add]
  have hh := mul_nonneg hv (pw_pos L (0.515*a)).le
  linarith only [hu,hh,mul_le_mul_of_nonneg_left ht hh]

theorem initial_control {Z : ℝ}
    (h : ∀ m < j, (tr hk x t).f m ≤ Z + 0.515*((tr hk x t).B m-(tr hk x t).B j))
    (hi : i < j) : Control k x t (pw (base k) Z) j i := by
  intro m hm
  rw [← tr_speed hk,envelope,← pw_add,(base_rule hk).iff]
  change (tr hk x t).f m ≤ Z + 0.511*((tr hk x t).B m-(tr hk x t).B j)
  linarith only [h m (lt_of_le_of_lt hm hi),(tr hk x t).B_mono (hm.trans hi.le)]

theorem earlier {Z : ℝ}
    (h : ∀ m < j, (tr hk x t).f m ≤ Z + 0.515*((tr hk x t).B m-(tr hk x t).B j))
    (hz : Z ≤ (tr hk x t).f j) (hi : i < j)
    (hs : size k x t y j ≤ 0.00036) :
    (tr hk x y).f i ≤ Z + 0.00015 +
      0.515*((tr hk x t).B i-(tr hk x t).B j) := by
  let a := (tr hk x t).B i-(tr hk x t).B j
  have ha : a ≤ -0.756 := by
    unfold a
    linarith only [(tr hk x t).lo i,(tr hk x t).B_mono (show i+1 ≤ j from hi)]
  have hr : speedAt k x t i ≤ pw (base k) Z*pw (base k) (0.515*a) := by
    rw [← tr_speed hk,← pw_add,(base_rule hk).iff]
    exact h i hi
  have ht : 1.0011 ≤ pw (base k) 0.00015 := by
    unfold pw
    linarith only [add_one_le_exp (base k*0.00015),(base_rule hk).log]
  have hh : pw (base k) Z*|y-t| ≤ 0.00036 := by
    apply le_trans _ hs
    unfold size
    rw [← tr_speed hk]
    exact mul_le_mul_of_nonneg_right ((base_rule hk).mono hz) (abs_nonneg _)
  have hu := pw_pos (base k) Z
  have hd := controlled hk hu (initial_control h hi) hi.le (hh.trans (by norm_num))
  have he : speedAt k x y i ≤ speedAt k x t i +
      46*(pw (base k) Z*(pw (base k) Z*|y-t|))*envelope k x t j i^2 :=
    max_le ((perturb hd.V).trans (add_le_add_left (le_max_left _ _) _))
      ((perturb hd.W).trans (add_le_add_left (le_max_right _ _) _))
  rw [← (base_rule hk).iff,pw_add,pw_add,tr_speed]
  apply he.trans
  apply (ratio_small (base_rule hk) ha hr hu.le (by positivity) hh).trans
  rw [mul_comm (pw (base k) Z)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hu.le) (pw_pos _ _).le

theorem height_change (h : (tr hk x t).Record 0.511 j) (hj : 0 < j)
    (hs : size k x t y j ≤ 0.00036) :
    (tr hk x t).f j ≤ (tr hk x y).f j + 0.0025 ∧
      (tr hk x y).f j ≤ (tr hk x t).f j + 0.0025 := by
  have he : 1.018 ≤ pw (base k) 0.0025 := by
    unfold pw
    linarith only [add_one_le_exp (base k*0.0025),(base_rule hk).log]
  obtain ⟨hl,hu⟩ := speed_last h hj hs
  have ht : |speed (coeff k x y) j| ≤ speedAt k x y j := le_max_left _ _
  have hn := speedAt_pos k x t j
  have hm := speedAt_pos k x y j
  constructor <;> rw [← (base_rule hk).iff,pw_add,tr_speed,tr_speed]
  · linarith only [ht,hl,hn,mul_le_mul_of_nonneg_left he hm.le]
  linarith only [hu,hn,mul_le_mul_of_nonneg_left he hn.le]

theorem stable (h : Seed hk (slice t x) i j) (hs : size k x t y j ≤ 0.00036) :
    Selected hk (slice y x) i j := by
  have hh : (tr hk x t).Record 0.515 j := h.record
  obtain ⟨hl,hu⟩ := height_change (weak hh) h.positive hs
  have hr : (tr hk x t).f j ∈ Icc (label i) (label i+1) := h.range
  let z := 0.485*((tr hk x t).f j - label i)
  have hz : 0 ≤ z := mul_nonneg (by norm_num) (sub_nonneg.mpr hr.1)
  have g (m : ℕ) (hm : m < j) :
      (tr hk x t).f m ≤ (tr hk x t).f j-z + 0.515*((tr hk x t).B m-(tr hk x t).B j) := by
    have he : z ≤ (tr hk x t).discount 0.515 j - (tr hk x t).discount 0.515 m := h.earned _ hm
    unfold Track.discount at he
    linarith only [he]
  have he (m : ℕ) (hm : m < j) : z ≤
        (tr hk x y).discount 0.511 j - (tr hk x y).discount 0.511 m := by
    unfold Track.discount
    have ht := expense_gap (weak hh) hm.le hs
    linarith only [ht,hl,earlier g (sub_le_self _ hz) hm hs,(tr hk x t).lo m,
      (tr hk x t).B_mono (show m+1 ≤ j from hm)]
  refine ⟨?_,?_⟩
  · intro m hm
    rcases hm.eq_or_lt with rfl|hm
    · exact le_rfl
    exact sub_nonneg.mp (hz.trans (he _ hm))
  have hp : (tr hk x t).f j - label i ≤ (tr hk x y).portion j := by
    refine le_min (by linarith only [hr.2]) (le_max_of_le_right ?_)
    have hd : Decay.ceiling ((tr hk x y).discount 0.511) (j-1) ≤
        (tr hk x y).discount 0.511 j - 0.485*((tr hk x t).f j - label i) := by
      refine Decay.ceiling_le_iff.mpr fun m hm => ?_
      have hm' : m < j := by have := h.positive; omega
      have hu := he m hm'
      exact le_sub_comm.mp hu
    rw [Track.lift]
    linarith only [hd]
  change (tr hk x y).f j ∈ Icc _ (label i+(tr hk x y).portion j+0.0025)
  constructor <;> linarith only [hl,hu,hr.1,hp]

end StandardMapModerateThreshold.Lens

/-!
## The part of a level claimed by a record controls earlier tangents
-/

namespace StandardMapModerateThreshold.Lens

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Glide Slope
open scoped Topology ENNReal

variable {k x z t L : ℝ} {i j n : ℕ} {hk : 1550 ≤ K k}

open Steer (base_rule)
open Zoom (speedAt)

def factor (L p : ℝ) := pw L (-(0.485*p))

private theorem tangent_exp {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    2.718*(1-c)*(x+c) ≤ exp x := by
  have he : 2.718 ≤ exp 1 := by linarith only [exp_one_gt_d9]
  calc
    _ ≤ exp 1*exp (-c)*exp (x+c-1) := by
      refine mul_le_mul (mul_le_mul he ?_ (sub_nonneg.mpr hc') (exp_pos _).le)
        ?_ (add_nonneg hx hc) (by positivity)
      · linarith only [add_one_le_exp (-c)]
      linarith only [add_one_le_exp (x+c-1)]
    _ = exp x := by rw [← exp_add,← exp_add]; congr 1; ring

theorem factor_bounds (h : Base L) {p q : ℝ} (hp : 0 ≤ p)
    (hq : q ≤ max 0.05 (p+0.006)) (hq' : 0 ≤ q) :
    factor L p ≤ 1 ∧ factor L p*q ≤ 0.108 ∧ factor L p^2*q ≤ 0.054 := by
  have hd : factor L p ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos h.pos.le (by linarith only [hp]))
  have hl : 0 < factor L p := pw_pos _ _
  have hd' := pow_le_one₀ hl.le hd (n := 2)
  refine ⟨hd,?_⟩
  rcases le_max_iff.mp hq with ht|ht
  · constructor
    · linarith only [ht,mul_le_of_le_one_left hq' hd]
    linarith only [ht,mul_le_of_le_one_left hq' hd']
  have hg : 3.563*p ≤ L*(0.485*p) := by
    linarith only [mul_le_mul_of_nonneg_right h.log.le hp,hp]
  rw [factor,pw_neg,inv_mul_le_iff₀ (pw_pos _ _),inv_pow,
    inv_mul_le_iff₀ (by exact pow_pos (pw_pos _ _) _ : 0 < (pw L (0.485*p))^2),pw_sq,pw,pw]
  have h₁ := (tangent_exp (mul_nonneg (by norm_num : (0:ℝ) ≤ 3.563) hp)
    (by norm_num : (0:ℝ) ≤ 0.021378) (by norm_num)).trans (exp_le_exp.mpr hg)
  have h₂ := (tangent_exp (mul_nonneg (by norm_num : (0:ℝ) ≤ 7.126) hp)
    (by norm_num : (0:ℝ) ≤ 0.042756) (by norm_num)).trans
    (exp_le_exp.mpr (by linarith only [hg] : 7.126*p ≤ L*(2*(0.485*p))))
  constructor <;> linarith only [hp,ht,h₁,h₂]

def weightAt (hk : 1550 ≤ K k) (x t : ℝ) (j : ℕ) :=
  factor (base k) ((tr hk x t).portion j)

theorem weightAt_pos (hk : 1550 ≤ K k) (x t : ℝ) (j : ℕ) :
    0 < weightAt hk x t j := pw_pos _ _

theorem quota_bounds (hk : 1550 ≤ K k) (x t : ℝ) (j : ℕ) :
    weightAt hk x t j ≤ 1 ∧
      weightAt hk x t j*(tr hk x t).quota j ≤ 0.108 ∧
      weightAt hk x t j^2*(tr hk x t).quota j ≤ 0.054 :=
  factor_bounds (base_rule hk) ((tr hk x t).portion_nn j) (min_le_right _ _)
    ((by norm_num : (0:ℝ) ≤ 0.05).trans ((tr hk x t).le_quota j))

theorem portion_le_lift {z : Slope.Track} (h : z.Record 0.511 j) (hi : i < j) :
    0.485*z.portion j ≤ z.discount 0.511 j - z.discount 0.511 i := by
  have hh : Decay.ceiling (z.discount 0.511) (j-1) ≤ z.discount 0.511 j :=
    Decay.ceiling_le_iff.mpr fun i hi => h _ (by omega)
  have hn : 0 ≤ z.lift j := sub_nonneg.mpr hh
  have ht : z.portion j ≤ z.lift j * (200/97) := by
    rw [Track.portion,max_eq_right (mul_nonneg hn (by norm_num))]
    exact min_le_right _ _
  unfold Track.lift at ht
  linarith only [ht,Decay.le_ceiling (z.discount 0.511) (show i ≤ j-1 by omega)]

theorem weighted_control (h : (tr hk x t).Record 0.511 j) (hi : i < j) :
    Control k x t (speedAt k x t j * weightAt hk x t j) j i := by
  intro m hm
  rw [← tr_speed hk,← tr_speed hk,envelope,weightAt,factor,← pw_add,← pw_add,(base_rule hk).iff]
  have hh := portion_le_lift h (lt_of_le_of_lt hm hi)
  unfold Track.discount at hh
  change _ ≤ _ + 0.511*((tr hk x t).B m-(tr hk x t).B j)
  linarith only [hh]

end StandardMapModerateThreshold.Lens

/-!
## The final row for a widened chart
-/

namespace StandardMapModerateThreshold.Lens

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Glide Slope
open scoped Topology ENNReal

variable {k x t r : ℝ} {i j : ℕ} {hk : 1550 ≤ K k}

open Decay (speed speed_succ old)
open Zoom (speedAt speedAt_pos coeff)

variable {A : ℝ}

private theorem cap_last {s W U c : ℝ} (hw : 259 ≤ W)
    (hc : |c|+1 ≤ W) (hu : 0 ≤ U) (hs : |s| ≤ U)
    (hc' : |c| * |s| ≤ 0.276*W*U) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ |s| ≤ q*U ∧
      (|c|+1)*46 + 37.704*(q+0.064)^2*W ≤ 57.56*W := by
  have hp : 0 < W := by linarith only [hw]
  rcases le_or_gt |c| (0.315*W) with ht|ht
  · refine ⟨1,zero_le_one,le_rfl,by simpa using hs,?_⟩
    linarith only [ht,hw]
  have aux {d r : ℝ} (hd : d*W < |c|) (hd' : 0 < d) (hr : (0.276:ℝ) ≤ d*r) :
      |s| ≤ r*U := by
    apply le_of_mul_le_mul_left _ (mul_pos hd' hp)
    linarith only [hc',mul_le_mul_of_nonneg_right hd.le (abs_nonneg s),
      mul_le_mul_of_nonneg_right hr (mul_nonneg hp.le hu)]
  rcases le_or_gt |c| (0.49*W) with he|he
  · refine ⟨0.877,by norm_num,by norm_num,aux ht (by norm_num) (by norm_num),?_⟩
    linarith only [he,hw]
  rcases le_or_gt |c| (0.75*W) with h|h
  · refine ⟨0.564,by norm_num,by norm_num,aux he (by norm_num) (by norm_num),?_⟩
    linarith only [h,hw]
  refine ⟨0.368,by norm_num,by norm_num,aux h (by norm_num) (by norm_num),?_⟩
  linarith only [hc,hw]

def rate (A T : ℝ) := if 0.25*T ≤ A then (54:ℝ) else 84

theorem rate_pos (A T : ℝ) : 0 < rate A T := by unfold rate; split <;> norm_num

theorem last_control (hk : 1550 ≤ K k) (ha : 0 < A) (h : Control k x t A j i)
    (hi : i < j) (hr : (tr hk x t).Record 0.511 j) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧
      |speed (coeff k x t) i| ≤ q*(A*envelope k x t j i) ∧
      (|coeff k x t i|+1)*46 + 37.704*(q+0.064)^2*wall k x t i ≤ 1.066*rate A (speedAt k x t j)*wall k x t i := by
  have hw : 259 ≤ wall k x t i := by
    have he := wall_base k x t i
    rw [M_eq] at he
    linarith only [hk,he]
  have hu := speedAt_pos k x t j
  have hh := env_pos k x t j i
  have ht := h i le_rfl
  have hs : |speed (coeff k x t) i| ≤ A*envelope k x t j i := (le_max_left _ _).trans ht
  unfold rate
  split
  next ht' =>
    obtain ⟨q,hq,he,hl,hc⟩ := cap_last hw (wall_coeff k x t i) (mul_nonneg ha.le hh.le) hs (by
      have hf : |speed (coeff k x t) (i+1)| ≤ speedAt k x t j*envelope k x t j (i+1) :=
        (le_max_left _ _).trans (record_bound hr hi)
      have ho : |old (coeff k x t) i| ≤ A*envelope k x t j i :=
        (le_max_right _ _).trans ht
      rw [← abs_mul,← sub_add_cancel (coeff k x t i * speed (coeff k x t) i)
        (old (coeff k x t) i),← speed_succ]
      apply (abs_add_le _ _).trans
      have hm := mul_nonneg (wall_pos k x t i).le hh.le
      linarith only [hf,ho,mul_nonneg ha.le hh.le,mul_le_mul_of_nonneg_right ht' hm,
        mul_le_mul_of_nonneg_left (env_step hk x t j i) hu.le,
        mul_le_mul_of_nonneg_right hw (mul_nonneg ha.le hh.le)])
    exact ⟨q,hq,he,hl,by linarith only [hc,hw]⟩
  refine ⟨1,zero_le_one,le_rfl,by simpa using hs,?_⟩
  linarith only [wall_coeff k x t i,hw]

end StandardMapModerateThreshold.Lens

/-!
## Closing the last row with a separate error allowance
-/

namespace StandardMapModerateThreshold.Lens

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Glide Slope
open scoped Topology ENNReal

variable {k x y t : ℝ} {i j : ℕ} {hk : 1550 ≤ K k}

open Decay (speed speed_succ)
open Zoom (speedAt qn coeff qn_succ coeff_eq)
open Zoom (dx dy dv dw)

variable {A : ℝ}

theorem both (hk : 1550 ≤ K k) (ha : 0 < A) (hi : i < j)
    (h : Control k x t A j i) (hs : A*|y-t| ≤ 0.0222) :
    |qn k x y i-qn k x t i| ≤ 1.064*((A*|y-t|)*envelope k x t j i) ∧
    |speed (coeff k x y) i| ≤ 1.064*(A*envelope k x t j i) := by
  have he := env_pos k x t j i
  have hn := mul_nonneg ha.le (abs_nonneg (y-t))
  have hh := mul_le_mul hs (env_small hk x t hi) he.le (by norm_num)
  have hf : |speed (coeff k x t) i| ≤ 1*(A*envelope k x t j i) := by
    rw [one_mul]
    exact (le_max_left _ _).trans (h _ le_rfl)
  have hd := controlled hk ha h hi.le hs
  rw [show (1.064:ℝ) = 1+0.064 by norm_num]
  refine ⟨improved he.le hn ?_ hd.X ?_,improved he.le ha.le hf hd.V ?_⟩
  · rw [abs_mul,mul_right_comm A,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hf (abs_nonneg _)
  · linarith only [hh]
  linarith only [hh]

theorem terminal (hk : 1550 ≤ K k) (ha : 0 < A) (h : Control k x t A j i) (hi : i < j) (hr : (tr hk x t).Record 0.511 j)
    (hs : (A*|y-t|) ≤ 0.0222) (hd : Deviates k x t y A j i) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1.064 ∧
      (|coeff k x t i|+1)*46 + 37.704*q^2*wall k x t i ≤ 1.066*rate A (speedAt k x t j)*wall k x t i ∧
      |qn k x y i-qn k x t i| ≤ q*((A*|y-t|)*envelope k x t j i) ∧
      |speed (coeff k x y) i| ≤ q*(A*envelope k x t j i) := by
  have he := env_pos k x t j i
  have hn := mul_nonneg ha.le (abs_nonneg (y-t))
  have hh := mul_le_mul hs (env_small hk x t hi) he.le (by norm_num)
  obtain ⟨q,hq,hq',hf,hc⟩ := last_control hk ha h hi hr
  refine ⟨_,by linarith only [hq],by linarith only [hq'],hc,improved he.le hn ?_ hd.X ?_,
    improved he.le ha.le hf hd.V ?_⟩
  · rw [abs_mul,mul_right_comm A,← mul_assoc q]
    exact mul_le_mul_of_nonneg_right hf (abs_nonneg _)
  · linarith only [hh]
  linarith only [hh]

theorem final_x (hk : 1550 ≤ K k) (ha : 0 < A) (h : Control k x t A j i) (hi : i < j) (hr : (tr hk x t).Record 0.511 j)
    (hs : (A*|y-t|) ≤ 0.0222) :
    |dx k x t y (i+1)| ≤ (rate A (speedAt k x t j)/2)*((A*|y-t|)*(A*|y-t|))*(envelope k x t j (i+1))^2 := by
  let v := phi k (qn k x y i)-phi k (qn k x t i) -
    coeff k x t i*(qn k x y i-qn k x t i)
  have he : dx k x t y (i+1) = coeff k x t i*dx k x t y i - dy k x t y i + v := by
    unfold dx dy v
    rw [speed_succ,qn_succ,qn_succ]
    ring
  rw [he]
  have hd := controlled hk ha h hi.le hs
  obtain ⟨q,hq,_,hc,hu,hv⟩ := terminal hk ha h hi hr hs hd
  have hp := rate_pos A (speedAt k x t j)
  have hn := mul_nonneg ha.le (abs_nonneg (y-t))
  refine (update (q := q) (β := 23) hn (env_pos _ _ _ _ _).le hn (by norm_num)
    (by positivity) (show (0:ℝ) ≤ 3.142 by norm_num) hq (wall_base _ _ _ _)
    (by rw [M_eq]; linarith only [hk]) (env_decay hk x t j i)
    (by linarith only [hc,wall_pos k x t i]) hd.X hd.Y hu hu ?_).1
  unfold v
  rw [coeff_eq,mul_assoc (3.142*M k),← sq]
  exact remainder hk _ _

theorem final_v (hk : 1550 ≤ K k) (ha : 0 < A) (h : Control k x t A j i) (hi : i < j) (hr : (tr hk x t).Record 0.511 j)
    (hs : (A*|y-t|) ≤ 0.0222) :
    |dv k x t y (i+1)| ≤ rate A (speedAt k x t j)*(A*(A*|y-t|))*(envelope k x t j (i+1))^2 := by
  let v := (coeff k x y i - coeff k x t i)*speed (coeff k x y) i
  have he : dv k x t y (i+1) = coeff k x t i*dv k x t y i - dw k x t y i + v := by
    unfold dv dw v
    rw [speed_succ,speed_succ]; ring
  rw [he]
  have hd := controlled hk ha h hi.le hs
  obtain ⟨q,hq,_,hc,hu,hv⟩ := terminal hk ha h hi hr hs hd
  have hp := rate_pos A (speedAt k x t j)
  refine (update (q := q) (β := 46) ha.le (env_pos _ _ _ _ _).le (mul_nonneg ha.le (abs_nonneg (y-t)))
    (by norm_num) hp.le (show (0:ℝ) ≤ 6.284 by norm_num) hq (wall_base _ _ _ _)
    (by rw [M_eq]; linarith only [hk]) (env_decay hk x t j i) (by linarith only [hc,wall_pos k x t i]) hd.V hd.W hv hu ?_).1
  unfold v
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [coeff_eq,coeff_eq]
  exact second hk _ _

end StandardMapModerateThreshold.Lens
