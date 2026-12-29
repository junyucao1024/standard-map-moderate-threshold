module

public import StandardMapModerateThreshold.Zoom.Deviation

/-!
# Persistence of the selected record in a short interval
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Zoom

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Decay
open scoped Topology ENNReal

variable {k x y t u a L : ℝ} {i j : ℕ} {hk : 10000 ≤ K k}

theorem weak (h : (tr hk x t).Record 0.563 j) : (tr hk x t).Record 0.56 j := by
  intro i hi
  have he := h i hi
  unfold Track.discount at he ⊢
  linarith only [he,(tr hk x t).B_mono hi]

theorem speed_change (h : (tr hk x t).Record 0.56 j) (hs : size k x t y j ≤ 0.04) :
    |speed (coeff k x y) j-speed (coeff k x t) j| ≤
      22.5*size k x t y j*speedAt k x t j := by
  have he := (deviates h le_rfl hs).V
  rw [env_last,one_pow,mul_one,mul_comm (speedAt _ _ _ _),← mul_assoc] at he
  exact he

private theorem perturb {X Y R : ℝ} (h : |X - Y| ≤ R) : |X| ≤ |Y|+R := by
  linarith only [abs_sub_abs_le_abs_sub X Y,h]

theorem speed_change_up (h : (tr hk x t).Record 0.56 j) (hi : i ≤ j)
    (hs : size k x t y j ≤ 0.04) :
    speedAt k x y i ≤ speedAt k x t i +
      22.5*(speedAt k x t j*size k x t y j)*envelope k x t j i^2 := by
  have hd := deviates h hi hs
  exact max_le ((perturb hd.V).trans (add_le_add_left (le_max_left _ _) _))
    ((perturb hd.W).trans (add_le_add_left (le_max_right _ _) _))

theorem speed_last (h : (tr hk x t).Record 0.56 j) (hj : 0 < j)
    (hs : size k x t y j ≤ 0.00075) :
    0.983*speedAt k x t j ≤ |speed (coeff k x y) j| ∧
    speedAt k x y j ≤ 1.017*speedAt k x t j := by
  have hs' := hs.trans (by norm_num : (0.00075:ℝ) ≤ 0.04)
  have hh := speed_change_up h le_rfl hs'
  rw [env_last,one_pow,mul_one] at hh
  have he := abs_sub_abs_le_abs_sub (speed (coeff k x t) j) (speed (coeff k x y) j)
  rw [speed_record h hj,abs_sub_comm] at he
  have ht := speedAt_pos k x t j
  have hm := mul_le_mul_of_nonneg_right hs ht.le
  constructor <;> linarith only [he,hh,hm,ht,speed_change h hs']

theorem wall_change (h : (tr hk x t).Record 0.56 j) (hi : i < j)
    (hs : size k x t y j ≤ 0.00075) :
    wall k x y i ≤ 1.0004*wall k x t i := by
  have hl := (improved_both h hi (hs.trans (by norm_num)) (deviates h hi.le
    (hs.trans (by norm_num)))).1
  have ht : |qn k x y i-qn k x t i| ≤ 0.000011 := by
    linarith only [hl,mul_le_mul hs (env_small hk x t hi) (env_pos _ _ _ _ _).le (by norm_num)]
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  have hc : |coeff k x y i - coeff k x t i| ≤ 6.284*M k*0.000011 := by
    rw [coeff_eq,coeff_eq]
    exact (second hk _ _).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  apply max_le
  · linarith only [wall_base k x t i,hm]
  have hh : |coeff k x t i| + 2 ≤ wall k x t i := le_max_right _ _
  linarith only [hh,perturb hc,wall_base k x t i,hm]

theorem expense (h : (tr hk x t).Record 0.56 j) (hi : i < j)
    (hs : size k x t y j ≤ 0.00075) :
    weight k x y i ≤ weight k x t i + 0.00005 := by
  rw [← (regime hk).iff,pw_add,wall_eq hk,wall_eq hk]
  have ht : 1.0004 ≤ pw (base k) 0.00005 := by
    unfold pw
    linarith only [add_one_le_exp (base k*0.00005),(regime hk).base]
  rw [mul_comm]
  exact (wall_change h hi hs).trans (mul_le_mul_of_nonneg_right ht (wall_pos _ _ _ _).le)

theorem expense_gap (h : (tr hk x t).Record 0.56 j) (hi : i ≤ j)
    (hs : size k x t y j ≤ 0.00075) :
    (tr hk x y).B j - (tr hk x y).B i ≤
      1.0001*((tr hk x t).B j - (tr hk x t).B i) := by
  suffices aux : ∀ m, i ≤ m → m ≤ j → acc (weight k x y) m - acc (weight k x y) i ≤
      1.0001*(acc (weight k x t) m-acc (weight k x t) i) from aux j hi le_rfl
  intro m hm
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    intro h'
    rw [acc_succ,acc_succ]
    linarith only [expense h (show m < j from h') hs,gain hk x t m,
      ih (Nat.le_of_lt h')]

private theorem ratio_small (h : Regime L) {a u v e : ℝ} (ha : a ≤ -0.825)
    (hu : u ≤ v*pw L (0.563*a)) (hv : 0 ≤ v) (he : 0 ≤ e) (he' : e ≤ 0.00075) :
    u + 22.5*(v*e)*pw L (0.56*a)^2 ≤ 1.0003*v*pw L (0.563*a) := by
  have hp := h.pow_cert (x := 0.557*a) (y := 0.016)
    9 20 16 1000 (by decide) (by decide) (by decide +kernel)
    (by push_cast; linarith only [ha]) (by norm_num)
  have ht := mul_le_mul hp he' he (by norm_num)
  rw [pw_sq,show 2*(0.56*a) = 0.557*a+0.563*a by ring,pw_add]
  have hh := mul_nonneg hv (pw_pos L (0.563*a)).le
  linarith only [hu,hh,mul_le_mul_of_nonneg_left ht hh]

theorem earlier (h : (tr hk x t).Record 0.563 j) (hi : i < j)
    (hs : size k x t y j ≤ 0.00075) :
    (tr hk x y).f i ≤ (tr hk x t).f j + 0.00004 +
      0.563*((tr hk x t).B i-(tr hk x t).B j) := by
  let a := (tr hk x t).B i-(tr hk x t).B j
  have ha : a ≤ -0.825 := by
    unfold a
    linarith only [(tr hk x t).lo i,(tr hk x t).B_mono (show i+1 ≤ j from hi)]
  have hr : speedAt k x t i ≤ speedAt k x t j*pw (base k) (0.563*a) := by
    rw [← tr_speed hk,← tr_speed hk,← pw_add,(regime hk).iff]
    have hh := h i hi.le
    unfold Track.discount at hh
    unfold a
    linarith only [hh]
  have ht : 1.0003 ≤ pw (base k) 0.00004 := by
    unfold pw
    linarith only [add_one_le_exp (base k*0.00004),(regime hk).base]
  rw [← (regime hk).iff,pw_add,pw_add,tr_speed,tr_speed]
  apply (speed_change_up (weak h) hi.le (hs.trans (by norm_num))).trans
  apply (ratio_small (regime hk) ha hr (speedAt_pos _ _ _ _).le (size_nn _ _ _ _ _) hs).trans
  rw [mul_comm (speedAt _ _ _ _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (speedAt_pos _ _ _ _).le)
    (pw_pos _ _).le

theorem height_change (h : (tr hk x t).Record 0.56 j) (hj : 0 < j)
    (hs : size k x t y j ≤ 0.00075) :
    (tr hk x t).f j ≤ (tr hk x y).f j + 0.002 ∧
      (tr hk x y).f j ≤ (tr hk x t).f j + 0.002 := by
  have he : 1.018 ≤ pw (base k) 0.002 := by
    unfold pw
    linarith only [add_one_le_exp (base k*0.002),(regime hk).base]
  obtain ⟨hl,hu⟩ := speed_last h hj hs
  have ht : |speed (coeff k x y) j| ≤ speedAt k x y j := le_max_left _ _
  have hn := speedAt_pos k x t j
  have hm := speedAt_pos k x y j
  constructor <;> rw [← (regime hk).iff,pw_add,tr_speed,tr_speed]
  · linarith only [ht,hl,hn,mul_le_mul_of_nonneg_left he hm.le]
  linarith only [hu,hn,mul_le_mul_of_nonneg_left he hn.le]

theorem stable (h : Seed hk (slice t x) i j) (hs : size k x t y j ≤ 0.00075) :
    Selected hk (slice y x) i j := by
  have hh : (tr hk x t).Record 0.563 j := h.record
  obtain ⟨hl,hu⟩ := height_change (weak hh) h.positive hs
  refine ⟨?_,?_⟩
  · intro m hm
    rcases hm.eq_or_lt with rfl|hm
    · exact le_rfl
    change (tr hk x y).discount _ _ ≤ (tr hk x y).discount _ _
    unfold Track.discount
    have ht := expense_gap (weak hh) hm.le hs
    linarith only [ht,hl,earlier hh hm hs,(tr hk x t).lo m,
      (tr hk x t).B_mono (show m+1 ≤ j from hm)]
  have hr : (tr hk x t).f j ∈ Icc (label i) (label i+1) := h.range
  change (tr hk x y).f j ∈ Icc _ _
  constructor <;> linarith only [hl,hu,hr.1,hr.2]

end StandardMapModerateThreshold.Zoom

/-!
## Monotone phase charts around a record
-/

namespace StandardMapModerateThreshold.Zoom

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Decay
open scoped Topology ENNReal

variable {k x y t a b : ℝ} {i j : ℕ} {hk : 10000 ≤ K k}

open Flow

def phase (k x : ℝ) (j : ℕ) := fun y => qn k x y j
def prevPhase (k x : ℝ) (j : ℕ) := fun y => last k x y j

theorem continuous_phase (k x : ℝ) (j : ℕ) : Continuous (phase k x j) :=
  continuous_liftedOrbit _ _ _

theorem continuous_prev (k x : ℝ) (j : ℕ) : Continuous (prevPhase k x j) :=
  continuous_liftedOrbit _ _ _

theorem ds (k x : ℝ) (j : ℕ) (y : ℝ) :
    deriv (phase k x j) y = speed (coeff k x y) j :=
  (derivs k x y j).1.hasDerivAt.deriv

theorem diff (k x : ℝ) (j : ℕ) (y : ℝ) :
    HasStrictDerivAt (phase k x j) (deriv (phase k x j) y) y := by
  rw [ds]; exact (derivs _ _ _ _).1

structure Patch (hk : 10000 ≤ K k) (x t a b : ℝ) (j : ℕ) : Prop where
  positive : 0 < j
  record : (tr hk x t).Record 0.56 j
  loc : t ∈ Icc a b
  small : speedAt k x t j*(b-a) ≤ 0.04

theorem Patch.ab (h : Patch hk x t a b j) : a ≤ b := h.loc.1.trans h.loc.2

theorem Patch.dist (h : Patch hk x t a b j) (hy : y ∈ Icc a b) :
    size k x t y j ≤ speedAt k x t j*(b-a) :=
  mul_le_mul_of_nonneg_left (abs_le.mpr (by
    constructor <;> linarith only [h.loc.1,h.loc.2,hy.1,hy.2])) (speedAt_pos _ _ _ _).le

theorem Patch.velocity (h : Patch hk x t a b j) (hy : y ∈ Icc a b) :
    |deriv (phase k x j) y - speed (coeff k x t) j| ≤ 0.9*speedAt k x t j := by
  have he := (h.dist hy).trans h.small
  rw [ds]
  exact (speed_change h.record he).trans (mul_le_mul_of_nonneg_right
    (by linarith only [he]) (speedAt_pos _ _ _ _).le)

theorem Patch.fast (h : Patch hk x t a b j) (hy : y ∈ Icc a b) :
    0.1*speedAt k x t j ≤ |deriv (phase k x j) y| := by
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

theorem Patch.endpoint (h : Patch hk x t a b j) (hy : y ∈ Icc a b) :
    |phase k x j y-phase k x j t| ≤ (1+11.25*(speedAt k x t j*(b-a)))*size k x t y j := by
  let v := speed (coeff k x t) j
  have he := (deviates h.record le_rfl ((h.dist hy).trans h.small)).X
  rw [env_last,one_pow,mul_one] at he
  have ht : |v*(y-t)| = size k x t y j := by
    rw [abs_mul,show |v| = _ from speed_record h.record h.positive]; rfl
  have hh := abs_sub_abs_le_abs_sub (qn k x y j - qn k x t j) (v*(y-t))
  rw [ht] at hh
  change |qn k x y j - qn k x t j| - _ ≤ |dx k x t y j| at hh
  change |qn k x y j - qn k x t j| ≤ _
  linarith only [hh,he,mul_le_mul_of_nonneg_right (h.dist hy) (size_nn k x t y j)]

theorem Patch.vol (h : Patch hk x t a b j) :
    volume.real (phase k x j '' Ioo a b) ≤
      (1+11.25*(speedAt k x t j*(b-a)))*(speedAt k x t j*(b-a)) := by
  apply (measureReal_mono h.sub).trans
  rw [uIcc,volume_real_Icc,max_eq_left (sub_nonneg.mpr
    ((min_le_left _ _).trans (le_max_left _ _))),max_sub_min_eq_abs]
  have he : size k x t a j + size k x t b j = speedAt k x t j*(b-a) := by
    rw [size,size,← mul_add,abs_of_nonpos (sub_nonpos.mpr h.loc.1),
      abs_of_nonneg (sub_nonneg.mpr h.loc.2),show -(a-t)+(b-t) = b-a by abel]
  nth_rw 2 [← he]
  rw [mul_add,abs_sub_comm]
  refine (abs_sub_le _ (phase k x j t) _).trans (add_le_add (h.endpoint (left_mem_Icc.mpr h.ab)) ?_)
  rw [abs_sub_comm]
  exact h.endpoint (right_mem_Icc.mpr h.ab)

theorem Patch.slow (h : Patch hk x t a b j) (hy : y ∈ Icc a b) :
    |old (coeff k x y) j| ≤ 0.15*|deriv (phase k x j) y| := by
  have hh := h.positive
  have hr := h.record
  have hs := (h.dist hy).trans h.small
  have hf := h.fast hy
  rcases j with _|i
  · omega
  have ht := (improved_both hr (Nat.lt_succ_self i) hs (deviates hr (Nat.le_succ i) hs)).2
  rw [old_succ]
  have hp := speedAt_pos k x t (i+1)
  linarith only [hf,ht,hp,mul_le_mul_of_nonneg_left (env_small hk x t (Nat.lt_succ_self i)) hp.le]

end StandardMapModerateThreshold.Zoom
