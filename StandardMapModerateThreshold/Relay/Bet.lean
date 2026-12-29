module

public import StandardMapModerateThreshold.Relay.Buffer

/-!
# Charging the exponential of each observed flag
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Relay

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {x y z t u a b C J : ℝ} {i j : ℕ}

open Decay (Rule Cash continuousSchedule)
variable {f v : ℕ → ℝ → ℝ} {U : Finset ℕ} {m₀ δ : ℝ}

/-- The argument at date i is deterministic once the path is given. -/
def bet (f : ℕ → ℝ → ℝ) (y : ℝ) : Rule :=
  fun i w => w = 0.3*(f i y-0.0251)

abbrev Stake (f : ℕ → ℝ → ℝ) (U : Finset ℕ) (a b C : ℝ) :=
  Cash continuousSchedule (bet f) U a b C

theorem replace_bet {f' : ℕ → ℝ → ℝ} (h : Stake f U a b C)
    (he : ∀ i ∈ U, ∀ y ∈ Ico a b, f i y = f' i y) : Stake f' U a b C := by
  obtain ⟨Z,hz,ht,hZ⟩ := h
  refine ⟨Z,hz,?_,hZ⟩
  intro y hy j
  obtain ⟨w,hw,hw'⟩ := ht y hy j
  refine ⟨w,fun i hi => ?_,hw'⟩
  rw [bet,← he i (Finset.mem_filter.mp hi).1 y hy]
  exact hw _ hi

theorem mark_rate {u : ℝ} (hp : 0 ≤ u) (hu : u ≤ 1) :
    exp (0.3*(u-0.0251)) ≤ 0.992502 + 0.34727*u := by
  have hl : exp (0.3*(0-0.0251)) ≤ 0.992502 := by
    rw [show (0.3 * (0-0.0251):ℝ) = -0.00753 by norm_num,exp_neg,
      inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.00753)]
  have hh : exp (0.3*(1-0.0251)) ≤ 0.992502+0.34727 := by
    refine (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 7)).trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hc := convexOn_exp.2 (mem_univ (0.3*(0-0.0251):ℝ)) (mem_univ (0.3*(1-0.0251):ℝ))
    (sub_nonneg.mpr hu) hp (sub_add_cancel _ _)
  simp only [smul_eq_mul] at hc
  rw [show 0.3*(u-0.0251) = (1-u)*(0.3*(0-0.0251))+u*(0.3*(1-0.0251)) by ring]
  linarith only [hc,mul_le_mul_of_nonneg_left hh hp,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu)]

theorem bet_free (h : Stake f U a b C) (hab : a ≤ b) (hc : b-a ≤ C)
    (hi : ∀ j ∈ U, i < j) (he : ∀ y ∈ Ico a b, f i y ≤ 0) :
    Stake f (insert i U) a b C := by
  refine (buffer_step h hab hc hi zero_lt_one ?_).mono (mul_one C).le
  intro x hx
  refine ⟨_,rfl,Real.exp_le_one_iff.mpr ?_⟩
  linarith only [he x hx]

theorem bet_block (ht : Cover.Tests (f i) (v i) m₀ δ 0.02146) (hi : ∀ j ∈ U, i < j)
    (hh : δ ≤ 0.000001) (hz : z ∈ Icc a b) (he : 0 < f i z)
    (hb : b ≤ a+v i z) (hw : ∀ y ∈ Ico a b, 0 < f i y → v i y ≤ 1.0001*v i z)
    (hc : ∀ x y, a ≤ x → y ≤ a+v i z → δ*v i z/2 ≤ y-x →
      Stake f U x y (y-x+0.00001*(δ*v i z/2))) :
    Stake f (insert i U) a b (0.99999*v i z) := by
  have hv := ht.width.trans_le (ht.floor z he)
  have hd := ht.gap
  obtain ⟨J,hJ,hcost,hmask⟩ := ht.test z he a b hz hb (f i)
    (fun y hy hy' => ⟨hy',hw y hy hy'⟩)
  let f' (j : ℕ) (y : ℝ) := if j = i ∧ b ≤ y then 0 else f j y
  let Y (t : ℝ) := 0.992502+0.34727*J t
  have hp : Pay Y := (pay_const (by norm_num)).add ((pay_const (by norm_num)).mul hJ)
  have hm : 0 < δ*v i z/2 := by positivity
  have h₁ : δ*v i z/2 ≤ (a+v i z)-a := by
    linarith only [mul_le_mul_of_nonneg_right hh hv.le,hv]
  have hn : ∀ t, 0 < Y t := by
    intro t; unfold Y; linarith only [hJ.nn t]
  have h₂ : (∫ t in Ico a (a+v i z), Y t) ≤ 0.99998*((a+v i z)-a) := by
    unfold Y
    rw [integral_add (integrableOn_const measure_Ico_lt_top.ne)
      ((hJ.int_on measure_Ico_lt_top.ne).const_mul _),integral_const_mul,setIntegral_const,
      volume_real_Ico,add_sub_cancel_left,max_eq_left hv.le,smul_eq_mul]
    linarith only [hcost,mul_nonneg hd.le hv.le,hv]
  have h₃ : Stake f' (insert i U) a (a+v i z) (0.99999*((a+v i z)-a)) := by
    apply buffer_block hm h₁ hi (hp.int_on measure_Ico_lt_top.ne) hn h₂
    · intro x hx t htx hclose
      refine ⟨_,rfl,?_⟩
      have hs' : f' i x ≤ J t := by
        rw [show f' i x = if b ≤ x then 0 else f i x by simp [f']]
        split
        · exact hJ.nn t
        next h =>
          rcases le_or_gt (f i x) 0 with hf|hf
          · exact hf.trans (hJ.nn t)
          exact hmask _ ⟨hx.1,lt_of_not_ge h⟩ hf _ htx (by
            rw [abs_sub_comm]; linarith only [hclose])
      have hmem : f' i x ∈ Icc (0:ℝ) 1 := by
        unfold f'
        split
        · exact ⟨le_rfl,zero_le_one⟩
        exact ⟨ht.pay.nn x,ht.cap x⟩
      exact (mark_rate hmem.1 hmem.2).trans (by unfold Y; gcongr)
    intro x y hx hy hxy
    exact replace_bet (hc x y hx hy hxy) fun j hj _ _ =>
      (ite_eq_right (fun h => (hi j hj).ne h.1.symm)).symm
  rw [add_sub_cancel_left] at h₃
  exact replace_bet (buffer_restrict h₃ hb) fun _ _ _ hy =>
    ite_eq_right (fun h => hy.2.not_ge h.2)

end StandardMapModerateThreshold.Relay

/-!
## Sweeping consecutive intervals at variable scales
-/

namespace StandardMapModerateThreshold.Relay

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {x y z t a b r s R : ℝ} {i j n : ℕ}

open Decay (Cash)

variable {f v : ℕ → ℝ → ℝ} {U : Finset ℕ} {m₀ δ : ℝ}

/-- The right endpoint is allowed to cut the last interval short by R. -/
def Fits (f v : ℕ → ℝ → ℝ) (U : Finset ℕ) (a b R : ℝ) :=
  ∀ j ∈ U, ∀ y ∈ Ico a b, 0 < f j y → v j y ≤ b-y+R

def Holds (f v : ℕ → ℝ → ℝ) (U : Finset ℕ) :=
  ∀ a b R : ℝ, a ≤ b → 0 ≤ R → Fits f v U a b R → Stake f U a b (b-a+R)

def Finer (f v : ℕ → ℝ → ℝ) (i : ℕ) (U : Finset ℕ) (δ : ℝ) :=
  ∀ j ∈ U, ∀ t y, 0 < f i t → 0 < f j y →
    |y-t| ≤ max (v i t) (v j y) → v j y ≤ 0.000004*δ*v i t

theorem gap_fits (hf : Finer f v i U δ) (hd : 0 ≤ δ) (hu : δ ≤ 0.000001)
    {E : Set ℝ} (hE : E.Nonempty) (hb : BddBelow E) (he : ∀ t ∈ E, 0 < f i t)
    (hv : 0 < r) (hw : ∀ t ∈ E, t-sInf E ≤ r → v i t ≤ 1.0001*r) :
    Fits f v U a (sInf E) (0.00001*r) := by
  intro j hj y hy hy'
  rcases le_or_gt (v j y) (sInf E-y) with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨t,ht,ht'⟩ := exists_lt_of_csInf_lt hE
    (show sInf E < min (sInf E+r) (y+v j y) from lt_min (lt_add_of_pos_right _ hv)
      (by linarith only [h]))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht'
  have hl := hy.2.trans_le (csInf_le hb ht)
  have ht'' : |y-t| ≤ max (v i t) (v j y) := by
    rw [abs_of_nonpos (by linarith only [hl] : y-t ≤ 0)]
    exact le_max_of_le_right (by linarith only [h₂])
  have h₃ := hf _ hj _ _ (he t ht) hy' ht''
  linarith only [h₃,mul_le_mul_of_nonneg_left (hw _ ht (by linarith only [h₁])) hd,
    mul_le_mul_of_nonneg_right hu hv.le,hy.2,hv]

theorem segment_stake (ht : Cover.Tests (f i) (v i) m₀ δ 0.02146)
    (hi : ∀ j ∈ U, i < j) (hs : Holds f v U)
    (hu : δ ≤ 0.000001) (hf : Finer f v i U δ)
    (hz : z ∈ Icc a b) (he : 0 < f i z)
    (hb : b ≤ a+v i z) (hw : ∀ y ∈ Ico a b, 0 < f i y → v i y ≤ 1.0001*v i z) :
    Stake f (insert i U) a b (0.99999*v i z) := by
  refine bet_block ht hi hu hz he hb hw ?_
  intro x y hx hy hxy
  have hd := ht.gap
  have hv := ht.width.trans_le (ht.floor z he)
  have hm : 0 < δ*v i z/2 := by positivity
  refine hs x y _ (by linarith only [hm,hxy]) (by linarith only [hm]) ?_
  intro j hj t htx ht'
  have h₁ : |t-z| ≤ max (v i z) (v j t) := by
    refine le_max_of_le_left (abs_le.mpr ?_)
    constructor <;> linarith only [htx.1,htx.2,hb,hz.1,hz.2,hx,hy]
  linarith only [hf _ hj _ _ he ht' h₁,hm,htx.2]

theorem holds_insert (ht : Cover.Tests (f i) (v i) m₀ δ 0.02146)
    (hi : ∀ j ∈ U, i < j) (hs : Holds f v U)
    (hu : δ ≤ 0.000001) (hf : Finer f v i U δ) : Holds f v (insert i U) := by
  intro a b R hab hr hc
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/m₀)
  have hm := (div_lt_iff₀ ht.width).mp hn
  clear hn
  induction n generalizing a with
  | zero => rw [Nat.cast_zero,zero_mul] at hm; linarith only [hm,hab]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hm
    let E := {y ∈ Ico a b | 0 < f i y}
    have hT : U ⊆ insert i U := Finset.subset_insert _ _
    by_cases hE : E.Nonempty
    case neg =>
      have hh : Fits f v U a b R := fun j hj => hc _ (hT hj)
      exact bet_free (hs _ _ _ hab hr hh) hab (by linarith only [hr]) hi
        fun y hy => le_of_not_gt (fun h => hE ⟨y,hy,h⟩)
    have hl : BddBelow E := ⟨a,fun _ hx => hx.1.1⟩
    let s := sInf E
    have ha : a ≤ s := le_csInf hE fun _ hx => hx.1.1
    obtain ⟨z,hz,hz',hw⟩ := Cover.choose_width (w:=v i) (R:=b-a+R) hE ht.width
      (fun x hx => ⟨ht.floor _ hx.2, (hc i (Finset.mem_insert_self _ _) _ hx.1 hx.2).trans
        (by linarith only [hx.1.1])⟩)
    have hz₁ : s ≤ z := csInf_le hl hz
    have hz₂ : z ≤ s+v i z := by change z-s ≤ v i z at hz'; linarith only [hz']
    have hp := ht.width.trans_le (ht.floor z hz.2)
    have hg := gap_fits (a:=a) hf ht.gap.le hu hE hl (fun _ he => he.2) hp hw
    have hfree : Stake f (insert i U) a s (s-a+0.00001*v i z) := by
      apply bet_free (hs _ _ _ ha (by positivity) hg) ha (by linarith only [hp]) hi
      intro y hy
      exact le_of_not_gt fun he => hy.2.not_ge (csInf_le hl (show y ∈ E from
        ⟨⟨hy.1,hy.2.trans_le (hz₁.trans hz.1.2.le)⟩,he⟩))
    let c := min b (s+v i z)
    have hz₃ : z ≤ c := le_min hz.1.2.le hz₂
    have hm' := segment_stake ht hi hs hu hf (show z ∈ Icc s c from ⟨hz₁,hz₃⟩) hz.2
      (min_le_right _ _) (fun y hy hy' =>
        hw y ⟨⟨ha.trans hy.1,hy.2.trans_le (min_le_left _ _)⟩,hy'⟩
          (by change y-s ≤ v i z; linarith only [hy.2.trans_le (min_le_right _ _)]))
    have hp' := Decay.Cash.append hfree hm' ha (hz₁.trans hz₃)
    rcases le_total b (s+v i z) with hb|hb
    · have hn := hc i (Finset.mem_insert_self _ _) _ hz.1 hz.2
      rw [show c = b from min_eq_left hb] at hp'
      exact hp'.mono (by linarith only [hn,hz₁])
    rw [show c = s+v i z from min_eq_right hb] at hp'
    have ht' : a ≤ s+v i z := ha.trans (le_add_of_nonneg_right hp.le)
    have he := ih (s+v i z) hb (fun j hj y hy => hc j hj y (Ico_subset_Ico_left ht' hy))
      (by linarith only [hm,ha,ht.floor _ hz.2])
    exact (hp'.append he ht' hb).mono (by linarith only)

end StandardMapModerateThreshold.Relay

/-!
## Comparing the sizes of windows with different centers
-/

namespace StandardMapModerateThreshold.Relay

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y t u a b s B : ℝ} {i j : ℕ} {hk : 1550 ≤ K k}

open Zoom (speedAt speedAt_pos coeff dv dw)
open Decay (slice speed old)
open Motion Glide Lens Slope
open Steer (base_rule)

theorem span_patch (ht : Trigger hk (slice t x) i) (hy : |y-t| ≤ radius hk x i t) :
    ∃ a b, Patch hk x t a b i ∧ y ∈ Icc a b := by
  refine ⟨min t y,max t y,⟨ht.pos,ht.1,⟨min_le_left ..,le_max_left ..⟩,?_⟩,
    min_le_right ..,le_max_right ..⟩
  have he : max t y - min t y = |y-t| := by
    rcases le_total t y with hl|hl
    · rw [min_eq_left hl,max_eq_right hl,abs_of_nonneg (sub_nonneg.mpr hl)]
    rw [min_eq_right hl,max_eq_left hl,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl)]
  rw [he,mul_comm]
  exact (le_div_iff₀ (speedAt_pos _ _ _ _)).mp hy

theorem distant_env (hk : 1550 ≤ K k) (x t : ℝ) (hij : i+51 ≤ j) :
    envelope k x t j i ≤ 0.00000002 * scale k := by
  have hu := gap (tr hk x t) (i:=i) (j:=j) (by omega)
  have hd : (i:ℝ)+51 ≤ j := by exact_mod_cast hij
  have he := (base_rule hk).cert (x := -2.45) (y := 0.00000002) 49 20 1 50000000
    (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right he (pw_pos _ _).le)
  rw [Lens.envelope,← pw_add]
  apply (base_rule hk).mono
  change 0.511 * ((tr hk x t).B i - (tr hk x t).B j) ≤ _
  linarith only [hu,hd]

private theorem adjust {u s a h v : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hh' : h ≤ 1) (hu : u ≤ s*h) (hx : a ≤ s) (hv : v ≤ 0.0222) :
    u+46*(a*v)*h^2 ≤ 3*s*h := by
  have ht := (mul_le_mul_of_nonneg_left hv ha).trans
    (mul_le_mul_of_nonneg_right hx (by norm_num : (0:ℝ) ≤ 0.0222))
  have h₂ : h^2 ≤ h := by rw [sq]; exact mul_le_of_le_one_right hh hh'
  linarith only [hu,mul_le_mul_of_nonneg_right ht (sq_nonneg h),mul_le_mul_of_nonneg_left h₂ hs,
    mul_nonneg hs hh]

theorem far_speed (h : Patch hk x y a b j) (ht : t ∈ Icc a b) (hi : i < j) :
    speedAt k x t i ≤ 3*speedAt k x y j*envelope k x y j i := by
  have hs := (h.shrink ht).1
  have hv := speedAt_pos k x y j
  have hw := weightAt_pos hk x y j
  have ha := mul_le_of_le_one_right hv.le (quota_bounds hk x y j).1
  have hd := controlled hk (mul_pos hv hw) (weighted_control h.record hi) hi.le hs
  have he := record_bound h.record hi.le
  have hn := (env_pos k x y j i).le
  have hh : envelope k x y j i ≤ 1 := by linarith only [env_small hk x y hi]
  have hb := adjust hv.le (mul_pos hv hw).le hn hh he ha hs
  apply max_le
  · have hu := abs_sub_abs_le_abs_sub (speed (coeff k x t) i) (speed (coeff k x y) i)
    have he' : |speed (coeff k x y) i| ≤ speedAt k x y i := le_max_left ..
    have h₁ := hd.V
    rw [dv] at h₁
    linarith only [hu,h₁,he',hb]
  have hu := abs_sub_abs_le_abs_sub (old (coeff k x t) i) (old (coeff k x y) i)
  have he' : |old (coeff k x y) i| ≤ speedAt k x y i := le_max_right ..
  have h₁ := hd.W
  rw [dw] at h₁
  linarith only [hu,h₁,he',hb]

theorem rel_speed (ht : Trigger hk (slice t x) i) (hy : Trigger hk (slice y x) j)
    (hij : i+51 ≤ j) (hd : |y-t| ≤ max (radius hk x i t) (radius hk x j y)) :
    speedAt k x t i ≤ 3*speedAt k x y j*(0.00000002*scale k) := by
  have he := distant_env hk x y hij
  have hs := speedAt_pos k x y j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  rcases le_max_iff.mp hd with h|h
  · obtain ⟨a,b,hp,hp'⟩ := span_patch ht h
    have hh : (tr hk x y).Record 0.511 j := hy.1
    have hw := hp.speed_floor hp'
    have hr := record_bound hh (show i ≤ j by omega)
    linarith only [hw,hr,mul_le_mul_of_nonneg_right (spread_le ((tr hk x t).quota i))
      (speedAt_pos k x t i).le,(speedAt_pos k x t i)]
  obtain ⟨a,b,hp,hp'⟩ := span_patch hy ((abs_sub_comm t y).le.trans h)
  exact far_speed hp hp' (by omega)

private theorem change_scale {A B u v δ : ℝ} (hu : 0 < u) (hv : 0 < v) (hd : 0 ≤ δ)
    (ha : A ≤ 0.44) (hb : 0.01025 ≤ B) (hs : v ≤ 3*u*(0.00000002*δ)) :
    A / u ≤ 0.000004*δ*(B/v) := by
  rw [div_le_iff₀ hu,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hv]
  linarith only [mul_le_mul_of_nonneg_right ha hv.le,hs,
    mul_le_mul_of_nonneg_right hb (mul_nonneg hu.le hd),mul_nonneg hu.le hd]

theorem flag_finer (hk : 1550 ≤ K k) (x : ℝ) {U : Finset ℕ} (hi : ∀ j ∈ U, i+51 ≤ j) :
    Finer (flag hk x) (radius hk x) i U (scale k) := by
  intro j hj t y ht hy hd
  apply change_scale (speedAt_pos _ _ _ _) (speedAt_pos _ _ _ _) (pw_pos _ _).le
  · exact (aperture_bounds ((tr hk x y).le_quota j) ((tr hk x y).quota_le j)).2.1
  · exact (aperture_bounds ((tr hk x t).le_quota i) ((tr hk x t).quota_le i)).1
  exact rel_speed (flag_active ht) (flag_active hy) (hi _ hj) hd

end StandardMapModerateThreshold.Relay

/-!
## A single tail estimate for all partial sums on each residue class
-/

namespace StandardMapModerateThreshold.Relay

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y t a b s R : ℝ} {i j n : ℕ} {hk : 1550 ≤ K k}

open Motion

abbrev sparse := Cover.Separated 51

variable {s : Finset ℕ}

theorem bets (hK : K k ≤ 10000) (hk : 1550 ≤ K k) (x : ℝ) (hs : sparse s) :
    Holds (flag hk x) (radius hk x) s := by
  induction s using Finset.induction_on_min with
  | empty =>
    intro a b R hab hr _
    exact (Decay.Cash.empty _ hab).mono (le_add_of_nonneg_right hr)
  | insert i U hi ih =>
    obtain ⟨_,ht⟩ := (arrangement hK hk x).test i
    have hu : U ⊆ insert i U := Finset.subset_insert ..
    exact holds_insert ht hi (ih (Cover.Separated.mono hs hu)) (scale_small hk)
      (flag_finer hk x fun j hj => hs i (Finset.mem_insert_self _ _) j (hu hj) (hi j hj))

def earnings (hk : 1550 ≤ K k) (x : ℝ) (s : Finset ℕ) (n : ℕ) (y : ℝ) :=
  ∑ i ∈ s, if i < n then flag hk x i y - 0.0251 else 0

theorem premium (hK : K k ≤ 10000) (hk : 1550 ≤ K k) (x : ℝ) (hab : firstSize (base k) ≤ b-a)
    (hs : sparse s) :
    ∃ W, Pay W ∧ (∀ n y, earnings hk x s n y ≤ W y) ∧
      (∫ t in Ico a b, W t) ≤ 3.337*(b-a) := by
  have ha : a ≤ b := sub_nonneg.mp ((pw_pos _ _).le.trans hab)
  have hm : Fits (flag hk x) (radius hk x) s a b (start k) := by
    intro j _ y hy hf
    exact ((arrangement hK hk x).cap _ y hf).trans
      (le_add_of_nonneg_left (sub_nonneg.mpr hy.2.le))
  obtain ⟨Z,hz,hh,ht⟩ := bets hK hk x hs a b _ ha (start_pos _).le hm
  let U := (Ico a b).piecewise (fun x => (10/3:ℝ)*Z x) (fun _ => (s.card:ℝ))
  have hp : Pay U := Decay.paid_piece ((pay_const (by norm_num)).mul hz)
    (pay_const (Nat.cast_nonneg _)) measurableSet_Ico
  refine ⟨U,hp,?_,?_⟩
  · intro n y
    by_cases hy : y ∈ Ico a b
    · obtain ⟨w,hw,he⟩ := hh y hy n
      have h₁ : ∑ i ∈ s.filter (· < n), w i = 0.3*earnings hk x s n y := by
        unfold earnings
        rw [← Finset.sum_filter,Finset.mul_sum]
        exact Finset.sum_congr rfl hw
      rw [h₁] at he
      unfold U; rw [Set.piecewise_eq_of_mem _ _ _ hy]
      linarith only [he]
    unfold U; rw [Set.piecewise_eq_of_notMem _ _ _ hy]
    have h₁ : earnings hk x s n y ≤ ∑ _i ∈ s, (1:ℝ) := by
      refine Finset.sum_le_sum ?_
      intro i _
      split
      · linarith only [(arrangement hK hk x).cap_one i y]
      norm_num
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using h₁
  have he : Set.EqOn U (fun x => (10/3:ℝ)*Z x) (Ico a b) :=
    fun _ hy => Set.piecewise_eq_of_mem _ _ _ hy
  rw [setIntegral_congr_fun measurableSet_Ico he,integral_const_mul]
  linarith only [ht.mean hz Decay.start_test,start_bound hk hab,ha]

end StandardMapModerateThreshold.Relay
