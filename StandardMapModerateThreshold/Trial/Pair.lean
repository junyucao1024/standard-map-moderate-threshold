module

public import StandardMapModerateThreshold.Trial.Safe
public import StandardMapModerateThreshold.Slope.Weighted
public import StandardMapModerateThreshold.Finish.Compare

/-!
# Transfer from a nearby point to the center of a mesh cell
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Trial

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z t a b r L C D : ℝ} {i j n m : ℕ} {hk : 1550 ≤ K k}

open Zoom (state state_cont coeff speedAt speedAt_pos)
open Motion Glide Slope
open Decay (label)
open Steer (base_rule base_exp)
open Relay (value Fail)
open Prism (depth)
open Transit (Sample)
variable {c : ℕ → ℝ}

structure Wide (k : ℝ) (c : ℕ → ℝ) (j : ℕ) : Prop where
  first : ∀ i < 13, 5.78 < value k c (j+i)
  rows : ∀ i < 2212, 0.0084 < value k c (j+i)
  pair : ∀ i < 2211, 5.4 < value k c (j+i) * value k c (j+(i+1))
  last : 0.5 < value k c (j+2211)

theorem triple (h : Base L) (hi : C ≤ pw L (label i+1)) :
    3*mesh L i*C ≤ epsilon L := by
  have he : mesh L i*C ≤ pw L (-2350) := by
    apply (mul_le_mul_of_nonneg_left hi (pw_pos _ _).le).trans
    rw [← pw_add,show -label i - 2351 + (label i+1) = -2350 by ring]
  have ht := bound_power h (by norm_num : (-2350:ℝ)+1 ≤ -2348)
  unfold epsilon; linarith only [he,ht,pw_pos L (-2350)]

theorem close (h : Sample hk x t a b i j) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b)
    (hd : |y-z| ≤ 3*mesh (base k) i) (hn : n ≤ 2340) :
    |value k (coeff k x y) (j+n) - value k (coeff k x z) (j+n)| ≤ 0.000001 := by
  have hr := base_rule hk
  have hu : speedAt k x t j ≤ pw (base k) (label i+1) := h.seed.scale.2
  have hs : speedAt k x t j * |y-z| ≤ pw (base k) (-(n:ℝ)-8) := by
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_right hd (speedAt_pos _ _ _ _).le).trans
      ((triple hr hu).trans (hr.mono ?_))
    have hh : (n:ℝ) ≤ 2340 := by exact_mod_cast hn
    linarith only [hh]
  exact (Relay.small_change h.patch hy hz hs).trans
    ((mul_le_mul_of_nonneg_left (show pw (base k) (-8) ≤ 0.000000000001 from
      hr.cert 4 1 1 1000000000000 (by norm_num) (by norm_num) (by decide +kernel)
        (by norm_num) (by norm_num)) (by norm_num : (0:ℝ) ≤ 19000)).trans (by norm_num))

open Finset

theorem coverage (hk : 1550 ≤ K k) {p : Point} (h : Safe k p 2212 D)
    (hd : ∀ i < 2340, depth k p i ≤ value k c (j+i)+0.000001)
    (hr : ∀ i < 2340, 0.0084 < value k c (j+i))
    (ht : Tube c (j+2212)) : covered (base k) c j D := by
  intro r he
  have ha (i : ℕ) (hi : i < 128) : exp (-(base k)) ≤ |c (j+2212+i)| := by
    rw [exp_neg,base_exp hk, Nat.add_assoc]
    have hm : 1554 ≤ M k := by rw [M_eq]; linarith only [hk]
    refine le_trans (b := 0.0084) ?_ ((hr (2212+i) (by omega)).le.trans
      (div_le_self (abs_nonneg _) (Relay.unit_one hk)))
    rw [inv_le_iff_one_le_mul₀ (by linarith only [hm] : 0 < M k)]
    linarith only [hm]
  have hb : pad (base k) c (j+2212) ≤ 2 := by
    have hh : 0.5 < |c (j+2211)| := lt_of_lt_of_le
      (show 0.5 < value k c (j+2211) by linarith only [hd 2211 (by decide),h.last])
      (div_le_self (abs_nonneg _) (Relay.unit_one hk))
    rw [show j+2212=j+2211+1 by omega,pad,cushion,exp_neg,base_exp hk]
    have hm : 1554 ≤ M k := by rw [M_eq]; linarith only [hk]
    have hv := hh.trans_le (le_max_right ((M k)⁻¹) _)
    apply max_le <;> rw [inv_le_iff_one_le_mul₀ (by linarith only [hv,hm])] <;> linarith only [hv,hm]
  have hl := ht.cone_due (Sharp.log_lower hk).le hb (le_of_not_ge he) ha
  have hf : ∑ i ∈ range 128, Trail.tilt₁ * (0.8697 - log |c (j+2212+i)|/log (M k)) ≤
      Finish.raw k 2212 p := by
    apply sum_le_sum
    intro i hi
    have hh : 2212+i < 2340 := by have := mem_range.mp hi; omega
    rw [Nat.add_assoc]
    apply Finish.compare hk (hr _ hh)
    · exact add_pos_of_nonneg_of_pos (Finish.depth_nn hk _ _) (by norm_num)
    · have hg := hd _ hh
      unfold value at hg
      linarith only [hg]
  rw [← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at hf
  have hd' := (le_max_right _ _).trans h.cost
  rw [div_le_iff₀ (by norm_num [Trail.tilt₁] : (0:ℝ) < 0.85*Trail.tilt₁*128)] at hd'
  unfold Trail.tilt₁ at hf hd'
  rw [base]
  linarith only [hl,hf,hd']

theorem wide_of_safe (hk : 1550 ≤ K k) {p : Point} (h : Safe k p 2212 D)
    (hd : ∀ i < 2340, depth k p i ≤ value k c (j+i)+0.000001) :
    Wide k c j ∧ covered (base k) c j D := by
  have h₁ (i : ℕ) (hi : i < 2340) :
      0.0084 < value k c (j+i) := by linarith only [hd i hi,h.all i hi]
  have hr (i : ℕ) (hi : i < 2340) :
      0.9998 * depth k p i ≤ value k c (j+i) := by linarith only [hd i hi,h.all i hi]
  have h₂ (i : ℕ) (hi : i < 2339) :
      5.4 < value k c (j+i) * value k c (j+(i+1)) := by
    have ht : 0 ≤ 0.9998 * depth k p (i+1) :=
      mul_nonneg (by norm_num) (le_trans (by norm_num) (h.all (i+1) (by omega)).le)
    apply lt_of_lt_of_le _ (mul_le_mul (hr i (by omega)) (hr (i+1) (by omega)) ht
      (by linarith only [hd i (by omega),h.all i (by omega)]))
    rw [mul_mul_mul_comm]
    linarith only [h.pair i (by omega)]
  refine ⟨⟨fun i hi => ?_,fun i hi => h₁ i (by omega),
    fun i hi => h₂ i (by omega),?_⟩,coverage hk h hd h₁ ?_⟩
  · linarith only [hd i (by omega),h.opening i (Or.inr (by omega))]
  · have ht : 0.51 < depth k p 2211 := h.last
    linarith only [ht,hd 2211 (by decide)]
  have hu (i : ℕ) : value k c i ≤ |c i| := div_le_self (abs_nonneg _) (Relay.unit_one hk)
  have hv (m : ℕ) (hm : m < 2340) : 0.9998 * depth k p m ≤ |c (j+m)| :=
    (hr m hm).trans (hu _)
  refine ⟨?_,?_,fun i hi => ?_,fun i hi => ?_⟩
  · rw [show j+2212-1=j+2211 by omega]
    linarith only [hu (j+2211),hd 2211 (by decide),h.last]
  · rw [show j+2212-1=j+2211 by omega]
    have hb := mul_le_mul (hv 2211 (by decide)) (hv 2212 (by decide))
      (mul_nonneg (by norm_num) (le_trans (by norm_num) (h.all 2212 (by decide)).le)) (abs_nonneg _)
    rw [mul_mul_mul_comm] at hb
    linarith only [hb,show 30.2 < depth k p 2211 * depth k p 2212 from h.tip]
  · rw [Nat.add_assoc]
    exact lt_of_lt_of_le (lt_trans (by norm_num) (h₁ (2212+i) (by omega))) (hu _)
  rw [Nat.add_assoc,Nat.add_assoc,← Nat.add_assoc 2212]
  apply lt_of_lt_of_le (h₂ (2212+i) (by omega))
  exact mul_le_mul (hu _) (hu _) (le_trans (by norm_num) (h₁ _ (by omega)).le) (abs_nonneg _)

def fee (k x : ℝ) (j : ℕ) (y : ℝ) := pay k (state k x y j)

theorem pay_fee (hk : 1550 ≤ K k) (hK : K k ≤ 10000) (x : ℝ) (j : ℕ) :
    Pay (fee k x j) := (pay_pay hk hK).comp (state_cont k x j).measurable

theorem robust (h : Sample hk x t a b i j) (hK : K k ≤ 10000) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b)
    (hd : |y-z| ≤ 3*mesh (base k) i) (hf : ¬ Fail k (coeff k x y) j 20)
    (ht : fee k x j z < 1) :
    Wide k (coeff k x y) j ∧ covered (base k) (coeff k x y) j (fee k x j z) := by
  have he (n : ℕ) (hn : n ≤ 2340) : depth k (state k x z j) n ≤
      value k (coeff k x y) (j+n)+0.000001 := by
    rw [at_site]
    linarith only [(abs_le.mp (close h hy hz hd hn)).1]
  have hs := depart_ok hk hK (i:=0) (z:=z) le_rfl (by omega) hf
    (fun n hn => close h hy hz hd (by omega)) le_rfl ht
  exact wide_of_safe hk hs (fun n hn => he n hn.le)

end StandardMapModerateThreshold.Trial

/-!
## A two-sided sample and the common price for the two arms
-/

namespace StandardMapModerateThreshold.Trial

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z t a b r s J : ℝ} {i j : ℕ} {hk : 1550 ≤ K k}
variable {S : Set ℝ} {F : Point → ℝ}

open Zoom (coeff speedAt)
open Motion Glide Slope
open Decay (label slice left right initial)
open Steer (base_exp)
open Relay (Fail)
open Transit (Sample)
variable {c : ℝ} {l : ℕ}

open Later (mirror right_eq flip_dist flip_mem reflected flip_sum)
structure Duo (hk : 1550 ≤ K k) (x t a b : ℝ) (i j l : ℕ) : Prop where
  pair : Pair hk x t i j l
  loc : t ∈ Ico a b
  size : (b-a)*initial k (slice x t) j l ∈ Icc 0.00035 0.00036

theorem Duo.ab (h : Duo hk x t a b i j l) : a < b := h.loc.1.trans_lt h.loc.2

theorem sample_of_scale (hs : Seed hk (slice t x) i j) (ht : t ∈ Icc a b)
    (hi : c ≤ pw (base k) (label i+1)) (hc : speedAt k x t j ≤ c)
    (he : (b-a)*c ∈ Icc 0.00035 0.00036) : Sample hk x t a b i j := by
  have ha := sub_nonneg.mpr (ht.1.trans ht.2)
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  have hh : c ≤ M k * speedAt k x t j := by
    apply hi.trans
    rw [pw_add,show pw (base k) 1 = M k by rw [pw,mul_one,base_exp hk],mul_comm]
    exact mul_le_mul_of_nonneg_left hs.scale.1 hm.le
  refine ⟨hs,ht,?_,?_⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hc ha).trans he.2
  rw [← mul_assoc,mul_comm]
  exact he.1.trans (mul_le_mul_of_nonneg_left hh ha)

theorem Duo.neg (h : Duo hk x t a b i j l) : Sample hk x t a b i j :=
  sample_of_scale h.pair.neg (Ico_subset_Icc_self h.loc) h.pair.scale.2 (le_max_left _ _) h.size

theorem Duo.pos (h : Duo hk x t a b i j l) :
    Sample hk x (mirror k x t) (mirror k x b) (mirror k x a) i l := by
  have hs := h.pair.pos
  rw [right_eq] at hs
  apply sample_of_scale hs (flip_mem k x (Ico_subset_Icc_self h.loc)) h.pair.scale.2
  · rw [initial,right_eq]
    exact le_max_right _ _
  rw [reflected]
  exact h.size

def joint (k x : ℝ) (j l : ℕ) (y : ℝ) :=
  fee k x j y + fee k x l (mirror k x y)

theorem joint_pay (hk : 1550 ≤ K k) (hK : K k ≤ 10000) (x : ℝ) (j l : ℕ) : Pay (joint k x j l) :=
  (pay_fee hk hK x j).add ((pay_fee hk hK x l).comp (measurable_const.sub measurable_id'))

theorem Duo.joint (h : Duo hk x t a b i j l) (hK : K k ≤ 10000) :
    (∫ y in Ico a b, Trial.joint k x j l y) ≤ (b-a)*0.205306 := by
  have hi := (pay_fee hk hK x j).int_on (μ := volume) (S := Ico a b) measure_Ico_lt_top.ne
  have hg : Pay (fun y => fee k x l (mirror k x y)) :=
    (pay_fee hk hK x l).comp (measurable_const.sub measurable_id')
  have he := pay_bound h.pos hK
  rw [reflected] at he
  unfold Trial.joint
  rw [integral_add hi (hg.int_on measure_Ico_lt_top.ne),flip_sum h.ab.le]
  exact (add_le_add (pay_bound h.neg hK) he).trans_eq (by ring)

def matched (k x : ℝ) (j l : ℕ) (y : ℝ) :=
  Wide k (coeff k x y) j ∧ Wide k (coeff k x (mirror k x y)) l ∧
    Slope.matchAt (potential k x) (coeff k x y) (coeff k x (mirror k x y)) j l

def Rare (r : ℝ) (hk : 1550 ≤ K k) :=
  ∀ ⦃x t a b : ℝ⦄ ⦃i j l : ℕ⦄, Duo hk x t a b i j l →
    ∃ J : ℝ → ℝ, Pay J ∧ (∫ y in Ico a b, J y) ≤ (b-a)*r ∧
      ∀ y ∈ Ico a b, matched k x j l y → ∀ z ∈ Ico a b,
        |y-z| ≤ 2*mesh (base k) i → ¬ Fail k (coeff k x y) j 20 →
        ¬ Fail k (coeff k x (mirror k x y)) l 20 → joint k x j l z < 1 → 1 ≤ J z

theorem Rare.tests {A : Deal} (h : Rare r hk) (hK : K k ≤ 10000) (hp₀ : 0.205306+r ≤ s) : Tests A s hk := by
  intro x t i j l hp a b ht he
  have hh : Duo hk x t a b i j l := ⟨hp,ht,he⟩
  obtain ⟨J,hJ,hj,hu⟩ := h hh
  let F := joint k x j l
  have hf : Pay F := joint_pay hk hK _ _ _
  let Z := fun z => min 1 (F z+J z)
  have hz (z : ℝ) : Z z ∈ Icc 0 1 := ⟨le_min zero_le_one (add_nonneg (hf.nn _) (hJ.nn _)),
    min_le_left _ _⟩
  have hz' : Pay Z := ⟨measurable_const.min (hf.meas.add hJ.meas),fun z => (hz z).1,1,
    zero_le_one,fun z => (hz z).2⟩
  have hi := hz'.int_on (μ := volume) (S := Ico a b) measure_Ico_lt_top.ne
  refine ⟨Z,hi,?_,fun z _ => hz z,?_⟩
  · apply (integral_mono hi ((hf.add hJ).int_on measure_Ico_lt_top.ne)
      (fun z => min_le_right _ _)).trans
    rw [integral_add (hf.int_on measure_Ico_lt_top.ne) (hJ.int_on measure_Ico_lt_top.ne)]
    exact (add_le_add (hh.joint hK) hj).trans ((le_of_eq (mul_add _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left hp₀ (sub_nonneg.mpr hh.ab.le)))
  intro y hy z hz₀ hd
  have hy' := Ico_subset_Icc_self hy
  have hz₁ := Ico_subset_Icc_self hz₀
  have h₁ : Selected hk (left (slice x y)) i j := hh.neg.select hy'
  have h₂ : Selected hk (right k (slice x y)) i l := by
    rw [right_eq]; exact hh.pos.select (flip_mem k x hy')
  apply selected hp.hi (hz z).1 h₁ h₂
  intro hs hleft hright
  have hl : Z z = F z + J z := min_eq_right
    ((min_lt_iff.mp hs).resolve_left (lt_irrefl _)).le
  have hj' : J z ≤ Z z := hl.symm ▸ le_add_of_nonneg_left (hf.nn _)
  have hv : F z ≤ Z z := hl.symm ▸ le_add_of_nonneg_right (hJ.nn _)
  have hd₁ : fee k x j z ≤ Z z :=
    (le_add_of_nonneg_right ((pay_fee hk hK x l).nn (mirror k x z))).trans hv
  have hd₂ : fee k x l (mirror k x z) ≤ Z z :=
    (le_add_of_nonneg_left ((pay_fee hk hK x j).nn z)).trans hv
  rw [right_eq] at hright ⊢
  have hd' := hd.trans (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 3)
    (pw_pos (base k) (-label i-2351)).le)
  obtain ⟨hw,hm⟩ := robust hh.neg hK hy' hz₁ hd' hleft (hd₁.trans_lt hs)
  obtain ⟨hw',hm'⟩ := robust hh.pos hK (flip_mem k x hy') (flip_mem k x hz₁)
    ((flip_dist _ _ _ _).trans_le hd') hright (hd₂.trans_lt hs)
  refine ⟨fun hm => ?_,hm.mono hd₁,hm'.mono hd₂⟩
  have heq : v k (slice x y) 0 = potential k x := by rw [v,q_zero]; rfl
  rw [heq] at hm
  exact hs.not_ge ((hu y hy ⟨hw,hw',hm⟩ z hz₀ hd hleft hright (hv.trans_lt hs)).trans hj')

end StandardMapModerateThreshold.Trial
