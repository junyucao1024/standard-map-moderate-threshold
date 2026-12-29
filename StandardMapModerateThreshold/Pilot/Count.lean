module

public import StandardMapModerateThreshold.Pilot.Score
public import StandardMapModerateThreshold.Pressure.Trade

/-!
# Two-sided charge for the loss of admissible dates
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Pilot

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z t a b s B : ℝ} {i j n : ℕ} {hk : 1550 ≤ K k}
variable {S : Set ℝ} {g : ℝ → ℝ}

open Zoom (state coeff state_cont)
open Trial (Duo matched joint)
open Later (mirror flip_mem flip_dist reflected flip_sum)
open Relay (Fail)
open Motion Slope Cover
variable {l : ℕ}

theorem tangent (x : ℝ) : 10.877*(x-1.4) ≤ exp x := by
  rcases le_total (x-1.4) 0 with hh|hh
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hh).trans (exp_pos x).le
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (x-2.4)) (exp_pos 2.4).le
  rw [← exp_add,add_sub_cancel,show x-2.4+1=x-1.4 by ring] at he
  have hc : 10.877 ≤ exp 2.4 := by
    rw [show (2.4:ℝ) = 1+1+0.4 by norm_num,exp_add,exp_add,← sq]
    exact le_trans (by norm_num) (mul_le_mul
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 2)
      (quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.4)) (by norm_num) (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_right hc hh).trans he

theorem depth_cost (n : ℕ) (hf : 0.0745*x ≤ 60.36032+s) (hg : 0.0745*y ≤ 60.36032+t)
    (hd : 2150 ≤ 5*(n:ℝ)+(x+y)) :
    26.995 ≤ exp (0.03665*n) + 1.07018*(s+t) := by
  linarith only [hf,hg,hd,tangent (0.03665*n)]

def charge (k x : ℝ) (j : ℕ) (y : ℝ) := pay k (state k x y j)

theorem paid_charge (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (x : ℝ) (j : ℕ) :
    Pay (charge k x j) := (pay_pay hk hu).comp (state_cont k x j).measurable

def total (k x : ℝ) (j l : ℕ) (z : ℝ) :=
  charge k x j z + charge k x l (mirror k x z)

theorem paid_total (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (x : ℝ) (j l : ℕ) : Pay (total k x j l) :=
  (paid_charge hk hu x j).add
    ((paid_charge hk hu x l).comp (measurable_const.sub measurable_id'))

theorem total_price (ha : Allow k B) (h : Duo hk x t a b i j l) (hu : K k ≤ 10000) :
    (∫ z in Ico a b, total k x j l z) ≤ (b-a) * (0.31+2.938*B) := by
  have hi := (paid_charge hk hu x j).int_on (μ := volume) (S := Ico a b) measure_Ico_lt_top.ne
  have hg : Pay (fun y => charge k x l (mirror k x y)) :=
    (paid_charge hk hu x l).comp (measurable_const.sub measurable_id')
  have he := pay_bound ha h.pos hu
  rw [reflected] at he
  unfold total
  rw [integral_add hi (hg.int_on measure_Ico_lt_top.ne),flip_sum h.ab.le]
  exact (add_le_add (pay_bound ha h.neg hu) he).trans_eq (by ring)

def loss (k x : ℝ) (j l : ℕ) (y : ℝ) :=
  scoreAll k (coeff k x y) j + scoreAll k (coeff k x (mirror k x y)) l

theorem loss_nn (k x : ℝ) (j l : ℕ) (y : ℝ) : 0 ≤ loss k x j l y :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Meter.count_pay.nn _)
    (Finset.sum_nonneg fun _ _ => Meter.count_pay.nn _)

def live (k x : ℝ) (j l : ℕ) (y : ℝ) := matched k x j l y ∧
  ¬ Fail k (coeff k x y) j 20 ∧ ¬ Fail k (coeff k x (mirror k x y)) l 20

def set (k x a b : ℝ) (i j l : ℕ) :=
  {z : ℝ | joint k x j l z < 1 ∧ ∃ y ∈ Ico a b, live k x j l y ∧ |y-z| < 3*mesh (base k) i}

theorem borel (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (x a b : ℝ) (i j l : ℕ) :
    MeasurableSet (set k x a b i j l) := by
  refine (measurableSet_lt (Trial.joint_pay hk hu x j l).meas measurable_const).inter
    (show IsOpen {z : ℝ | ∃ y ∈ Ico a b, live k x j l y ∧ |y-z| < 3*mesh (base k) i} from ?_).measurableSet
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨y,hy,hs,hd⟩
  have he := isOpen_lt (show Continuous (fun z => |y-z|) by fun_prop) continuous_const
    (g := fun _ => 3*mesh (base k) i)
  filter_upwards [he.mem_nhds (show z ∈ _ from hd)] with w hw using ⟨y,hy,hs,hw⟩

def audit (k x a b : ℝ) (i j l : ℕ) := (set k x a b i j l).indicator
  (fun z => max 0 (26.995 - 1.07018*total k x j l z))

theorem paid_audit (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (x a b : ℝ) (i j l : ℕ) :
    Pay (audit k x a b i j l) := by
  have ht := paid_total hk hu x j l
  refine Pay.ind ?_ (borel hk hu _ _ _ _ _ _)
  exact ⟨measurable_const.max (measurable_const.sub (measurable_const.mul ht.meas)),
    fun _ => le_max_left _ _,26.995,by norm_num,fun z => max_le (by norm_num)
      (sub_le_self _ (mul_nonneg (by norm_num) (ht.nn _)))⟩

theorem depth_rate : 0.964 * exp 0.03665 ≤ 1 := by
  have he := exp_bound' (by norm_num : (0:ℝ) ≤ 0.03665) (by norm_num) (by decide : 0 < 5)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith only [he]

theorem witness (h : Duo hk x t a b i j l) (hu : K k ≤ 10000) (hz : z ∈ Ico a b)
    (ha : 1 < balance (audit k x a b i j l) 0.964 n z) :
    ∃ y ∈ Ico a b, matched k x j l y ∧ |y-z| < 3*mesh (base k) i ∧
      5*(n:ℝ)+loss k x j l y < 2150 := by
  have hn := pos_of_balance (paid_audit hk hu x a b i j l) (zero_lt_one.trans ha)
  have hm : z ∈ set k x a b i j l := by
    by_contra hc
    rw [audit,indicator_of_notMem hc] at hn
    exact lt_irrefl _ hn
  obtain ⟨hj,y,hy,⟨hs,hf,hg⟩,hd⟩ := id hm
  refine ⟨y,hy,hs,hd,lt_of_not_ge fun he => ?_⟩
  have ht₁ := (le_add_of_nonneg_right ((Trial.pay_fee hk hu x l).nn (mirror k x z))).trans_lt hj
  have ht₂ := (le_add_of_nonneg_left ((Trial.pay_fee hk hu x j).nn z)).trans_lt hj
  have h₁ := estimate h.neg hu (Ico_subset_Icc_self hy) (Ico_subset_Icc_self hz) hd.le hf ht₁
  have h₂ := estimate h.pos hu (flip_mem k x (Ico_subset_Icc_self hy))
    (flip_mem k x (Ico_subset_Icc_self hz)) ((flip_dist k x y z).trans_le hd.le) hg ht₂
  have ht : 26.995 ≤ exp (0.03665*n)+1.07018*total k x j l z :=
    depth_cost n h₁ h₂ he
  have hu : audit k x a b i j l z ≤ exp (0.03665*n) := by
    rw [audit,indicator_of_mem hm]
    exact max_le (exp_pos _).le (sub_le_iff_le_add.mpr ht)
  apply ha.not_ge
  apply (mul_le_mul_of_nonneg_left hu (pow_nonneg (by norm_num : (0:ℝ) ≤ 0.964) n)).trans
  rw [mul_comm 0.03665,exp_natCast_mul,← mul_pow]
  exact pow_le_one₀ (by positivity) depth_rate

end StandardMapModerateThreshold.Pilot

/-!
## Price of a sequence of paired exclusions
-/

namespace StandardMapModerateThreshold.Pilot

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z t u a b r s B J : ℝ} {i j n m : ℕ} {hk : 1550 ≤ K k}
variable {P : Set ℝ}

open Trial (Duo matched)
open Motion Slope Cover
variable {l : ℕ}
variable {d m : ℝ}

def test (k x a b : ℝ) (j l : ℕ) (y e d r : ℝ) :=
  ∀ s, y ∈ Icc (s-e) (s+r+e) →
    ∃ J : ℝ → ℝ, Pay J ∧ (∫ u in Ico s (s+r), J u) ≤ (0.964-d)*r ∧
      ∀ z ∈ Ico a b, matched k x j l z → ∀ w ∈ Ico s (s+r), |w-z| ≤ d*r+e → 1 ≤ J w

structure Tests (k x a b : ℝ) (i j l : ℕ) (m d y : ℝ) (V : ℕ → ℝ) : Prop where
  floor : ∀ n : ℕ, 5*n+loss k x j l y < 2150 → m ≤ V n
  cap : 5*(0:ℝ)+loss k x j l y < 2150 → V 0 ≤ 0.001*(b-a)
  step : ∀ n : ℕ, 5*(↑(n+1:ℕ):ℝ)+loss k x j l y < 2150 → 1.0001 * V (n+1) ≤ d*V n
  bound : ∀ n : ℕ, 5*n+loss k x j l y < 2150 →
    test k x a b j l y (3*mesh (base k) i) d (V n)

def Exclusions (hk : 1550 ≤ K k) :=
  ∀ ⦃x t a b : ℝ⦄ ⦃i j l : ℕ⦄, Duo hk x t a b i j l →
    ∃ m d : ℝ, 0 < m ∧ 0 < d ∧ ∀ y ∈ Ico a b, matched k x j l y →
      ∃ V, Tests k x a b i j l m d y V

theorem member (ha : 0 < audit k x a b i j l z) : z ∈ set k x a b i j l := by
  by_contra hh
  rw [audit,indicator_of_notMem hh] at ha
  exact lt_irrefl _ ha

theorem shield (ht : test k x a b j l y (3*mesh (base k) i) d r)
    (hz : z ∈ Icc s u) (hu : u ≤ s+r) (hd : |y-z| < 3*mesh (base k) i) :
    Shield (audit k x a b i j l) s u r d 0.964 := by
  obtain ⟨f,hf,hm,he⟩ := ht s
    ⟨by linarith only [hz.1,(abs_lt.mp hd).1],by linarith only [hz.2,hu,(abs_lt.mp hd).2]⟩
  refine ⟨f,hf,hm,?_⟩
  intro w _ hw v hv h
  obtain ⟨_,q,hq,⟨hq',_⟩,hn⟩ := member hw
  refine he q hq hq' v hv ((abs_sub_le _ w _).trans (add_le_add h ?_))
  rw [abs_sub_comm]; exact hn.le

theorem ordered (hK : K k ≤ 10000) (h : Duo hk x t a b i j l) (hm : 0 < m) (hd : 0 < d)
    (he : ∀ y ∈ Ico a b, matched k x j l y → ∃ V, Tests k x a b i j l m d y V) :
    (∫ z in Ico a b, audit k x a b i j l z) ≤ 1.001*(b-a) := by
  let f := audit k x a b i j l
  have hh (z : ℝ) : ∃ V : ℕ → ℝ, ∀ n, z ∈ Ico a b → 1 < balance f 0.964 n z →
      m ≤ V n ∧ (n = 0 → V n ≤ 0.001*(b-a)) ∧
      (n ≠ 0 → 1.0001*V n ≤ d*V (n-1)) ∧
      ∀ s u, z ∈ Icc s u → u ≤ s + V n → Shield f s u (V n) d 0.964 := by
    by_cases hz : z ∈ Ico a b ∧ 1 < f z
    · have h₀ : 1 < balance f 0.964 0 z := by simpa [balance] using hz.2
      have hl (n : ℕ) (ha : 1 < balance f 0.964 n z) : n < 480 := by
        obtain ⟨y,_,_,_,ht⟩ := witness h hK hz.1 ha
        have : (n:ℝ) < 480 := by linarith only [ht,loss_nn k x j l y]
        exact_mod_cast this
      let N := Nat.findGreatest (fun n => 1 < balance f 0.964 n z) 480
      have ha : 1 < balance f 0.964 N z := Nat.findGreatest_spec (P := fun n => 1 < balance f 0.964 n z) (Nat.zero_le 480) h₀
      obtain ⟨y,hy,hs,hyz,hp⟩ := witness h hK hz.1 ha
      obtain ⟨V,hv⟩ := he y hy hs
      refine ⟨V,fun n _ hu => ?_⟩
      have hn : n ≤ N := Nat.le_findGreatest (P := fun n => 1 < balance f 0.964 n z) (hl n hu).le hu
      have ht : 5*n+loss k x j l y < 2150 :=
        lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn)
          (by norm_num : (0:ℝ) ≤ 5)) _) hp
      refine ⟨hv.floor _ ht,?_,?_,fun s u hz hu => shield (hv.bound n ht) hz hu hyz⟩
      · rintro rfl
        exact hv.cap (by simpa using ht)
      intro hn
      cases n with
      | zero => contradiction
      | succ n => exact hv.step n ht
    refine ⟨fun _ => 0,fun n hz' he => (hz ⟨hz',?_⟩).elim⟩
    exact he.trans_le (mul_le_of_le_one_left ((paid_audit hk hK x a b i j l).nn z)
      (pow_le_one₀ (by norm_num) (by norm_num)))
  choose V hV using hh
  have ho : Ordered f a b m d 0.964 (fun n z => V z n) 480 := by
    refine ⟨paid_audit hk hK _ _ _ _ _ _,by norm_num,by norm_num,hd,hm,?_,?_,?_,?_⟩
    · intro z hz
      apply le_of_not_gt
      intro he
      obtain ⟨y,_,_,_,ht⟩ := witness h hK hz he
      norm_num at ht
      linarith only [ht,loss_nn k x j l y]
    · intro n _ z hz he; exact (hV z n hz he).1
    · intro n _ z hz he; exact (hV z (n+1) hz he).2.2.1 (by omega)
    intro n _ z hz he s u _ _ hz' _ hu _
    exact (hV z n hz he).2.2.2 s u hz' hu
  have ha := ho.bound h.ab.le (mul_pos (by norm_num : (0:ℝ) < 0.001) (sub_pos.mpr h.ab))
    (fun z hz he => (hV z 0 hz (by simpa [balance] using he)).2.1 rfl)
  exact ha.trans_eq (by ring)

theorem Exclusions.rare (hx : Exclusions hk) (hK : K k ≤ 10000)
    (ha : Allow k B) (hr : 1.001+1.07018*(0.31+2.938*B) ≤ 26.995*r) : Trial.Rare r hk := by
  intro x t a b i j l h
  obtain ⟨m,d,hm,hd,he⟩ := hx h
  let E := set k x a b i j l
  let J := E.indicator (fun _ => (1:ℝ))
  have hj : Pay J := (pay_const zero_le_one).ind (borel hk hK _ _ _ _ _ _)
  refine ⟨J,hj,?_,?_⟩
  · have hf := paid_audit hk hK x a b i j l
    have ht := paid_total hk hK x j l
    have h₁ := ordered hK h hm hd he
    have h₂ := total_price ha h hK
    have hb (z : ℝ) : 26.995*J z ≤ audit k x a b i j l z + 1.07018*total k x j l z := by
      by_cases hz : z ∈ E
      · rw [show J z = 1 from indicator_of_mem hz _,audit,indicator_of_mem hz,mul_one]
        exact sub_le_iff_le_add.mp (le_max_right _ _)
      rw [show J z = 0 from indicator_of_notMem hz _,mul_zero]
      exact add_nonneg (hf.nn _) (mul_nonneg (by norm_num) (ht.nn _))
    have h₃ := integral_mono (μ := volume.restrict (Ico a b))
      (Integrable.const_mul (hj.int_on measure_Ico_lt_top.ne) _)
      (Integrable.add (hf.int_on measure_Ico_lt_top.ne)
        (Integrable.const_mul (ht.int_on measure_Ico_lt_top.ne) _)) hb
    simp only [Pi.add_apply] at h₃
    rw [integral_const_mul,integral_add (hf.int_on measure_Ico_lt_top.ne)
        (Integrable.const_mul (ht.int_on measure_Ico_lt_top.ne) _),integral_const_mul] at h₃
    linarith only [h₁,h₂,h₃,h.ab,mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h.ab.le)]
  intro y hy hs z _ hz h₁ h₂ ht'
  have ht : z ∈ E := ⟨ht',y,hy,⟨hs,h₁,h₂⟩,hz.trans_lt
    (mul_lt_mul_of_pos_right (by norm_num) (pw_pos _ _))⟩
  exact (show J z = 1 from indicator_of_mem ht _).ge

theorem Exclusions.tests {A : Deal} (hx : Exclusions hk) (hK : K k ≤ 10000) :
    Slope.Tests A 0.299196 hk :=
  (hx.rare hK (anytime hk hK) (r:=0.09389) (by norm_num)).tests hK (by norm_num)

end StandardMapModerateThreshold.Pilot
