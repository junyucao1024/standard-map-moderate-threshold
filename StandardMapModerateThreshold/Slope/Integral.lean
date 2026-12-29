module

public import StandardMapModerateThreshold.Slope.Scale
public import StandardMapModerateThreshold.Decay.Integral
public import StandardMapModerateThreshold.Saddle.Average

/-!
# Persistence of an exact witness on a radius-twelve cell
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Slope

open Real MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x : ℝ} {z : ℤ → ℝ}
variable {i j m n l : ℕ} {t r : ℤ}

open Motion Glide
open Steer (base_exp)
open Decay (slice)

variable {r : ℝ}
variable {z : Torus} {hk : 1550 ≤ K k} {A : Deal}

open Decay (v_dist)
open Relay (firstSize)
open Flow
variable {x t r : ℝ} {φ : Field}
local notation "μ₀" => OAI.StandardMapEntropy.area

theorem root_eq (hk : 1550 ≤ K k) : firstSize (base k) = (M k ^ 18)⁻¹ := by
  rw [firstSize,pw_neg,show pw (base k) 18 = M k ^ 18 by
    rw [pw,mul_comm,show (18:ℝ) = ↑(18:ℕ) from by norm_num,exp_natCast_mul,base_exp hk]]

private theorem root_error {D : ℝ} {j m : ℕ} (hd : 1554 ≤ D) (hj : j+m ≤ 16) :
    2*π*D*(D^j*(2*(D^18)⁻¹)) ≤ (D^m)⁻¹ := by
  have hp : 0 < D := by linarith only [hd]
  have ht := pow_le_pow_right₀ (by linarith only [hd] : 1 ≤ D) hj
  rw [pow_add] at ht
  rw [← one_div (D^m),le_div_iff₀ (by positivity)]
  have he : 4*π*(D^j*D^m) ≤ D*D^16 :=
    mul_le_mul (by linarith only [hd,Real.pi_lt_four]) ht (by positivity) hp.le
  calc
    _ = D*(4*π*(D^j*D^m))/D^18 := by ring
    _ ≤ D*(D*D^16)/D^18 := by gcongr
    _ = 1 := by field_simp

theorem v_close (hk : 1550 ≤ K k) (x : ℝ) (hr : |t-r| ≤ 2*firstSize (base k))
    {i : ℤ} (hl : -(12:ℕ) < i) (hu : i < (12:ℕ)) :
    |v k (slice x t) i - v k (slice x r) i| ≤
      if i.natAbs ≤ 5 then (M k ^ 11)⁻¹ else (M k ^ 5)⁻¹ := by
  have hd : 1554 ≤ M k := by rw [M_eq]; linarith only [hk]
  have hp : 0 < M k := by linarith only [hd]
  rw [root_eq hk] at hr
  refine (v_dist (kick_pos hk).le x t r i).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (pow_nonneg hp.le _))
    (by positivity))
  split <;> exact root_error hd (by omega)

theorem support (hk : 1550 ≤ K k) (hf : Admissible k (slice x r) φ 12 12 0)
    (hr : |t-r| ≤ 2*firstSize (base k)) : slice x t ∈ chi k := by
  refine ⟨φ,hf.1,hf.2.1,fun i hl hu => ?_⟩
  have he := hf.exact_step hl hu
  have hs := v_close hk x hr (i := i) hl hu
  rw [residual,show v k (slice x t) i*φ i-φ (i-1)-φ (i+1) =
    (v k (slice x t) i-v k (slice x r) i)*φ i by linear_combination he,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf.2.1 i hl.le hu.le)).trans hs

theorem no_field (A : Deal) (hp : 0 ≤ k) (hn : z ∉ peak k 12 12 0) (n : ℕ) :
    A.best hp n n z = 0 := by
  rcases scores_attained k (A.toWeights.continuous_test hp) (caps 12 n n) z with he |
    ⟨⟨l,r⟩,h,φ,hφ,_⟩
  · exact he
  obtain ⟨⟨hl,_⟩,hr,_⟩ := mem_caps.mp h
  exact (hn ⟨φ,hφ.restrict hl hr (fun _ _ _ => le_rfl)⟩).elim

theorem wage_pay (A : Deal) (hp : 0 ≤ k) (n : ℕ) : Pay (A.wage hp n) := by
  apply Pay.ind _ (peak_measurable ..)
  obtain ⟨C,hc⟩ := (scores k (A.test k) (A.toWeights.continuous_test hp) (caps 12 n n)).bounded
  refine ⟨measurable_const.sup (measurable_const.add
    (measurable_const.mul (best_meas (A:=A) hp n n))),
    fun _ => le_max_of_le_left A.toWeights.limit_nn,
    max A.limit (574.3 + 2*C),le_max_of_le_left A.toWeights.limit_nn,?_⟩
  intro z
  exact max_le_max le_rfl (add_le_add_right (mul_le_mul_of_nonneg_left (hc z) (by norm_num)) _)

end StandardMapModerateThreshold.Slope

/-!
## Expected payment in an initial cell
-/

namespace StandardMapModerateThreshold.Slope

open Real MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x : ℝ} {w z : ℤ → ℝ}
variable {n : ℕ} {a b s : ℤ}

open Motion Glide

variable {w : ℕ → ℝ}
variable {z : Torus} {hk : 1550 ≤ K k} {A : Deal}

open Flow
variable {x a b : ℝ}
local notation "μ₀" => OAI.StandardMapEntropy.area

namespace Deal

variable {W V Z : ℝ → ℝ}

def flat (A : Deal) := max (574.3 + 2*A.reimbursement 0 0 0) A.limit
def earlyRate (A : Deal) := 2*A.rate*1.006/A.scale
def lateRate (A : Deal) := 4704/A.scale
def reward (A : Deal) (w v z : ℝ) := A.flat + A.earlyRate*(w+v) + A.lateRate*z
def price (A : Deal) := A.reward 170.2 170.2 1

theorem reward_bound (A : Deal) (w v z : ℝ) :
    574.3 + 2*A.reimbursement w v z ≤ A.reward w v z := by
  unfold reward flat
  refine le_trans ?_ (add_le_add (add_le_add (le_max_left ..) le_rfl) le_rfl)
  apply le_of_eq
  unfold earlyRate lateRate reimbursement
  ring

theorem flat_nn (A : Deal) : 0 ≤ A.flat :=
  A.toWeights.limit_nn.trans (le_max_right ..)

theorem earlyRate_nn (A : Deal) : 0 ≤ A.earlyRate := by
  have := A.rate_nn
  have := A.scale_pos
  unfold earlyRate; positivity

theorem lateRate_nn (A : Deal) : 0 ≤ A.lateRate := by
  have := A.scale_pos
  unfold lateRate; positivity

theorem lower (A : Deal) {w v z : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    A.flat ≤ A.reward w v z :=
  le_trans (le_add_of_nonneg_right (mul_nonneg A.earlyRate_nn (add_nonneg hw hv)))
    (le_add_of_nonneg_right (mul_nonneg A.lateRate_nn hz))

theorem flat_price (A : Deal) : A.flat ≤ A.price :=
  A.lower (by norm_num) (by norm_num) zero_le_one

theorem mean (A : Deal) (hab : a ≤ b) (hw : Pay W) (hv : Pay V) (hz : Pay Z)
    (hu : (∫ x in Ico a b, W x) ≤ 170.2*(b-a)) (hu' : (∫ x in Ico a b, V x) ≤ 170.2*(b-a))
    (hc : (∫ x in Ico a b, Z x) ≤ b-a) :
    IntegrableOn (fun x => A.reward (W x) (V x) (Z x)) (Ico a b) ∧
    (∫ x in Ico a b, A.reward (W x) (V x) (Z x)) ≤ A.price*(b-a) := by
  have hd := integrableOn_const (C := A.flat) (s := Ico a b) (μ := volume) measure_Ico_lt_top.ne
  have h₁ := hw.int_on (S := Ico a b) (μ := volume) measure_Ico_lt_top.ne
  have h₂ := hv.int_on (μ := volume) (S := Ico a b) measure_Ico_lt_top.ne
  have h₃ := hz.int_on (μ := volume) (S := Ico a b) measure_Ico_lt_top.ne
  have hwv : IntegrableOn (fun x => W x + V x) (Ico a b) := h₁.add h₂
  have h₄ : IntegrableOn (fun x => A.flat + A.earlyRate*(W x+V x)) (Ico a b) :=
    hd.add (hwv.const_mul A.earlyRate)
  refine ⟨h₄.add (h₃.const_mul A.lateRate),?_⟩
  unfold price reward
  rw [integral_add h₄ (h₃.const_mul _),integral_add hd (hwv.const_mul _),
    integral_const_mul,integral_const_mul,integral_add h₁ h₂,setIntegral_const,
    volume_real_Ico,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hu hu') A.earlyRate_nn,
    mul_le_mul_of_nonneg_left hc A.lateRate_nn]

end Deal

theorem wage_le {W V Z : ℝ} (hf : A.limit ≤ A.flat)
    (h : Estimate A hk n n z W V Z) (hp : 0 ≤ k) :
    A.wage hp n z ≤ A.reward W V Z := by
  have ht := A.lower h.countLeft.pos h.countRight.pos h.pos
  rw [Saddle.Weights.wage]
  by_cases hz : z ∈ chi k
  · rw [indicator_of_mem hz]
    refine max_le (hf.trans ht) ?_
    apply le_trans _ (A.reward_bound ..)
    exact add_le_add_right (mul_le_mul_of_nonneg_left (h.best_le hp) (by norm_num)) _
  rw [indicator_of_notMem hz]
  exact A.flat_nn.trans ht

def Deal.bill (A : Deal) (k : ℝ) := (chi k).indicator (fun _ => A.price)

theorem Deal.bill_pay (A : Deal) (k : ℝ) : Pay (A.bill k) :=
  (pay_const (A.flat_nn.trans A.flat_price)).ind (peak_measurable ..)

theorem wage_quiet (A : Deal) (hf : A.limit ≤ A.flat) (hp : 0 ≤ k)
    (hn : z ∉ peak k 12 12 0) (n : ℕ) : A.wage hp n z ≤ A.bill k z := by
  rw [Saddle.Weights.wage,Deal.bill]
  by_cases hz : z ∈ chi k
  · rw [indicator_of_mem hz,indicator_of_mem hz]
    apply max_le (hf.trans A.flat_price)
    change 574.3+2*A.best hp n n z ≤ A.price
    rw [no_field A hp hn]
    apply le_trans _ A.flat_price
    have := A.net_nn
    have := A.rate_nn
    have := A.scale_pos
    rw [Deal.flat,mul_zero]
    apply le_trans _ (le_max_left ..)
    apply add_le_add le_rfl
    have := A.advance_nn
    unfold Deal.reimbursement; positivity
  rw [indicator_of_notMem hz,indicator_of_notMem hz]

end StandardMapModerateThreshold.Slope

/-!
## Reducing the full peak wage to one short two-arm test
-/

namespace StandardMapModerateThreshold.Slope

open Real MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x : ℝ} {p g : ℤ → ℝ}
variable {n : ℕ} {a b t r : ℤ}

open Motion Glide
open Steer (base_rule)
open Decay (slice)

variable {r : ℝ}
variable {hk : 1550 ≤ K k} {A : Deal}

open Decay (cells torus_integral slice_meas)
open Relay (firstSize early_payment)
open Flow
variable {x a b t r p : ℝ} {φ : Field}
local notation "μ₀" => OAI.StandardMapEntropy.area

theorem cell_price (hK : K k ≤ 10000) (hr : Risk A p) (hf : A.limit ≤ A.flat) (ht : Tests A p hk)
    (hp : 0 ≤ k) (n : ℕ) (x : ℝ) (hl : firstSize (base k) ≤ b-a)
    (hs : b-a ≤ 2*firstSize (base k)) :
    (∫ t in Ico a b, A.wage hp n (slice x t)) ≤ ∫ t in Ico a b, A.bill k (slice x t) := by
  have hi := ((wage_pay A hp n).comp (slice_meas x)).int_on (S := Ico a b)
    (μ := volume) measure_Ico_lt_top.ne
  by_cases hu : ∃ r ∈ Ico a b, slice x r ∈ peak k 12 12 0
  · obtain ⟨r,h₁,φ,h₂⟩ := hu
    have he := early_payment hK hk
    obtain ⟨W,hw,hw',hu⟩ := he x a b hl n
    obtain ⟨V,hv,hv',hu'⟩ := he.reflect x hl n
    obtain ⟨Z,hz,hz',hc⟩ := ht.fund hr x n hl
    have hab := h₁.1.trans h₁.2.le
    obtain ⟨h₃,h₄⟩ := A.mean hab hw hv hz hu hu' hc
    have hh (t) (hm : t ∈ Ico a b) : A.bill k (slice x t) = A.price := by
      apply indicator_of_mem
      exact support hk h₂ (abs_le.mpr (by
        constructor <;> linarith only [hm.1,hm.2,h₁.1,h₁.2,hs]))
    rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ => A.price) hh,setIntegral_const,
      volume_real_Ico,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul,mul_comm]
    refine le_trans (setIntegral_mono_on hi h₃ measurableSet_Ico ?_) h₄
    intro t hm
    exact wage_le (hk := hk) hf ⟨hw' t hm,hv' t hm,hz.nn t,hz' t hm⟩ hp
  refine setIntegral_mono_on hi (((A.bill_pay k).comp (slice_meas x)).int_on
    measure_Ico_lt_top.ne) measurableSet_Ico fun t hm => ?_
  exact wage_quiet A hf hp (fun h => hu ⟨t,hm,h⟩) n

theorem fee_bound (hK : K k ≤ 10000) (hr : Risk A p) (hf : A.limit ≤ A.flat) (ht : Tests A p hk)
    (hp : 0 ≤ k) (n : ℕ) :
    2000^2*Saddle.fee A.toWeights hp n ≤ A.price * Low.mass (chi k) := by
  have hm : firstSize (base k) ≤ 1 - 0 := by
    rw [sub_zero,← pw_zero (base k)]
    exact (base_rule hk).mono (by norm_num)
  have hu := torus_integral (wage_pay A hp n) (A.bill_pay k) fun x =>
    cells (pw_pos _ _) hm ((wage_pay A hp n).comp (slice_meas x))
      ((A.bill_pay k).comp (slice_meas x)) (fun _ _ => cell_price hK hr hf ht hp n x)
  rw [Deal.bill,integral_indicator_const _ (show MeasurableSet (chi k) from peak_measurable ..),
    smul_eq_mul] at hu
  unfold Saddle.fee Low.mass
  linarith only [hu]

end StandardMapModerateThreshold.Slope
