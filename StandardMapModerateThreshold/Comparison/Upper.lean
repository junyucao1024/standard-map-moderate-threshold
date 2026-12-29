module

public import StandardMapModerateThreshold.Comparison.Region
public import StandardMapModerateThreshold.Runs.Scaled

/-!
# Parametric costs after scaling the derivative
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Region

open MeasureTheory Survey

variable {k Y Z E : ℝ}

open OAI.StandardMapEntropy
open Large (amount scale)
open Runs Trail Budget
local notation "μ₀" => OAI.StandardMapEntropy.area
variable {C L d : ℝ}

theorem return_bounds (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (h : ReturnBudget k d)
    (hy : 2000^2 * daily 102 d tilt₁ 0.0255 ≤ Y)
    (hz : 2000^2 * daily 102 d tilt₂ 0.0152 ≤ Z) :
    2000^2 * fullMean k ≤ Y ∧ 2000^2 * cutMean k ≤ Z := by
  have ha := lawA hk hu
  have hb := lawB hk hu
  have ht := quote ha (h.price ha) off₁.pos off₁.nonneg
  have hw := quote hb (h.price hb) off₂.pos off₂.nonneg
  exact ⟨(mul_le_mul_of_nonneg_left ht.le (by norm_num : (0:ℝ) ≤ 2000^2)).trans hy,
    (mul_le_mul_of_nonneg_left hw.le (by norm_num : (0:ℝ) ≤ 2000^2)).trans hz⟩

private theorem factor {a b : ℝ} (hl : L ≤ K k) (hs : 0 ≤ a)
    (hb : 1550*K k*(a+11.095*(μ₀).real (chi k)) ≤ C)
    (hm : 0 < L) (ht : 2000^2*C ≤ 1550*L*b) :
    2000^2*a+11.095*Low.mass (chi k) ≤ b := by
  have he := mul_le_mul_of_nonneg_right (show 1550*L ≤ 1550*K k by linarith only [hl])
    (add_nonneg hs (mul_nonneg (by norm_num : (0:ℝ) ≤ 11.095)
      (show 0 ≤ (μ₀).real (chi k) from measureReal_nonneg)))
  apply le_of_mul_le_mul_left _ hm
  unfold Low.mass
  linarith only [he.trans hb,ht]

theorem physical_costs (hK : 3130 ≤ K k) (hu : K k ≤ 10000)
    (hl : L ≤ K k) (hm : 0 < L) (hd : 0 ≤ d) (hs : 1550 ≤ d*Large.scale k)
    (he : 2000^2*(27+26.49*d) ≤ 1550*L*E)
    (hc : 2000^2*(16.95+26.49*d) ≤ 1550*L*C) :
    Bridge.charge k + 11.095*Low.mass (chi k) ≤ E ∧ Short k C := by
  have hk := preliminary hK
  have fee {a : ℝ} {S : Set Torus} (h : amount (Large.scale k*K k) S ≤ a) :
      1550*K k*(μ₀).real S ≤ d*a := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h hd)
    rw [amount,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs (by linarith only [hk])) measureReal_nonneg
  have hw := fee (Trim.W.wide_bound hK)
  have hr := fee (Trim.W.radius_bound hK)
  have ht := fee (radius_five hK)
  exact ⟨factor hl (integral_nonneg fun _ => Bond.physical_nn hk)
      (by linarith only [KernelMean.price_bound hk hu,hr,ht,hd]) hm he,
    factor hl (integral_nonneg fun _ => Trim.effective_nn hk)
      (by linarith only [Trim.price_bound hk hu,hw,hr,ht,hd]) hm hc⟩

end StandardMapModerateThreshold.Region

/-!
## Loss bound from 3130 to 10000
-/

namespace StandardMapModerateThreshold.Region

open MeasureTheory Survey

variable {k : ℝ}

open Slope

/-- Coefficients for the moderate-kick comparison. The fields below check
the linear constraints before this choice is used in the crossing test. -/
def upperDeal : Deal where
  x := 0.1601075
  α := 0.4137057
  β := 0.3914916
  γ := 0.0168001
  c := 0.0346952
  rate := 1.078254
  net := 0.635
  scale := 3.259701
  xn := by norm_num
  xu := by norm_num
  ratio := by norm_num
  an := by norm_num
  au := by norm_num
  bn := by norm_num
  cn := by norm_num
  cu := by norm_num
  split := by norm_num
  slope := by norm_num
  rate_nn := by norm_num
  net_nn := by norm_num
  room := by norm_num
  scale_pos := by norm_num
  head := by norm_num
  track := by norm_num
  rows := by norm_num
  time := by norm_num

theorem upperDeal_flat : upperDeal.limit ≤ upperDeal.flat := by
  norm_num [Saddle.Weights.limit,Deal.flat,Deal.reimbursement,Deal.advance,upperDeal]

def upperDealRisk : Risk upperDeal 0.299196 :=
  Risk.discrete upperDeal (h:=0.635) (q:=1/(1+0.635)) (d:=0.443254) rfl (by norm_num [upperDeal])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Decay.discount])

theorem upperDeal_price : upperDeal.price ≤ 3178.63 := by
  norm_num [upperDeal,Deal.price,Deal.reward,Deal.flat,Saddle.Weights.limit,Deal.earlyRate,Deal.lateRate,
    Deal.reimbursement,Deal.advance]

theorem upperBudget : Steer.Limits 167.07 90.7 (90.7+39.57) 0.294 93164 85560 := by
  constructor <;> norm_num [Steer.fraction,Steer.enlargedLimit,Steer.projected,
    Balance.gain,fixed]

theorem upperTest (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 0.294) :
    cost upperDeal 167.07 90.7 39.57 31.29 93164 85560 p < 35200*upperDeal.x := by
  have he := mul_le_mul_of_nonneg_right upperDeal_price hp.1
  unfold cost Saddle.expenses
  dsimp only
  generalize upperDeal.price = z at he ⊢
  norm_num [upperDeal]
  linarith only [hp.2,he]

theorem upper_control (hl : 3130 ≤ K k) (hu : K k ≤ 10000) : LossControl k := by
  have hk : 1550 ≤ K k := by linarith only [hl]
  have hs := scale_floor hl
  have hp := Low.peak_mass hl
  have hs' : 1550 ≤ 0.79234*Large.scale k := by linarith only [hs]
  obtain ⟨he,hc⟩ := physical_costs (E:=39.57) (C:=31.29) hl hu hl (by norm_num)
    (by norm_num : (0:ℝ) ≤ 0.79234) hs' (by norm_num) (by norm_num)
  have hr : Runs.ReturnBudget k 7.325 :=
    Runs.ReturnBudget.of_lower (C:=0.12355) (D:=0.12138) (t:=6.1289) hl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hyz := return_bounds (Y:=167.07) (Z:=90.7) hk hu hr
    (by norm_num [Trail.daily,Trail.rate,Trail.tilt₁,Runs.coin,Runs.gapPrice])
    (by norm_num [Trail.daily,Trail.rate,Trail.tilt₂,Runs.coin,Runs.gapPrice])
  exact control hl hu upperDealRisk upperDeal_flat
    ⟨hyz.1,hyz.2,he,hp⟩ hc upperBudget upperTest

end StandardMapModerateThreshold.Region
