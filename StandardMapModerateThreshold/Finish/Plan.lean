module

public import StandardMapModerateThreshold.Meter.Moment

/-!
# A bounded logarithmic score for the last part of an arm
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Finish

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x : ℝ}

open Meter Ledger Ledger.Policy Budget Trail
variable {hk : 1550 ≤ K k} {hu : K k ≤ 10000}

def plan : Policy := {planA with rd:=0.00255, rh:=0.00555}

theorem valid : plan.Valid := by
  constructor <;> norm_num [plan,planA,direct,hcharge,rise,shift,head,extraW,main,ArcStep.price,ArcStep.amount]

theorem reserve : Reserve plan 0.4 := by
  constructor <;> norm_num [plan,planA,direct,hcharge,rise,shift,head,extraW,main,ArcStep.price,ArcStep.amount,
    Policy.gap,spare,tariff]

theorem rule (hk : 1550 ≤ K k) (hu : K k ≤ 10000) : plan.Rule k wtA := by
  have h := ruleA hk hu
  exact ⟨valid,hk,hu,h.top,h.all,h.low,h.bot,h.cap,h.central,h.trough,h.left,h.right,h.iw,h.id,h.ic,h.avg,h.discount⟩

def point (k x : ℝ) :=
  min 0.6 (tilt₁ * (log (max 1 (1554/x))/log (M k) - 0.13))

theorem point_fit (hk : 1550 ≤ K k) (x : ℝ) : exp (point k x) ≤ wtA x :=
  (exp_le_exp.mpr (min_le_right _ _)).trans
    (fit hk (by norm_num : (0:ℝ) ≤ 0.05) discountA le_rfl)

theorem point_cap (k x : ℝ) : exp (point k x) ≤ 1.88 := by
  apply (exp_le_exp.mpr (min_le_left _ _)).trans
  refine (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 5)).trans ?_
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem shared_cap (hk : 1550 ≤ K k) (x : ℝ) :
    exp (point k x) ≤ 1.88 * share x := by
  rcases le_or_gt x 1.38 with hx|hx
  · rw [share,ite_eq_left hx,mul_one]
    exact point_cap k x
  have ht : max 1 (1554/x) ≤ M k := by
    rw [M_eq]
    exact max_le (by linarith only [hk])
      ((div_le_self (by norm_num : (0:ℝ) ≤ 1554) (by linarith only [hx])).trans
        (by linarith only [hk]))
  have hu := div_le_one_of_le₀ (log_le_log (by positivity) ht)
    (by linarith only [Sharp.log_lower hk] : 0 ≤ log (M k))
  have he : point k x ≤ 0.32 := by
    unfold point tilt₁
    exact min_le_of_right_le (by linarith only [hu])
  rw [share,ite_eq_right hx.not_ge]
  refine (exp_le_exp.mpr he).trans ((exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 5)).trans ?_)
  norm_num [Finset.sum_range_succ,Nat.factorial]

def game (hk : 1550 ≤ K k) : Program :=
  ⟨plan,wtA,0.4,1.74,point k,1.88,rfl,rfl,rfl,0.9,by norm_num,
    by norm_num [plan,planA],by norm_num [plan,planA],reserve,
    by norm_num,by norm_num,point_fit hk,shared_cap hk⟩

end StandardMapModerateThreshold.Finish
