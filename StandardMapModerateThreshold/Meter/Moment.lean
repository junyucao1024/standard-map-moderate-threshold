module

public import StandardMapModerateThreshold.Meter.Account

/-!
# Decomposition at the next one- or two-step branch
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Meter

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x z b w u : ℝ} {f : ℝ → ℝ}

open Ledger Ledger.Policy
variable {p : Policy} {W : ℝ → ℝ} {n j : ℕ}
open Gate (zone)
open Signal (Live)

local notation "μ₀" => OAI.StandardMapEntropy.area

structure Program where
  policy : Policy
  W : ℝ → ℝ
  stake : ℝ
  charge : ℝ
  score : ℝ → ℝ
  cap : ℝ
  hl : policy.l = 54
  hj : policy.j = 5.65
  hw : policy.w = 0.05
  initial : ℝ
  small : 0 ≤ initial
  seed : initial ≤ policy.f
  pair : initial ≤ policy.f * policy.f
  reserve : Reserve policy stake
  nn : 0 ≤ charge
  price : cap ≤ stake * charge * 2.71828
  fits : ∀ x, exp (score x) ≤ W x
  bound : ∀ x, exp (score x) ≤ cap * share x

namespace Program

variable (A : Program)

def opening (k : ℝ) (n : ℕ) := (walk A.policy k A.stake A.W n).top
def entry (k : ℝ) (n : ℕ) := A.opening k n + stop k A.stake 5.65
def resume (k : ℝ) (n : ℕ) := (walk A.policy k A.stake A.W n).mid

theorem paid (h : A.policy.Rule k A.W) (n : ℕ) :
    Loans A.policy k A.W (A.opening k n) (A.resume k n) := loans h A.reserve n

theorem live (h : A.policy.Rule k A.W) (n : ℕ) : Live (A.entry k n) :=
  Signal.Live.add ⟨(A.paid h n).first,(cycles _ _ _ _ _).1⟩
    ⟨stop_pay _ _ A.reserve.pos,stop_cycle _ _ _⟩

def active (k : ℝ) (n : ℕ) (p : Point) :=
  if level k p.2 ≤ 54 then A.resume k n p else A.opening k n p

theorem eq_resume (k : ℝ) (n : ℕ) :
    A.resume k (n+1) = slow A.policy k A.stake A.W (A.opening k n) (A.resume k n) := rfl

theorem eq_opening (k : ℝ) (n : ℕ) (u : Point) :
    A.opening k (n+1) u =
      stop k A.stake (2/3) u + (A.policy.move k A.W (A.opening k n) (A.resume k n) u +
      (A.policy.liftW k A.W (A.opening k (n-1)) u + settlement A.policy k A.stake u)) := by
  change (quick A.policy k A.stake A.W (A.opening k n) (A.resume k n) (walk A.policy k A.stake A.W n).before) u = _
  rw [before_eq]; rfl

theorem move_le (h : A.policy.Rule k A.W) (n : ℕ) (u : Point) :
    A.policy.move k A.W (A.opening k n) (A.resume k n) u ≤ A.opening k (n+1) u := by
  rw [A.eq_opening]
  exact (le_add_of_nonneg_right (add_nonneg
    ((weak_pay h.low h.top (A.paid h (n-1)).first k).nn u)
    ((settlement_pay A.policy k A.reserve.pos).nn u))).trans
    (le_add_of_nonneg_left ((stop_pay _ _ A.reserve.pos).nn _))

theorem active_le (h : A.policy.Rule k A.W) (n : ℕ) (u : Point) :
    A.active k n u ≤ A.entry k n u := by
  rw [entry,Pi.add_apply,active]
  have hs := (stop_pay k 5.65 A.reserve.pos).nn u
  split
  · cases n with
    | zero => exact le_add_of_nonneg_right hs
    | succ n =>
      rw [A.eq_resume,slow,Pi.add_apply,A.hj,add_comm]
      exact add_le_add (A.move_le h n u) le_rfl
  exact le_add_of_nonneg_right hs

theorem at_step (h : A.policy.Rule k A.W) (n : ℕ) (u : Point)
    (hc : 5.65 < level k u.1) :
    A.W (level k u.1) * A.active k n (advancePoint k u) ≤ A.active k (n+1) u := by
  apply le_trans (b := A.policy.move k A.W (A.opening k n) (A.resume k n) u)
  swap
  · rw [active]
    split
    · rw [A.eq_resume,slow,Pi.add_apply]
      exact le_add_of_nonneg_left ((stop_pay _ _ A.reserve.pos).nn _)
    exact A.move_le h n u
  change _ ≤ A.policy.H.indicator A.W (level k u.1)*A.opening k n (advancePoint k u) +
    A.policy.D.indicator A.W (level k u.1)*A.resume k n (advancePoint k u)
  rw [Ledger.Policy.H,Ledger.Policy.D,A.hl,A.hj]
  rcases le_or_gt (level k u.1) 54 with he|he
  · rw [active,show (advancePoint k u).2 = u.1 by rfl,ite_eq_left he,indicator_of_notMem (show level k u.1 ∉ Ioi 54 from he.not_gt),
      indicator_of_mem (show level k u.1 ∈ Ioc 5.65 54 from ⟨hc,he⟩),zero_mul,zero_add]
  rw [active,show (advancePoint k u).2 = u.1 by rfl,ite_eq_right he.not_ge,indicator_of_notMem (show level k u.1 ∉ Ioc 5.65 54
      from fun h => he.not_ge h.2),indicator_of_mem (show level k u.1 ∈ Ioi 54 from he),
      zero_mul,add_zero]

theorem at_stop (h : A.policy.Rule k A.W) (n : ℕ) (u : Point)
    (hc : level k u.1 ≤ 5.65) (hs : advancePoint k u ∈ zone k) :
    A.stake ≤ A.active k (n+1) u := by
  have hm := (h.move_pay (A.paid h n).first (A.paid h n).second).nn u
  rw [active]
  split
  · rw [A.eq_resume,slow,Pi.add_apply,stop_eval,A.hj,ite_eq_left hc]
    exact le_add_of_nonneg_right hm
  next he =>
    have hw := (weak_pay h.low h.top (A.paid h (n-1)).first k).nn u
    rw [A.eq_opening,stop_eval]
    split
    · exact le_add_of_nonneg_right
        (add_nonneg hm (add_nonneg hw ((settlement_pay _ _ A.reserve.pos).nn u)))
    next hq =>
      have ha := lt_of_not_ge hq
      have hl : level k (advancePoint k u).1 ≤ 54 := by
        by_contra! hh
        have aux (z : ℝ) (hz : 54 < z) : 36 ≤ level k u.1 * z :=
          le_trans (by norm_num : (36:ℝ) ≤ 2/3*54) (mul_le_mul ha.le hz.le (by norm_num)
            (le_trans (by norm_num) ha.le))
        apply (show advancePoint k u ∉ zone k from ?_) hs
        simp only [zone,mem_ofPred_eq,Gate.seam,advancePoint,sub_sub_cancel,not_or,not_le,not_lt]
        exact ⟨lt_trans (by norm_num) ha,lt_of_not_ge he,hh,aux _ (lt_of_not_ge he),aux _ hh⟩
      have hv : settlement A.policy k A.stake u = A.stake := by
        unfold settlement
        apply indicator_of_mem
        exact ⟨⟨ha,A.hj.symm ▸ hc⟩,A.hl.symm ▸ hl⟩
      rw [zero_add,hv]
      exact (le_add_of_nonneg_left hw).trans (le_add_of_nonneg_left hm)

theorem at_pair (h : A.policy.Rule k A.W) (n : ℕ) (u : Point)
    (hc : level k u.1 ≤ 5.65) (hs : advancePoint k u ∉ zone k) :
    54 < level k (advancePoint k u).1 ∧
      A.W (level k u.1)*(A.W (level k (advancePoint k u).1) *
        A.opening k (n-1) (advancePoint k (advancePoint k u))) ≤ A.active k (n+1) u := by
  simp only [zone,mem_ofPred_eq,Gate.seam,advancePoint,sub_sub_cancel,not_or,not_le,not_lt] at hs
  obtain ⟨hw,hh,ht,h₁,h₂⟩ := hs
  refine ⟨ht,?_⟩
  rw [active,ite_eq_right hh.not_ge,A.eq_opening]
  apply le_trans _ (le_add_of_nonneg_left ((stop_pay _ _ A.reserve.pos).nn u))
  apply le_trans _ (le_add_of_nonneg_left ((h.move_pay (A.paid h n).first (A.paid h n).second).nn u))
  apply le_trans _ (le_add_of_nonneg_right ((settlement_pay _ _ A.reserve.pos).nn u))
  have hp : u ∈ pass k A.policy.l := by rw [A.hl]; exact ⟨ht,h₁,h₂⟩
  rw [liftW,weak,indicator_of_mem hp]
  change _ ≤ A.policy.Wd.indicator A.W (level k u.1)*
    (A.policy.H.indicator A.W (level k (advancePoint k u).1)*_)
  rw [Wd,Ledger.Policy.H,A.hw,A.hj,A.hl,indicator_of_mem (show level k u.1 ∈ Ioc 0.05 5.65 from ⟨hw,hc⟩),
      indicator_of_mem (show level k (advancePoint k u).1 ∈ Ioi 54 from ht)]
  exact le_rfl

end Program

end StandardMapModerateThreshold.Meter

/-!
## A single exponential bound covering every restart pattern
-/

namespace StandardMapModerateThreshold.Meter

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x u : ℝ}

open Ledger Ledger.Policy
variable {W : ℝ → ℝ} {n : ℕ}
open Gate (zone)
open Signal (Live)
variable {hk : 1550 ≤ K k} {hu : K k ≤ 10000}
local notation "μ₀" => OAI.StandardMapEntropy.area

def score (k : ℝ) : ℕ → Point → ℝ
  | 0 => fun _ => 0
  | n+1 => fun u => count (level k u.1) + score k n (advancePoint k u)

namespace Program

variable (A : Program)

def total (k : ℝ) : ℕ → Point → ℝ
  | 0 => fun _ => 0
  | n+1 => fun u => A.score (level k u.1) + total k n (advancePoint k u)

def fees (k : ℝ) : ℕ → Point → ℝ
  | 0 => 0
  | n+1 => later k (alarm k (A.resume k n) + fees k n)

def demand (k : ℝ) (n : ℕ) (u : Point) :=
  A.initial*exp (A.total k n u - A.charge*A.fees k n u)

theorem demand_pos (k : ℝ) (n : ℕ) (u : Point) : 0 ≤ A.demand k n u :=
  mul_nonneg A.small (exp_pos _).le

theorem demand_step (k : ℝ) (n : ℕ) (u : Point) :
    A.demand k (n+1) u = exp (A.score (level k u.1)) *
      (A.demand k n (advancePoint k u)/exp (A.charge*alarm k (A.resume k n) (advancePoint k u))) := by
  rw [demand,demand,total,fees,later,Function.comp_apply,Pi.add_apply,mul_add,add_sub_assoc,
    add_comm (A.charge * alarm _ _ _),← sub_sub,exp_add,
    exp_sub _ (A.charge*alarm k (A.resume k n) (advancePoint k u)),mul_left_comm,← mul_div_assoc]

theorem resume_live (h : A.policy.Rule k A.W) (n : ℕ) : Live (A.resume k n) :=
  ⟨(A.paid h n).second,(cycles _ _ _ _ _).2⟩

theorem step_loose (h : A.policy.Rule k A.W) (n : ℕ) (u : Point) :
    A.demand k (n+1) u ≤ A.W (level k u.1) * A.demand k n (advancePoint k u) := by
  have hh := (alarm_live (A.resume_live h n) k).nn (advancePoint k u)
  rw [A.demand_step]
  exact mul_le_mul (A.fits _) (div_le_self (A.demand_pos _ _ _)
    (one_le_exp (mul_nonneg A.nn hh))) (div_nonneg (A.demand_pos _ _ _) (exp_pos _).le)
    ((exp_pos _).le.trans (A.fits _))

theorem penalty (X : ℝ) (hx : 0 ≤ X) :
    A.cap * (X / exp (A.charge*X)) ≤ A.stake := by
  rw [← mul_div_assoc,div_le_iff₀ (exp_pos _)]
  have hv := mul_le_mul_of_nonneg_left (add_one_le_exp (A.charge*X-1)) (exp_pos 1).le
  rw [← exp_add,add_sub_cancel,sub_add_cancel] at hv
  have hl : 2.71828 ≤ exp 1 := le_trans (by norm_num) exp_one_gt_d9.le
  calc
    _ ≤ A.stake * A.charge * 2.71828 * X := mul_le_mul_of_nonneg_right A.price hx
    _ = A.stake * (2.71828 * (A.charge*X)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hl (mul_nonneg A.nn hx)).trans hv) A.reserve.pos

theorem at_alarm (h : A.policy.Rule k A.W) (n : ℕ) (u : Point)
    (hc : level k u.1 ≤ 5.65) (hs : advancePoint k u ∈ zone k)
    (hh : A.demand k n (advancePoint k u) ≤ A.active k n (advancePoint k u)) :
    A.demand k (n+1) u ≤ A.active k (n+1) u := by
  have hm : level k (advancePoint k u).2 ≤ 54 := hc.trans (by norm_num)
  rw [active,ite_eq_left hm] at hh
  apply le_trans _ (A.at_stop h n u hc hs)
  rw [A.demand_step,alarm,alert,indicator_of_mem (show level k (advancePoint k u).2 ∈ Iic 5.65 from hc),
    indicator_of_mem hs]
  refine (mul_le_mul (A.bound _) (div_le_div_of_nonneg_right hh (exp_pos _).le)
    (div_nonneg (A.demand_pos _ _ _) (exp_pos _).le)
    ((exp_pos _).le.trans (A.bound (level k u.1)))).trans ?_
  rw [mul_assoc,← mul_div_assoc]
  exact A.penalty _ (mul_nonneg (share_nn _) ((A.resume_live h n).nn _))

theorem adequate (h : A.policy.Rule k A.W) (n : ℕ) (u : Point) :
    A.demand k n u ≤ A.active k n u := by
  induction n using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    cases n with
    | zero =>
      have he : A.demand k 0 u = A.initial := by simp [demand,total,fees]
      rw [he,active]; split <;> exact A.seed
    | succ n =>
      have hi := ih n (by omega) (advancePoint k u)
      have hr := (exp_pos _).le.trans (A.fits (level k u.1))
      rcases le_or_gt (level k u.1) 5.65 with hc|hc
      · by_cases hs : advancePoint k u ∈ zone k
        · exact A.at_alarm h n u hc hs hi
        have hp := A.at_pair h n u hc hs
        apply le_trans _ hp.2
        apply (A.step_loose h _ _).trans
        apply mul_le_mul_of_nonneg_left _ hr
        cases n with
        | zero =>
          simp only [demand,total,fees,Pi.zero_apply,mul_zero,sub_zero,exp_zero,mul_one]
          exact A.pair.trans (mul_le_mul_of_nonneg_right (h.bot _) (A.small.trans A.seed))
        | succ n =>
          apply (A.step_loose h _ _).trans
          have hi := ih n (by omega) (advancePoint k (advancePoint k u))
          rw [active,ite_eq_right (show ¬ level k (advancePoint k (advancePoint k u)).2 ≤ 54 from hp.1.not_ge)] at hi
          exact mul_le_mul_of_nonneg_left hi
            ((exp_pos _).le.trans (A.fits _))
      exact (A.step_loose h _ _).trans ((mul_le_mul_of_nonneg_left hi hr).trans
        (A.at_step h n u hc))

theorem moment (h : A.policy.Rule k A.W) (n : ℕ) (u : Point) :
    A.initial*exp (A.total k n u - A.charge*A.fees k n u) ≤ A.entry k n u :=
  (A.adequate h n u).trans (A.active_le h n u)

end Program

def meter : Program :=
  ⟨plan,rate,0.53,1.058,(fun x => 0.0745*count x - 0.025628),1.524096,
    rfl,rfl,rfl,0.94,by norm_num,by norm_num [plan],by norm_num [plan],reserve,
    by norm_num,by norm_num,per_row,
    fun x => (per_row x).trans (by unfold rate share; split_ifs <;> norm_num)⟩

theorem meter_total (k : ℝ) (n : ℕ) (u : Point) :
    meter.total k n u = 0.0745*score k n u - 0.025628*n := by
  induction n generalizing u with
  | zero => simp [Program.total,score]
  | succ n ih =>
    simp only [Program.total,score,ih,Nat.cast_succ]
    change 0.0745*count (level k u.1) - 0.025628 + _ = _
    ring

theorem meter_fees (k : ℝ) (n : ℕ) : meter.fees k n = restarts k n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Program.fees,restarts,ih]; rfl

theorem moment (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (n : ℕ) (u : Point) :
    0.94*exp (0.0745*score k n u - 0.025628*n - 1.058*restarts k n u) ≤ entry k n u := by
  have h := meter.moment (rule hk hu) n u
  rw [meter_total,meter_fees] at h
  exact h

end StandardMapModerateThreshold.Meter
