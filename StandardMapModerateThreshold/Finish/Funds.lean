module

public import StandardMapModerateThreshold.Finish.Plan

/-!
# Mean cost of restarting a terminal estimate
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Finish

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x z : ℝ} {S : Set ℝ}

open Meter Ledger Ledger.Policy Budget Trail
variable {n : ℕ} {hk : 1550 ≤ K k} {hu : K k ≤ 10000}

open Signal (Live)
local notation "μ₀" => OAI.StandardMapEntropy.area

theorem start (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (n : ℕ) :
    avg₀ ((game hk).entry k n) ≤ 1.01 :=
  entry_fee (rule hk hu) ((game hk).paid (rule hk hu) n)
    ((game hk).reserve.pos) ((game hk).live (rule hk hu) n) (by norm_num [game,plan,planA])

theorem restart_price (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (n : ℕ) :
    avg₀ (alarm k ((game hk).resume k n)) ≤ 0.000453 := by
  let A := game hk
  let H := A.resume k n
  have h : Limit k (fun p => 0.364 * H p) := by
    refine ⟨(Live.const (by norm_num : (0:ℝ) ≤ 0.364)).mul (A.resume_live (rule hk hu) n),?_⟩
    intro x S ws
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (credit (rule hk hu) (A.paid (rule hk hu) n) x ws)
      (by norm_num : (0:ℝ) ≤ 0.364)).trans
    rw [mul_add,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num [plan,planA])
      measureReal_nonneg) (by norm_num [plan,planA])
  have he : alarm k (fun p => 0.364*H p) = fun p => 0.364*alarm k H p := by
    ext p; simp only [alarm,Meter.alert,indicator]; split_ifs <;> ring
  have hp := restart hk h
  rw [he,integral_const_mul] at hp
  change (∫ z, alarm k H (lift z) ∂μ₀) ≤ _
  linarith only [hp]

theorem restarts_mean (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (n : ℕ) :
    Live ((game hk).fees k n) ∧ avg₀ ((game hk).fees k n) ≤ 0.000453*n := by
  induction n with
  | zero => exact ⟨Signal.live_zero,by simp [Program.fees,avg₀]⟩
  | succ n ih =>
    have hp := alarm_live ((game hk).resume_live (rule hk hu) n) k
    rw [Program.fees]
    refine ⟨later_live k (hp.add ih.1),?_⟩
    rw [avg_later k (hp.add ih.1).period,avg_plus hp ih.1,Nat.cast_succ,mul_add,mul_one,add_comm]
    exact add_le_add ih.2 (restart_price hk hu n)

end StandardMapModerateThreshold.Finish
