module

public import StandardMapModerateThreshold.Slope.Deficit
public import StandardMapModerateThreshold.Saddle.Account

/-!
# A uniform financial comparison for all pairs of endpoints
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Slope

open Real MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {H : ℝ} {f u : ℤ → ℝ}
variable {i j m n l : ℕ} {a b t R : ℤ}

open Finset

/-- The net coefficient and the cost of the terminal deficit are kept separate
so the same comparison works for different local integral estimates. -/
structure Deal extends Saddle.Weights where
  rate : ℝ
  net : ℝ
  scale : ℝ
  rate_nn : 0 ≤ rate
  net_nn : 0 ≤ net
  room : 0.076*rate ≤ net
  scale_pos : 0 < scale
  head : scale ≤ net*(303/97) + rate*1.006*(20/17) - 0.000001
  track : net*(206/97) ≤ scale*α
  rows : rate*1.006*(20/17) ≤ scale*β
  time : net/2048 + rate*0.0505012 ≤ scale*γ

namespace Deal

variable (A : Deal)
variable {D E H W V Z B R l : ℝ}

def ticket (D S : ℝ) := A.rate*S - (A.rate-A.net)*D - 0.000001

theorem ticket_sum {D S : ℕ → ℝ} (h : 0 ≤ H)
    (hz : ∑ i ∈ grid H, A.ticket (D i) (S i) ≤ 4096*2352*Z) :
    A.net*((∑ i ∈ grid H, D i)/4096) - A.rate*((∑ i ∈ grid H, (D i-S i))/4096)
      ≤ 2352*Z + 0.000001*H := by
  unfold ticket at hz
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul] at hz
  rw [sum_sub_distrib]
  linarith only [hz,grid_cap h]

def advance := 2367*A.net - 118.172808*A.rate

theorem advance_nn : 0 ≤ A.advance := by
  unfold advance
  linarith only [A.room,A.rate_nn]

def reimbursement (W V Z : ℝ) :=
  (A.advance + A.rate*1.006*(W+V+0.19*(10/17)) + 2352*Z)/A.scale

private theorem balance (hh : 0 ≤ H)
    (hb : 0 ≤ B) (ha : 0 ≤ R) (hl : 0 ≤ l)
    (hd : H - 2367 - (206/97)*(B/2-H) - l/4096 + max 0 (2340.1-H) ≤ D)
    (he : E ≤ 1.006*(0.0251*l + W + V + 10/17*(R-2*H+0.19)-117.468 + 0.0502*max 0 (2340.1-H)))
    (hz : A.net*D - A.rate*E ≤ 2352*Z + 0.000001*H) :
    H - (A.α*B+A.β*R+A.γ*(l+1))/2 ≤ A.reimbursement W V Z := by
  rw [reimbursement,advance,le_div_iff₀ A.scale_pos]
  have hg : 0 ≤ A.scale * A.γ :=
    le_trans (add_nonneg (div_nonneg A.net_nn (by norm_num))
      (mul_nonneg A.rate_nn (by norm_num))) A.time
  linarith only [mul_le_mul_of_nonneg_left hd A.net_nn,
    mul_le_mul_of_nonneg_left he A.rate_nn,hz,hg,mul_le_mul_of_nonneg_right A.head hh,
    mul_le_mul_of_nonneg_right A.track hb,mul_le_mul_of_nonneg_right A.rows ha,
    mul_le_mul_of_nonneg_right A.time hl,
    mul_le_mul_of_nonneg_right A.room (le_max_left 0 (2340.1-H)),
    mul_nonneg A.rate_nn (le_max_left 0 (2340.1-H))]

variable {t u : Track} {n m : ℕ} {e f : ℕ → ℝ}

private theorem delayed {v : Track} {j : ℕ} (h : H-0.095 ≤ v.f j) :
    ((j-2340:ℕ):ℝ) ≤ (j:ℝ)-2340 + max 0 (2340.1-H) := by
  by_cases hj : 2340 ≤ j
  · rw [Nat.cast_sub hj,Nat.cast_ofNat]
    exact le_add_of_nonneg_right (le_max_left _ _)
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge hj),Nat.cast_zero]
  linarith only [v.height_le j,h,le_max_right 0 (2340.1-H)]

theorem comparison (a : EndPoint t H n e W) (b : EndPoint u H m f V)
    {D S : ℕ → ℝ} {Z : ℝ} (hh : 0 ≤ H)
    (hd : ∀ i ∈ grid H, 0 ≤ D i) (hd' : ∀ i ∈ grid H, t.Seen i → u.Seen i → 1 ≤ D i)
    (hs : ∀ i ∈ grid H, S i < D i → a.Pays i (D i-S i) ∨ b.Pays i (D i-S i))
    (hz : ∑ i ∈ grid H, A.ticket (D i) (S i) ≤ 4096*2352*Z) :
    H - (A.α*(t.B n + u.B m)+A.β*(a.S+b.S)+A.γ*(n + (m:ℝ)+1))/2 ≤
      A.reimbursement W V Z := by
  have hu := upper a.pay_nn b.pay_nn (H := H) (t := t) (u := u) (D := D) (S := S)
    (n := n-2340) (m := m-2340) fun i hi h => (hs i hi h).imp (a.bill hi) (b.bill hi)
  have hb (v : Track) (j : ℕ) : 0 ≤ v.B j := v.zero ▸ v.B_mono (Nat.zero_le j)
  refine A.balance hh (add_nonneg (hb _ _) (hb _ _)) (add_nonneg a.nonneg b.nonneg)
    (by positivity) ?_ ?_ (A.ticket_sum hh hz)
  · rcases le_total (2340.1-H) 0 with h|h
    · rw [max_eq_left h,add_zero]
      exact lower a.height b.height hd hd'
    rw [max_eq_right h]
    have hD := sum_nonneg hd
    linarith only [hD,t.height_B n,u.height_B m,a.height,b.height,
      Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) m]
  · linarith only [hu,a.estimate,b.estimate,delayed a.height,delayed b.height]

end Deal

end StandardMapModerateThreshold.Slope
