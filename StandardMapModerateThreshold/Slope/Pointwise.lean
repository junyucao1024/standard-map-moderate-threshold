module

public import StandardMapModerateThreshold.Slope.Deal
public import StandardMapModerateThreshold.Relay.Early

/-!
# Choices independent of the endpoint and the trial field
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Slope

open Real MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k H : ℝ} {d : ℤ → ℤ → ℝ} {w y z f : ℤ → ℝ}
variable {i j l : ℕ} {s r L : ℤ}

open Motion Glide
open Steer (base_rule)
open Decay (left right Rule Paid label)
open Relay (early Fail Trigger)

variable {c w : ℕ → ℝ} {L r : ℝ}
variable {z : Torus} {hk : 1550 ≤ K k} {A : Deal}

open Finset
open scoped Classical

def tip (c : ℕ → ℝ) (j : ℕ) (r : ℝ) :=
  |line c r (j+2212)| ≤ 0.375*|c (j+2212-1)| *|lag c r (j+2212)|

def covered (L : ℝ) (c : ℕ → ℝ) (j : ℕ) (S : ℝ) :=
  ∀ r, ¬tip c j r → 1-S ≤ 10/17 * pool (due L c r) j

theorem covered.mono {S T : ℝ} (h : covered L c j S) (hs : S ≤ T) : covered L c j T :=
  fun r hr => le_trans (sub_le_sub_left hs 1) (h r hr)

def matchAt (v : ℝ) (c d : ℕ → ℝ) (j l : ℕ) :=
  ∃ r s, |r| ≤ 1 ∧ |s| ≤ 1 ∧ r+s = v ∧ tip c j r ∧ tip d l s

theorem early_nn (hk : 1550 ≤ K k) (z : Torus) (j : ℕ) : 0 ≤ early hk z j :=
  ite_nonneg zero_le_one le_rfl

def eligible (hk : 1550 ≤ K k) (z : Torus) (i : ℕ) :=
  (orbitTrack hk (left z)).Seen i ∧ (orbitTrack hk (right k z)).Seen i

def billed (hk : 1550 ≤ K k) (z : Torus) (r y : ℝ) (i : ℕ) :=
  ∃ j, (orbitTrack hk z).Record 0.511 j ∧ (orbitTrack hk z).near j i ∧
    y ≤ early hk z j + (10/17) * pool (due (base k) (tape k z) r) j

structure Accept (hk : 1550 ≤ K k) (z : Torus) (i : ℕ) (D S : ℝ) : Prop where
  nn : 0 ≤ D
  active : eligible hk z i → 1 ≤ D
  paid : S < D → ∀ r s : ℝ, |r| ≤ 1 → |s| ≤ 1 → r+s = v k z 0 →
    billed hk (left z) r (D-S) i ∨ billed hk (right k z) s (D-S) i

def Deal.rules (A : Deal) (hk : 1550 ≤ K k) (z : Torus) : Rule :=
  fun i y => ∃ D S, Accept hk z i D S ∧ A.ticket D S ≤ y

theorem vacant (h : ¬ eligible hk z i) : A.rules hk z i (-0.000001) :=
  ⟨0,0,⟨le_rfl,fun he => (h he).elim,fun he => (lt_irrefl _ he).elim⟩,by norm_num [Deal.ticket]⟩

theorem full (A : Deal) (hk : 1550 ≤ K k) (z : Torus) (i : ℕ) :
    A.rules hk z i (A.ticket 1 1) :=
  ⟨1,1,⟨zero_le_one,fun _ => le_rfl,fun he => (lt_irrefl _ he).elim⟩,le_rfl⟩

theorem Selected.bill (h : Selected hk z i j) {S : ℝ} (hs : 0 ≤ S)
    (hb : Fail k (tape k z) j 20 ∨
      (¬tip (tape k z) j r ∧ covered (base k) (tape k z) j S))
    (hi : 21 ≤ label i) : billed hk z r (1-S) i := by
  refine ⟨j,h.1,h.2,?_⟩
  have ht : 0 ≤ pool (due (base k) (tape k z) r) j :=
    div_nonneg (sum_nonneg fun _ _ => due_nn (base_rule hk) _ _ _) (by norm_num)
  rcases hb with he|⟨he,hh⟩
  · have hf : 20 ≤ (orbitTrack hk z).f j := by linarith only [h.2.1,hi]
    rw [early,ite_eq_left (show Trigger hk z j from ⟨h.1,hf,he⟩)]
    linarith only [ht,hs]
  exact le_add_of_nonneg_of_le (early_nn _ _ _)
    (hh r he)

theorem selected {l : ℕ} {S : ℝ} (hi : 21 ≤ label i) (hs : 0 ≤ S)
    (h₁ : Selected hk (left z) i j) (h₂ : Selected hk (right k z) i l)
    (ht : S < 1 → ¬Fail k (tape k (left z)) j 20 → ¬Fail k (tape k (right k z)) l 20 →
      ¬matchAt (v k z 0) (tape k (left z)) (tape k (right k z)) j l ∧
      covered (base k) (tape k (left z)) j S ∧
      covered (base k) (tape k (right k z)) l S) :
    A.rules hk z i (A.ticket 1 S) := by
  refine ⟨1,S,⟨zero_le_one,fun _ => le_rfl,?_⟩,le_rfl⟩
  intro hl r s hr hs' hv
  by_cases he : Fail k (tape k (left z)) j 20
  · exact Or.inl (h₁.bill hs (Or.inl he) hi)
  by_cases he' : Fail k (tape k (right k z)) l 20
  · exact Or.inr (h₂.bill hs (Or.inl he') hi)
  obtain ⟨hm,hp,hq⟩ := ht hl he he'
  by_cases hg : tip (tape k (left z)) j r
  · exact Or.inr (h₂.bill hs (Or.inr ⟨fun hh => hm ⟨r,s,hr,hs',hv,hg,hh⟩,hq⟩) hi)
  exact Or.inl (h₁.bill hs (Or.inr ⟨hg,hp⟩) hi)

theorem debit_of_paid {Z : ℝ}
    (hp : Paid (A.rules hk z) (grid H) (4096*2352*Z)) :
    ∃ D S : ℕ → ℝ, (∀ i ∈ grid H, Accept hk z i (D i) (S i)) ∧
      ∑ i ∈ grid H, A.ticket (D i) (S i) ≤ 4096*2352*Z := by
  obtain ⟨w,hw,hb⟩ := hp
  unfold Deal.rules at hw
  choose! D S h using hw
  exact ⟨D,S,fun i hi => (h i hi).1,
    (sum_le_sum fun i hi => (h i hi).2).trans hb⟩

end StandardMapModerateThreshold.Slope

/-!
## Simultaneous control of all central peak witnesses
-/

namespace StandardMapModerateThreshold.Slope

open Real MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k H : ℝ} {z p f u : ℤ → ℝ}
variable {i l : ℕ} {a b r : ℤ}

open Motion Glide
open Steer (base_rule)
open Decay (left right Rule Reserve Paid)
open Relay (Counts)

variable {r : ℝ}
variable {z : Torus} {hk : 1550 ≤ K k} {A : Deal}

open Finset
open Decay (ends central end_le)

variable {k : ℝ} {z : Torus} {u : Field} {hk : 1550 ≤ K k}
  {a b P B : ℕ} {W V Z : ℝ}

theorem restrict_grid {p : Rule} {P C : ℝ} (hh : H ≤ P) (h : Reserve p (grid P) C) :
    Paid p (grid H) C := by
  have he : grid H = (grid P).filter (· < ⌊4096*(H-2344)⌋₊+1) := by
    ext i
    rw [grid,grid,mem_filter,Finset.mem_Icc,Finset.mem_Icc]
    have ht := Nat.floor_mono (show 4096*(H-2344) ≤ 4096*(P-2344) by gcongr)
    omega
  rw [he]
  exact h _

structure Estimate (A : Deal) (hk : 1550 ≤ K k) (P B : ℕ) (z : Torus) (W V Z : ℝ) : Prop where
  countLeft : Counts hk (left z) P W
  countRight : Counts hk (right k z) B V
  pos : 0 ≤ Z
  fund : Reserve (A.rules hk z) (grid P) (4096*2352*Z)

theorem Estimate.positive (h : Estimate A hk P B z W V Z) : 0 ≤ A.reimbursement W V Z := by
  have := h.countLeft.pos
  have := h.countRight.pos
  have := h.pos
  have := A.net_nn
  have := A.rate_nn
  have := A.scale_pos
  have := A.advance_nn
  unfold Deal.reimbursement
  positivity

theorem Estimate.field (h : Estimate A hk P B z W V Z) (ha : a+1 ≤ P) (hb : b+1 ≤ B)
    (hu : Admissible k z u (a+1) (b+1) 0) :
    StandardMapModerateThreshold.height k (a+1) (b+1) u - A.test k (a+1) (b+1) z ≤
      A.reimbursement W V Z := by
  let E := endSize (a+1) (b+1) u
  let hgt := -log E / base k
  have he : 0 < E := hu.endSize_pos
  obtain ⟨hl,hr⟩ := ends hu
  let l := endpoint (orbit_rows hk (left z)) he hl (end_le hu) (early_nn hk _)
    (h.countLeft (a-2340) (by omega))
  let r := endpoint (orbit_rows hk (right k z)) he hr (end_le hu) (early_nn hk _)
    (h.countRight (b-2340) (by omega))
  have hz : 0 ≤ hgt := div_nonneg (neg_nonneg.mpr
    (log_nonpos he.le (end_le hu))) (base_rule hk).pos.le
  have ht : hgt ≤ P := by
    have hf : hgt - 0.095 ≤ (orbitTrack hk (left z)).f a := l.height
    linarith only [hf,(orbitTrack hk (left z)).height_le a,
      show (a:ℝ)+1 ≤ P by exact_mod_cast ha]
  obtain ⟨D,S,hds,hm⟩ := debit_of_paid (restrict_grid ht h.fund)
  have hp (i) (hi : i ∈ grid hgt) (hs : S i < D i) :
      l.Pays i (D i-S i) ∨ r.Pays i (D i-S i) := by
    obtain ⟨h₁,h₂,h₃⟩ := central hu
    exact (hds i hi).paid hs _ _ h₁ h₂ h₃
  have hc := A.comparison l r hz (D := D) (S := S) (fun _ hi => (hds _ hi).nn)
    (fun _ hi hl hr => (hds _ hi).active ⟨hl,hr⟩) hp hm
  rw [Saddle.Weights.test,split_weight hk,
    show ((a+1:ℕ):ℝ) + ((b+1:ℕ):ℝ) - 1 = a+(b:ℝ)+1 by push_cast; ring]
  have hs : l.S+r.S ≤ rowSum (Saddle.inward k) (a+1) (b+1) z + 2.2 := by
    change acc (tariff (base k) (tape k (left z))) a + 1.1 +
      (acc (tariff (base k) (tape k (right k z))) b + 1.1) ≤ _
    linarith only [Saddle.arms_le hk z a b]
  exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_right
    (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left hs A.bn) _) _) (by norm_num)) _) hc

def Deal.best (A : Deal) {k : ℝ} (hk' : 0 ≤ k) (P B : ℕ) :=
  (scores k (A.test k) (A.toWeights.continuous_test hk') (caps 12 P B)).best

theorem Estimate.best_le (h : Estimate A hk P B z W V Z) (hk' : 0 ≤ k) :
    A.best hk' P B z ≤ A.reimbursement W V Z := by
  unfold Deal.best
  rcases scores_attained k (A.toWeights.continuous_test hk') (caps 12 P B) z with hz |
    ⟨⟨a,b⟩,hh,u,hu,he⟩
  · rw [hz]; exact h.positive
  obtain ⟨⟨ha,ha'⟩,hb,hb'⟩ := mem_caps.mp hh
  rw [he]
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b => exact h.field ha' hb' hu

theorem best_meas (hk' : 0 ≤ k) (P B : ℕ) : Measurable (A.best hk' P B) := Scores.measurable _

end StandardMapModerateThreshold.Slope
