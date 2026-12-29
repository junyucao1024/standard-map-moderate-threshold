module

public import StandardMapModerateThreshold.Decay.Arms
public import StandardMapModerateThreshold.Decay.Choices

/-!
# Rules for activating a label before selecting an endpoint
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Decay

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Finset Motion

variable {c w : ℕ → ℝ} {r H : ℝ} {n i j : ℕ}

open scoped Classical
variable {k : ℝ} {z : Torus} {hk : 10000 ≤ K k}

def value (k : ℝ) (c : ℕ → ℝ) (j : ℕ) := |c j|/(M k/10000)
def gate (i : ℕ) : ℝ := if i < 4 then 6 else 16
def Fail (k : ℝ) (c : ℕ → ℝ) (j : ℕ) :=
  ∃ i < 11, value k c (j+i) ≤ gate i

def earlyTest (hk : 10000 ≤ K k) (z : Torus) (j : ℕ) :=
  (orbitTrack hk z).Record 0.56 j ∧ 12 ≤ (orbitTrack hk z).f j ∧ Fail k (tape k z) j

def early (hk : 10000 ≤ K k) (z : Torus) (j : ℕ) : ℝ :=
  if earlyTest hk z j then 1 else 0

theorem early_nn (hk : 10000 ≤ K k) (z : Torus) (j : ℕ) : 0 ≤ early hk z j :=
  ite_nonneg zero_le_one le_rfl

def Counts (hk : 10000 ≤ K k) (z : Torus) (a : ℕ) (W : ℝ) :=
  ∀ n ≤ a, ∑ i ∈ range n, early hk z i ≤ 0.029*n + W

theorem Counts.pos {W : ℝ} {a : ℕ} (h : Counts hk z a W) : 0 ≤ W := by
  simpa using h 0 (Nat.zero_le _)

def eligible (hk : 10000 ≤ K k) (z : Torus) (i : ℕ) :=
  (orbitTrack hk (left z)).Seen i ∧ (orbitTrack hk (right k z)).Seen i

def billed (hk : 10000 ≤ K k) (z : Torus) (r y : ℝ) (i : ℕ) :=
  ∃ j, (orbitTrack hk z).Record 0.56 j ∧ (orbitTrack hk z).near j i ∧
    y ≤ early hk z j + (5/8) * deficit (base k) (tape k z) r (j+1512)

structure Accept (hk : 10000 ≤ K k) (z : Torus) (i : ℕ) (D S : ℝ) : Prop where
  nn : 0 ≤ D
  active : eligible hk z i → 1 ≤ D
  paid : S < D → ∀ r s : ℝ, |r| ≤ 1 → |s| ≤ 1 → r+s = v k z 0 →
    billed hk (left z) r (D-S) i ∨ billed hk (right k z) s (D-S) i

def rules (hk : 10000 ≤ K k) (z : Torus) : Rule :=
  fun i y => ∃ D S, Accept hk z i D S ∧ ticket D S ≤ y

theorem vacant (h : ¬ eligible hk z i) : rules hk z i (-0.000001) :=
  ⟨0,0,⟨le_rfl,fun he => (h he).elim,fun he => (lt_irrefl _ he).elim⟩,by norm_num [ticket]⟩

theorem full (hk : 10000 ≤ K k) (z : Torus) (i : ℕ) :
    rules hk z i (ticket 1 1) :=
  ⟨1,1,⟨zero_le_one,fun _ => le_rfl,fun he => (lt_irrefl _ he).elim⟩,le_rfl⟩

def tip (c : ℕ → ℝ) (j : ℕ) (r : ℝ) :=
  |line c r (j+1512)| ≤ 2*|lag c r (j+1512)|

def matchAt (v : ℝ) (c d : ℕ → ℝ) (j l : ℕ) :=
  ∃ r s, |r| ≤ 1 ∧ |s| ≤ 1 ∧ r+s = v ∧ tip c j r ∧ tip d l s

def Selected (hk : 10000 ≤ K k) (z : Torus) (i j : ℕ) :=
  (orbitTrack hk z).Record 0.56 j ∧ (orbitTrack hk z).near j i

theorem Selected.bill (h : Selected hk z i j) {S : ℝ} (hs : 0 ≤ S)
    (hb : Fail k (tape k z) j ∨
      (¬tip (tape k z) j r ∧ pen (base k) |tape k z (j+1512)| ≤ S))
    (hi : 13 ≤ label i) : billed hk z r (1-S) i := by
  refine ⟨j,h.1,h.2,?_⟩
  have ht := deficit_nn (regime hk) (tape k z) r (j+1512)
  rcases hb with he|⟨he,hh⟩
  · have hf : 12 ≤ (orbitTrack hk z).f j := by linarith only [h.2.1,hi]
    rw [early,ite_eq_left (show earlyTest hk z j from ⟨h.1,hf,he⟩)]
    linarith only [ht,hs]
  exact le_add_of_nonneg_of_le (early_nn _ _ _)
    ((sub_le_sub_left hh 1).trans (penalty (regime hk) (le_of_not_ge he)))

theorem selected {l : ℕ} {S : ℝ} (hi : 13 ≤ label i) (hs : 0 ≤ S)
    (h₁ : Selected hk (left z) i j) (h₂ : Selected hk (right k z) i l)
    (ht : S < 1 → ¬Fail k (tape k (left z)) j → ¬Fail k (tape k (right k z)) l →
      ¬matchAt (v k z 0) (tape k (left z)) (tape k (right k z)) j l ∧
      pen (base k) |tape k (left z) (j+1512)| ≤ S ∧
      pen (base k) |tape k (right k z) (l+1512)| ≤ S) :
    rules hk z i (ticket 1 S) := by
  refine ⟨1,S,⟨zero_le_one,fun _ => le_rfl,?_⟩,le_rfl⟩
  intro hl r s hr hs' hv
  by_cases he : Fail k (tape k (left z)) j
  · exact Or.inl (h₁.bill hs (Or.inl he) hi)
  by_cases he' : Fail k (tape k (right k z)) l
  · exact Or.inr (h₂.bill hs (Or.inl he') hi)
  obtain ⟨hm,hp,hq⟩ := ht hl he he'
  by_cases hg : tip (tape k (left z)) j r
  · exact Or.inr (h₂.bill hs (Or.inr ⟨fun hh => hm ⟨r,s,hr,hs',hv,hg,hh⟩,hq⟩) hi)
  exact Or.inl (h₁.bill hs (Or.inr ⟨hg,hp⟩) hi)

theorem debit_of_paid {Z : ℝ}
    (hp : Paid (rules hk z) (grid H) (4096*1524*Z)) :
    ∃ D S : ℕ → ℝ, (∀ i ∈ grid H, Accept hk z i (D i) (S i)) ∧
      ∑ i ∈ grid H, ticket (D i) (S i) ≤ 4096*1524*Z := by
  obtain ⟨w,hw,hb⟩ := hp
  unfold rules at hw
  choose! D S h using hw
  exact ⟨D,S,fun i hi => (h i hi).1,
    (sum_le_sum fun i hi => (h i hi).2).trans hb⟩

end StandardMapModerateThreshold.Decay

/-!
## One common bound for all exact solutions in a capped family
-/

namespace StandardMapModerateThreshold.Decay

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Finset Motion

variable {r H : ℝ} {i : ℕ}
variable {k : ℝ} {z : Torus} {u : Field} {hk : 10000 ≤ K k}
  {a b A B : ℕ} {W V Z : ℝ}

theorem Track.height_le (t : Track) (a : ℕ) : t.f a ≤ a := by
  simpa only [t.start,Nat.cast_zero,zero_add,sub_zero] using t.growth (Nat.zero_le a)

theorem restrict_grid {p : Rule} {A C : ℝ} (hh : H ≤ A) (h : Reserve p (grid A) C) :
    Paid p (grid H) C := by
  have he : grid H = (grid A).filter (· < ⌊4096*(H-1516)⌋₊+1) := by
    ext i
    rw [grid,grid,mem_filter,mem_Icc,mem_Icc]
    have ht := Nat.floor_mono (show 4096*(H-1516) ≤ 4096*(A-1516) by gcongr)
    omega
  rw [he]
  exact h _

structure Estimate (hk : 10000 ≤ K k) (A B : ℕ) (z : Torus) (W V Z : ℝ) : Prop where
  countLeft : Counts hk (left z) A W
  countRight : Counts hk (right k z) B V
  pos : 0 ≤ Z
  fund : Reserve (rules hk z) (grid A) (4096*1524*Z)

theorem Estimate.positive (h : Estimate hk A B z W V Z) : 0 ≤ reimbursement W V Z := by
  have := h.countLeft.pos
  have := h.countRight.pos
  have := h.pos
  unfold reimbursement
  positivity

theorem Estimate.field (h : Estimate hk A B z W V Z) (ha : a+1 ≤ A) (hb : b+1 ≤ B)
    (hu : Admissible k z u (a+1) (b+1) 0) :
    StandardMapModerateThreshold.height k (a+1) (b+1) u - High.price k (a+1) (b+1) z ≤
      reimbursement W V Z := by
  let E := endSize (a+1) (b+1) u
  let hgt := -log E / base k
  have he : 0 < E := hu.endSize_pos
  obtain ⟨hl,hr⟩ := ends hu
  let l := endpoint (reading_rows hk (left z)) he hl (early_nn hk _)
    (h.countLeft a (by omega))
  let r := endpoint (reading_rows hk (right k z)) he hr (early_nn hk _)
    (h.countRight b (by omega))
  have hz : 0 ≤ hgt := div_nonneg (neg_nonneg.mpr
    (log_nonpos he.le (end_le hu))) (regime hk).pos.le
  have ht : hgt ≤ A := by
    have hf : hgt - 0.08 ≤ (orbitTrack hk (left z)).f a := l.height
    linarith only [hf,(orbitTrack hk (left z)).height_le a,
      show (a:ℝ)+1 ≤ A by exact_mod_cast ha]
  obtain ⟨D,S,hds,hm⟩ := debit_of_paid (restrict_grid ht h.fund)
  have hp (i) (hi : i ∈ grid hgt) (hs : S i < D i) :
      l.Pays i (D i-S i) ∨ r.Pays i (D i-S i) := by
    obtain ⟨h₁,h₂,h₃⟩ := central hu
    exact (hds i hi).paid hs _ _ h₁ h₂ h₃
  have hc := comparison l r hz (D := D) (S := S) (fun _ hi => (hds _ hi).nn)
    (fun _ hi hl hr => (hds _ hi).active ⟨hl,hr⟩) hp hm
  rw [High.price,split_weight hk,split_norm,
    show ((a+1:ℕ):ℝ) + ((b+1:ℕ):ℝ) - 1 = a+(b:ℝ)+1 by push_cast; ring]
  exact hc

def best {k : ℝ} (hk' : 0 ≤ k) (A B : ℕ) :=
  (scores k (High.price k) (High.continuous_price hk') (caps 3 A B)).best

theorem Estimate.best_le (h : Estimate hk A B z W V Z) (hk' : 0 ≤ k) :
    best hk' A B z ≤ reimbursement W V Z := by
  unfold best
  rcases scores_attained k (High.continuous_price hk') (caps 3 A B) z with hz |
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

theorem best_nn (hk' : 0 ≤ k) (A B : ℕ) (z : Torus) :
    0 ≤ best hk' A B z := Scores.nonneg _ _

theorem best_meas (hk' : 0 ≤ k) (A B : ℕ) : Measurable (best hk' A B) := Scores.measurable _

theorem best_int (hk' : 0 ≤ k) (A B : ℕ) :
    Integrable (best hk' A B) OAI.StandardMapEntropy.area := Scores.integrable _

end StandardMapModerateThreshold.Decay
