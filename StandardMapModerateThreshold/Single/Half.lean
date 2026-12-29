module

public import StandardMapModerateThreshold.Traverse.Change

/-!
# A single unshifted detector under a speed ratio bound
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Single

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b s C B : ℝ} {i n : ℕ}

open Beam Ripple Swing Twist
open Oscillation (len)

variable {g f : ℝ → ℝ} {S : Set ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}
variable {l : ℤ}
variable {F : Track u x} {G : Track v x}
open Turn
open Finset (range)

variable {τ : ℕ → ℝ}
open Scorecard (rank rank_mono)
open Vault
open Scorecard (Check Good flag tallies table)

theorem half (J : Scorecard.Slot F G a b l) (hc : Check F G P S 0)
    (hm : MeasurableSet S) (hr : ∀ z ∈ Icc a b, F.g z ≤ 0.74*G.g z) :
    0.163 * flag P u v l a b ≤ Twist.span F.g S a b := by
  by_cases hg : Good P u v l a b
  · rw [flag,ite_eq_left hg,mul_one]
    obtain ⟨s,t,hs,ht,h⟩ := J.lane hm hc hg
    exact (h.wide (fun z hz => hr _ (Icc_subset_Icc hs ht hz))).trans
      (SpanWeight.sub J.slow.curve hm hs ht h.ab)
  rw [flag,ite_eq_right hg,mul_zero]
  exact SpanWeight.nn J.slow.curve _

theorem half_bound (J : Pair F G a b) (hc : Check F G P S 0)
    (hm : MeasurableSet S) (hr : ∀ z ∈ Icc a b, F.g z ≤ 0.74*G.g z) :
    0.163*(F.f b-F.f a) - Twist.span F.g S a b ≤ 0.2445+0.0815*(rank P b-rank P a) := by
  rcases le_total 1 (F.f b-F.f a) with he|he
  · obtain ⟨l,n,τ,H,hj⟩ := table J he
    have hi (i : ℕ) (ha : i ∈ range n) :
        0.163*tallies P u v l τ i ≤ Twist.span F.g S (τ i) (τ (i+1)) := by
      replace ha := Finset.mem_range.mp ha
      exact half (H.slot ha) hc hm fun z hz =>
        hr z (Icc_subset_Icc (H.inside i ha.le).1 (H.inside (i+1) ha).2 hz)
    have hh := (Finset.sum_le_sum hi).trans (H.spans hm)
    rw [← Finset.mul_sum] at hh
    linarith only [hh,H.count P,hj]
  linarith only [he,SpanWeight.nn J.slow.curve S,rank_mono P J.ab]

def cost (P : Polynomial ℝ) (z : ℝ) := 0.0815 * rank P z

theorem cost_mono (P : Polynomial ℝ) : Monotone (cost P) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (rank_mono P h) (by norm_num)

theorem due (ha : F.Active z) (S : Set ℝ) :
    Abel.due 0.16299 u S z ≤ 0.163*F.g z-F.g z*mask S z := by
  unfold Abel.due
  by_cases hz : z ∈ S
  · rw [mask_in hz,mul_one,mul_one]; linarith only [ha.tempo.1,ha.pace_pos]
  rw [mask_out hz,mul_zero,mul_zero]; linarith only [ha.tempo.2,ha.pos]

theorem charge (J : Pair F G a b) (hc : Check F G P S 0)
    (hm : MeasurableSet S) (hr : ∀ z ∈ Icc a b, F.g z ≤ 0.74*G.g z) :
    (∫ z in Ioo a b, Abel.due 0.16299 u S z) ≤ 0.2445+(cost P b-cost P a) := by
  have hh := J.slow.curve
  have hi := SpanWeight.int hh hm
  have he := setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le J.ab).mp (Abel.due_int 0.16299 u hm a b))
    ((hh.int.const_mul 0.163).sub hi) measurableSet_Ioo
    (fun z hz => due (J.slow.onTrack _ (Ioo_subset_Icc_self hz)) S)
  simp only [Pi.sub_apply] at he
  rw [integral_sub (hh.int.const_mul _) hi,integral_const_mul,hh.length] at he
  have hb := half_bound J hc hm hr
  unfold cost
  unfold Twist.span at hb
  linarith only [hb,he]

theorem estimate (H : Pair F G a b) (hp : Check F G P S 0) (hm : MeasurableSet S)
    (hr : ∀ z ∈ Icc a b, F.g z ≤ 0.74*G.g z) (hc : 0 < C) (hq : Quarter u.phase a b) :
    0.16299*(∫ z in Ioo a b, shade u C z) - len S a b ≤
      0.2445*(1/(K k*C)+fee u C*(b-a)) + 1/(K k*C)*(cost P b-cost P a) := by
  have hs := H.slow.onTrack
  have J : Swing.Span x a b := ⟨F.center,H.ab,(hs _ (left_mem_Icc.mpr H.ab)).point,
    (hs _ (right_mem_Icc.mpr H.ab)).point⟩
  have hv := H.slow.wave.variation J (by norm_num) hq hc
  apply (Abel.to_time 0.16299 H.slow hc hm).trans
  apply Abel.integral hv (cost_mono P) _ (Abel.due_int 0.16299 u hm a b) (by norm_num)
  · exact fun _ _ ha hab hb => charge (H.sub ha hab hb) hp hm
      fun z hz => hr z (Icc_subset_Icc ha hb hz)
  intro z hz
  rw [shade_id hc (H.slow.wave.ne J (by norm_num) _ hz)]
  exact one_div_le_one_div_of_le (mul_pos u.kp hc)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) u.kp.le)

end StandardMapModerateThreshold.Single
