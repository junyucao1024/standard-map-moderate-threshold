module

public import StandardMapModerateThreshold.Oscillation.Curve

/-!
# Length of a prescribed cosine sign on any interval
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Oscillation

open Expansion Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {z s t a b r : ℝ} {n h : ℕ}
variable {S : Set ℝ}

def periodic (S : Set ℝ) (r : ℝ) := ∀ z, z+r ∈ S ↔ z ∈ S

theorem periodic.ind (hp : periodic S r) :
    Function.Periodic (S.indicator (fun _ => (1:ℝ))) r := by
  intro z
  by_cases h : z ∈ S
  · rw [indicator_of_mem h,indicator_of_mem ((hp _).mpr h)]
  rw [indicator_of_notMem h,indicator_of_notMem (mt (hp z).mp h)]

theorem periodic.translate (hp : periodic S r) (hS : MeasurableSet S) (hr : 0 ≤ r)
    (s a : ℝ) : len S s (s+r) = len S a (a+r) := by
  rw [len_integral hS,len_integral hS,oo_eq (le_add_of_nonneg_right hr),
    oo_eq (le_add_of_nonneg_right hr),hp.ind.intervalIntegral_add_eq s a]

theorem periodic.sub (hp : periodic S 1) (hS : MeasurableSet S)
    (ha : len S a (a+1) ≤ b) (hl : t-s ≤ 1) : len S s t ≤ b := by
  apply (len_subset S (Ioo_subset_Ioo le_rfl (by linarith only [hl] : t ≤ s+1))).trans
  rwa [hp.translate hS zero_le_one s a]

theorem periodic.whole (hp : periodic S 1) (hS : MeasurableSet S)
    (ha : len S a (a+1) ≤ b) (hst : s ≤ t) : len S s t ≤ (t-s+1)*b := by
  rw [len_integral hS]
  have hh : len S 0 1 ≤ b := by simpa using hp.sub hS ha (show 1-(0:ℝ) ≤ 1 by norm_num)
  rw [len_integral hS] at hh
  exact (Shadow.full_period ((pay_const zero_le_one).ind hS) hp.ind hst).trans
    (mul_le_mul_of_nonneg_left hh (by linarith only [hst]))

theorem periodic.sign_length (hp : periodic S 1) (hS : MeasurableSet S)
    (ha : len S a (a+1) ≤ 0.5) (hst : s ≤ t) : len S s t ≤ (t-s)/2+0.25 := by
  let n := ⌊t-s⌋
  have hn : 0 ≤ (n:ℝ) := by exact_mod_cast (show 0 ≤ n from Int.floor_nonneg.mpr (sub_nonneg.mpr hst))
  have hs : s ≤ s+(n:ℝ) := by linarith only [hn]
  have ht : s+(n:ℝ) ≤ t := by linarith only [show (n:ℝ) ≤ t-s from Int.floor_le _]
  have hv : len S s (s+n) = (n:ℝ) * len S s (s+1) := by
    have h := hp.ind.intervalIntegral_add_zsmul_eq n s ((pay_const zero_le_one).ind hS).interval
    rw [zsmul_eq_mul,mul_one,zsmul_eq_mul] at h
    rwa [len_integral hS,len_integral hS,oo_eq hs,oo_eq (by linarith only : s ≤ s+1)]
  have h₁ := hp.sub hS ha (show t-(s+n) ≤ 1 by
    linarith only [show t-s < (n:ℝ)+1 from Int.lt_floor_add_one _])
  have h₂ := len_le S ht
  have h₃ := mul_le_mul_of_nonneg_left (hp.sub hS ha (show s+1-s ≤ 1 by linarith only)) hn
  rw [len_add hS hs ht,hv]
  linarith only [h₁,h₂,h₃]

def cosine (z : ℝ) := cos (2*π*z)
def signArc (r : ℝ) := {z | 0 < r*cosine z}

theorem cos_turn (z : ℝ) : cosine (z+1) = cosine z := by
  rw [cosine,mul_add,mul_one,cos_add_two_pi,cosine]

theorem sign_meas (r : ℝ) : MeasurableSet (signArc r) := by
  unfold signArc cosine
  exact measurableSet_lt measurable_const (by fun_prop)

theorem cos_hit (hz : z ∈ Ioo (-0.25) 0.25) : 0 < cosine z := by
  apply cos_pos_of_mem_Ioo
  constructor
  · linarith only [mul_lt_mul_of_pos_left hz.1 pi_pos]
  linarith only [mul_lt_mul_of_pos_left hz.2 pi_pos]

theorem cos_miss (hz : z ∈ Ioo 0.25 0.75) : cosine z < 0 := by
  apply cos_neg_of_pi_div_two_lt_of_lt
  · linarith only [mul_lt_mul_of_pos_left hz.1 pi_pos]
  linarith only [mul_lt_mul_of_pos_left hz.2 pi_pos]

theorem sign_length (r : ℝ) (hst : s ≤ t) : len (signArc r) s t ≤ (t-s)/2+0.25 := by
  have hp : periodic (signArc r) 1 := fun z => by simp only [signArc,mem_ofPred_eq,cos_turn]
  apply hp.sign_length (a := -0.25) (sign_meas r) _ hst
  rw [show (-0.25:ℝ)+1 = 0.75 by norm_num]
  rcases le_total 0 r with hr|hr
  · have ht : Ioo (-0.25) 0.75 ∩ signArc r ⊆ Icc (-0.25) 0.25 := by
      intro z hz
      exact ⟨hz.1.1.le,le_of_not_gt fun he => hz.2.not_ge
        (mul_nonpos_of_nonneg_of_nonpos hr (cos_miss ⟨he,hz.1.2⟩).le)⟩
    exact (measureReal_mono ht measure_Icc_lt_top.ne).trans (by norm_num)
  have ht : Ioo (-0.25) 0.75 ∩ signArc r ⊆ Icc 0.25 0.75 := by
    intro z hz
    exact ⟨le_of_not_gt fun he => hz.2.not_ge
      (mul_nonpos_of_nonpos_of_nonneg hr (cos_hit ⟨hz.1.1,he⟩).le),hz.1.2.le⟩
  exact (measureReal_mono ht measure_Icc_lt_top.ne).trans (by norm_num)

end StandardMapModerateThreshold.Oscillation
