module

public import StandardMapModerateThreshold.Slow.Polynomial
public import StandardMapModerateThreshold.Oscillation.Cuts

/-!
# Accumulation of sign mismatches along the fast coordinate
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Slow

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z s t a r L B w : ℝ} {h : ℕ} {u v : Arm k B}

open Polynomial

variable {P : ℝ[X]} {S : Set ℝ} {A : ℝ}

theorem same_region (hP : ∀ z ∈ Ioo s t, z ∉ zeros P)
    (hv : ∀ z ∈ Ioo s t, v.wave z ≠ 0)
    (hs : ∀ z ∈ Ioo s t, z ∉ S → 0 < (P.eval z * v.wave z)*u.wave z) :
    ∃ r : ℝ, ∀ z ∈ Ioo s t, z ∉ S → u.phase z ∈ signArc r := by
  by_cases hh : ∃ z ∈ Ioo s t, z ∉ S
  · obtain ⟨z,hz,hg⟩ := hh
    have hp : P ≠ 0 := by
      intro h
      simpa [h] using hs _ hz hg
    have hn (w : ℝ) (hw : w ∈ Ioo s t) : P.eval w * v.wave w ≠ 0 :=
      mul_ne_zero (mt (zero_mem hp).mpr (hP w hw)) (hv w hw)
    have hc : Continuous (fun z => P.eval z * v.wave z) := by
      have hp : Continuous (fun z => P.eval z) :=
        continuous_iff_continuousAt.mpr fun z => (P.hasDerivAt z).continuousAt
      have he : Continuous v.phase :=
        continuous_iff_continuousAt.mpr fun z => (v.phase_deriv z).hasDerivAt.continuousAt
      exact hp.mul (Real.continuous_cos.comp ((continuous_const (y := 2*π)).mul he))
    refine ⟨P.eval z*v.wave z,?_⟩
    intro w hw hg'
    exact trans_sign (sign_fixed (f := fun z => P.eval z*v.wave z) hc.continuousOn hn hz hw) (hs w hw hg')
  exact ⟨0,fun z hz hn => (hh ⟨z,hz,hn⟩).elim⟩

theorem counted (hu : Curve u.phase u.rate s t) (hv : Curve v.phase v.rate s t)
    (ha : ∀ z ∈ Ioo s t, u.rate z ≤ A) (hS : MeasurableSet S)
    (hs : ∀ z ∈ Ioo s t, z ∉ S → 0 < (P.eval z * v.wave z)*u.wave z) :
    (u.phase t - u.phase s)/2 ≤ A * len S s t +
      0.25*((P.natDegree:ℝ) + 2*(v.phase t-v.phase s)+2) := by
  obtain ⟨Q,hQ,hq⟩ := cos_cuts hv
  let cuts := zeros P ∪ Q
  have hc : (cuts.card:ℝ) ≤ (P.natDegree:ℝ) + (2*(v.phase t-v.phase s)+1) := by
    have he : cuts.card ≤ P.natDegree + Q.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (zeros_card P) _)
    have hr : (cuts.card:ℝ) ≤ P.natDegree + (Q.card:ℝ) := by exact_mod_cast he
    linarith only [hr,hQ]
  let L := fun w z => (u.phase z-u.phase w)/2 - A*len S w z
  have hadd : ∀ {w z y}, s ≤ w → w ≤ y → y ≤ z → z ≤ t → L w z = L w y + L y z := by
    intro w z y _ h₁ h₂ _
    unfold L
    rw [len_add hS h₁ h₂]
    ring
  have he : L s t ≤ ((cuts.card:ℝ)+1)*0.25 := by
    apply divide cuts hu.ab (by norm_num) hadd
    intro w z h₁ h₂ h₃ hh
    have ha' := Ioo_subset_Ioo h₁ h₃
    have hp : ∀ r ∈ Ioo w z, r ∉ zeros P :=
      fun r hr hm => hh r hr (Finset.mem_union_left _ hm)
    have hv' : ∀ r ∈ Ioo w z, v.wave r ≠ 0 :=
      fun r hr hm => hh r hr (Finset.mem_union_right _ (hq r (ha' hr) hm))
    obtain ⟨r,hr⟩ := same_region hp hv' (fun r h => hs _ (ha' h))
    have hw := hu.sub h₁ h₃ h₂
    have ht := hw.split_bound hS (sign_meas r) (fun r h => ha _ (ha' h)) hr
    unfold L
    linarith only [ht,sign_length r hw.ends]
  unfold L at he
  linarith only [hc,he]

theorem Detect.bound (hP : Detect u v a x P) (hst : Ioo s t ⊆ patch k x)
    (hu : Curve u.phase u.rate s t) (hv : Curve v.phase v.rate s t)
    (ha : ∀ z ∈ Ioo s t, u.rate z ≤ A) (hS : MeasurableSet S)
    (hs : ∀ z ∈ Ioo s t, z ∉ S → Safe u v z) :
    (u.phase t - u.phase s)/2 ≤ A *
      len (free u v a x ∪ S ∪ collar (zeros P) (margin k)) s t +
      0.25*((P.natDegree:ℝ) + 2*(v.phase t-v.phase s)+2) := by
  apply counted hu hv ha (((free_meas _ _ _ _).union hS).union (collar_meas _ _))
  intro z hz hn
  obtain ⟨y,_,he,h⟩ := hP z (hst hz) (hs _ hz (fun h => hn (Or.inl (Or.inr h))))
    (fun h => hn (Or.inl (Or.inl h)))
  have hp : P ≠ 0 := by
    intro hr
    simp [hr] at h
  have hi := trans_sign (near_sign hp (fun h => hn (Or.inr h)) he) h
  rwa [mul_assoc,mul_comm (v.wave z)]

end StandardMapModerateThreshold.Slow
