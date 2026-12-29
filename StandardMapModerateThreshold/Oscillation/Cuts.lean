module

public import StandardMapModerateThreshold.Oscillation.Periods

/-!
# Counting polynomial and phase zeros
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Oscillation

open Expansion Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {x y z s t a b g w d : ℝ} {i j h : ℕ}

open Polynomial

variable {f g : ℝ → ℝ}

def zeros (P : ℝ[X]) := P.roots.toFinset

theorem zeros_card (P : ℝ[X]) : (zeros P).card ≤ P.natDegree :=
  (Multiset.toFinset_card_le _).trans (card_roots' _)

theorem zero_mem {P : ℝ[X]} (h : P ≠ 0) : t ∈ zeros P ↔ P.eval t = 0 :=
  Multiset.mem_toFinset.trans (Polynomial.mem_roots h)

theorem sign_fixed (hf : ContinuousOn f (Icc s t))
    (hn : ∀ z ∈ Ioo s t, f z ≠ 0) (hx : x ∈ Ioo s t) (hy : y ∈ Ioo s t) :
    0 < f x * f y := by
  have he : ∀ a ∈ Ioo s t, ∀ b ∈ Ioo s t, f a < 0 → 0 < f b → False := by
    intro a ha b hb h₁ h₂
    rcases le_total a b with hh|hh
    · obtain ⟨z,hz,hf'⟩ := intermediate_value_Ioo hh
        (hf.mono (Icc_subset_Icc ha.1.le hb.2.le)) (show (0:ℝ) ∈ _ from ⟨h₁,h₂⟩)
      exact hn z ⟨ha.1.trans hz.1,hz.2.trans hb.2⟩ hf'
    obtain ⟨z,hz,hf'⟩ := intermediate_value_Ioo' hh
      (hf.mono (Icc_subset_Icc hb.1.le ha.2.le)) (show (0:ℝ) ∈ _ from ⟨h₁,h₂⟩)
    exact hn z ⟨hb.1.trans hz.1,hz.2.trans ha.2⟩ hf'
  rcases (hn x hx).lt_or_gt with h|h <;> rcases (hn y hy).lt_or_gt with h'|h'
  · exact mul_pos_of_neg_of_neg h h'
  · exact (he _ hx _ hy h h').elim
  · exact (he _ hy _ hx h' h).elim
  exact mul_pos h h'

theorem int_grid (hst : s ≤ t) :
    ((Finset.Icc ⌈s⌉ ⌊t⌋).card : ℝ) ≤ t-s+1 := by
  rw [Int.card_Icc]
  rcases le_total 0 (⌊t⌋+1-⌈s⌉) with hp|hp
  · have hh : ((⌊t⌋+1-⌈s⌉).toNat:ℝ) = (⌊t⌋:ℝ)+1-⌈s⌉ := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hp]
      push_cast; rfl
    rw [hh]
    linarith only [Int.floor_le t,Int.le_ceil s]
  rw [Int.toNat_eq_zero.mpr hp,Nat.cast_zero]
  linarith only [hst]

theorem cos_index {z : ℝ} (hz : cosine z = 0) : ∃ j : ℤ, 2*z-0.5 = j := by
  obtain ⟨j,hj⟩ := cos_eq_zero_iff.mp hz
  refine ⟨j,mul_right_cancel₀ pi_ne_zero ?_⟩
  linarith only [hj]

theorem cos_cuts (H : Curve f g s t) :
    ∃ P : Finset ℝ, (P.card:ℝ) ≤ 2*(f t-f s)+1 ∧
      ∀ z ∈ Ioo s t, cosine (f z) = 0 → z ∈ P := by
  let a := 2*f s-0.5
  let b := 2*f t-0.5
  let J := Finset.Icc ⌈a⌉ ⌊b⌋
  let h := fun i : ℤ => Function.invFunOn f (Icc s t) ((i+0.5)/2)
  have hi : a ≤ b := by unfold a b; linarith only [H.ends]
  refine ⟨J.image h,?_,?_⟩
  · apply (Nat.cast_le.mpr Finset.card_image_le).trans
    apply (int_grid hi).trans
    unfold a b; linarith only
  intro z hz hh
  obtain ⟨i,he⟩ := cos_index hh
  have hw := Ioo_subset_Icc_self hz
  have ha := H.rise.monotoneOn (left_mem_Icc.mpr H.ab) hw hz.1.le
  have hb := H.rise.monotoneOn hw (right_mem_Icc.mpr H.ab) hz.2.le
  apply Finset.mem_image.mpr
  refine ⟨i,Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_,Int.le_floor.mpr ?_⟩,?_⟩
  · unfold a; linarith only [ha,he]
  · unfold b; linarith only [hb,he]
  unfold h
  rw [show ((i:ℝ)+0.5)/2 = f z by linarith only [he]]
  exact H.rise.injOn.leftInvOn_invFunOn hw

theorem near_sign {P : ℝ[X]} (hP : P ≠ 0) (ht : t ∉ collar (zeros P) d) (h : |t-y| ≤ d) :
    0 < P.eval t * P.eval y := by
  let a := t-d
  let b := t+d
  have h₁ : t ∈ Icc a b := by
    have hd := le_trans (abs_nonneg _) h
    exact ⟨sub_le_self _ hd,le_add_of_nonneg_right hd⟩
  have h₂ : y ∈ Icc a b :=
    ⟨by unfold a;linarith only [(abs_le.mp h).2],by unfold b;linarith only [(abs_le.mp h).1]⟩
  have hn : ∀ z ∈ Icc a b, P.eval z ≠ 0 := by
    intro z hz hh
    apply collar_ne ht _ ((zero_mem hP).mpr hh)
    unfold a b at hz
    exact abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have he (w x : ℝ) (hw : w ∈ Icc a b) (hx : x ∈ Icc a b)
      (hw' : P.eval w < 0) (hx' : 0 < P.eval x) : False := by
    have hc : Continuous (fun t => P.eval t) := continuous_iff_continuousAt.mpr fun t => (P.hasDerivAt t).continuousAt
    obtain ⟨z,hz,hh⟩ := hc.continuousOn.surjOn_Icc hw hx
      (show (0:ℝ) ∈ Icc (P.eval w) (P.eval x) from ⟨hw'.le,hx'.le⟩)
    exact hn z hz hh
  rcases (hn _ h₁).lt_or_gt with hh|hh <;> rcases (hn _ h₂).lt_or_gt with hy|hy
  · exact mul_pos_of_neg_of_neg hh hy
  · exact (he _ _ h₁ h₂ hh hy).elim
  · exact (he _ _ h₂ h₁ hy hh).elim
  exact mul_pos hh hy

end StandardMapModerateThreshold.Oscillation
