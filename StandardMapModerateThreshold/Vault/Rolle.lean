module

public import StandardMapModerateThreshold.Oscillation.Cuts

/-!
# Counting different levels of a polynomial quotient
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Vault

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {y z t a b r s C : ℝ}

open Oscillation (zeros zero_mem zeros_card)
variable {P H : Polynomial ℝ} {c : ℝ}

open Polynomial

def level (P H : Polynomial ℝ) (c : ℝ) := P+Polynomial.C c*H

def critical (P H : Polynomial ℝ) := derivative P * H - P * derivative H

theorem critical_size (P H : Polynomial ℝ) :
    (critical P H).natDegree ≤ P.natDegree+H.natDegree := by
  apply (natDegree_sub_le _ _).trans
  exact max_le (natDegree_mul_le.trans (Nat.add_le_add_right
    ((natDegree_derivative_le _).trans (Nat.sub_le ..)) _))
    (natDegree_mul_le.trans (Nat.add_le_add_left ((natDegree_derivative_le _).trans
      (Nat.sub_le ..)) _))

theorem level_size (P H : Polynomial ℝ) (c : ℝ) :
    (level P H c).natDegree ≤ max P.natDegree H.natDegree :=
  (natDegree_add_le _ _).trans (max_le_max le_rfl (natDegree_C_mul_le _ _))

theorem level_eq (h : level P H c ≠ 0) (hn : H.eval z ≠ 0) :
    z ∈ zeros (level P H c) ↔ P.eval z/H.eval z = -c := by
  rw [zero_mem h,level,eval_add,eval_mul,eval_C,div_eq_iff hn,neg_mul]
  exact add_eq_zero_iff_eq_neg

theorem quo_mvt (P : Polynomial ℝ) (hst : s < t) (h : ∀ z ∈ Icc s t, H.eval z ≠ 0) :
    ∃ z ∈ Ioo s t, (critical P H).eval z / H.eval z^2 =
      (P.eval t/H.eval t-P.eval s/H.eval s)/(t-s) := by
  apply exists_hasDerivAt_eq_slope (fun z => P.eval z / H.eval z)
    (fun z => (critical P H).eval z/H.eval z^2) hst
    (fun z hz => ((P.hasDerivAt z).continuousAt.div (H.hasDerivAt z).continuousAt (h z hz)).continuousWithinAt)
  intro z hz
  rw [critical,eval_sub,eval_mul,eval_mul]
  exact (P.hasDerivAt z).div (H.hasDerivAt z) (h z (Ioo_subset_Icc_self hz))

theorem rolle (hst : s < t) (h : ∀ z ∈ Icc s t, H.eval z ≠ 0)
    (hs : s ∈ zeros (level P H c)) (ht : t ∈ zeros (level P H c)) :
    ∃ z ∈ Ioo s t, z ∈ zeros (critical P H) := by
  have hp : level P H c ≠ 0 := by intro hh; simp [hh,zeros] at hs
  have h₁ := (level_eq hp (h _ (left_mem_Icc.mpr hst.le))).mp hs
  have h₂ := (level_eq hp (h _ (right_mem_Icc.mpr hst.le))).mp ht
  obtain ⟨z,hz,h₃⟩ := quo_mvt P hst h
  rw [h₁,h₂,sub_self,zero_div] at h₃
  have hn : critical P H ≠ 0 := by
    intro he
    obtain ⟨r,hr,hh⟩ := (Ioo_infinite hst).exists_notMem_finset (zeros (level P H c))
    obtain ⟨w,hw,hw'⟩ := quo_mvt P hr.1 (fun y hy => h _ (Icc_subset_Icc_right hr.2.le hy))
    rw [he,eval_zero,zero_div,eq_comm,div_eq_zero_iff] at hw'
    exact hh ((level_eq hp (h _ (Ioo_subset_Icc_self hr))).mpr
      ((sub_eq_zero.mp (hw'.resolve_right (sub_ne_zero.mpr hr.1.ne'))).trans h₁))
  exact ⟨z,hz,(zero_mem hn).mpr ((div_eq_zero_iff.mp h₃).resolve_right
    (pow_ne_zero _ (h _ (Ioo_subset_Icc_self hz))))⟩

variable {f : ℝ → ℝ} {U : Finset ℝ}

open Classical in
def points (P H : Polynomial ℝ) (a b c : ℝ) (f : ℝ → ℝ) :=
  (zeros (level P H c) ∪ zeros (level P H (-c))).filter fun z =>
    z ∈ Icc a b ∧ ((0 < f z ∧ z ∈ zeros (level P H c)) ∨
      (f z < 0 ∧ z ∈ zeros (level P H (-c))))

theorem points_pos (hz : z ∈ Icc a b) (hf : 0 < f z) (hp : z ∈ zeros (level P H c)) :
    z ∈ points P H a b c f :=
  Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inl hp),hz,Or.inl ⟨hf,hp⟩⟩

theorem points_neg (hz : z ∈ Icc a b) (hf : f z < 0) (hp : z ∈ zeros (level P H (-c))) :
    z ∈ points P H a b c f :=
  Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr hp),hz,Or.inr ⟨hf,hp⟩⟩

theorem points_size (P : Polynomial ℝ) (c : ℝ) (hH : ∀ z ∈ Icc a b, H.eval z ≠ 0)
    (hf : Continuous f) (hr : ∀ z ∈ Ioo a b, f z = 0 → z ∈ U) :
    (points P H a b c f).card ≤ P.natDegree + H.natDegree + U.card + 1 := by
  apply le_trans (b:=(zeros (critical P H) ∪ U).card+1)
  · apply Finset.card_le_of_interleaved
    intro s hs t ht hst _
    obtain ⟨_,hs,h₁⟩ := Finset.mem_filter.mp hs
    obtain ⟨_,ht,h₂⟩ := Finset.mem_filter.mp ht
    have hh := fun z hz => hH z (Icc_subset_Icc hs.1 ht.2 (show z ∈ Icc s t from hz))
    have h (z : ℝ) (hz : z ∈ Ioo s t) (he : f z = 0) :
        z ∈ zeros (critical P H) ∪ U := Finset.mem_union.mpr
      (Or.inr (hr z (Ioo_subset_Ioo hs.1 ht.2 hz) he))
    rcases h₁ with ⟨h₁,hp⟩ | ⟨h₁,hp⟩ <;> rcases h₂ with ⟨h₂,hq⟩ | ⟨h₂,hq⟩
    · obtain ⟨z,hz,he⟩ := rolle hst hh hp hq
      exact ⟨z,Finset.mem_union.mpr (Or.inl he),hz⟩
    · obtain ⟨z,hz,he⟩ := intermediate_value_Ioo' hst.le hf.continuousOn
        (show (0:ℝ) ∈ _ from ⟨h₂,h₁⟩)
      exact ⟨z,h z hz he,hz⟩
    · obtain ⟨z,hz,he⟩ := intermediate_value_Ioo hst.le hf.continuousOn
        (show (0:ℝ) ∈ _ from ⟨h₁,h₂⟩)
      exact ⟨z,h z hz he,hz⟩
    obtain ⟨z,hz,he⟩ := rolle hst hh hp hq
    exact ⟨z,Finset.mem_union.mpr (Or.inl he),hz⟩
  exact Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right ((zeros_card _).trans (critical_size P H)) _)) _

end StandardMapModerateThreshold.Vault
