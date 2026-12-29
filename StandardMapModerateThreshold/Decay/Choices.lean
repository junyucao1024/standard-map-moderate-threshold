module

public import StandardMapModerateThreshold.Decay.Debit

/-!
# Local choices and simultaneous bounds for all prefixes
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Decay

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Finset

abbrev Rule := ℕ → ℝ → Prop

/-- Each label in s receives a payment, chosen separately at the point. -/
def Paid (p : Rule) (s : Finset ℕ) (C : ℝ) :=
  ∃ w : ℕ → ℝ, (∀ i ∈ s, p i (w i)) ∧ ∑ i ∈ s, w i ≤ C

def Reserve (p : Rule) (s : Finset ℕ) (C : ℝ) :=
  ∀ j : ℕ, Paid p (s.filter (· < j)) C

variable {p : Rule} {s t : Finset ℕ} {C D : ℝ} {i : ℕ}

theorem Paid.empty (p : Rule) (h : 0 ≤ C) : Paid p ∅ C :=
  ⟨0,by simp,by simpa using h⟩

theorem Paid.mono (h : Paid p s C) (h' : C ≤ D) : Paid p s D := by
  obtain ⟨w,hw,hc⟩ := h
  exact ⟨w,hw,hc.trans h'⟩

theorem Paid.join (hs : Paid p s C) (ht : Paid p t D) (hd : Disjoint s t) :
    Paid p (s ∪ t) (C+D) := by
  obtain ⟨w,hw,hc⟩ := hs
  obtain ⟨v,hv,hb⟩ := ht
  let u (i) := if i ∈ s then w i else v i
  have h₁ (i) (hi : i ∈ s) : u i = w i := ite_eq_left hi
  have h₂ (i) (hi : i ∈ t) : u i = v i :=
    ite_eq_right (fun he => disjoint_left.mp hd he hi)
  refine ⟨u,fun i hi => ?_,?_⟩
  · rcases mem_union.mp hi with h|h
    · rw [h₁ i h]; exact hw i h
    rw [h₂ i h]; exact hv i h
  rw [sum_union hd,sum_congr rfl h₁,sum_congr rfl h₂]
  exact add_le_add hc hb

theorem Reserve.empty (p : Rule) : Reserve p ∅ 0 :=
  fun _ => by rw [filter_empty]; exact Paid.empty _ le_rfl

theorem Reserve.mono (h : Reserve p s C) (h' : C ≤ D) : Reserve p s D :=
  fun j => (h j).mono h'

theorem Reserve.join (hs : Reserve p s C) (ht : Reserve p t D) (hd : Disjoint s t) :
    Reserve p (s ∪ t) (C+D) := by
  intro j
  rw [filter_union]
  exact (hs j).join (ht j) (hd.mono (filter_subset _ _) (filter_subset _ _))

theorem Reserve.step (hs : Reserve p s C) (hi : ∀ j ∈ s, i < j) (hp : p i D) :
    Reserve p (insert i s) (max 0 (D+C)) := by
  intro j
  by_cases h : i < j
  · have hd : Paid p {i} D := ⟨fun _ => D,by simpa using hp,by simp⟩
    have ht : Disjoint {i} (s.filter (· < j)) :=
      disjoint_singleton_left.mpr (fun he => lt_irrefl i (hi _ (mem_filter.mp he).1))
    rw [filter_insert,ite_eq_left h,← singleton_union]
    exact (hd.join (hs j) ht).mono (le_max_right _ _)
  have he : (insert i s).filter (· < j) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun k hk => ?_
    obtain ⟨hk,hkj⟩ := mem_filter.mp hk
    rcases mem_insert.mp hk with rfl|hk
    · exact h hkj
    exact h ((hi _ hk).trans hkj)
  rw [he]
  exact Paid.empty _ (le_max_left _ _)

end StandardMapModerateThreshold.Decay
