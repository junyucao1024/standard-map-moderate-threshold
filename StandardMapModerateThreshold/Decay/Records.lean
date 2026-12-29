module

public import StandardMapModerateThreshold.High.Observer

/-!
# Record crossings on an integer height grid
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Decay

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Finset
open scoped Classical

/-- Date zero in a record process denotes the initial tangent pair at
positions one and zero. The row joining dates n and n+1 is at position n+1. -/
structure Track where
  f : ℕ → ℝ
  B : ℕ → ℝ
  start : f 0 = 0
  zero : B 0 = 0
  up : ∀ n, f (n+1) - f n ≤ B (n+1) - B n
  lo : ∀ n, 0.825 ≤ B (n+1) - B n
  hi : ∀ n, B (n+1) - B n ≤ 1

def ceiling (f : ℕ → ℝ) (n : ℕ) :=
  (range (n+1)).sup' (by simp) f

theorem ceiling_le_iff {f : ℕ → ℝ} {n : ℕ} {a : ℝ} :
    ceiling f n ≤ a ↔ ∀ i ≤ n, f i ≤ a := by
  simp [ceiling,sup'_le_iff]

theorem le_ceiling (f : ℕ → ℝ) {n i : ℕ} (hi : i ≤ n) : f i ≤ ceiling f n :=
  ceiling_le_iff.mp le_rfl _ hi

theorem ceiling_mono (f : ℕ → ℝ) : Monotone (ceiling f) :=
  fun _ _ h => ceiling_le_iff.mpr fun _ hi => le_ceiling f (hi.trans h)

@[simp] theorem ceiling_zero (f : ℕ → ℝ) : ceiling f 0 = f 0 :=
  le_antisymm (ceiling_le_iff.mpr (by simp)) (le_ceiling f le_rfl)

theorem ceiling_next (f : ℕ → ℝ) (n : ℕ) :
    ceiling f (n+1) = max (ceiling f n) (f (n+1)) := by
  apply le_antisymm _ (max_le (ceiling_mono f n.le_succ) (le_ceiling f le_rfl))
  refine ceiling_le_iff.mpr fun i hi => ?_
  rcases hi.eq_or_lt with hi|hi
  · rw [hi]; exact le_max_right _ _
  exact (le_ceiling f (Nat.le_of_lt_succ hi)).trans (le_max_left _ _)

def label (r : ℕ) := (r:ℝ) / 4096

theorem label_count {s : Finset ℕ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ i ∈ s, label i ∈ Set.Icc a b) :
    (s.card:ℝ) ≤ 4096*(b-a) + 1 := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · rw [hs,card_empty,Nat.cast_zero]; linarith only [hab]
  have hl := (h _ (min'_mem s hs)).1
  have hr := (h _ (max'_mem s hs)).2
  have hc := card_le_card (show s ⊆ Icc (s.min' hs) (s.max' hs) from fun i hi =>
    mem_Icc.mpr ⟨min'_le s i hi,le_max' s i hi⟩)
  rw [Nat.card_Icc] at hc
  have ht : s.min' hs ≤ s.max' hs := min'_le _ _ (max'_mem _ _)
  have hh : (s.card:ℝ) + (s.min' hs:ℝ) ≤ (s.max' hs:ℝ) + 1 := by
    exact_mod_cast (show s.card + s.min' hs ≤ s.max' hs + 1 by omega)
  unfold label at hl hr
  linarith only [hl,hr,hh]

namespace Track

variable (t : Track)

def discount (c : ℝ) (n : ℕ) := t.f n - c*t.B n
def Record (c : ℝ) (n : ℕ) := ∀ i ≤ n, t.discount c i ≤ t.discount c n
def Seen (r : ℕ) := ∃ j, 0 < j ∧ t.Record 0.563 j ∧
  ceiling t.f (j-1) ≤ label r ∧ label r ≤ t.f j

theorem B_mono : Monotone t.B :=
  monotone_nat_of_le_succ (fun i => by linarith only [t.lo i])

theorem step (n : ℕ) : t.f (n+1) ≤ t.f n + 1 := by
  linarith only [t.up n,t.hi n]

theorem growth {i n : ℕ} (h : i ≤ n) :
    t.f n ≤ t.f i + ((n:ℝ)-i) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [Nat.cast_succ]; linarith only [ih,t.step n]

theorem width {r : ℕ} (h : t.Seen r) :
    ∃ j, 0 < j ∧ t.Record 0.563 j ∧ t.f j ∈ Set.Icc (label r) (label r+1) := by
  obtain ⟨_|j,hj,hr,hl,hu⟩ := h
  · omega
  exact ⟨_,hj,hr,hu,(t.step j).trans
    (add_le_add_left ((le_ceiling t.f (le_refl j)).trans hl) 1)⟩

theorem past {j i : ℕ} {c : ℝ} (hr : t.Record c j) (hc : 0 ≤ c) (hij : i ≤ j) :
    t.f i ≤ t.f j := by
  have h := hr i hij
  unfold discount at h
  linarith only [h,mul_le_mul_of_nonneg_left (t.B_mono hij) hc]

theorem paid_step (n : ℕ) :
    ceiling (t.discount 0.563) (n+1) - ceiling (t.discount 0.563) n ≤
      0.437 * (ceiling t.f (n+1) - ceiling t.f n) := by
  have hf := ceiling_mono t.f (Nat.le_succ n)
  have hd : ceiling t.f n ≤ ceiling (t.discount 0.563) n + 0.563 * t.B n := by
    refine ceiling_le_iff.mpr fun i hi => ?_
    have h := le_ceiling (t.discount 0.563) hi
    unfold discount at h ⊢
    linarith only [h,t.B_mono hi]
  have hs : ceiling t.f (n+1) ≤ ceiling t.f n + (t.B (n+1)-t.B n) := by
    rw [ceiling_next]; apply max_le
    · linarith only [t.lo n]
    linarith only [t.up n,le_ceiling t.f (le_refl n)]
  rw [ceiling_next (t.discount _),← max_sub_sub_right]
  apply max_le
  · linarith only [hf]
  unfold discount at hd ⊢
  linarith only [hs,hd,le_ceiling t.f (le_refl (n+1))]

theorem discount_le (n : ℕ) :
    ceiling t.f n - 0.563*t.B n ≤ ceiling (t.discount 0.563) n := by
  rw [sub_le_iff_le_add]
  refine ceiling_le_iff.mpr fun i hi => ?_
  have h := le_ceiling (t.discount 0.563) hi
  unfold discount at h ⊢
  linarith only [h,t.B_mono hi]

/-- Charge each new missed level at the first crossing of its height.
Only the rise of the ordinary maximum is charged on a nonrecord date. -/
theorem lost (n : ℕ) (s : Finset ℕ)
    (h : ∀ r ∈ s, 0 < label r ∧ label r ≤ ceiling t.f n ∧ ¬t.Seen r) :
    (s.card:ℝ) ≤ 4096*(ceiling t.f n - ceiling (t.discount 0.563) n * (1000/437)) + n := by
  induction n generalizing s with
  | zero =>
    have hs : s = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      obtain ⟨hl,hr,_⟩ := h i hi
      simp [t.start] at hr
      exact hl.not_ge hr
    simp [hs,discount,t.start,t.zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    let g := t.discount 0.563
    by_cases he : ceiling g n ≤ g (n+1)
    · have hs (r) (hr : r ∈ s) : label r ≤ ceiling t.f n := by
        obtain ⟨_,hu,hn⟩ := h r hr
        by_contra! ht
        rw [ceiling_next] at hu
        refine hn ⟨n+1,Nat.zero_lt_succ _,?_,ht.le,(le_max_iff.mp hu).resolve_left ht.not_ge⟩
        intro i hi
        rcases hi.eq_or_lt with rfl|hi
        · exact le_rfl
        exact (le_ceiling g (Nat.le_of_lt_succ hi)).trans he
      have hh := ih s fun i hi => ⟨(h i hi).1,hs i hi,(h i hi).2.2⟩
      linarith only [hh,t.paid_step n]
    have hh := ih (s.filter fun i => label i ≤ ceiling t.f n) fun i hi => by
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      exact ⟨(h i hi).1,hi',(h i hi).2.2⟩
    have hu := label_count (s := s.filter fun i => ¬label i ≤ ceiling t.f n)
      (ceiling_mono t.f n.le_succ) fun i hi => by
        obtain ⟨hi,hi'⟩ := mem_filter.mp hi
        exact ⟨le_of_not_ge hi',(h i hi).2.1⟩
    have hc := congrArg Nat.cast (α := ℕ) (β := ℝ)
      (card_filter_add_card_filter_not (s := s) (fun i => label i ≤ ceiling t.f n))
    rw [Nat.cast_add] at hc
    rw [ceiling_next (t.discount _),max_eq_left (le_of_not_ge he)]
    unfold g
    rw [Nat.succ_eq_add_one] at hu
    linarith only [hc,hh,hu]

theorem missed (n : ℕ) (s : Finset ℕ)
    (h : ∀ r ∈ s, 0 < label r ∧ label r ≤ t.f n ∧ ¬t.Seen r) :
    (s.card:ℝ) / 4096 ≤ (563/437)*(t.B n - t.f n) + n/4096 := by
  have hh := t.lost n s fun r hr => ⟨(h r hr).1,
    (h r hr).2.1.trans (le_ceiling _ le_rfl),(h r hr).2.2⟩
  linarith only [hh,t.discount_le n,le_ceiling t.f (le_refl n)]

end Track

end StandardMapModerateThreshold.Decay
