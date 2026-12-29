module

public import StandardMapModerateThreshold.Long.Segment

/-!
# Disjoint charges for overlapping terminal extensions
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Long

open Real Finset OAI.StandardMapEntropy

def cumulative (q : ℤ → ℝ) (i : ℤ) : ℝ := seg q 0 i - seg q i 0

variable {a b c t r : ℤ} {u q : ℤ → ℝ} {α C : ℝ}

theorem cumulative_diff (q : ℤ → ℝ) (h : a ≤ b) :
    cumulative q b - cumulative q a = seg q a b := by
  unfold cumulative
  rcases le_total 0 a with ha|ha
  · rw [seg_zero q (ha.trans h),seg_zero q ha,← seg_join _ ha h]
    abel
  rcases le_total b 0 with hb|hb
  · rw [seg_zero q hb,seg_zero q (h.trans hb),← seg_join _ h hb]
    abel
  rw [seg_zero q hb,seg_zero q ha,← seg_join _ ha hb]
  abel

theorem cumulative_mono (hp : ∀ i, 0 ≤ q i) : Monotone (cumulative q) := by
  intro i j hij
  rw [← sub_nonneg,cumulative_diff q hij]
  exact seg_nn hp _ _

/-- An interval bound with a fixed overhead and a finite extension to the right. -/
structure Delay (u q : ℤ → ℝ) (α C : ℝ) (r : ℤ) : Prop where
  upos : ∀ i, 0 ≤ u i
  qpos : ∀ i, 0 ≤ q i
  apos : 0 ≤ α
  rpos : 0 ≤ r
  joinable : α*r ≤ C
  bound : ∀ {a b : ℤ}, a ≤ b → seg u a b ≤ α*((b:ℝ)-a)+C+seg q a (b+r)

namespace Delay

def balance (u q : ℤ → ℝ) (α C : ℝ) (a b : ℤ) :=
  cumulative q a + (seg u a b - α*((b:ℝ)-a) - C)

def gains (u q : ℤ → ℝ) (α C : ℝ) (t : ℤ) : Set ℝ :=
  {x | ∃ a b, a ≤ b ∧ b ≤ t ∧ x = balance u q α C a b}

def value (u q : ℤ → ℝ) (α C : ℝ) (t : ℤ) : ℝ :=
  max (cumulative q t) (sSup (gains u q α C t))

theorem gains_nonempty (u q : ℤ → ℝ) (α C : ℝ) (t : ℤ) :
    (gains u q α C t).Nonempty := ⟨_,t,t,le_rfl,le_rfl,rfl⟩

variable (h : Delay u q α C r)
include h

theorem balance_le (hab : a ≤ b) :
    balance u q α C a b ≤ cumulative q (b+r) := by
  rw [balance,add_comm,← le_sub_iff_add_le,
    cumulative_diff q (show a ≤ b+r from hab.trans (le_add_of_nonneg_right h.rpos))]
  linarith only [h.bound hab]

theorem gains_le {x : ℝ} (hx : x ∈ gains u q α C t) : x ≤ cumulative q (t+r) := by
  obtain ⟨a,b,hab,hbt,rfl⟩ := hx
  exact (h.balance_le hab).trans (cumulative_mono h.qpos (add_le_add_left hbt _))

theorem bdd (t : ℤ) : BddAbove (gains u q α C t) :=
  ⟨_,fun _ hx => h.gains_le hx⟩

theorem le_value (hab : a ≤ b) (hbt : b ≤ t) :
    balance u q α C a b ≤ value u q α C t :=
  (le_csSup (h.bdd t) (show balance u q α C a b ∈ gains u q α C t from
    ⟨a,b,hab,hbt,rfl⟩)).trans (le_max_right _ _)

theorem value_le (t : ℤ) : value u q α C t ≤ cumulative q (t+r) :=
  max_le (cumulative_mono h.qpos (le_add_of_nonneg_right h.rpos))
    (csSup_le (gains_nonempty _ _ _ _ _) (fun _ hx => h.gains_le hx))

theorem mono : Monotone (value u q α C) := by
  intro s t hst
  refine max_le_max (cumulative_mono h.qpos hst)
    (csSup_le_csSup (h.bdd t) (gains_nonempty _ _ _ _ _) ?_)
  rintro x ⟨a,b,hab,hbs,rfl⟩
  exact ⟨a,b,hab,hbs.trans hst,rfl⟩

end Delay

namespace Delay

variable (h : Delay u q α C r)
include h

theorem combine (hab : a ≤ b) (hbt : b ≤ t) (htc : t ≤ c) :
    balance u q α C a b + (seg u t c - α*((c:ℝ)-t) - C) ≤ value u q α C c := by
  rcases le_total (b+r) t with hr|hr
  · exact (add_le_add_left ((h.balance_le hab).trans (cumulative_mono h.qpos hr)) _).trans
      (h.le_value htc le_rfl)
  apply le_trans _ (h.le_value (hab.trans (hbt.trans htc)) le_rfl)
  have hv : (t:ℝ) ≤ b + (r:ℝ) := by exact_mod_cast hr
  have he := (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hv) h.apos).trans h.joinable
  rw [balance,balance,← seg_join _ hab (hbt.trans htc),← seg_join _ hbt htc]
  linarith only [he,seg_nn h.upos b t]

theorem diff (hab : a ≤ b) :
    seg u a b ≤ α*((b:ℝ)-a)+C + (value u q α C b - value u q α C a) := by
  suffices value u q α C a ≤ value u q α C b - (seg u a b - α*((b:ℝ)-a) - C) from
    by linarith only [this]
  refine max_le (le_sub_iff_add_le.mpr (h.le_value hab le_rfl))
    (csSup_le (gains_nonempty _ _ _ _ _) ?_)
  rintro x ⟨i,j,hi,hj,rfl⟩
  exact le_sub_iff_add_le.mpr (h.combine hi hj hab)

omit h in
def payment (u q : ℤ → ℝ) (α C : ℝ) (i : ℤ) :=
  value u q α C (i+1) - value u q α C i

theorem payment_nn (i : ℤ) : 0 ≤ payment u q α C i :=
  sub_nonneg.mpr (h.mono (by omega : i ≤ i+1))

theorem local_bound (hab : a ≤ b) :
    seg u a b ≤ α*((b:ℝ)-a)+C + seg (payment u q α C) a b := by
  unfold payment
  rw [seg_diff _ hab]
  exact h.diff hab

theorem total_bound (hab : a ≤ b) :
    seg (payment u q α C) a b ≤ seg q a (b+r) := by
  unfold payment
  rw [seg_diff _ hab,← cumulative_diff q (hab.trans (le_add_of_nonneg_right h.rpos))]
  exact sub_le_sub (h.value_le _) (le_max_left _ _)

end Delay

end StandardMapModerateThreshold.Long
