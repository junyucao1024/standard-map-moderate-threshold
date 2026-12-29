module

public import StandardMapModerateThreshold.Long.Budget

/-!
# Disjoint selections in both orders without measurable choices
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Long

open Real Finset OAI.StandardMapEntropy

variable {a b c : ℤ} {f : ℤ → ℝ} {C : ℤ → ℤ → ℝ}

theorem induct_up_to (b : ℤ) (P : ℤ → Prop) (h : ∀ i, b ≤ i → P i)
    (s : ∀ i, a ≤ i → i < b → (∀ j, i < j → P j) → P i) : P a := by
  suffices ∀ n : ℕ, ∀ i : ℤ, a ≤ i → b ≤ i+n → P i from this (b-a).toNat a le_rfl (by omega)
  intro n
  induction n with
  | zero => exact fun i _ hi => h i (by omega)
  | succ n ih =>
    intro i hi hib
    rcases le_or_gt b i with h'|h'
    · exact h i h'
    exact s i hi h' fun j hij => ih j (by omega) (by omega)

theorem induct_down_to (a : ℤ) (P : ℤ → Prop) (h : ∀ i, i ≤ a → P i)
    (s : ∀ i, a < i → i ≤ b → (∀ j, j < i → P j) → P i) : P b := by
  have e : P (- -b) := by
    refine induct_up_to (a := -b) (-a) (fun i => P (-i)) (fun i hi => h (-i) (by omega)) ?_
    intro i hi hi' ih
    exact s _ (by omega) (by omega) (fun j hj => by simpa using ih (-j) (by omega))
  simpa using e

/-- Each start has a paying block, which may project beyond the last start.
Only the displayed deterministic terminal bound is needed. -/
theorem Account.greedy (h : Account C) (ha : a ≤ c)
    (hi : ∀ i, a ≤ i → i < b → ∃ j, i < j ∧ j ≤ c ∧ Long.seg f i (min j b) ≤ C i j) :
    Long.seg f a b ≤ C a c := by
  refine induct_up_to b (fun i => i ≤ c → Long.seg f i b ≤ C i c) ?_ ?_ ha
  · intro i hbi hic
    rw [seg_zero _ hbi]
    exact h.pos _ _ hic
  intro i hai hib ih _
  obtain ⟨j,hij,hjc,he⟩ := hi i hai hib
  have hs := h.join hij.le hjc
  have ht := ih j hij hjc
  rcases le_total j b with he'|he'
  · rw [min_eq_left he'] at he
    rw [← seg_join _ hij.le he']
    exact (add_le_add he ht).trans hs
  rw [min_eq_right he'] at he
  exact he.trans (h.sub le_rfl hij.le hjc)

/-- Used for variable-length witnesses of a failed test. -/
theorem Account.count (h : Account C) (ha : a ≤ c) (hb : b ≤ c)
    {w : ℝ} (hw : 0 ≤ w) (hf : ∀ i, f i ≤ w)
    (hi : ∀ i, a ≤ i → i < b → 0 < f i →
      ∃ j, i < j ∧ j ≤ c ∧ w*((j:ℝ)-i) ≤ C i j) :
    Long.seg f a b ≤ C a c := by
  apply h.greedy ha
  intro i hai hib
  rcases le_or_gt (f i) 0 with hl|hl
  · refine ⟨i+1,by omega,by omega,?_⟩
    rw [min_eq_left (by omega : i+1 ≤ b),seg_one]
    exact hl.trans (h.pos _ _ (by omega))
  obtain ⟨j,hij,hjc,hh⟩ := hi i hai hib hl
  refine ⟨j,hij,hjc,?_⟩
  apply (seg_upper (show i ≤ min j b by omega) (fun l _ _ => hf l)).trans
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right
    (by exact_mod_cast min_le_left j b : ((min j b : ℤ):ℝ) ≤ j) _) hw).trans hh

end StandardMapModerateThreshold.Long
