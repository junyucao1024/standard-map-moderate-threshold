module

public import StandardMapModerateThreshold.Fields.Peak

/-!
# Compact maxima of scalar scores

A compact set of attainable (base point, score) pairs includes the
zero section. Its upper envelope is a genuine maximum, Borel and bounded
on the entire torus. This permits integration *after* maximizing over
both the lengths and all normalized solutions.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold

open MeasureTheory Set Filter

structure Scores where
  pairs : Set (Torus × ℝ)
  compact : IsCompact pairs
  zero : ∀ z, (z, 0) ∈ pairs

namespace Scores

variable (S : Scores)

def values (z : Torus) := {t : ℝ | (z, t) ∈ S.pairs}

theorem values_compact (z : Torus) : IsCompact (S.values z) := by
  have he : S.values z = Prod.snd '' (S.pairs ∩ {x | x.1 = z}) := by
    ext t
    constructor
    · exact fun h => ⟨(z,t), ⟨h, rfl⟩, rfl⟩
    · rintro ⟨⟨y,r⟩, ⟨hm, hy⟩, hr⟩
      change y = z at hy
      change r = t at hr
      subst y r
      exact hm
  rw [he]
  exact (S.compact.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

def best (z : Torus) := sSup (S.values z)

theorem attained (z : Torus) : (z, S.best z) ∈ S.pairs :=
  (S.values_compact z).sSup_mem ⟨0, S.zero z⟩

theorem le_best {z : Torus} {r : ℝ} (hr : (z,r) ∈ S.pairs) : r ≤ S.best z :=
  le_csSup (S.values_compact z).bddAbove hr

theorem nonneg (z : Torus) : 0 ≤ S.best z := S.le_best (S.zero z)

theorem mono {S T : Scores} (h : S.pairs ⊆ T.pairs) (z : Torus) :
    S.best z ≤ T.best z := T.le_best (h (S.attained z))

theorem upper : UpperSemicontinuous S.best := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro b
  have he : S.best ⁻¹' Ici b = Prod.fst '' (S.pairs ∩ {x | b ≤ x.2}) := by
    ext z
    constructor
    · exact fun h => ⟨(z, S.best z), ⟨S.attained z, h⟩, rfl⟩
    · rintro ⟨⟨y,t⟩, ⟨hm, ht⟩, rfl⟩
      exact le_trans (show b ≤ t from ht) (S.le_best hm)
  rw [he]
  exact ((S.compact.inter_right (isClosed_le continuous_const continuous_snd)).image
    continuous_fst).isClosed

theorem measurable : Measurable S.best := S.upper.measurable

theorem bounded : ∃ b : ℝ, ∀ z, S.best z ≤ b := by
  obtain ⟨b, hb⟩ := (S.compact.image continuous_snd).bddAbove
  exact ⟨b, fun z => hb ⟨(z, S.best z), S.attained z, rfl⟩⟩

theorem integrable : Integrable S.best OAI.StandardMapEntropy.area := by
  obtain ⟨b, hb⟩ := S.bounded
  apply (integrable_const b).mono' S.measurable.aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (S.nonneg z)]
    exact hb z

end Scores

/-- End rows `-a,-a+1,b-1,b` all enter the score. -/
def endSize (a b : ℕ) (u : Field) : ℝ :=
  max (max |u (-(a : ℤ))| |u (-(a : ℤ)+1)|) (max |u ((b : ℤ)-1)| |u b|)

theorem continuous_endSize (a b : ℕ) : Continuous (endSize a b) :=
  by unfold endSize; fun_prop

theorem Admissible.exact_step {k : ℝ} {z : Torus} {u : Field} {a b : ℕ}
    (h : Admissible k z u a b 0) {i : ℤ} (hl : -(a : ℤ) < i) (hr : i < b) :
    v k z i * u i - u (i-1) - u (i+1) = 0 :=
  abs_nonpos_iff.mp (h.2.2 i hl hr)

theorem Admissible.pair_ne_zero {k : ℝ} {z : Torus} {u : Field} {a b : ℕ}
    (h : Admissible k z u a b 0) {i : ℕ} (hi : i ≤ b) :
    ¬ (u ((i : ℤ)-1) = 0 ∧ u i = 0) := by
  induction i with
  | zero => simp [h.1]
  | succ i ih =>
    simp only [Nat.cast_succ, add_sub_cancel_right]
    rintro ⟨h0, h1⟩
    by_cases hi0 : i = 0
    · subst i
      simp [h.1] at h0
    have he := h.exact_step (i := i) (by omega) (by omega)
    rw [h0, h1, mul_zero] at he
    exact ih (by omega) ⟨by linarith, h0⟩

theorem Admissible.endSize_pos {k : ℝ} {z : Torus} {u : Field} {a b : ℕ}
    (h : Admissible k z u a b 0) : 0 < endSize a b u := by
  by_contra! he
  have ht := (max_le_iff.mp he).2
  exact h.pair_ne_zero (le_refl b)
    ⟨abs_nonpos_iff.mp (max_le_iff.mp ht).1, abs_nonpos_iff.mp (max_le_iff.mp ht).2⟩

def height (k : ℝ) (a b : ℕ) (u : Field) : ℝ :=
  - Real.log (endSize a b u) / Real.log (M k)

abbrev Penalty := ℕ → ℕ → Torus → ℝ

def fieldScore (k : ℝ) (cost : Penalty) (a b : ℕ) (x : Torus × Field) : ℝ :=
  height k a b x.2 - cost a b x.1

theorem fieldScore_continuousOn (k : ℝ) {cost : Penalty}
    (hc : ∀ a b, Continuous (cost a b)) (a b : ℕ) :
    ContinuousOn (fieldScore k cost a b) (fieldGraph k a b 0) := by
  have hl : ContinuousOn (fun x : Torus × Field => Real.log (endSize a b x.2))
      (fieldGraph k a b 0) :=
    ((continuous_endSize a b).comp continuous_snd).continuousOn.log
      (fun _ hx => hx.2.endSize_pos.ne')
  exact (hl.neg.div_const _).sub ((hc a b).comp continuous_fst).continuousOn

def attainable (k : ℝ) (cost : Penalty) (p : ℕ × ℕ) : Set (Torus × ℝ) :=
  (fun x => (x.1, fieldScore k cost p.1 p.2 x)) '' fieldGraph k p.1 p.2 0

def scores (k : ℝ) (cost : Penalty) (hc : ∀ a b, Continuous (cost a b))
    (lengths : Finset (ℕ × ℕ)) : Scores where
  pairs := (univ ×ˢ {0}) ∪ ⋃ p ∈ lengths, attainable k cost p
  compact := (isCompact_univ.prod isCompact_singleton).union
    (lengths.isCompact_biUnion fun p _ =>
      (fieldGraph_compact k p.1 p.2 0).image_of_continuousOn
        (continuous_fst.continuousOn.prodMk (fieldScore_continuousOn k hc _ _)))
  zero := fun z => Or.inl ⟨mem_univ z, rfl⟩

theorem scores_mono (k : ℝ) {cost : Penalty} (hc : ∀ a b, Continuous (cost a b))
    {L L' : Finset (ℕ × ℕ)} (h : L ⊆ L') (z : Torus) :
    (scores k cost hc L).best z ≤ (scores k cost hc L').best z := by
  apply Scores.mono
  exact union_subset_union (Subset.refl _) (iUnion₂_mono' fun p hp => ⟨p, h hp, Subset.refl _⟩)

theorem scores_attained (k : ℝ) {cost : Penalty} (hc : ∀ a b, Continuous (cost a b))
    (L : Finset (ℕ × ℕ)) (z : Torus) :
    (scores k cost hc L).best z = 0 ∨
      ∃ p ∈ L, ∃ u, Admissible k z u p.1 p.2 0 ∧
        (scores k cost hc L).best z = height k p.1 p.2 u - cost p.1 p.2 z := by
  rcases (scores k cost hc L).attained z with h | h
  · exact Or.inl h.2
  right
  obtain ⟨p, hpairs⟩ := mem_iUnion.mp h
  obtain ⟨hp, ⟨⟨y,u⟩, hu, he⟩⟩ := mem_iUnion.mp hpairs
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, hv⟩ := he
  exact ⟨p, hp, u, hu.2, hv.symm⟩

theorem Admissible.le_score {k : ℝ} {cost : Penalty} (hc : ∀ a b, Continuous (cost a b))
    {L : Finset (ℕ × ℕ)} {a b : ℕ} (hab : (a,b) ∈ L) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {z : Torus} {u : Field} (h : Admissible k z u a b 0) :
    height k a b u - cost a b z ≤ (scores k cost hc L).best z := by
  obtain ⟨w, hw, he⟩ := h.pad
  have hend : endSize a b w = endSize a b u := by
    unfold endSize
    rw [he _ (by omega) (by omega), he (-(a : ℤ)+1) (by omega) (by omega),
      he ((b : ℤ)-1) (by omega) (by omega), he b (by omega) (by omega)]
  apply Scores.le_best
  refine Or.inr (mem_iUnion₂.mpr ⟨(a,b), hab, (z,w), hw, ?_⟩)
  simp [fieldScore, height, hend]

end StandardMapModerateThreshold
