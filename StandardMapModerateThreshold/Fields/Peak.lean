module

public import StandardMapModerateThreshold.Entropy.Transfer

/-!
# Bounded fields on a two-sided orbit

All coordinates below are companion coordinates. A field is normalized at
date zero and bounded *through both endpoints*. Its residual is tested on
interior dates only. Padding by zero outside the window puts every field
in one compact space. Projection then yields Borel events, including the
two different tolerances for the radius-twelve test.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold

open MeasureTheory Set OAI.StandardMapEntropy

/-- Physical phase at integer time `i`, in companion coordinates. -/
def q (k : ℝ) (z : Torus) (i : ℤ) : Circle := (torusIter k i z).1

def v (k : ℝ) (z : Torus) (i : ℤ) : ℝ := torusPotential k (q k z i)

theorem continuous_v (k : ℝ) (i : ℤ) : Continuous (fun z => v k z i) :=
  (continuous_torusPotential k).comp (continuous_fst.comp (continuous_torusIter k i))

@[simp] theorem q_zero (k : ℝ) (z : Torus) : q k z 0 = z.1 := by simp [q]

theorem q_pred (k : ℝ) (z : Torus) (i : ℤ) :
    q k z (i - 1) = (torusIter k i z).2 := by
  rw [q, sub_eq_add_neg, add_comm, torusIter_add]
  change ((torusStep k ^ (-1 : ℤ)) (torusIter k i z)).1 = _
  rw [zpow_neg_one]
  rfl

theorem q_step (k : ℝ) (z : Torus) (i : ℤ) :
    q k z (i + 1) = 2 • q k z i + kick k (q k z i) - q k z (i - 1) := by
  rw [q_pred, q, add_comm i, torusIter_add]
  change ((torusStep k ^ (1 : ℤ)) (torusIter k i z)).1 = _
  rw [zpow_one]
  rfl

theorem v_shift (k : ℝ) (z : Torus) (i j : ℤ) :
    v k (torusIter k j z) i = v k z (i + j) := by rw [v, v, q, q, torusIter_add]

abbrev Field := ℤ → ℝ

def residual (k : ℝ) (z : Torus) (u : Field) (i : ℤ) : ℝ :=
  v k z i * u i - u (i-1) - u (i+1)

def Admissible (k : ℝ) (z : Torus) (u : Field) (a b : ℕ) (ε : ℤ → ℝ) : Prop :=
  u 0 = 1 ∧ (∀ i : ℤ, -(a : ℤ) ≤ i → i ≤ b → |u i| ≤ 1) ∧
    ∀ i : ℤ, -(a : ℤ) < i → i < b → |residual k z u i| ≤ ε i

def peak (k : ℝ) (a b : ℕ) (ε : ℤ → ℝ) : Set Torus :=
  { z | ∃ u, Admissible k z u a b ε }

def cube : Set Field := {u | ∀ i, |u i| ≤ 1}

theorem cube_compact : IsCompact cube := by
  simpa only [cube, abs_le, mem_Icc] using
    (isCompact_pi_infinite (X := fun _ : ℤ => ℝ) (s := fun _ => Icc (-1) 1)
      fun _ => isCompact_Icc)

def fieldGraph (k : ℝ) (a b : ℕ) (ε : ℤ → ℝ) : Set (Torus × Field) :=
  { x | x.2 ∈ cube ∧ Admissible k x.1 x.2 a b ε }

theorem continuous_residual (k : ℝ) (i : ℤ) :
    Continuous (fun x : Torus × Field => residual k x.1 x.2 i) :=
  ((((continuous_v k i).comp continuous_fst).mul
    ((continuous_apply i).comp continuous_snd)).sub
    ((continuous_apply (i-1)).comp continuous_snd)).sub
    ((continuous_apply (i+1)).comp continuous_snd)

theorem fieldGraph_compact (k : ℝ) (a b : ℕ) (ε : ℤ → ℝ) :
    IsCompact (fieldGraph k a b ε) := by
  have he : fieldGraph k a b ε =
      (univ ×ˢ cube) ∩ {x : Torus × Field | x.2 0 = 1} ∩
      ⋂ i ∈ Ioo (-(a : ℤ)) b, {x | |residual k x.1 x.2 i| ≤ ε i} := by
    ext x
    simp only [fieldGraph, mem_ofPred_eq, Admissible, mem_inter_iff, mem_prod, mem_univ,
      true_and, mem_iInter, mem_Ioo]
    exact ⟨fun ⟨hu, h0, _, h⟩ => ⟨⟨hu, h0⟩, fun i hi => h i hi.1 hi.2⟩,
      fun ⟨⟨hu, h0⟩, h⟩ => ⟨hu, h0, fun i _ _ => hu i, fun i hl hr => h i ⟨hl, hr⟩⟩⟩
  rw [he]
  exact ((isCompact_univ.prod cube_compact).inter_right
    (isClosed_eq ((continuous_apply 0).comp continuous_snd) continuous_const)).inter_right
    (isClosed_biInter fun i _ => isClosed_le (continuous_residual k i).abs continuous_const)

theorem Admissible.pad {k : ℝ} {z : Torus} {u : Field} {a b : ℕ} {ε : ℤ → ℝ}
    (h : Admissible k z u a b ε) :
    ∃ w, (z,w) ∈ fieldGraph k a b ε ∧ ∀ i : ℤ, -(a : ℤ) ≤ i → i ≤ b → w i = u i := by
  let w : Field := fun i => if -(a : ℤ) ≤ i ∧ i ≤ b then u i else 0
  have he (i : ℤ) (hl : -(a : ℤ) ≤ i) (hr : i ≤ b) : w i = u i := ite_eq_left ⟨hl,hr⟩
  have hw : w ∈ cube := by
    intro i
    dsimp only [w]
    split
    · exact h.2.1 i (by omega) (by omega)
    · simp
  refine ⟨w, ⟨hw, (he 0 (by omega) (by omega)).trans h.1, fun i _ _ => hw i, ?_⟩, he⟩
  intro i hl hr
  change |residual k z w i| ≤ _
  rw [residual, he i hl.le hr.le, he (i-1) (by omega) (by omega), he (i+1) (by omega) (by omega)]
  exact h.2.2 i hl hr

theorem peak_compact (k : ℝ) (a b : ℕ) (ε : ℤ → ℝ) : IsCompact (peak k a b ε) := by
  have he : peak k a b ε = Prod.fst '' fieldGraph k a b ε := by
    ext z
    exact ⟨fun ⟨_, h⟩ => let ⟨w, hw, _⟩ := h.pad; ⟨(z,w), hw, rfl⟩,
      fun ⟨x, hx, h⟩ => h ▸ (show x.1 ∈ peak k a b ε from ⟨x.2, hx.2⟩)⟩
  rw [he]
  exact (fieldGraph_compact k a b ε).image continuous_fst

theorem peak_measurable (k : ℝ) (a b : ℕ) (ε : ℤ → ℝ) :
    MeasurableSet (peak k a b ε) :=
  (peak_compact k a b ε).isClosed.measurableSet

theorem Admissible.restrict {k : ℝ} {z : Torus} {u : Field} {a b a' b' : ℕ} {ε ε' : ℤ → ℝ}
    (h : Admissible k z u a b ε) (ha : a' ≤ a) (hb : b' ≤ b)
    (he : ∀ i : ℤ, -(a' : ℤ) < i → i < b' → ε i ≤ ε' i) :
    Admissible k z u a' b' ε' :=
  ⟨h.1, fun i hl hr => h.2.1 i (by omega) (by omega),
    fun i hl hr => (h.2.2 i (by omega) (by omega)).trans (he i hl hr)⟩

theorem Admissible.bound {k : ℝ} {z : Torus} {u : Field} {a b : ℕ} {ε : ℤ → ℝ}
    (h : Admissible k z u a b ε) {i : ℤ} (hl : -(a : ℤ) < i) (hr : i < b) :
    |v k z i| * |u i| ≤ 2 + ε i := by
  rw [← abs_mul]
  have h₀ := abs_le.mp (h.2.2 i hl hr)
  unfold residual at h₀
  have h₁ := abs_le.mp (h.2.1 (i-1) (by omega) (by omega))
  have h₂ := abs_le.mp (h.2.1 (i+1) (by omega) (by omega))
  rw [abs_le]
  constructor <;> linarith

/-- Five residual tests on seven entries. -/
def R3 (k : ℝ) := peak k 3 3 (fun _ => (M k ^ 2)⁻¹)

/-- Nine residual tests on eleven entries, used in both parameter ranges. -/
def R5 (k : ℝ) := peak k 5 5 (fun _ => (M k ^ 4)⁻¹)

/-- The peak event tests 23 residuals with two precision levels. -/
def chi (k : ℝ) := peak k 12 12
  (fun i => if i.natAbs ≤ 5 then (M k ^ 11)⁻¹ else (M k ^ 5)⁻¹)

theorem chi_subset_R5 {k : ℝ} (hk : 0 ≤ k) : chi k ⊆ R5 k := by
  rintro z ⟨u, hu⟩
  refine ⟨u, hu.restrict (by decide) (by decide) ?_⟩
  intro i hl hr
  simp only [ite_eq_left (show i.natAbs ≤ 5 by omega)]
  have hM : 1 ≤ M k := le_trans (by norm_num) (growthBase_ge_four k hk)
  exact inv_anti₀ (by have := zero_lt_one.trans_le hM; positivity)
    (pow_le_pow_right₀ hM (by decide : 4 ≤ 11))

end StandardMapModerateThreshold
