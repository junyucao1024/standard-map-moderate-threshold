module

public import StandardMapModerateThreshold.Fields.Cost
public import StandardMapModerateThreshold.Comparison.High

/-!
# Observables on the high ray

The two lengths have independent caps. We take the maximum before
integration (entry 892a7c3dd8b21498). The second failure test allows
short segments extending outside the observation window (1153ce787734e5ad).
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.High

open MeasureTheory Set Filter OAI.StandardMapEntropy

def price (k : ℝ) : Penalty := fun a b z =>
  (0.46 * rowSum (rowWeight 5 k) a b z + 0.363 * rowSum (rowNorm k) a b z +
    0.017 * (a + b - 1 : ℝ)) / 2

theorem continuous_price {k : ℝ} (hk : 0 ≤ k) (a b : ℕ) : Continuous (price k a b) := by
  have hs (i : ℤ) : Continuous (fun z => rowNorm k z i) :=
    continuous_productDistance k hk i (i+1)
  exact (((continuous_const.mul (continuous_rowSum (continuous_rowWeight 5 k) a b)).add
    (continuous_const.mul (continuous_rowSum hs a b))).add continuous_const).div_const _

def charge {k : ℝ} (hk : 0 ≤ k) (L : Finset (ℕ × ℕ)) : ℝ :=
  10^8 * ∫ z, (scores k (price k) (continuous_price hk) L).best z
    ∂OAI.StandardMapEntropy.area

def C {k : ℝ} (hk : 0 ≤ k) (n : ℕ) := charge hk (windows 3 n)

theorem charge_mono {k : ℝ} (hk : 0 ≤ k) {L T : Finset (ℕ × ℕ)} (h : L ⊆ T) :
    charge hk L ≤ charge hk T :=
  mul_le_mul_of_nonneg_left (integral_mono (Scores.integrable _) (Scores.integrable _)
    (scores_mono k (continuous_price hk) h)) (by positivity)

theorem C_mono {k : ℝ} (hk : 0 ≤ k) : Monotone (C hk) :=
  fun _ _ h => charge_mono hk (windows_mono 3 h)

theorem length_cap_bound {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ a b, 3 ≤ a → 3 ≤ b → charge hk (caps 3 a b) ≤ 6200) (n : ℕ) :
    C hk n ≤ 6200 :=
  (charge_mono hk (windows_subset_caps 3 n)).trans
    (h _ _ (le_max_left _ _) (le_max_left _ _))

/-- Physical rows of a segment between two dates, in either order. -/
def L (k : ℝ) (z : Torus) (t s : ℤ) : ℝ :=
  ∑ i ∈ Finset.Ico (min t s) (max t s), rowWeight 5 k z i

theorem continuous_L (k : ℝ) (t s : ℤ) : Continuous (fun z => L k z t s) :=
  continuous_finsetSum _ fun i _ => continuous_rowWeight 5 k i

def qualified (k : ℝ) (t sign : ℤ) : Set Torus :=
  ⋂ i ∈ Icc (1 : ℕ) 200,
    {z | 0.77 * L k z t (t + sign * i) ≤ productDistance k z t (t + sign * i)}

def fails (k : ℝ) (N : ℕ) (t sign : ℤ) : Set Torus :=
  ⋃ j : ℕ, ⋃ (_ : 200 ≤ j ∧ (j < 8000 ∨ t + sign * j ∈ Icc (0 : ℤ) N)),
    {z | productDistance k z t (t + sign * j) ≤ 0.60 * L k z t (t + sign * j)}

def doubleFailure (k : ℝ) (N : ℕ) (t : ℤ) : Set Torus :=
  (qualified k t 1 ∩ fails k N t 1) ∩ (qualified k t (-1) ∩ fails k N t (-1))

theorem measurable_doubleFailure {k : ℝ} (hk : 0 ≤ k) (N : ℕ) (t : ℤ) :
    MeasurableSet (doubleFailure k N t) := by
  have hq (s : ℤ) : IsClosed (qualified k t s) :=
    isClosed_biInter fun i _ => isClosed_le
      (continuous_const.mul (continuous_L k t _)) (continuous_productDistance k hk t _)
  have hf (s : ℤ) : MeasurableSet (fails k N t s) :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      (isClosed_le (continuous_productDistance k hk t _)
        (continuous_const.mul (continuous_L k t _))).measurableSet
  exact ((hq 1).measurableSet.inter (hf 1)).inter ((hq (-1)).measurableSet.inter (hf (-1)))

def simultaneous (k : ℝ) (N : ℕ) : ℝ :=
  10^8 / N * ∑ t ∈ Finset.range N, OAI.StandardMapEntropy.area.real (doubleFailure k N t)

def count (k : ℝ) (N : ℕ) (z : Torus) : ℝ :=
  ∑ t ∈ Finset.range N, (doubleFailure k N t).indicator (1 : Torus → ℝ) z

theorem integral_count {k : ℝ} (hk : 0 ≤ k) (N : ℕ) :
    10^8 / N * (∫ z, count k N z ∂OAI.StandardMapEntropy.area) = simultaneous k N := by
  unfold count simultaneous
  congr 1
  rw [integral_finsetSum (Finset.range N) (f := fun i => (doubleFailure k N i).indicator 1)
    (fun t _ => (integrable_const (1 : ℝ)).indicator
    (measurable_doubleFailure hk N t))]
  exact Finset.sum_congr rfl fun i _ => integral_indicator_one (measurable_doubleFailure hk N i)

/-- The quantitative estimates needed at a single parameter for the high ray. -/
structure Inputs (k : ℝ) (hk : 0 ≤ k) : Prop where
  short : x k 300000 < 400000
  scalar : ∀ a b, 3 ≤ a → 3 ≤ b → charge hk (caps 3 a b) ≤ 6200
  joint : ∀ n, Crossing k n →
    simultaneous k n ≤ 1.04 / 10^8 * ((x k n + 10000) / 0.32)^2
  removal : ∀ n, 300000 < n → Crossing k n →
    0.1 * x k n ≤ 13800 + 1.4 * C hk n + simultaneous k n

theorem Inputs.estimates {k : ℝ} {hk : 0 ≤ k} (h : Inputs k hk) :
    Estimates k (C hk) (simultaneous k) :=
  ⟨h.short, C_mono hk, (Eventually.of_forall fun n =>
    length_cap_bound hk h.scalar n).frequently,
    h.joint, h.removal⟩

end StandardMapModerateThreshold.High
