/-
Adapted from OpenAI, openai/math (Apache-2.0).
Modified for Lean modules and the reduced import graph. See NOTICE.
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

namespace OAI

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace StandardMapEntropy

abbrev Circle := AddCircle (1 : ℝ)
abbrev Torus := Circle × Circle

lemma sine_periodic : Function.Periodic (fun x : ℝ => Real.sin (2 * Real.pi * x)) 1 := by
  intro x
  dsimp only
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring]
  exact Real.sin_add_two_pi _

noncomputable def sine (x : Circle) : ℝ := sine_periodic.lift x

noncomputable def standardMap (k : ℝ) (z : Torus) : Torus :=
  (z.1 + z.2 + (k * sine z.1 : ℝ), z.2 + (k * sine z.1 : ℝ))

noncomputable def area : Measure Torus :=
  (volume : Measure Circle).prod (volume : Measure Circle)

def FinitePartition (r : ℕ) := { p : Torus → Fin (r + 1) // Measurable p }

def blockAtom {r : ℕ} (f : Torus → Torus) (p : FinitePartition r)
    (n : ℕ) (w : Fin n → Fin (r + 1)) : Set Torus :=
  { z | ∀ i : Fin n, p.val (f^[i.val] z) = w i }

noncomputable def blockEntropy {r : ℕ} (μ : Measure Torus) (f : Torus → Torus)
    (p : FinitePartition r) (n : ℕ) : ℝ :=
  - ∑ w : Fin n → Fin (r + 1),
    (μ (blockAtom f p n w)).toReal * Real.log (μ (blockAtom f p n w)).toReal

noncomputable def partitionEntropy {r : ℕ} (μ : Measure Torus) (f : Torus → Torus)
    (p : FinitePartition r) : ℝ≥0∞ :=
  ⨅ n : ℕ, ENNReal.ofReal (blockEntropy μ f p (n + 1) / (n + 1 : ℝ))

noncomputable def metricEntropy (μ : Measure Torus) (f : Torus → Torus) : ℝ≥0∞ :=
  ⨆ r : ℕ, ⨆ p : FinitePartition r, partitionEntropy μ f p

@[simp] lemma sine_coe (x : ℝ) : sine (x : Circle) = Real.sin (2 * Real.pi * x) :=
  sine_periodic.lift_coe x

lemma continuous_sine : Continuous sine := by
  apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr
  change Continuous (fun x : ℝ => sine (x : Circle))
  simpa only [sine_coe, Function.comp_def, Pi.mul_apply, id_eq] using
    Real.continuous_sin.comp (continuous_const.mul continuous_id)

instance circleVolumeProbability : IsProbabilityMeasure (volume : Measure Circle) := by
  constructor
  rw [AddCircle.measure_univ]
  norm_num

instance areaProbability : IsProbabilityMeasure area := by
  unfold area
  infer_instance

noncomputable def kick (k : ℝ) (x : Circle) : Circle := (k * sine x : ℝ)

lemma continuous_kick (k : ℝ) : Continuous (kick k) :=
  (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.mul continuous_sine)

lemma continuous_standardMap (k : ℝ) : Continuous (standardMap k) := by
  exact ((continuous_fst.add continuous_snd).add
    ((continuous_kick k).comp continuous_fst)).prodMk
      (continuous_snd.add ((continuous_kick k).comp continuous_fst))

theorem measurePreserving_standardMap (k : ℝ) : MeasurePreserving (standardMap k) area area := by
  unfold area
  have hkick : MeasurePreserving
      (fun z : Torus => (z.1, z.2 + kick k z.1))
        ((volume : Measure Circle).prod volume) (volume.prod volume) := by
    refine (MeasurePreserving.id (volume : Measure Circle)).skew_product
      (g := fun x y : Circle => y + kick k x) ?_ ?_
    · exact measurable_snd.add ((continuous_kick k).measurable.comp measurable_fst)
    · exact Filter.Eventually.of_forall (fun x => map_add_right_eq_self volume (kick k x))
  convert (measurePreserving_add_prod (volume : Measure Circle) volume).comp hkick using 1
  funext z
  simp only [Function.comp_apply, standardMap, kick]
  congr 1
  abel

noncomputable def inverseMap (k : ℝ) (z : Torus) : Torus :=
  (z.1 - z.2, z.2 - kick k (z.1 - z.2))

lemma standardMap_inverseMap (k : ℝ) (z : Torus) :
    standardMap k (inverseMap k z) = z := by
  apply Prod.ext <;> simp only [standardMap, inverseMap, kick]
  · abel
  · abel

lemma inverseMap_standardMap (k : ℝ) (z : Torus) :
    inverseMap k (standardMap k z) = z := by
  have hx : (standardMap k z).1 - (standardMap k z).2 = z.1 := by
    simp only [standardMap]
    abel
  apply Prod.ext
  · exact hx
  · change (standardMap k z).2 - kick k
      ((standardMap k z).1 - (standardMap k z).2) = z.2
    rw [hx]
    simp [standardMap, kick]

def recurrenceCoordinates (z : Torus) : Torus := (z.1, z.1 - z.2)

lemma recurrenceCoordinates_involutive : Function.Involutive recurrenceCoordinates := by
  intro z
  apply Prod.ext <;> simp [recurrenceCoordinates]

noncomputable def recurrenceMap (k : ℝ) (z : Torus) : Torus :=
  (2 • z.1 + kick k z.1 - z.2, z.1)

lemma standardMap_conjugacy (k : ℝ) (z : Torus) :
    recurrenceCoordinates (standardMap k z) =
      recurrenceMap k (recurrenceCoordinates z) := by
  apply Prod.ext <;> simp only [recurrenceCoordinates, recurrenceMap, standardMap, kick, two_smul]
  · abel
  · abel

noncomputable def phi (k x : ℝ) : ℝ := 2 * x + k * Real.sin (2 * Real.pi * x)

noncomputable def potential (k x : ℝ) : ℝ := 2 + (2 * Real.pi * k) * Real.cos (2 * Real.pi * x)

lemma hasDerivAt_phi (k x : ℝ) : HasDerivAt (phi k) (potential k x) x := by
  have hs : HasDerivAt (fun y : ℝ => Real.sin (2 * Real.pi * y))
      (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi)).sin
  have hl : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  convert! hl.add (hs.const_mul k) using 1
  unfold potential
  ring

noncomputable def linearSolution (v : ℕ → ℝ) (a b : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | n + 2 => v (n + 1) * linearSolution v a b (n + 1) - linearSolution v a b n

noncomputable def tSolution (v : ℕ → ℝ) : ℕ → ℝ := linearSolution v 0 1

noncomputable def liftedOrbit (k q₀ q₁ : ℝ) : ℕ → ℝ
  | 0 => q₀
  | 1 => q₁
  | n + 2 => phi k (liftedOrbit k q₀ q₁ (n + 1)) - liftedOrbit k q₀ q₁ n

noncomputable def orbitCoefficient (k q₀ q₁ : ℝ) (n : ℕ) : ℝ :=
  potential k (liftedOrbit k q₀ q₁ n)

theorem hasDerivAt_liftedOrbit (k q₀ θ : ℝ) (n : ℕ) :
    HasDerivAt (fun x : ℝ => liftedOrbit k q₀ x n)
      (tSolution (orbitCoefficient k q₀ θ) n) θ := by
  induction n using Nat.twoStepInduction with
  | zero => exact hasDerivAt_const θ q₀
  | one =>
    convert! hasDerivAt_id θ using 1
  | more n h₀ h₁ =>
    have h := ((hasDerivAt_phi k (liftedOrbit k q₀ θ (n + 1))).comp θ h₁).sub h₀
    convert! h using 1

lemma continuous_liftedOrbit (k q₀ : ℝ) (n : ℕ) :
    Continuous (fun x : ℝ => liftedOrbit k q₀ x n) := by
  exact continuous_iff_continuousAt.mpr (fun θ => (hasDerivAt_liftedOrbit k q₀ θ n).continuousAt)

end StandardMapEntropy

end OAI
