/-
Adapted from OpenAI, openai/math (Apache-2.0).
Modified for Lean modules and the reduced import graph. See NOTICE.
-/
module

public import OAI.Dynamics.StandardMap.FixedPointContinuity
public import OAI.Dynamics.StandardMap.GraphCalculus
public import OAI.Dynamics.StandardMap.GraphJacobians
public import OAI.Dynamics.StandardMap.GraphUniqueness
public import OAI.Dynamics.StandardMap.LiftDynamics
public import OAI.Dynamics.StandardMap.NonlinearDirichlet
public import OAI.Dynamics.StandardMap.TorusIntegral
public import OAI.Dynamics.StandardMap.TransferCore
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

namespace OAI

open MeasureTheory Set
open scoped ENNReal BigOperators

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
namespace StandardMapEntropy
lemma continuous_liftProjection : Continuous liftProjection :=
  (((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_snd))
end StandardMapEntropy

end OAI
