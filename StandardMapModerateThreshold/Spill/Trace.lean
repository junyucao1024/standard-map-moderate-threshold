module

public import StandardMapModerateThreshold.Spill.Events

/-!
# One uniform graph price per late date
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Spill

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open Motion hiding slope tol target
open scoped Topology ENNReal

variable {k x y z a b : ℝ} {i j : ℕ} {hk : 1550 ≤ K k}
variable {p w : Plane}

open Prism
open Later (below paid_below)

local notation "μ₀" => OAI.StandardMapEntropy.area
def charge (k : ℝ) (i : ℕ) (p : Point) := cost (depth k p i) (depth k p (i+1))
def event (k : ℝ) (i : ℕ) :=
  {p | Pass k p i ∧ fault (depth k p i) (depth k p (i+1))}.indicator (fun _ => (1:ℝ))

theorem paid_charge (k : ℝ) (i : ℕ) : Pay (charge k i) :=
  let hh := (value_cont k i).measurable
  ((paid_below _).comp (depth_cont k i).measurable).add
    (((corner_pay _).comp hh).add ((corner_pay _).comp (measurable_swap.comp hh)))

theorem transport (hk : 1550 ≤ K k) (i : ℕ) : Transfer k i (event k i) (charge k i) := by
  have hp (p : Point) (h : 0 < event k i p) :
      Pass k p i ∧ fault (depth k p i) (depth k p (i+1)) :=
    of_not_not fun hn => (lt_irrefl (0:ℝ)) (h.trans_le (indicator_of_notMem hn _).le)
  refine ⟨?_,paid_charge k i,?_,fun p h => (hp p h).1,?_⟩
  · have hm (j : ℕ) (a : ℝ) : MeasurableSet {p | depth k p j ≤ a} :=
      measurableSet_le (depth_cont k j).measurable measurable_const
    have ht (j : ℕ) : MeasurableSet {p | 0.0085 < depth k p j} :=
      measurableSet_lt measurable_const (depth_cont k j).measurable
    have hu : MeasurableSet {p | depth k p i * depth k p (i+1) ≤ 5.42} :=
      measurableSet_le ((depth_cont _ i).measurable.mul (depth_cont _ _).measurable) measurable_const
    exact (pay_const zero_le_one).ind ((measurable_pass k i).inter ((hm i _).union
      ((ht i).inter ((ht (i+1)).inter hu))))
  · intro x y a b; simp only [charge,depth_add]
  intro p w he hw
  obtain ⟨ht,hf⟩ := hp p he
  rw [event,indicator_of_mem (show Pass k p i ∧ _ from ⟨ht,hf⟩),charge,keep hw]
  exact cost_full hf (nearby hk ht hw)

theorem charge_bill (hk : 1550 ≤ K k) (i : ℕ) :
    (∫ z, charge k i (lift z) ∂μ₀) ≤ 0.00001353 := by
  have hi : Pay (fun p => below 0.0085 (depth k p i)) :=
    (paid_below _).comp (depth_cont k i).measurable
  have hj : Pay (fun p => corner 0 (value k i p) + corner 2.32 (value k i p).swap) :=
    ((corner_pay _).comp (value_cont k i).measurable).add
      ((corner_pay _).comp (measurable_swap.comp (value_cont k i).measurable))
  refine le_trans (integral_add (hi.int (μ := μ₀) lift_meas.aemeasurable)
    (hj.int (μ := μ₀) lift_meas.aemeasurable)).le ?_
  rw [one_date _ _ (paid_below _)]
  exact (add_le_add (avg_below hk (by norm_num) (by norm_num)) (corner_pair hk i)).trans
    (by norm_num)

theorem event_trace (hk : 1550 ≤ K k) (i : ℕ) :
    Zoom.Trace 0.2 (event k i) (1.05*0.00001353) (1.054*0.00001353) :=
  (transport hk i).trace hk (charge_bill hk i)

end StandardMapModerateThreshold.Spill
