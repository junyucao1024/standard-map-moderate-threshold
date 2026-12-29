module

public import StandardMapModerateThreshold.Steer.Count

/-!
# Charging both sides of an interior date
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance

variable {k t : ℝ} {i n : ℕ}
variable {U : Torus}

open Motion (Plane)
open Filter
open scoped Topology
variable {d : Plane}

open MeasureTheory
open scoped ENNReal
local notation "μ₀" => OAI.StandardMapEntropy.area

variable {f : Torus → ℝ}

def swapEnd (k : ℝ) (n : ℕ) (U : Torus) := (torusIter k n U).swap

def tax (k : ℝ) (n : ℕ) (U : Torus) (i : ℤ) :=
  charge k ((n:ℤ)-i).toNat i.toNat (torusIter k i U)

def returnTax (k : ℝ) (n : ℕ) (U : Torus) (i : ℤ) :=
  tax k n (swapEnd k n U) (n-i)

def fare (k : ℝ) (n : ℕ) (U : Torus) (i : ℤ) :=
  0.683*(tax k n U i + returnTax k n U i)

def outlay (k : ℝ) (n : ℕ) (U : Torus) :=
  0.683*(seg (tax k n U) 0 n + seg (tax k n (swapEnd k n U)) 0 n)

theorem fare_nn (k : ℝ) (n : ℕ) (U : Torus) (i : ℤ) : 0 ≤ fare k n U i :=
  mul_nonneg (by norm_num) (add_nonneg (charge_nn ..) (charge_nn ..))

theorem fare_sum (k : ℝ) (n : ℕ) (U : Torus) :
    seg (fare k n U) 1 n ≤ outlay k n U := by
  have he : returnTax k n U = High.mirror (fun t => tax k n (swapEnd k n U) (t+n)) := by
    ext i; rw [returnTax,High.mirror,sub_eq_neg_add]
  unfold fare outlay
  rw [he,seg_mul,seg_add,High.seg_mirror,seg_translate,show -(n:ℤ)+1+n=1 by omega,
    show -(1:ℤ)+1+n=n by omega]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (seg_mono (fun _ => charge_nn ..) (by norm_num) le_rfl)
      (seg_mono (fun _ => charge_nn ..) (by norm_num) le_rfl)) (by norm_num)

theorem tax_exp (hk : 0 ≤ k) (n : ℕ) :
    Expectation (fun U => seg (tax k n U) 0 n) (income k n) := by
  refine Survey.expectation_range k n (fun i => charge k (n-i) i)
    (fun _ => charge_int hk _ _) ?_
  intro U i _
  simp only [tax,Int.toNat_natCast,Int.toNat_sub]

theorem outlay_exp (hk : 0 ≤ k) (n : ℕ) :
    Expectation (outlay k n) (1.366*income k n) := by
  have hh : MeasurePreserving (swapEnd k n) μ₀ μ₀ :=
    (Measure.measurePreserving_swap (μ:=volume) (ν:=volume)).comp (measurePreserving_torusIter k n)
  have hf := tax_exp hk n
  have he : Expectation (fun U => seg (tax k n (swapEnd k n U)) 0 n) (income k n) := by
    refine ⟨hh.integrable_comp_of_integrable hf.int,?_⟩
    have hi := hf.int.aestronglyMeasurable
    rw [← integral_map (f:=fun U => seg (tax k n U) 0 n) hh.measurable.aemeasurable
      (by rw [hh.map_eq]; exact hi),hh.map_eq]
    exact hf.value
  rw [show 1.366*income k n = 0.683*(income k n+income k n) by ring]
  exact (hf.add he).mul _

theorem entry_shift (k : ℝ) (U : Torus) (i : ℤ) : entry k (torusIter k i U) =
    ticket (rowWeight 6 k U i) (steps (productDistance k U) i) := by
  change ticket _ (steps (productDistance k (torusIter k i U)) 0) = _
  rw [weight_shift,steps_shift,zero_add]

def margin (d : ℤ → ℤ → ℝ) (i : ℤ) :=
  allowance 0.625 (steps d i) * allowance 0.625 (steps d (i-1))

theorem fare_dual (hk : 1550 ≤ K k) {i : ℤ} (hd : Dual (productDistance k U)
    (rowWeight 6 k U) (peaks k U) i n false) : fare k n U i =
      0.683*margin (productDistance k U) i*(ticket (rowWeight 6 k U i) (steps (productDistance k U) i) +
        ticket (rowWeight 6 k U (i-1)) (steps (productDistance k U) (i-1))) := by
  have hh := (Survey.add_joint ..).mpr hd
  have he : torusIter k ((n:ℤ)-i) (swapEnd k n U) = (torusIter k i U).swap := by
    rw [swapEnd,Survey.swap_shift,← torusIter_add,show -((n:ℤ)-i)+n=i by omega]
  have hm : (torusIter k i U).swap ∈ Survey.joint k false i.toNat ((n:ℤ)-i).toNat :=
    ⟨hh.2,hh.1⟩
  rw [fare,returnTax,tax,tax,charge,charge,sub_sub_cancel,he,Set.indicator_of_mem hh,
    Set.indicator_of_mem hm,adjusted,adjusted,entry_shift,reduction,reduction,Prod.swap_swap]
  have ht := Survey.swap_shift k U (-i)
  rw [neg_neg] at ht
  simp only [credit,← ht,entry_shift,Survey.swap_weights,steps_shift,Survey.swap_dist,
    steps_reverse (forward hk U),backwards,neg_neg,zero_add,margin]
  ring

end StandardMapModerateThreshold.Steer
