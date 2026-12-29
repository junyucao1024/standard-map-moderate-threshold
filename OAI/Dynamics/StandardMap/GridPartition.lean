/-
Adapted from OpenAI, openai/math (Apache-2.0).
Modified for Lean modules and the reduced import graph. See NOTICE.
-/
module

public import OAI.Dynamics.StandardMap.TorusIntegral
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace OAI

open MeasureTheory Set
open scoped ENNReal BigOperators

open Set Filter MeasureTheory
open scoped Topology ENNReal Classical BigOperators
namespace StandardMapEntropy
noncomputable def circleRep (x : Circle) : ℝ := (AddCircle.equivIco 1 0 x).val
lemma circleRep_mem (x : Circle) : circleRep x∈Ico (0:ℝ) 1 := by
  have h:=(AddCircle.equivIco 1 0 x).property
  simpa only [zero_add,circleRep] using h
lemma measurable_circleRep : Measurable circleRep := by
  exact measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable
@[simp] lemma coe_circleRep (x : Circle) : (circleRep x : Circle)=x := AddCircle.coe_equivIco
@[simp] lemma circleRep_coe (x : ℝ) : circleRep (x:Circle)=Int.fract x := by
  simpa only [div_one,mul_one,circleRep] using AddCircle.coe_equivIco_mk_apply (1:ℝ) x
lemma circleRep_coe_of_mem {x:ℝ} (hx:x∈Ico (0:ℝ) 1) : circleRep (x:Circle)=x := by
  rw [circleRep_coe,Int.fract_eq_self.mpr hx]
noncomputable def gridIndex (Q:ℕ) (hQ:0<Q) (x:Circle) : Fin Q :=
  ⟨⌊(Q:ℝ)*circleRep x⌋₊,(Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (circleRep_mem x).1)).mpr
    (by nlinarith [(circleRep_mem x).2,(Nat.cast_pos.mpr hQ : (0:ℝ)<Q)])⟩
lemma measurable_gridIndex (Q:ℕ) (hQ:0<Q) : Measurable (gridIndex Q hQ) := by
  apply measurable_to_countable
  intro y
  have h:Measurable (fun x:Circle=>⌊(Q:ℝ)*circleRep x⌋₊) :=
    Nat.measurable_floor.comp (measurable_const.mul measurable_circleRep)
  convert h (measurableSet_singleton (gridIndex Q hQ y).val) using 1
  ext x
  simp only [mem_preimage,mem_singleton_iff,Fin.ext_iff,gridIndex]
noncomputable def gridLabel (Q:ℕ) (hQ:0<Q) (z:Torus) : Fin (Q*Q+1) :=
  (finProdFinEquiv (gridIndex Q hQ z.1,gridIndex Q hQ z.2)).castSucc
lemma measurable_gridLabel (Q:ℕ) (hQ:0<Q) : Measurable (gridLabel Q hQ) := by
  exact (measurable_of_finite (fun i:Fin Q×Fin Q=>(finProdFinEquiv i).castSucc)).comp
    (((measurable_gridIndex Q hQ).comp measurable_fst).prodMk ((measurable_gridIndex Q hQ).comp measurable_snd))
lemma gridLabel_eq_iff (Q:ℕ) (hQ:0<Q) (z w:Torus) :
    gridLabel Q hQ z=gridLabel Q hQ w ↔
      gridIndex Q hQ z.1=gridIndex Q hQ w.1 ∧ gridIndex Q hQ z.2=gridIndex Q hQ w.2 := by
  constructor
  · intro h
    have hv := congrArg (fun i:Fin (Q*Q+1)=>i.val) h
    have he:finProdFinEquiv (gridIndex Q hQ z.1,gridIndex Q hQ z.2)=
        finProdFinEquiv (gridIndex Q hQ w.1,gridIndex Q hQ w.2) := Fin.ext hv
    exact Prod.mk.inj (finProdFinEquiv.injective he)
  · rintro ⟨h1,h2⟩; simp only [gridLabel,h1,h2]
lemma gridIndex_bounds (Q:ℕ) (hQ:0<Q) (x:Circle) :
    (gridIndex Q hQ x:ℝ)/(Q:ℝ)≤circleRep x ∧ circleRep x<((gridIndex Q hQ x:ℝ)+1)/(Q:ℝ) := by
  have hq:(0:ℝ)<Q := Nat.cast_pos.mpr hQ
  constructor
  · apply (div_le_iff₀ hq).mpr
    simpa only [mul_comm,gridIndex] using Nat.floor_le (mul_nonneg hq.le (circleRep_mem x).1)
  · apply (lt_div_iff₀ hq).mpr
    simpa only [mul_comm,gridIndex] using Nat.lt_floor_add_one ((Q:ℝ)*circleRep x)
lemma gridIndex_close (Q:ℕ) (hQ:0<Q) {x y:Circle} (h:gridIndex Q hQ x=gridIndex Q hQ y) :
    |circleRep x-circleRep y|≤1/(Q:ℝ) := by
  have hx:=gridIndex_bounds Q hQ x
  have hy:=gridIndex_bounds Q hQ y
  rw [h] at hx
  rw [add_div] at hx hy
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end StandardMapEntropy

end OAI
