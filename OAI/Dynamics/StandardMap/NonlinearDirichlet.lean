/-
Adapted from OpenAI, openai/math (Apache-2.0).
Modified for Lean modules and the reduced import graph. See NOTICE.
-/
module

public import OAI.Dynamics.StandardMap.Dirichlet

@[expose] public section

namespace OAI

open MeasureTheory Set
open scoped ENNReal BigOperators

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace StandardMapEntropy

lemma phi_remainder_lipschitz (k x u v R : ℝ) (hk : 0 ≤ k) (hu : |u| ≤ R) (hv : |v| ≤ R) :
    |(phi k (x+u)-phi k x-potential k x*u)-
      (phi k (x+v)-phi k x-potential k x*v)| ≤
      (2*Real.pi*growthBase k)*R*|u-v| := by
  let f := fun z => phi k (x+z)-phi k x-potential k x*z
  have hd' (z : ℝ) : HasDerivAt f (potential k (x+z)-potential k x) z := by
    have hh:=((hasDerivAt_phi k (x+z)).comp z ((hasDerivAt_const z x).add (hasDerivAt_id z))).sub_const (phi k x)
    have hh':=hh.sub ((hasDerivAt_id z).const_mul (potential k x))
    convert! hh' using 1; simp
  have hC : 0 ≤ 2*Real.pi*growthBase k := by have := growthBase_ge_four k hk; positivity
  have hf:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun z => potential k (x+z)-potential k x)
    (s := uIcc v u) (C := (2*Real.pi*growthBase k)*R)
    (fun z _ => (hd' z).hasDerivWithinAt)
    (by
      intro z hz
      rw [Real.norm_eq_abs]
      have hzR : |z| ≤ R := by
        have hmin : -R ≤ min v u := le_min (abs_le.mp hv).1 (abs_le.mp hu).1
        have hmax : max v u ≤ R := max_le (abs_le.mp hv).2 (abs_le.mp hu).2
        exact abs_le.mpr ⟨hmin.trans hz.1,hz.2.trans hmax⟩
      calc
        _ ≤ (2*Real.pi*growthBase k)*|x+z-x| := potential_lipschitz k x (x+z) hk
        _ ≤ _ := by simpa only [add_sub_cancel_left] using mul_le_mul_of_nonneg_left hzR hC)
    (convex_uIcc v u) left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs,f] using hf

end StandardMapEntropy

end OAI
