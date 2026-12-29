/-
Adapted from OpenAI, openai/math (Apache-2.0).
Modified for Lean modules and the reduced import graph. See NOTICE.
-/
module

public import OAI.Dynamics.StandardMap.Stable.SmoothRemainder

@[expose] public section

namespace OAI

section
section
namespace StandardMapEntropy.NonlinearStable
open Filter
open scoped Topology NNReal

noncomputable def unitClip (x : ℝ) : ℝ := max (min x 1) (-1)
lemma abs_unitClip_le (x : ℝ) : |unitClip x|≤1 := by
  rw [abs_le]
  exact ⟨le_max_right _ _,max_le (min_le_right _ _) (by norm_num)⟩
lemma unitClip_eq {x : ℝ} (hx : |x|≤1) : unitClip x=x := by
  rw [abs_le] at hx
  simp only [unitClip,min_eq_left hx.2,max_eq_left hx.1]
lemma unitClip_lipschitz : LipschitzWith 1 unitClip :=
  (LipschitzWith.id.min_const 1).max_const (-1)

noncomputable def planeClip (v : Plane) : Plane := (unitClip v.1,unitClip v.2)
lemma norm_planeClip_le (v : Plane) : ‖planeClip v‖≤1 :=
  max_le (abs_unitClip_le _) (abs_unitClip_le _)
lemma planeClip_eq {v : Plane} (hv : ‖v‖≤1) : planeClip v=v := by
  exact Prod.ext (unitClip_eq ((norm_fst_le v).trans hv)) (unitClip_eq ((norm_snd_le v).trans hv))
@[simp] lemma planeClip_zero : planeClip 0=0 := planeClip_eq (by simp)
lemma planeClip_lipschitz : LipschitzWith 1 planeClip := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  simp only [NNReal.coe_one,one_mul,Prod.dist_eq,planeClip]
  have h1 := unitClip_lipschitz.dist_le_mul v.1 w.1
  have h2 := unitClip_lipschitz.dist_le_mul v.2 w.2
  simp only [NNReal.coe_one,one_mul] at h1 h2
  exact max_le_max h1 h2

structure LocalRecurrence (ℓ δ : ℝ≥0) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  remainder : ℕ → Plane → Plane
  stable_bound : ∀ n, |a n|≤ℓ
  inverse_bound : ∀ n, |(b n)⁻¹|≤ℓ
  b_ne : ∀ n, b n≠0
  local_lipschitz : ∀ n v w, ‖v‖≤1 → ‖w‖≤1 →
    ‖remainder n v-remainder n w‖≤(δ : ℝ)*‖v-w‖
  zero : ∀ n, remainder n 0=0

variable {ℓ δ : ℝ≥0}
def LocalRecurrence.step (r : LocalRecurrence ℓ δ) (n : ℕ) (v : Plane) : Plane :=
  (r.a n*v.1+(r.remainder n v).1,r.b n*v.2+(r.remainder n v).2)
noncomputable def LocalRecurrence.extend (r : LocalRecurrence ℓ δ) : Recurrence ℓ δ where
  a := r.a
  b := r.b
  remainder n v := r.remainder n (planeClip v)
  stable_bound := r.stable_bound
  inverse_bound := r.inverse_bound
  b_ne := r.b_ne
  lipschitz n := LipschitzWith.of_dist_le_mul fun v w => by
    have hh := r.local_lipschitz n (planeClip v) (planeClip w) (norm_planeClip_le v) (norm_planeClip_le w)
    have he := planeClip_lipschitz.dist_le_mul v w
    simp only [dist_eq_norm,NNReal.coe_one,one_mul] at he ⊢
    exact hh.trans (mul_le_mul_of_nonneg_left he δ.coe_nonneg)
  zero n := by rw [planeClip_zero,r.zero]

lemma extend_step_eq (r : LocalRecurrence ℓ δ) (n : ℕ) {v : Plane} (hv : ‖v‖≤1) :
    r.extend.step n v=r.step n v := by
  simp only [LocalRecurrence.extend,Recurrence.step,LocalRecurrence.step,planeClip_eq hv]

end StandardMapEntropy.NonlinearStable

end
section
namespace StandardMapEntropy
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

lemma slow_radius_ratio {a b ε : ℝ} (_ha : 0<a) (hb : 0<b)
    (hab : Real.exp (-ε)*a≤b) : a/b≤Real.exp ε := by
  apply (div_le_iff₀ hb).mpr
  have hh := mul_le_mul_of_nonneg_left hab (Real.exp_pos ε).le
  have he : Real.exp ε*Real.exp (-ε)=1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  simpa only [←mul_assoc,he,one_mul] using hh

end StandardMapEntropy

end
section
namespace StandardMapEntropy
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

end StandardMapEntropy

end
section
namespace StandardMapEntropy
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
open NonlinearStable

end StandardMapEntropy

end
section
namespace StandardMapEntropy.NonlinearStable
open Filter
open scoped Topology NNReal
variable {ℓ δ : ℝ≥0}


end StandardMapEntropy.NonlinearStable

end
end

end OAI
