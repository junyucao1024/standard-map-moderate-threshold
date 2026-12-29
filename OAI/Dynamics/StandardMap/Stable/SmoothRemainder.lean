/-
Adapted from OpenAI, openai/math (Apache-2.0).
Modified for Lean modules and the reduced import graph. See NOTICE.
-/
module

public import OAI.Dynamics.StandardMap.Lyapunov.MeasurableFrame

@[expose] public section

namespace OAI

section
section
namespace StandardMapEntropy
open MeasureTheory Set Filter
open scoped Topology ENNReal

lemma potential_lift_sub_bound (k : ℝ) (z w : ℂ) :
    |torusPotential k (complexProjection z).1-torusPotential k (complexProjection w).1|≤
      4*Real.pi^2*|k| *‖z-w‖ := by
  have hc := Real.abs_cos_sub_cos_le (2*Real.pi*z.re) (2*Real.pi*w.re)
  have hz : |z.re-w.re|≤‖z-w‖ := Complex.abs_re_le_norm (z-w)
  have he : torusPotential k (complexProjection z).1-torusPotential k (complexProjection w).1 =
      2*Real.pi*k*(Real.cos (2*Real.pi*z.re)-Real.cos (2*Real.pi*w.re)) := by
    simp only [complexProjection,torusPotential,cosine_coe]
    ring
  rw [he,abs_mul]
  calc
    _ ≤ |2*Real.pi*k| * |2*Real.pi*z.re-2*Real.pi*w.re| :=
      mul_le_mul_of_nonneg_left hc (abs_nonneg _)
    _ = (4*Real.pi^2*|k|)*|z.re-w.re| := by
      rw [show 2*Real.pi*z.re-2*Real.pi*w.re=2*Real.pi*(z.re-w.re) by ring]
      simp only [abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0 : ℝ)<2)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)

noncomputable def derivativeVariationBound (k : ℝ) : ℝ := 8*Real.pi^2*|k|
lemma derivativeVariationBound_nonneg (k : ℝ) : 0≤derivativeVariationBound k := by
  unfold derivativeVariationBound
  positivity

lemma standardDerivative_lift_sub_bound (k : ℝ) (z w : ℂ) :
    ‖standardDerivative k (complexProjection z)-standardDerivative k (complexProjection w)‖≤
      derivativeVariationBound k*‖z-w‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (derivativeVariationBound_nonneg k) (norm_nonneg _))
  intro v
  have hre : ((standardDerivative k (complexProjection z)-standardDerivative k (complexProjection w)) v).re =
      (torusPotential k (complexProjection z).1-torusPotential k (complexProjection w).1)*v.re := by
    simp only [sub_apply,Complex.sub_re,standardDerivative_re]
    ring
  have him : ((standardDerivative k (complexProjection z)-standardDerivative k (complexProjection w)) v).im =
      (torusPotential k (complexProjection z).1-torusPotential k (complexProjection w).1)*v.re := by
    simp only [sub_apply,Complex.sub_im,standardDerivative_im]
    ring
  calc
    _ ≤ |((standardDerivative k (complexProjection z)-standardDerivative k (complexProjection w)) v).re|+
        |((standardDerivative k (complexProjection z)-standardDerivative k (complexProjection w)) v).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = 2*|torusPotential k (complexProjection z).1-torusPotential k (complexProjection w).1| * |v.re| := by
      rw [hre,him,abs_mul]
      ring
    _ ≤ 2*(4*Real.pi^2*|k| *‖z-w‖)*‖v‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (potential_lift_sub_bound k z w) (by norm_num))
        (Complex.abs_re_le_norm v) (abs_nonneg _) (by positivity)
    _ = _ := by unfold derivativeVariationBound; ring

noncomputable def liftRemainder (k : ℝ) (z v : ℂ) : ℂ :=
  standardLift k (z+v)-standardLift k z-standardDerivative k (complexProjection z) v
@[simp] lemma liftRemainder_zero (k : ℝ) (z : ℂ) : liftRemainder k z 0=0 := by
  simp only [liftRemainder,add_zero,sub_self,map_zero]

lemma hasFDerivAt_liftRemainder (k : ℝ) (z v : ℂ) :
    HasFDerivAt (liftRemainder k z)
      (standardDerivative k (complexProjection (z+v))-standardDerivative k (complexProjection z)) v := by
  have hh := ((hasFDerivAt_standardLift k (z+v)).comp v ((hasFDerivAt_id v).const_add z)).sub_const (standardLift k z)
  have hh' := hh.sub (standardDerivative k (complexProjection z)).hasFDerivAt
  convert! hh' using 1

lemma liftRemainder_sub_bound (k : ℝ) (z : ℂ) {r : ℝ} {v w : ℂ}
    (hv : ‖v‖≤r) (hw : ‖w‖≤r) :
    ‖liftRemainder k z v-liftRemainder k z w‖≤derivativeVariationBound k*r*‖v-w‖ := by
  apply (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hasFDerivAt_liftRemainder k z x).hasFDerivWithinAt) (fun x hx => ?_)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hw)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hv)
  have hh := standardDerivative_lift_sub_bound k (z+x) z
  rw [add_sub_cancel_left] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall,dist_zero_right] using hx)
    (derivativeVariationBound_nonneg k))

end StandardMapEntropy

end
section
namespace StandardMapEntropy.NonlinearStable
open Filter
open scoped Topology NNReal

abbrev Plane := ℝ × ℝ
structure Recurrence (ℓ δ : ℝ≥0) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  remainder : ℕ → Plane → Plane
  stable_bound : ∀ n, |a n|≤ℓ
  inverse_bound : ∀ n, |(b n)⁻¹|≤ℓ
  b_ne : ∀ n, b n≠0
  lipschitz : ∀ n, LipschitzWith δ (remainder n)
  zero : ∀ n, remainder n 0=0

variable {ℓ δ : ℝ≥0}

def Recurrence.step (r : Recurrence ℓ δ) (n : ℕ) (v : Plane) : Plane :=
  (r.a n*v.1+(r.remainder n v).1, r.b n*v.2+(r.remainder n v).2)


end StandardMapEntropy.NonlinearStable

end
section
namespace StandardMapEntropy.NonlinearStable
open Filter
open scoped Topology NNReal
variable {ℓ δ : ℝ≥0}


lemma step_fst_sub_bound (r : Recurrence ℓ δ) (n : ℕ) (v w : Plane) :
    |(r.step n v).1-(r.step n w).1|≤((ℓ+δ : ℝ≥0) : ℝ)*‖v-w‖ := by
  have hr := (r.lipschitz n).dist_le_mul v w
  rw [dist_eq_norm,dist_eq_norm] at hr
  have hrf := (norm_fst_le (r.remainder n v-r.remainder n w)).trans hr
  have hvw : |v.1-w.1|≤‖v-w‖ := norm_fst_le (v-w)
  change |r.a n*v.1+(r.remainder n v).1-(r.a n*w.1+(r.remainder n w).1)|≤_
  calc
    _ = |r.a n*(v.1-w.1)+((r.remainder n v).1-(r.remainder n w).1)| := by congr 1; ring
    _ ≤ |r.a n| * |v.1-w.1|+|(r.remainder n v).1-(r.remainder n w).1| := by
      simpa only [abs_mul] using abs_add_le (r.a n*(v.1-w.1)) ((r.remainder n v).1-(r.remainder n w).1)
    _ ≤ (ℓ : ℝ)*‖v-w‖+(δ : ℝ)*‖v-w‖ := add_le_add
      (mul_le_mul (r.stable_bound n) hvw (abs_nonneg _) ℓ.coe_nonneg) hrf
    _ = _ := by push_cast; ring

end StandardMapEntropy.NonlinearStable

end
section
namespace StandardMapEntropy
open MeasureTheory Set Filter
open scoped Topology NNReal

abbrev RealPlane := ℝ × ℝ
noncomputable def complexToPair : ℂ →L[ℝ] RealPlane := Complex.equivRealProdCLM.toContinuousLinearMap
noncomputable def pairToComplex : RealPlane →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
@[simp] lemma complexToPair_apply (v : ℂ) : complexToPair v=(v.re,v.im) := rfl
@[simp] lemma pairToComplex_apply (v : RealPlane) : pairToComplex v=⟨v.1,v.2⟩ := rfl
@[simp] lemma complexToPair_pairToComplex (v : RealPlane) : complexToPair (pairToComplex v)=v := by rfl
@[simp] lemma pairToComplex_complexToPair (v : ℂ) : pairToComplex (complexToPair v)=v := by rfl
lemma complexToPair_norm_le (v : ℂ) : ‖complexToPair v‖≤‖v‖ := by
  exact max_le (Complex.abs_re_le_norm v) (Complex.abs_im_le_norm v)
lemma pairToComplex_norm_le (v : RealPlane) : ‖pairToComplex v‖≤2*‖v‖ := by
  have hh := Complex.norm_le_abs_re_add_abs_im (pairToComplex v)
  have h1 : |v.1|≤‖v‖ := norm_fst_le v
  have h2 : |v.2|≤‖v‖ := norm_snd_le v
  exact hh.trans (by change |v.1|+|v.2|≤_; linarith)
noncomputable def flatFrame (q : ℝ) (F : ℂ →L[ℝ] ℂ) : RealPlane →L[ℝ] ℂ :=
  (q • F).comp pairToComplex
noncomputable def flatInverse (q : ℝ) (C : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] RealPlane :=
  complexToPair.comp (q⁻¹ • C)

lemma flatInverse_frame {q : ℝ} (hq : q≠0) {F C : ℂ →L[ℝ] ℂ}
    (hCF : C.comp F=ContinuousLinearMap.id ℝ ℂ) (v : RealPlane) :
    flatInverse q C (flatFrame q F v)=v := by
  have hh : C (F (pairToComplex v))=pairToComplex v := congrArg (fun D : ℂ →L[ℝ] ℂ => D (pairToComplex v)) hCF
  simp only [flatInverse,flatFrame,ContinuousLinearMap.comp_apply,smul_apply,map_smul,
    hh,smul_smul,mul_inv_cancel₀ hq,one_smul,complexToPair_pairToComplex]
lemma flatFrame_inverse {q : ℝ} (hq : q≠0) {F C : ℂ →L[ℝ] ℂ}
    (hFC : F.comp C=ContinuousLinearMap.id ℝ ℂ) (v : ℂ) :
    flatFrame q F (flatInverse q C v)=v := by
  have hh : F (C v)=v := congrArg (fun D : ℂ →L[ℝ] ℂ => D v) hFC
  simp only [flatInverse,flatFrame,ContinuousLinearMap.comp_apply,smul_apply,map_smul,
    pairToComplex_complexToPair,hh,smul_smul,inv_mul_cancel₀ hq,one_smul]

lemma flatFrame_norm_le {q : ℝ} (hq : 0≤q) {F : ℂ →L[ℝ] ℂ} (hF : ‖F‖≤1) :
    ‖flatFrame q F‖≤2*q := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  simp only [flatFrame,ContinuousLinearMap.comp_apply,smul_apply,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hq]
  have hh := (F.le_opNorm (pairToComplex v)).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
  have hh' : ‖F (pairToComplex v)‖≤2*‖v‖ := by simpa only [one_mul] using hh.trans (by simpa using pairToComplex_norm_le v)
  exact (mul_le_mul_of_nonneg_left hh' hq).trans_eq (by ring)

lemma flatInverse_norm_le {q : ℝ} (hq : 0≤q) (C : ℂ →L[ℝ] ℂ) :
    ‖flatInverse q C‖≤q⁻¹*‖C‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hh := complexToPair_norm_le (q⁻¹ • C v)
  simp only [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg hq] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (C.le_opNorm v) (inv_nonneg.mpr hq)).trans_eq (by ring))

lemma flat_diagonal {q p : ℝ} (D F C : ℂ →L[ℝ] ℂ) {a b : ℝ}
    (h : C.comp (D.comp F)=diagonalPlane a b) (v : RealPlane) :
    flatInverse p C (D (flatFrame q F v))=(q/p*a*v.1,q/p*b*v.2) := by
  have hh : C (D (F (pairToComplex v)))=diagonalPlane a b (pairToComplex v) :=
    congrArg (fun T : ℂ →L[ℝ] ℂ => T (pairToComplex v)) h
  simp only [flatInverse,flatFrame,ContinuousLinearMap.comp_apply,smul_apply,map_smul]
  rw [hh]
  simp only [diagonalPlane_apply,complexToPair_apply,pairToComplex_apply]
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,div_eq_mul_inv] <;> ring

noncomputable def flatRemainder (k : ℝ) (z : ℂ) (F : RealPlane →L[ℝ] ℂ)
    (C : ℂ →L[ℝ] RealPlane) (v : RealPlane) : RealPlane := C (liftRemainder k z (F v))
@[simp] lemma flatRemainder_zero (k : ℝ) (z : ℂ) (F : RealPlane →L[ℝ] ℂ)
    (C : ℂ →L[ℝ] RealPlane) : flatRemainder k z F C 0=0 := by
  simp only [flatRemainder,map_zero,liftRemainder_zero]

lemma flatRemainder_sub_bound (k : ℝ) (z : ℂ) (F : RealPlane →L[ℝ] ℂ)
    (C : ℂ →L[ℝ] RealPlane) {v w : RealPlane} (hv : ‖v‖≤1) (hw : ‖w‖≤1) :
    ‖flatRemainder k z F C v-flatRemainder k z F C w‖≤
      (‖C‖*derivativeVariationBound k*‖F‖^2)*‖v-w‖ := by
  have hfv : ‖F v‖≤‖F‖ := (F.le_opNorm v).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv (norm_nonneg F))
  have hfw : ‖F w‖≤‖F‖ := (F.le_opNorm w).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hw (norm_nonneg F))
  calc
    _ = ‖C (liftRemainder k z (F v)-liftRemainder k z (F w))‖ := by rw [map_sub]; rfl
    _ ≤ ‖C‖*‖liftRemainder k z (F v)-liftRemainder k z (F w)‖ := C.le_opNorm _
    _ ≤ ‖C‖*(derivativeVariationBound k*‖F‖*‖F v-F w‖) :=
      mul_le_mul_of_nonneg_left (liftRemainder_sub_bound k z hfv hfw) (norm_nonneg C)
    _ ≤ ‖C‖*(derivativeVariationBound k*‖F‖*(‖F‖*‖v-w‖)) := by
      rw [←map_sub]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (F.le_opNorm (v-w))
        (mul_nonneg (derivativeVariationBound_nonneg k) (norm_nonneg F))) (norm_nonneg C)
    _ = _ := by ring

end StandardMapEntropy

end
end

end OAI
