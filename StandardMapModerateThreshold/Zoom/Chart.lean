module

public import StandardMapModerateThreshold.Zoom.Window

/-!
# Integration through a recorded phase
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Zoom

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Decay
open scoped Topology ENNReal

variable {k x y z t a b : ℝ} {j : ℕ} {hk : 10000 ≤ K k}

open Flow

def graph (k x a b : ℝ) (j : ℕ) :=
  prevPhase k x j ∘ Function.invFunOn (phase k x j) (Ioo a b)

def state (k x y : ℝ) (j : ℕ) := (qn k x y j,last k x y j)

theorem state_cont (k x : ℝ) (j : ℕ) : Continuous (fun y => state k x y j) :=
  (continuous_phase _ _ _).prodMk (continuous_prev _ _ _)

theorem Patch.graph (h : Patch hk x t a b j) :
    Graph 0.15 (phase k x j '' Ioo a b) (graph k x a b j) := by
  let f := phase k x j
  let g := Function.invFunOn f (Ioo a b)
  have hi := inverse_graph (window_Ioo a b) (fun _ _ => diff k x j _) h.injective
    (mul_pos (by norm_num : (0:ℝ) < 0.1) (speedAt_pos k x t j))
    (fun _ hy => h.fast (Ioo_subset_Icc_self hy))
  have hj : LeftInvOn g f (Ioo a b) := h.injective.leftInvOn_invFunOn
  have he (y : ℝ) (hy : y ∈ Ioo a b) :
      HasStrictDerivAt (Zoom.graph k x a b j)
        (old (coeff k x y) j * deriv g (f y)) (f y) := by
    have hv : HasStrictDerivAt (prevPhase k x j) (old (coeff k x y) j) (g (f y)) := by
      rw [hj hy]; exact (derivs _ _ _ _).2
    exact hv.comp _ (hi.diff _ (mem_image_of_mem _ hy))
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    have hd := he _ hy
    rw [hd.hasDerivAt.deriv]
    exact hd
  · rintro _ ⟨y,hy,rfl⟩
    rw [(he y hy).hasDerivAt.deriv,abs_mul]
    have hn := (hi.diff _ (mem_image_of_mem _ hy)).comp y (diff _ _ _ _)
    have heq : g ∘ f =ᶠ[𝓝 y] id :=
      (isOpen_Ioo.eventually_mem hy).mono fun z hz => hj hz
    have hs : HasStrictDerivAt id (deriv g (f y)*deriv f y) y := hn.congr_of_eventuallyEq heq
    have hm := congrArg abs (hs.hasDerivAt.unique (hasDerivAt_id y))
    rw [abs_mul,abs_one,mul_comm] at hm
    apply (mul_le_mul_of_nonneg_right (h.slow (Ioo_subset_Icc_self hy)) (abs_nonneg _)).trans
    rw [mul_assoc,hm,mul_one]
  apply (isCompact_Icc.image (continuous_prev k x j)).isBounded.subset
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  exact ⟨y,Ioo_subset_Icc_self hy,congrArg _ (hj hy).symm⟩

variable {F : Point → ℝ} {C R : ℝ}

theorem Patch.price (h : Patch hk x t a b j) (hc : 0 ≤ C) (hf : Bound 0.15 F C R) :
    (∫ y in Ioo a b, |speed (coeff k x y) j| * F (state k x y j)) ≤
      C*((1+11.25*(speedAt k x t j*(b-a)))*(speedAt k x t j*(b-a))) + R := by
  have hh := hf _ h.image _ h.graph
  have hd (y) (_ : y ∈ Ioo a b) :
      HasDerivWithinAt (phase k x j) (speed (coeff k x y) j) (Ioo a b) y :=
    (derivs _ _ _ _).1.hasDerivAt.hasDerivWithinAt
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd h.injective] at hh
  refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioo ?_)) (hh.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left h.vol hc) _))
  intro y hy
  dsimp only
  rw [smul_eq_mul,Zoom.graph,Function.comp_apply,h.injective.leftInvOn_invFunOn hy]
  rfl

end StandardMapModerateThreshold.Zoom
