module

public import StandardMapModerateThreshold.Lens.Window
public import StandardMapModerateThreshold.Zoom.Chart

/-!
# Change of variables on a weighted record chart
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Lens

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Glide Slope
open scoped Topology ENNReal

variable {k x y z t a b : ℝ} {j : ℕ} {hk : 1550 ≤ K k}

open Decay (old)
open Zoom (speedAt_pos coeff derivs)
open Flow
open Zoom (phase prevPhase continuous_prev diff)
open Zoom (graph)

theorem Patch.graph (h : Patch hk x t a b j) :
    Graph 0.17 (phase k x j '' Ioo a b) (graph k x a b j) := by
  let f := phase k x j
  let g := Function.invFunOn f (Ioo a b)
  have hi := inverse_graph (window_Ioo a b) (fun _ _ => diff k x j _) h.injective
    (mul_pos (by norm_num : (0:ℝ) < 0.388) (speedAt_pos k x t j))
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

end StandardMapModerateThreshold.Lens

/-!
## A uniform image bound on weighted record charts
-/

namespace StandardMapModerateThreshold.Lens

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Glide Slope
open scoped Topology ENNReal

variable {k x y t a b : ℝ} {i j : ℕ} {hk : 1550 ≤ K k}

open Decay (speed)
open Zoom (speedAt speedAt_pos qn coeff derivs)
open Zoom (dx size size_nn)
open Flow
open Zoom (phase)
open Zoom (graph state)

def extent (k x t a b : ℝ) (j : ℕ) := speedAt k x t j*(b-a)

theorem Patch.extent_bound (h : Patch hk x t a b j) :
    (1+42*weightAt hk x t j^2*extent k x t a b j)*extent k x t a b j ≤ reach ((tr hk x t).quota j) := by
  obtain ⟨_,hl,hu⟩ := quota_bounds hk x t j
  have ht := mul_nonneg (speedAt_pos k x t j).le (sub_nonneg.mpr h.ab)
  have hd := (weightAt_pos hk x t j).le
  exact aperture_reach ht hd h.small (aperture_shrink ht hd h.small hl hu (narrow hk x t j)).1

theorem Patch.tight_error (h : Patch hk x t a b j) (hy : y ∈ Icc a b) :
    |dx k x t y j| ≤ 42*weightAt hk x t j^2*extent k x t a b j*size k x t y j := by
  have hj := h.positive
  have hr := h.record
  have hs := (h.shrink hy).1
  rcases j with _|i
  · omega
  have ha := mul_pos (speedAt_pos k x t (i+1)) (weightAt_pos hk x t (i+1))
  have ht := final_x hk ha (weighted_control hr (Nat.lt_succ_self _)) (Nat.lt_succ_self i) hr hs
  rw [env_last,one_pow,mul_one] at ht
  have hu (A T : ℝ) : rate A T/2 ≤ 42 := by unfold rate; split <;> norm_num
  apply ht.trans
  apply le_trans (mul_le_mul_of_nonneg_right (hu _ _) (by positivity))
  have hw : size k x t y (i+1) ≤ extent k x t a b (i+1) := h.dist hy
  have hn := mul_nonneg (sq_nonneg (weightAt hk x t (i+1))) (size_nn k x t y (i+1))
  have he := mul_le_mul_of_nonneg_right hw hn
  unfold size at he ⊢
  linarith only [he]

theorem Patch.tip (h : Patch hk x t a b j) (hy : y ∈ Icc a b) :
    |phase k x j y-phase k x j t| ≤ (1+42*weightAt hk x t j^2*extent k x t a b j)*size k x t y j := by
  let v := speed (coeff k x t) j
  have he := h.tight_error hy
  have ht : |v*(y-t)| = size k x t y j := by
    rw [abs_mul,show |v| = _ from speed_record h.record h.positive]; rfl
  have hh := abs_sub_abs_le_abs_sub (qn k x y j - qn k x t j) (v*(y-t))
  rw [ht] at hh
  change |qn k x y j - qn k x t j| - _ ≤ |dx k x t y j| at hh
  change |qn k x y j - qn k x t j| ≤ _
  linarith only [hh,he]

theorem Patch.price_vol (h : Patch hk x t a b j) :
    volume.real (phase k x j '' Ioo a b) ≤
      reach ((tr hk x t).quota j) := by
  apply le_trans _ h.extent_bound
  change _ ≤ (1+42*weightAt hk x t j^2*extent k x t a b j)*(speedAt k x t j*(b-a))
  apply (measureReal_mono h.sub).trans
  rw [uIcc,volume_real_Icc,max_eq_left (sub_nonneg.mpr
    ((min_le_left _ _).trans (le_max_left _ _))),max_sub_min_eq_abs]
  have he : size k x t a j + size k x t b j = speedAt k x t j*(b-a) := by
    rw [size,size,← mul_add,abs_of_nonpos (sub_nonpos.mpr h.loc.1),
      abs_of_nonneg (sub_nonneg.mpr h.loc.2),show -(a-t)+(b-t) = b-a by abel]
  rw [← he]
  rw [mul_add,abs_sub_comm]
  refine (abs_sub_le _ (phase k x j t) _).trans (add_le_add (h.tip (left_mem_Icc.mpr h.ab)) ?_)
  rw [abs_sub_comm]
  exact h.tip (right_mem_Icc.mpr h.ab)

variable {F : Point → ℝ} {C R : ℝ}

def ShortBound (s : ℝ) (F : Point → ℝ) (C R q : ℝ) :=
  ∀ S, Window S → volume.real S ≤ q →
    ∀ g, Graph s S g → (∫ x in S, F (x,g x)) ≤ C * volume.real S + R

theorem Patch.fee (h : Patch hk x t a b j) (hc : 0 ≤ C) (hf : ShortBound 0.17 F C R (reach ((tr hk x t).quota j))) :
    (∫ y in Ioo a b, |speed (coeff k x y) j| * F (state k x y j)) ≤
      C*(reach ((tr hk x t).quota j)) + R := by
  have hh := hf _ h.image h.price_vol _ h.graph
  have hd (y) (_ : y ∈ Ioo a b) :
      HasDerivWithinAt (phase k x j) (speed (coeff k x y) j) (Ioo a b) y :=
    (derivs _ _ _ _).1.hasDerivAt.hasDerivWithinAt
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd h.injective] at hh
  refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioo ?_)) (hh.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left h.price_vol hc) _))
  intro y hy
  dsimp only
  rw [smul_eq_mul,Zoom.graph,Function.comp_apply,h.injective.leftInvOn_invFunOn hy]
  rfl

end StandardMapModerateThreshold.Lens
