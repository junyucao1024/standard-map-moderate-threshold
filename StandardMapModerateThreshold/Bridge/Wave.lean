module

public import StandardMapModerateThreshold.Bridge.Tail
public import StandardMapModerateThreshold.Long.Wave

/-!
# The internal bond correction for a norming vector
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Bridge

open Real Det Bond Large MeasureTheory intervalIntegral Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z a b : ℝ} {i : ℕ}

open Long
variable {u : Torus} {i a b : ℤ} {X : ℂ}

def regular (k : ℝ) (u : Torus) := ∀ a, 0 < |v k u a|
def cost (k : ℝ) (u : Torus) (a b : ℤ) :=
  seg (plain k u) a b + difference k u a + seg (observe k (bond k) u) (a+1) b

def height (k : ℝ) (u : Torus) (a b : ℤ) := exp (log (M k) * cost k u a b)

theorem height_one (hk : 0 ≤ k) (u : Torus) (a : ℤ) : height k u a (a+1) = edge k u a (a+1) := by
  rw [height,cost,difference,seg_empty,seg_one,add_zero,add_sub_cancel,rowNorm,edge_exp hk]

theorem bond_at (k : ℝ) (u : Torus) (i : ℤ) :
    observe k (bond k) u i =
      log (1+1/(|v k u i| * |v k u (i-1)|)) / log (M k) := by
  have he (z : Torus) : product k z = v k z 0 * v k z (-1) := by
    rw [product,v,v,Charts.prev,q_zero]
  rw [observe,bond,bonus,he,v_shift,v_shift,zero_add,show -1+i=i-1 by omega,abs_mul]

theorem height_step (hk : 0 ≤ k) (hu : regular k u) (ha : a < b) :
    height k u a (b+1) = (|v k u b|+1/|v k u (b-1)|)*height k u a b := by
  have hc : cost k u a (b+1) = plain k u b + observe k (bond k) u b + cost k u a b := by
    rw [cost,cost,seg_succ _ ha.le,seg_succ _ ha]
    ring
  have hj := hu b
  have hv := hu (b-1)
  rw [height,height,hc,mul_add,exp_add,bond_at,plain,observe,ell_shift,← add_div,
    mul_div_cancel₀ _ (log_growthBase_pos _ hk).ne',exp_add,exp_log hj,exp_log (by positivity)]
  congr 1
  field_simp

def Tracked (x : ℝ) (z : ℂ) (y : ℝ) := |z.re| ≤ y ∧ |z.im| * |x| ≤ y

theorem first (hk : 0 ≤ k) (hx : ‖X‖ = 1) (u : Torus) (a : ℤ) :
    Tracked (v k u a) (wave k u a X (a+1)) (height k u a (a+1)) := by
  rw [height_one hk]
  refine ⟨(Complex.abs_re_le_norm _).trans (wave_norm hx _ _ _ _),?_⟩
  rw [wave_succ,wave_self,transferStep_im,edge,step_transfer]
  refine (mul_le_of_le_one_left (abs_nonneg _)
    ((Complex.abs_re_le_norm _).trans_eq hx)).trans ?_
  simpa using (Complex.abs_re_le_norm (transferStep (v k u a) 1)).trans
    ((transferStep (v k u a)).le_opNorm 1)

theorem Tracked.step (h : Tracked x X y) (hx : 0 < |x|) (z : ℝ) :
    Tracked z (transferStep z X) ((|z|+1/|x|)*y) := by
  have hn := (abs_nonneg X.re).trans h.1
  rw [Tracked,transferStep_re,transferStep_im,add_mul,one_div,inv_mul_eq_div]
  refine ⟨(abs_sub _ _).trans ?_,?_⟩
  · rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h.1 (abs_nonneg _)) ((le_div_iff₀ hx).mpr h.2)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left h.1 (abs_nonneg _)).trans
    (le_add_of_nonneg_right (div_nonneg hn hx.le))

theorem track (hk : 0 ≤ k) (hu : regular k u) (hx : ‖X‖ = 1) {a b : ℤ} (ha : a < b) :
    Tracked (v k u (b-1)) (wave k u a X b) (height k u a b) := by
  by_cases h : b=a+1
  · rw [h,add_sub_cancel_right]; exact first hk hx u a
  have hh := track hk hu hx (show a < b-1 by omega)
  have he := hh.step (hu _) (v k u (b-1))
  rw [← wave_succ,← height_step hk hu (by omega : a < b-1),sub_add_cancel] at he
  exact he
termination_by (b-a).toNat
decreasing_by omega

theorem Tracked.norm (h : Tracked x X y) :
    ‖X‖*|x| ≤ ‖transferStep x‖ * y := by
  have hy := (abs_nonneg X.re).trans h.1
  have ht : ‖transferStep x 1‖ ≤ ‖transferStep x‖ := by
    simpa using (transferStep x).le_opNorm 1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hy)
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) hy)
  have hd := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (abs_nonneg _) h.1 2) (sq_nonneg x)
  have hi := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h.2 2
  rw [mul_pow,sq_abs,sq_abs] at hi
  rw [sq_abs] at hd
  rw [mul_pow,mul_pow,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,
    Complex.normSq_apply,transferStep_re,transferStep_im,sq_abs,Complex.one_re,
    Complex.one_im,mul_one,sub_zero]
  linarith only [hd,hi]

theorem diff_exp (hk : 0 ≤ k) (hu : regular k u) (b : ℤ) :
    exp (log (M k)*difference k u b) * |v k u b| = ‖transferStep (v k u b)‖ := by
  have hv := zero_lt_one.trans_le (transferStep_area (v k u b)).singular_pair.choose_spec.2.2.2.2
  rw [difference,plain,observe,ell_shift,rowNorm_eq,← sub_div,
    mul_div_cancel₀ _ (log_growthBase_pos _ hk).ne',exp_sub,exp_log hv,
    exp_log (hu _),div_mul_cancel₀ _ (hu _).ne']

theorem upper (hk : 0 ≤ k) (hu : regular k u) (hab : a < b) :
    productDistance k u a b ≤ seg (plain k u) a b + difference k u a +
      difference k u (b-1) + seg (observe k (bond k) u) (a+1) b := by
  obtain ⟨X,hx,he,_⟩ := (torusTransfer_area k u a b).singular_pair
  have hh := (track hk hu hx hab).norm
  apply le_of_mul_le_mul_left _ (log_growthBase_pos k hk)
  rw [← exp_le_exp,edge_exp hk]
  apply le_of_mul_le_mul_right _ (hu (b-1))
  rw [add_right_comm _ (difference _ _ _),add_comm _ (difference _ _ _),mul_add,exp_add,
    mul_right_comm,diff_exp hk hu,edge,← he]
  exact hh

end StandardMapModerateThreshold.Bridge
