module

public import StandardMapModerateThreshold.Motion.Linear
public import OAI.Dynamics.StandardMap.GraphJacobians
public import OAI.Dynamics.StandardMap.GraphUniqueness
public import OAI.Dynamics.StandardMap.GraphCalculus

/-!
# Strict derivatives and regularity of the lifted level
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy

variable {k L t s : ℝ} {z : Plane} {n : ℕ}

def form (x : ℂ) := planeDual x.re x.im

theorem phase_deriv (k : ℝ) (z : Plane) (n : ℕ) :
    HasStrictFDerivAt (fun p => phases k p n) (form (F (vals k z) n)) z ∧
    HasStrictFDerivAt (fun p : Plane => liftedOrbit k p.2 p.1 n) (form (P (vals k z) n)) z := by
  induction n with
  | zero =>
    simp only [F_zero,P_zero,form,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
      planeDual,one_smul,zero_smul,add_zero,zero_add]
    exact ⟨hasStrictFDerivAt_fst,hasStrictFDerivAt_snd⟩
  | succ n ih =>
    refine ⟨?_,ih.1⟩
    have hh := ((hasStrictDerivAt_phi k _).comp_hasStrictFDerivAt z ih.1).sub ih.2
    refine hh.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro a
    change vals k z n * planeDual (F (vals k z) n).re (F (vals k z) n).im a -
      planeDual (P (vals k z) n).re (P (vals k z) n).im a = _
    simp only [F_succ,form,planeDual_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring

def C (c : ℕ → ℝ) (t : ℝ) (n : ℕ) := (F c n).im+t*(P c n).im

theorem level_deriv (k t : ℝ) (n : ℕ) (z : Plane) :
    HasStrictFDerivAt (level k t n) (planeDual (B (vals k z) t n) (C (vals k z) t n)) z := by
  obtain ⟨h₁,h₂⟩ := phase_deriv k z n
  refine (h₁.add (h₂.const_mul t)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro a
  change form _ a + t*form _ a = _
  rw [form,form,planeDual_apply,planeDual_apply,planeDual_apply,B,C]
  ring

theorem level_swap_deriv (k t : ℝ) (n : ℕ) (z : Plane) :
    HasStrictFDerivAt (fun z : Plane => level k t n z.swap)
      (planeDual (C (vals k z.swap) t n) (B (vals k z.swap) t n)) z := by
  have hs := (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := z)).prodMk hasStrictFDerivAt_fst
  refine ((level_deriv k t n z.swap).comp z hs).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro a
  change planeDual _ _ a.swap = _
  rw [planeDual_apply,planeDual_apply,Prod.fst_swap,Prod.snd_swap,add_comm]

theorem Branch.regular (h : Branch k L z t n) (hs : |s| ≤ 0.5) :
    B (vals k (moved k L z t n s)) t n ≠ 0 :=
  (h.perturbed hs).ne h.toRetained

def atY (k L : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (y : ℝ) :=
  graph k L z t n (y-z.2)

def point (k L : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (y : ℝ) : Plane :=
  (atY k L z t n y,y)

variable {y : ℝ} {w : Plane}

theorem point_eq (k L : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (y : ℝ) :
    point k L z t n y = moved k L z t n (y-z.2) := by
  rw [point,atY,moved,add_sub_cancel]

theorem Branch.level_eq (h : Branch k L z t n) (hy : |y-z.2| ≤ 0.5) :
    level k t n (point k L z t n y) = level k t n z := by
  rw [point_eq]
  exact h.constant hy

theorem Branch.B_ne (h : Branch k L z t n) (hy : |y-z.2| ≤ 0.5) :
    B (vals k (point k L z t n y)) t n ≠ 0 := by
  rw [point_eq]
  exact h.regular hy

theorem Branch.coincide (h : Branch k L z t n) (h' : Branch k L w t n)
    (hy : |y-z.2| ≤ 0.5) (hy' : |y-w.2| ≤ 0.5) (hw : |w.2-z.2| ≤ 0.5)
    (he : atY k L z t n y = atY k L w t n y) :
    |w.1-z.1| ≤ 0.005*|w.2-z.2| := by
  let D := Metric.closedBall z.2 0.5 ∩ Metric.closedBall w.2 0.5
  have hD : IsPreconnected D :=
    ((convex_closedBall z.2 0.5).inter (convex_closedBall w.2 0.5)).isPreconnected
  have hz : ∀ a ∈ D, |a-z.2| ≤ 0.5 := fun a ha =>
    (Real.dist_eq _ _).symm.le.trans ha.1
  have hw' : ∀ a ∈ D, |a-w.2| ≤ 0.5 := fun a ha =>
    (Real.dist_eq _ _).symm.le.trans ha.2
  have hc : level k t n w = level k t n z := by
    rw [← h'.level_eq hy',← h.level_eq hy,point,point,he]
  have hh := regular_graphs_coincide (fun a : Plane => level k t n a.swap)
    (atY k L z t n) (atY k L w t n) D hD
    (graph_cont continuous_const (continuous_id.sub continuous_const) (fun _ _ => h) hz)
    (graph_cont continuous_const (continuous_id.sub continuous_const) (fun _ _ => h') hw')
    (level k t n z) (fun a ha => h.level_eq (hz a ha))
    (fun a ha => (h'.level_eq (hw' a ha)).trans hc)
    (fun a ha => ⟨_,_,h.B_ne (hz a ha),level_swap_deriv k t n (a,atY k L z t n a)⟩)
    y (by simpa [D,Metric.mem_closedBall,Real.dist_eq] using And.intro hy hy') he
  have hb : w.2 ∈ D := by simp [D,Metric.mem_closedBall,Real.dist_eq,hw]; norm_num
  have ha := hh hb
  unfold atY at ha
  rw [sub_self,h'.graph_zero] at ha
  have hd := h.graph_lip hw (u := 0) (by norm_num)
  rw [ha,h.graph_zero,sub_zero] at hd
  exact hd

end StandardMapModerateThreshold.Motion
