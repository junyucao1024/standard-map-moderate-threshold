module

public import StandardMapModerateThreshold.Motion.Select
public import StandardMapModerateThreshold.Motion.Derivative

/-!
# Recovering the stopping index on both sides of a graph
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy
open Filter MeasureTheory
open scoped Topology Classical

def index (k : ℝ) (p : Params) (u : Torus) :=
  if h : ∃ n, First (base k) (tape k u) p.τ n then h.choose else 0

def angle (k : ℝ) (p : Params) (u : Torus) :=
  slope (tape k u) p.t (index k p u) ^ 2 * (-(2*π)^2*k*sine u.1)

variable {k : ℝ} {z : Plane} {p : Params} {u : Torus} {n : ℕ}

theorem index_eq (h : First (base k) (tape k u) p.τ n) : index k p u = n := by
  have he : ∃ l, First (base k) (tape k u) p.τ l := ⟨_,h⟩
  rw [index,dite_eq_left he]
  exact he.choose_spec.unique h

theorem index_piece (h : u ∈ valid k p) : u ∈ piece k p (index k p u) := by
  obtain ⟨n,_,hn⟩ := in_piece h
  rw [index_eq hn.2]
  exact hn

theorem index_meas (k : ℝ) (p : Params) : Measurable (index k p) := by
  apply measurable_to_countable'
  intro n
  by_cases hn : n = 0
  · have he : index k p ⁻¹' {n} = (⋃ i, {u | First (base k) (tape k u) p.τ i})ᶜ := by
      ext u
      rw [Set.mem_preimage,Set.mem_singleton_iff,hn,Set.mem_compl_iff,Set.mem_iUnion]
      constructor
      · rintro he ⟨i,hi⟩
        have hf : First (base k) (tape k u) p.τ i := hi
        rw [index_eq hf] at he
        have := hf.long
        omega
      exact fun he => dite_eq_right he
    rw [he]
    exact (MeasurableSet.iUnion fun _ => first_meas _ _ _).compl
  have he : index k p ⁻¹' {n} = {u | First (base k) (tape k u) p.τ n} := by
    ext u
    rw [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_ofPred_eq]
    refine ⟨fun hi => ?_,index_eq⟩
    rw [← hi]
    unfold index
    split_ifs with h
    · exact h.choose_spec
    exact False.elim (hn (hi.symm.trans (dite_eq_right h)))
  rw [he]
  exact first_meas _ _ _

theorem angle_meas (k : ℝ) (p : Params) : Measurable (angle k p) := by
  have hs : Measurable (fun a : Torus × ℕ => slope (tape k a.1) p.t a.2) := by
    apply measurable_from_prod_countable_left
    intro n
    have hi := (Complex.continuous_im.comp (rows_cont (tape_cont k) n).1).add
      ((continuous_const (y := p.t)).mul (Complex.continuous_im.comp (rows_cont (tape_cont k) n).2))
    exact hi.neg.measurable.div (B_cont (tape_cont k) p.t n).measurable
  exact ((hs.comp (measurable_id.prodMk (index_meas k p))).pow_const _).mul
    (measurable_const.mul (continuous_sine.comp continuous_fst).measurable)

theorem angle_eq (k : ℝ) (p : Params) (z : Plane) :
    angle k p (liftProjection z) =
      tilt k z.1 (vals k z) p.t (index k p (liftProjection z)) := by
  rw [angle,tape_lift]
  rfl

theorem angle_bound (hk : 10000 ≤ K k) (h : u ∈ valid k p) :
    |angle k p u| ≤ 0.6 := by
  obtain ⟨z,rfl⟩ := liftProjection_surjective u
  rw [angle_eq]
  exact (branch hk (index_piece h)).tilt_bound

theorem index_local (hu : u ∈ valid k p) :
    ∀ᶠ v in 𝓝 u, index k p v = index k p u := by
  let n := index k p u
  have hn : u ∈ piece k p n := index_piece hu
  have hf : First (base k) (tape k u) p.τ n := hn.2
  have he : score (base k) (tape k u) p.τ n < 0 := by
    have hs := hu.1.2 n hf.long (piece_spec hn).1
    rw [abs_of_nonpos hf.hit,tol] at hs
    linarith only [hs,tail_pos (High.cut n)]
  have hp : ∀ᶠ v in 𝓝 u, ∀ l ∈ Ico 200 n, 0 < score (base k) (tape k v) p.τ l := by
    apply (eventually_all_finset _).mpr
    intro l hl
    exact continuousAt_const.eventually_lt (score_cont k p.τ l).continuousAt
      (hf.prior l (mem_Ico.mp hl).1 (mem_Ico.mp hl).2)
  filter_upwards [(score_cont k p.τ n).continuousAt.eventually_lt continuousAt_const he,hp]
    with v hv hv'
  exact index_eq ⟨hf.long,hv.le,fun l hl hl' => hv' l (mem_Ico.mpr ⟨hl,hl'⟩)⟩

def mark (k : ℝ) (p : Params) (z : Plane) := index k p (liftProjection z)

def out (k : ℝ) (p : Params) (y : ℝ) (z : Plane) :=
  atY k (base k) z p.t (mark k p z) y

def endpt (k : ℝ) (p : Params) (y : ℝ) (z : Plane) : Plane := (out k p y z,y)

variable {y : ℝ}

theorem endpt_eq (k : ℝ) (p : Params) (y : ℝ) (z : Plane) :
    endpt k p y z = moved k (base k) z p.t (mark k p z) (y-z.2) :=
  point_eq ..

theorem valid_branch (hk : 10000 ≤ K k) (hu : liftProjection z ∈ valid k p) :
    Branch k (base k) z p.t (mark k p z) :=
  branch hk (index_piece hu)

theorem recovers (hk : 10000 ≤ K k) (hu : liftProjection z ∈ valid k p)
    (hy : |y-z.2| ≤ 0.5) :
    mark k p (endpt k p y z) = mark k p z := by
  rw [endpt_eq]
  exact index_eq (same_first hk (index_piece hu) hy)

theorem endpt_target (hk : 10000 ≤ K k) (hu : liftProjection z ∈ valid k p)
    (hy : |y-z.2| ≤ 0.5) : liftProjection (endpt k p y z) ∈ target k p.j := by
  rw [endpt_eq]
  exact reaches hk (index_piece hu) hy

end StandardMapModerateThreshold.Motion

/-!
## Derivative of a section at a fixed transverse coordinate
-/

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy
open Filter
open scoped Topology

theorem section_deriv (Q : Plane → ℝ) (X : Plane → ℝ) (D : Set Plane)
    (z : Plane) (y a b u v : ℝ)
    (hQ : HasStrictFDerivAt Q (planeDual u v) (X z,y))
    (hR : HasStrictFDerivAt Q (planeDual a b) z)
    (hu : u ≠ 0) (hX : ContinuousWithinAt X D z)
    (he : ∀ᶠ w in 𝓝[D] z, Q (X w,y) = Q w) (he' : Q (X z,y) = Q z) :
    HasFDerivWithinAt X (planeDual (a/u) (b/u)) D z := by
  let J := fun w : Plane × ℝ => Q (w.2,y) - Q w.1
  let A := -planeDual a b
  have hd : HasStrictFDerivAt J
      (A.comp (ContinuousLinearMap.fst ℝ Plane ℝ) + u • ContinuousLinearMap.snd ℝ Plane ℝ)
      (z,X z) := by
    have hs := (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (z,X z))).prodMk
      (hasStrictFDerivAt_const y (z,X z))
    have hh := (hQ.comp (z,X z) hs).sub (hR.comp (z,X z) hasStrictFDerivAt_fst)
    refine hh.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro w
    change u*w.2+v*0-(a*w.1.1+b*w.1.2) = -(a*w.1.1+b*w.1.2) + u*w.2
    rw [mul_zero,add_zero,sub_eq_neg_add]
  have hl : ∀ᶠ w in 𝓝[D] z, J (w,X w) = J (z,X z) := by
    filter_upwards [he] with w hw
    simp only [J,he',hw,sub_self]
  refine (hasFDerivWithinAt_of_regular_level J X D z A u hd hu hX hl).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro w
  change -u⁻¹ * (-(a*w.1+b*w.2)) = a/u*w.1 + b/u*w.2
  rw [neg_mul_neg,div_eq_mul_inv,div_eq_mul_inv]
  ring

variable {k y : ℝ} {p : Params} {D : Set Plane} {z : Plane} {n : ℕ}

def factor (k : ℝ) (p : Params) (y : ℝ) (z : Plane) :=
  B (vals k z) p.t (mark k p z) / B (vals k (endpt k p y z)) p.t (mark k p z)

def cross (k : ℝ) (p : Params) (y : ℝ) (z : Plane) :=
  C (vals k z) p.t (mark k p z) / B (vals k (endpt k p y z)) p.t (mark k p z)

theorem out_deriv (hk : 10000 ≤ K k)
    (hu : ∀ w ∈ D, liftProjection w ∈ valid k p) (hy : ∀ w ∈ D, |y-w.2| ≤ 0.5)
    (hz : z ∈ D) :
    HasFDerivWithinAt (out k p y) (planeDual (factor k p y z) (cross k p y z)) D z := by
  let n := mark k p z
  let E := {w ∈ D | mark k p w = n}
  have hz' : z ∈ E := ⟨hz,rfl⟩
  have hn : ∀ᶠ w in 𝓝[D] z, mark k p w = n :=
    (continuous_liftProjection.continuousWithinAt (s := D) (x := z)).eventually
      (index_local (hu z hz))
  have he : E ∈ 𝓝[D] z := Filter.inter_mem self_mem_nhdsWithin hn
  have hb (w : Plane) (hw : w ∈ E) : Branch k (base k) w p.t n := by
    rw [← hw.2]
    exact valid_branch hk (hu w hw.1)
  have hc : ContinuousOn (fun w => atY k (base k) w p.t n y) E :=
    graph_cont continuous_id (continuous_const.sub continuous_snd) hb (fun w hw => hy w hw.1)
  have hl := section_deriv (level k p.t n) (fun w => atY k (base k) w p.t n y) E z y _ _ _ _
    (level_deriv _ _ _ _) (level_deriv _ _ _ _) ((hb z hz').B_ne (hy z hz)) (hc z hz')
    (by filter_upwards [self_mem_nhdsWithin] with w hw; exact (hb w hw).level_eq (hy w hw.1))
    ((hb z hz').level_eq (hy z hz))
  refine (hl.mono_of_mem_nhdsWithin he).congr_of_eventuallyEq ?_ rfl
  filter_upwards [hn] with w hw
  rw [out,hw]

theorem factor_lower (hk : 10000 ≤ K k) (hu : liftProjection z ∈ valid k p) (hy : |y-z.2| ≤ 0.5) :
    adjust (angle k p (liftProjection z)) (y-z.2) ≤ factor k p y z := by
  rw [factor,endpt_eq,angle_eq]
  exact (valid_branch hk hu).estimate hy

theorem factor_pos (hk : 10000 ≤ K k) (hu : liftProjection z ∈ valid k p) (hy : |y-z.2| ≤ 0.5) :
    0 ≤ factor k p y z :=
  (adjust_bound (angle_bound hk hu) hy).1.trans (factor_lower hk hu hy)

theorem cross_bound (hk : 10000 ≤ K k) (hu : liftProjection z ∈ valid k p) (hy : |y-z.2| ≤ 0.5) :
    |cross k p y z| ≤ 0.003 * factor k p y z := by
  have h := valid_branch hk hu
  have hn : 0 < mark k p z := by have := h.long; omega
  have hs := (h.line_bound h.toRetained hn).trans (h.w0 h.toWeights)
  rw [line_zero,slope] at hs
  change |(-C (vals k z) p.t (mark k p z)) / B (vals k z) p.t (mark k p z)| ≤ _ at hs
  rw [neg_div,abs_neg] at hs
  have he : cross k p y z =
      C (vals k z) p.t (mark k p z) / B (vals k z) p.t (mark k p z) * factor k p y z := by
    rw [factor,cross,← mul_div_assoc,div_mul_cancel₀ _ h.ne]
  rw [he,abs_mul,abs_of_nonneg (factor_pos hk hu hy)]
  exact mul_le_mul_of_nonneg_right hs (factor_pos hk hu hy)

theorem out_close (hk : 10000 ≤ K k) (hu : liftProjection z ∈ valid k p) (hy : |y-z.2| ≤ 0.5) :
    |out k p y z - z.1| ≤ 0.0025 :=
  (valid_branch hk hu).graph_small hy

theorem intersection (hk : 10000 ≤ K k) {w : Plane}
    (hu : liftProjection z ∈ valid k p) (hv : liftProjection w ∈ valid k p)
    (hy : |y-z.2| ≤ 0.5) (hy' : |y-w.2| ≤ 0.5)
    (he : out k p y z = out k p y w) (hw : |w.2-z.2| ≤ 0.5) :
    |w.1-z.1| ≤ 0.005*|w.2-z.2| := by
  have hn : mark k p w = mark k p z := by
    rw [← recovers hk hu hy,← recovers hk hv hy',endpt,endpt,he]
  have hb := valid_branch hk hv
  unfold out at he
  rw [hn] at hb he
  exact (valid_branch hk hu).coincide hb hy hy' hw he

end StandardMapModerateThreshold.Motion
