module

public import StandardMapModerateThreshold.Prism.Change
public import StandardMapModerateThreshold.Prism.Continuation

/-!
# Lower bound on the Jacobian and the available vertical mass
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Prism

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open Motion hiding slope
open scoped Topology ENNReal

variable {k x y z t a b s : ℝ} {n : ℕ} {hk : 1550 ≤ K k}
variable {p w : Plane}

open Shadow (slope)
open Finset
open Shadow (strip mem_strip)

def adjust (s : ℝ) := 0.999 - 0.161*|s|

theorem jac_bound (hk : 1550 ≤ K k) (hp : p ∈ region k n y) (hs : |s| ≤ 0.2) :
    adjust (y-p.2) ≤ |jac k n y p + skew k n y p * s| := by
  let w := moved k n y p
  have hw : Along k p w n := moved_along hk hp
  have he := hp.1.secure hk (near_refl _ _ _)
  have hh : 1 - 0.161*|y-p.2| ≤ |jac k n y p| := by
    rw [jac,he.real,(hp.1.secure hk hw.1).real,abs_div,abs_prod,abs_prod,← prod_div_distrib]
    exact hp.1.full_ratio hk hw
  have hn : 0 < n := by have := hp.1.long; omega
  have hu := he.bound hn
  rw [cap_zero hp.1] at hu
  have hd : skew k n y p = jac k n y p * (-slope (vals k p) n 0) := by
    rw [skew,jac,he.imag,mul_div_right_comm]
  have ht := (abs_sub_abs_le_abs_sub (jac k n y p) (-(skew k n y p*s)))
  rw [abs_neg,abs_mul,sub_neg_eq_add] at ht
  have hv : |skew k n y p| * |s| ≤ |jac k n y p| * (1/310*0.2) := by
    rw [hd,abs_mul,abs_neg,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hu hs (abs_nonneg _) (by norm_num)) (abs_nonneg _)
  unfold adjust
  linarith only [hh,hv,ht,abs_nonneg (y-p.2)]

def mass (p : Plane) (y : ℝ) := if |y-p.2| < 0.497 then adjust (y-p.2) else 0

theorem paid_mass : Pay (Function.uncurry mass) := by
  have hm : Measurable (Function.uncurry mass) := by
    unfold Function.uncurry mass adjust
    apply Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) _ measurable_const
    fun_prop
  refine ⟨hm,fun z => ?_,1,zero_le_one,fun z => ?_⟩ <;>
    simp only [Function.uncurry,mass,adjust] <;> split
  · rename_i h; linarith only [h]
  · exact le_rfl
  · linarith only [abs_nonneg (z.2-z.1.2)]
  exact zero_le_one

private theorem absolute_integral {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in -t..t, |x|) = t^2 := by
  have he : (∫ x in (0:ℝ)..t, |x|) = (t^2 - 0^2)/2 := by
    rw [← integral_id]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    exact fun _ hx => abs_of_nonneg hx.1
  have hf := intervalIntegral.integral_comp_neg (a := 0) (b := t) (fun x : ℝ => |x|)
  simp only [abs_neg,neg_zero] at hf
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    ((show Continuous (fun x : ℝ => |x|) by fun_prop).intervalIntegrable _ _) ((show Continuous (fun x : ℝ => |x|) by fun_prop).intervalIntegrable _ _),
    ← hf,he]
  ring

theorem total_mass {T : Set ℝ} (ht : Shadow.strip p.2 0.497 ⊆ T) :
    0.953 ≤ ∫ y in T, mass p y := by
  have he : mass p = (Shadow.strip p.2 0.497).indicator (fun y => adjust (y-p.2)) := by
    ext y; simp only [mass,indicator,mem_strip]
  rw [he,setIntegral_indicator (show MeasurableSet (Shadow.strip p.2 0.497) from measurableSet_Ioo),
    inter_eq_right.mpr ht,Shadow.strip,Flow.oo_eq (by linarith only),intervalIntegral.integral_comp_sub_right,
    sub_right_comm,sub_self,zero_sub,add_sub_cancel_left]
  unfold adjust
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      (((show Continuous (fun x : ℝ => |x|) by fun_prop).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    absolute_integral (by norm_num)]
  norm_num

end StandardMapModerateThreshold.Prism

/-!
## Comparison of the trace on a graph with area on the torus
-/

namespace StandardMapModerateThreshold.Prism

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open Motion hiding slope target
open scoped Topology ENNReal

variable {k x y z u a b s D J : ℝ} {n : ℕ} {hk : 1550 ≤ K k}
variable {p w : Plane} {v : ℝ}

open Shadow (target paid_target rectangle target_area)
structure Transfer (k : ℝ) (n : ℕ) (F G : Point → ℝ) : Prop where
  src : Pay F
  dst : Pay G
  cyc : Cyclic G
  ok : ∀ p, 0 < F p → Pass k p n
  major : ∀ p w, 0 < F p → Along k p w n → F p ≤ G w

variable {a b : ℝ} {F G : Point → ℝ} {g : ℝ → ℝ} {S T : Set ℝ}

def source (F : Point → ℝ) (g : ℝ → ℝ) (x y : ℝ) :=
  F (x,g x) * mass (x,g x) y

theorem paid_source (hf : Pay F) (hg : Measurable g) :
    Pay (Function.uncurry (source F g)) :=
  let h := measurable_fst (α := ℝ) (β := ℝ) |>.prodMk (hg.comp measurable_fst)
  (hf.comp h).mul (paid_mass.comp (h.prodMk measurable_snd))

theorem extend (hw : Window S) (hg : Graph 0.2 S g) :
    ∃ f, LipschitzWith 1 f ∧ Graph 0.2 S f ∧ EqOn g f S := by
  have hl : LipschitzOnWith 1 g S := by
    apply Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun x hx => (hg.diff x hx).hasDerivAt.differentiableAt) _ hw.conn.convex
    intro x hx
    rw [← NNReal.coe_le_coe,coe_nnNorm,Real.norm_eq_abs,NNReal.coe_one]
    exact (hg.slope x hx).trans (by norm_num)
  obtain ⟨f,hf,he⟩ := hl.extend_real
  have hd (x : ℝ) (hx : x ∈ S) : HasStrictDerivAt f (deriv g x) x :=
    (hg.diff x hx).congr_of_eventuallyEq (by filter_upwards [hw.op.mem_nhds hx] with _ hy using he hy)
  refine ⟨f,hf,⟨fun x hx => ?_,fun x hx => ?_,?_⟩,he⟩
  · rw [(hd x hx).hasDerivAt.deriv]; exact hd x hx
  · rw [(hd x hx).hasDerivAt.deriv]; exact hg.slope x hx
  rw [← he.image_eq]
  exact hg.bdd

theorem diff_one (hl : LipschitzWith 1 g) (x y : ℝ) : |g x - g y| ≤ |x-y| := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hl.dist_le_mul x y

theorem Transfer.slice (h : Transfer k n F G) (hk : 1550 ≤ K k)
    (hg : Graph 0.2 (Ioo a b) g) (hl : LipschitzWith 1 g) (y : ℝ) :
    (∫ x in Ioo a b, source F g x y) ≤
      ∫ x in Ioo (a-0.002) (b+0.002), target G g x y := by
  let P := fun x => (x,g x)
  let D := {x | 0 < F (P x) ∧ |y-g x| < 0.497}
  let E := Ioo a b ∩ D
  let X := out k n y ∘ P
  let J := fun x => jac k n y (P x) + skew k n y (P x) * deriv g x
  have hm := hl.continuous.measurable
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_const (h.src.meas.comp (measurable_id'.prodMk hm))).inter
      (measurableSet_lt (measurable_const.sub hm).abs measurable_const)
  have hE : MeasurableSet E := measurableSet_Ioo.inter hD
  have hp : MapsTo P E (region k n y) :=
    fun _ hx => ⟨h.ok _ hx.2.1,hx.2.2.trans (by norm_num)⟩
  have hd (x : ℝ) (hx : x ∈ E) : HasDerivWithinAt X (J x) E x := by
    have hu := ((hasDerivAt_id' x).prodMk (hg.diff x hx.1).hasDerivAt).hasDerivWithinAt (s := E)
    simpa only [planeDual_apply,mul_one] using (out_diff hk (hp hx)).comp_hasDerivWithinAt x hu hp
  have hin : InjOn X E := by
    intro x hx z hz he
    have hw : moved k n y (P x) = moved k n y (P z) := Prod.ext he rfl
    have ht := moved_along hk (hp hz)
    rw [← hw] at ht
    have hj : |x-z| ≤ 0.01 * |g x-g z| :=
      (hp hx).1.join hk (moved_along hk (hp hx)) ht
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [hj,diff_one hl x z]))
  have hx (x : ℝ) (he : x ∈ E) : |X x - x| ≤ 0.002 :=
    (moved_along hk (hp he)).1.first hk (by have := (hp he).1.long; omega)
  have hsub : X '' E ⊆ Ioo (a-0.002) (b+0.002) := by
    rintro _ ⟨x,he,rfl⟩
    obtain ⟨hu,hv⟩ := abs_le.mp (hx x he)
    exact ⟨by linarith only [hu,he.1.1],by linarith only [hv,he.1.2]⟩
  let T := fun x => target G g x y
  let U := fun x => source F g x y
  have iu : Pay U := (paid_source h.src hm).comp (measurable_id'.prodMk measurable_const)
  have it : Pay T := (paid_target h.dst hm).comp (measurable_id'.prodMk measurable_const)
  have hi : IntegrableOn T (Ioo (a-0.002) (b+0.002)) := it.int_on measure_Ioo_lt_top.ne
  have he : U = D.indicator U := by
    ext x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx]
    by_cases hf : 0 < F (P x)
    · have hd : ¬ |y-g x| < 0.497 := fun ht => hx ⟨hf,ht⟩
      simp only [U,source,mass,ite_eq_right hd,mul_zero]
    have hf' : F (x,g x) = 0 := (le_of_not_gt hf).antisymm (h.src.nn _)
    simp only [U,source,hf',zero_mul]
  change (∫ x in Ioo a b, U x) ≤ ∫ x in _, T x
  calc
    _ = ∫ x in E, U x := by conv_lhs => rw [he,setIntegral_indicator hD]
    _ ≤ ∫ x in E, |J x| • T (X x) := by
      apply setIntegral_mono_on (iu.int_on (measure_ne_top_of_subset inter_subset_left
        measure_Ioo_lt_top.ne)) ((integrableOn_image_iff_integrableOn_abs_deriv_smul hE hd hin T).mp
          (hi.mono_set hsub)) hE
      intro x he
      have hty : |y-g (X x)| < 0.5 := by
        have ha := (diff_one hl (X x) x).trans (hx x he)
        rw [abs_sub_comm] at ha
        exact (abs_sub_le _ (g x) _).trans_lt (by linarith only [ha,he.2.2])
      have hw := moved_along hk (hp he)
      have hm : F (P x) ≤ G (X x,y) := h.major _ _ he.2.1 hw
      have hu : mass (P x) y ≤ |J x| := by
        rw [mass,ite_eq_left he.2.2]
        exact jac_bound hk (hp he) (hg.slope x he.1)
      simp only [U,T,smul_eq_mul,source,target,ite_eq_left hty]
      rw [mul_comm]
      exact mul_le_mul hu hm (h.src.nn _) (abs_nonneg _)
    _ = ∫ x in X '' E, T x := (integral_image_eq_integral_abs_deriv_smul hE hd hin T).symm
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall it.nn)
      (Eventually.of_forall fun _ => @hsub _)

theorem source_area (h : Transfer k n F G) (hk : 1550 ≤ K k)
    (hg : Graph 0.2 (Ioo a b) g) (hl : LipschitzWith 1 g)
    (ht : volume T ≠ ∞) (hs : ∀ x ∈ Ioo a b, Shadow.strip (g x) 0.497 ⊆ T) :
    0.953 * (∫ x in Ioo a b, F (x,g x)) ≤
      ∫ x in Ioo (a-0.002) (b+0.002), ∫ y in T, target G g x y := by
  have hm := hl.continuous.measurable
  have hi := rectangle (paid_source h.src hm) (S := Ioo a b) measure_Ioo_lt_top.ne ht
  have hj := rectangle (paid_target h.dst hm) (S := Ioo (a-0.002) (b+0.002)) measure_Ioo_lt_top.ne ht
  calc
    _ ≤ ∫ x in Ioo a b, ∫ y in T, source F g x y := by
      rw [mul_comm,← integral_mul_const]
      apply setIntegral_mono_on ((graph_int (window_Ioo a b) hg h.src).mul_const _)
        hi.integral_prod_left measurableSet_Ioo
      intro x hx
      change F (x,g x) * 0.953 ≤ ∫ y in T, source F g x y
      simp only [source,integral_const_mul]
      rcases (h.src.nn (x,g x)).eq_or_lt with he|he
      · rw [← he,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (total_mass (p := (x,g x)) (hs x hx)) he.le
    _ = ∫ y in T, ∫ x in Ioo a b, source F g x y := integral_integral_swap hi
    _ ≤ ∫ y in T, ∫ x in Ioo (a-0.002) (b+0.002), target G g x y :=
      integral_mono hi.integral_prod_right hj.integral_prod_right (h.slice hk hg hl)
    _ = _ := (integral_integral_swap hj).symm

theorem Transfer.trace (h : Transfer k n F G) (hk : 1550 ≤ K k)
    (hD : (∫ z, G (lift z) ∂OAI.StandardMapEntropy.area) ≤ D) :
    Zoom.Trace 0.2 F (1.05*D) (1.054*D) := by
  have hn : 0 ≤ D := (integral_nonneg fun z => h.dst.nn (lift z)).trans hD
  refine ⟨h.src,?_,by positivity,by positivity⟩
  intro S hw f hf
  obtain ⟨g,hl,hg,he⟩ := extend hw hf
  obtain ⟨a,b,hab,rfl⟩ := hw.as_interval
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := isBounded_iff_bddBelow_bddAbove.mp hg.bdd
  have hs (x : ℝ) (hx : x ∈ Ioo a b) : Shadow.strip (g x) 0.497 ⊆ Ioo (u-1) (v+1) := by
    have hm : g x ∈ g '' Ioo a b := mem_image_of_mem _ hx
    intro y hy
    exact ⟨by linarith only [hu hm,hy.1],by linarith only [hv hm,hy.2]⟩
  have hb : a-0.002 ≤ b+0.002 := by linarith only [hab]
  have hc := (source_area h hk hg hl measure_Ioo_lt_top.ne hs).trans
    ((target_area h.dst h.cyc hl.continuous.measurable hb (T := Ioo (u-1) (v+1))
      measure_Ioo_lt_top.ne).trans (mul_le_mul_of_nonneg_left hD (by linarith only [hb])))
  have he' : (∫ x in Ioo a b, F (x,f x)) = ∫ x in Ioo a b, F (x,g x) :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx => by rw [he hx]
  rw [he',volume_real_Ioo,max_eq_left (sub_nonneg.mpr hab)]
  linarith only [hc,hn,mul_nonneg (sub_nonneg.mpr hab) hn]

end StandardMapModerateThreshold.Prism
