module

public import StandardMapModerateThreshold.Shadow.Jacobian
public import StandardMapModerateThreshold.Flow.Envelope

/-!
# Averaging the signed correction on the vertical segment
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Shadow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z s t : ℝ} {p : Plane} {i n : ℕ} {hk : 10000 ≤ K k}
variable {a b : ℝ}

def strip (c r : ℝ) := Ioo (c-r) (c+r)

theorem mem_strip : y ∈ strip x s ↔ |y-x| < s := by
  rw [strip,mem_Ioo,abs_lt]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith only [h,h']

theorem slope_meas (k : ℝ) (n i : ℕ) : Measurable (fun p => slope (vals k p) n i) := by
  by_cases hi : i ≤ n
  · induction hi using Nat.decreasingInduction with
    | self => simp only [slope_end]; exact measurable_const
    | of_succ i hi ih =>
      simp only [slope_eq _ hi, pivot]
      exact measurable_const.div ((vals_cont k i).measurable.sub ih)
  rw [show (fun p => slope (vals k p) n i) = (fun _ : Plane => (0:ℝ)) by
    ext p; rw [slope,ite_eq_right (show ¬ i < n by omega)]]
  exact measurable_const

theorem tilt_meas (k : ℝ) (n : ℕ) : Measurable (fun p => tilt k p n) := by
  have hd : Continuous (phiSecond k) := Large.cont_second k
  exact (hd.measurable.comp measurable_fst).div ((vals_cont k 0).measurable.mul
    ((vals_cont k 0).measurable.sub (slope_meas k n 1)))

def mass (k : ℝ) (n : ℕ) (p : Plane) (y : ℝ) :=
  if |y-p.2| < 0.497 then min 2 (max 0 (adjust k p n (y-p.2))) else 0

theorem paid_mass (k : ℝ) (n : ℕ) : Pay (Function.uncurry (mass k n)) := by
  have hm : Measurable (Function.uncurry (mass k n)) := by
    have hc := tilt_meas k n
    unfold Function.uncurry mass adjust
    apply Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) _ measurable_const
    fun_prop
  refine ⟨hm,fun z => ?_,2,by norm_num,fun z => ?_⟩ <;>
    simp only [Function.uncurry,mass] <;> split
  · exact le_min (by norm_num) (le_max_left _ _)
  · exact le_rfl
  · exact min_le_left _ _
  norm_num

theorem Pass.mass_eq (h : Pass k p n) (hk : 10000 ≤ K k) :
    mass k n p = (strip p.2 0.497).indicator (fun y => adjust k p n (y-p.2)) := by
  ext y
  rw [mass]
  split
  next he =>
    rw [indicator_of_mem (mem_strip.mpr he)]
    have ht := h.adjust_bound hk (he.le.trans (by norm_num))
    rw [max_eq_right ht.1,min_eq_right ht.2]
  next he => rw [indicator_of_notMem (mt mem_strip.mp he)]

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

theorem Pass.total_mass (h : Pass k p n) (hk : 10000 ≤ K k) {T : Set ℝ}
    (ht : strip p.2 0.497 ⊆ T) : 0.975 ≤ ∫ y in T, mass k n p y := by
  rw [h.mass_eq hk,setIntegral_indicator (show MeasurableSet (strip p.2 0.497) from measurableSet_Ioo),
    inter_eq_right.mpr ht,strip,Flow.oo_eq (by linarith only),intervalIntegral.integral_comp_sub_right,
    sub_right_comm,sub_self,zero_sub,add_sub_cancel_left]
  have hc : Continuous (fun x : ℝ => 0.999 - 0.07 * |x|) := by fun_prop
  have hd : Continuous (fun x : ℝ => tilt k p n*x) := by fun_prop
  unfold adjust
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _),
    intervalIntegral.integral_sub intervalIntegrable_const
      (((show Continuous (fun x : ℝ => |x|) by fun_prop).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,absolute_integral (by norm_num),integral_id]
  norm_num

end StandardMapModerateThreshold.Shadow

/-!
## Substitution on a horizontal slice of the implicit motion
-/

namespace StandardMapModerateThreshold.Shadow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z s : ℝ} {p w : Plane} {n : ℕ} {hk : 10000 ≤ K k}

structure Transfer (k : ℝ) (n : ℕ) (F G : Point → ℝ) : Prop where
  src : Pay F
  dst : Pay G
  cyc : Cyclic G
  ok : ∀ p, 0 < F p → Pass k p n
  major : ∀ p w, 0 < F p → Along k p w n → F p ≤ G w

variable {a b : ℝ} {F G : Point → ℝ} {g : ℝ → ℝ} {S : Set ℝ}

def source (k : ℝ) (n : ℕ) (F : Point → ℝ) (g : ℝ → ℝ) (x y : ℝ) :=
  F (x,g x) * mass k n (x,g x) y

def target (G : Point → ℝ) (g : ℝ → ℝ) (x y : ℝ) :=
  if |y-g x| < 0.5 then G (x,y) else 0

theorem paid_source (k : ℝ) (n : ℕ) (hf : Pay F) (hg : Measurable g) :
    Pay (Function.uncurry (source k n F g)) :=
  let h := measurable_fst (α := ℝ) (β := ℝ) |>.prodMk (hg.comp measurable_fst)
  (hf.comp h).mul ((paid_mass k n).comp (h.prodMk measurable_snd))

theorem paid_target (hf : Pay G) (hg : Measurable g) :
    Pay (Function.uncurry (target G g)) := by
  have hm : MeasurableSet {p : Point | |p.2-g p.1| < 0.5} :=
    measurableSet_lt (measurable_snd.sub (hg.comp measurable_fst)).abs measurable_const
  convert hf.ind hm using 1
  ext p
  simp [Function.uncurry,target,indicator]

theorem extend (hw : Window S) (hg : Graph 0.017 S g) :
    ∃ f, LipschitzWith 1 f ∧ Graph 0.017 S f ∧ EqOn g f S := by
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

theorem Transfer.slice (h : Transfer k n F G) (hk : 10000 ≤ K k)
    (hg : Graph 0.017 (Ioo a b) g) (hl : LipschitzWith 1 g) (y : ℝ) :
    (∫ x in Ioo a b, source k n F g x y) ≤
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
  let U := fun x => source k n F g x y
  have iu : Pay U := (paid_source k n h.src hm).comp (measurable_id'.prodMk measurable_const)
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
      have hu : mass k n (P x) y ≤ |J x| := by
        rw [(hp he).1.mass_eq hk,indicator_of_mem (mem_strip.mpr he.2.2)]
        exact jac_bound hk (hp he) (hg.slope x he.1)
      simp only [U,T,smul_eq_mul,source,target,ite_eq_left hty]
      rw [mul_comm]
      exact mul_le_mul hu hm (h.src.nn _) (abs_nonneg _)
    _ = ∫ x in X '' E, T x := (integral_image_eq_integral_abs_deriv_smul hE hd hin T).symm
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall it.nn)
      (Eventually.of_forall fun _ => @hsub _)

end StandardMapModerateThreshold.Shadow

/-!
## A uniform graph estimate from area on the torus
-/

namespace StandardMapModerateThreshold.Shadow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z s t u v : ℝ} {n : ℕ} {hk : 10000 ≤ K k}
variable {a b D : ℝ} {F G : Point → ℝ} {g : ℝ → ℝ} {S T : Set ℝ}

theorem rectangle {f : ℝ → ℝ → ℝ} (h : Pay (Function.uncurry f))
    (hs : volume S ≠ ∞) (ht : volume T ≠ ∞) :
    Integrable (Function.uncurry f) ((volume.restrict S).prod (volume.restrict T)) := by
  let := isFiniteMeasure_restrict.mpr hs
  let := isFiniteMeasure_restrict.mpr ht
  exact h.int aemeasurable_id

theorem full_period (hf : Pay g) (hp : Function.Periodic g 1) (hab : a ≤ b) :
    (∫ x in Ioo a b, g x) ≤ (b-a+1) * ∫ x in Ioo 0 1, g x := by
  let m := ⌈b-a⌉
  have ht : b ≤ a + m • (1:ℝ) := by
    rw [zsmul_eq_mul,mul_one]
    linarith only [show b-a ≤ (m:ℝ) from Int.le_ceil _]
  calc
    _ ≤ ∫ x in Ioo a (a + m • (1:ℝ)), g x :=
      setIntegral_mono_set (s := Ioo a b) (t := Ioo a (a + m • (1:ℝ))) (hf.int_on measure_Ioo_lt_top.ne) (Eventually.of_forall hf.nn)
        (Eventually.of_forall fun _ hx => ⟨hx.1,hx.2.trans_le ht⟩)
    _ = (m:ℝ) * ∫ x in Ioo 0 1, g x := by
      rw [oo_eq (hab.trans ht),hp.intervalIntegral_add_zsmul_eq _ _ hf.interval,
        hp.intervalIntegral_add_eq a 0,zero_add,zsmul_eq_mul,oo_eq zero_le_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one _).le
      (integral_nonneg hf.nn)

theorem target_period (hg : Pay G) (hp : Cyclic G) (x : ℝ) (g : ℝ → ℝ) (T : Set ℝ) :
    (∫ y in T, target G g x y) ≤ ∫ y in Ioo 0 1, G (x,y) := by
  have he : target G g x = (strip (g x) 0.5).indicator (fun y => G (x,y)) := by
    ext y
    simp only [target,indicator,mem_strip]
  have hG : Pay (fun y => G (x,y)) := hg.comp (measurable_const.prodMk measurable_id')
  have h : Function.Periodic (fun y => G (x,y)) 1 := fun y => by simpa using hp x y 0 1
  rw [he,strip,setIntegral_indicator measurableSet_Ioo]
  refine (setIntegral_mono_set (s := T ∩ Ioo (g x - 0.5) (g x + 0.5)) (t := Ioo (g x - 0.5) (g x + 0.5)) (hG.int_on measure_Ioo_lt_top.ne) (Eventually.of_forall hG.nn)
    (Eventually.of_forall fun _ hx => hx.2)).trans_eq ?_
  rw [oo_eq (by linarith only),oo_eq zero_le_one,show g x + 0.5 = g x - 0.5 + 1 by ring,
    h.intervalIntegral_add_eq _ 0,zero_add]

theorem target_area (hg : Pay G) (hp : Cyclic G) (hm : Measurable g)
    (hab : a ≤ b) (ht : volume T ≠ ∞) :
    (∫ x in Ioo a b, ∫ y in T, target G g x y) ≤
      (b-a+1) * ∫ z, G (lift z) ∂OAI.StandardMapEntropy.area := by
  have hi (u v s t : ℝ) := rectangle (f := fun x y => G (x,y)) hg
    (S := Ioo u v) (T := Ioo s t) measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
  rw [transfer_integral hg hp]
  calc
    _ ≤ ∫ x in Ioo a b, ∫ y in Ioo 0 1, G (x,y) :=
      setIntegral_mono_on ((rectangle (paid_target hg hm) measure_Ioo_lt_top.ne ht).integral_prod_left)
        (hi a b 0 1).integral_prod_left measurableSet_Ioo fun x _ => target_period hg hp x g T
    _ = ∫ y in Ioo 0 1, ∫ x in Ioo a b, G (x,y) := integral_integral_swap (hi a b 0 1)
    _ ≤ ∫ y in Ioo 0 1, (b-a+1) * ∫ x in Ioo 0 1, G (x,y) := by
      apply setIntegral_mono_on (hi a b 0 1).integral_prod_right
        ((hi 0 1 0 1).integral_prod_right.const_mul _) measurableSet_Ioo
      intro y _
      exact full_period (hg.comp (measurable_id'.prodMk measurable_const)) (hp.period y) hab
    _ = _ := integral_const_mul _ _

theorem source_area (h : Transfer k n F G) (hk : 10000 ≤ K k)
    (hg : Graph 0.017 (Ioo a b) g) (hl : LipschitzWith 1 g)
    (ht : volume T ≠ ∞) (hs : ∀ x ∈ Ioo a b, strip (g x) 0.497 ⊆ T) :
    0.975 * (∫ x in Ioo a b, F (x,g x)) ≤
      ∫ x in Ioo (a-0.002) (b+0.002), ∫ y in T, target G g x y := by
  have hm := hl.continuous.measurable
  have hi := rectangle (paid_source k n h.src hm) (S := Ioo a b) measure_Ioo_lt_top.ne ht
  have hj := rectangle (paid_target h.dst hm) (S := Ioo (a-0.002) (b+0.002)) measure_Ioo_lt_top.ne ht
  calc
    _ ≤ ∫ x in Ioo a b, ∫ y in T, source k n F g x y := by
      rw [mul_comm,← integral_mul_const]
      apply setIntegral_mono_on ((graph_int (window_Ioo a b) hg h.src).mul_const _)
        hi.integral_prod_left measurableSet_Ioo
      intro x hx
      change F (x,g x) * 0.975 ≤ ∫ y in T, source k n F g x y
      simp only [source,integral_const_mul]
      rcases (h.src.nn (x,g x)).eq_or_lt with he|he
      · rw [← he,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left ((h.ok _ he).total_mass hk (hs x hx)) he.le
    _ = ∫ y in T, ∫ x in Ioo a b, source k n F g x y := integral_integral_swap hi
    _ ≤ ∫ y in T, ∫ x in Ioo (a-0.002) (b+0.002), target G g x y :=
      integral_mono hi.integral_prod_right hj.integral_prod_right (h.slice hk hg hl)
    _ = _ := (integral_integral_swap hj).symm

theorem Transfer.trace (h : Transfer k n F G) (hk : 10000 ≤ K k)
    (hD : (∫ z, G (lift z) ∂OAI.StandardMapEntropy.area) ≤ D) :
    Zoom.Trace 0.017 F (1.03*D) (1.04*D) := by
  have hn : 0 ≤ D := (integral_nonneg fun z => h.dst.nn (lift z)).trans hD
  refine ⟨h.src,?_,by positivity,by positivity⟩
  intro S hw f hf
  obtain ⟨g,hl,hg,he⟩ := extend hw hf
  obtain ⟨a,b,hab,rfl⟩ := hw.as_interval
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := isBounded_iff_bddBelow_bddAbove.mp hg.bdd
  have hs (x : ℝ) (hx : x ∈ Ioo a b) : strip (g x) 0.497 ⊆ Ioo (u-1) (v+1) := by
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

end StandardMapModerateThreshold.Shadow
