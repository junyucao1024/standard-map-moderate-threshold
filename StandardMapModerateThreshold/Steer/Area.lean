module

public import StandardMapModerateThreshold.Steer.Cycle

/-!
# Integration on a cell with two moving cuts
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance

variable {x r : ℝ}
variable {U : Torus}

open Motion (Plane)

variable {z : Plane}

open Filter
open scoped Topology
variable {y : ℝ} {e : Plane}

open MeasureTheory
open scoped ENNReal
local notation "μ₀" => OAI.StandardMapEntropy.area
variable {a b : ℝ} {F : Torus → ℝ≥0∞}

def stripe (a y : ℝ) (u : Circle) : Set ℝ :=
  Set.Ioc (y+a*sine u-0.5) (y+a*sine u-0.5+1)

def cell (a b : ℝ) (e : Plane) :=
  {z : Plane | z.2 ∈ stripe a e.2 z.1 ∧ z.1 ∈ stripe b e.1 z.2}

theorem coe_meas : Measurable (fun x : ℝ => (x : Circle)) := (AddCircle.continuous_mk' 1).measurable

theorem stripe_meas {α : Type*} [MeasurableSpace α] {X : α → ℝ} {Y : α → Circle}
    (hx : Measurable X) (hy : Measurable Y) (a y : ℝ) :
    MeasurableSet {z | X z ∈ stripe a y (Y z)} := by
  have hm : Measurable (fun z => y+a*sine (Y z)-0.5) :=
    (measurable_const.add (measurable_const.mul (continuous_sine.measurable.comp hy))).sub
      measurable_const
  exact (measurableSet_lt hm hx).inter (measurableSet_le hx (hm.add measurable_const))

theorem cell_meas (a b : ℝ) (e : Plane) : MeasurableSet (cell a b e) :=
  (stripe_meas measurable_snd (coe_meas.comp measurable_fst) a e.2).inter
    (stripe_meas measurable_fst (coe_meas.comp measurable_snd) b e.1)

def part (b u : ℝ) (F : Torus → ℝ≥0∞) (x : ℝ) (y : Circle) :=
  (stripe b u y).indicator (fun r : ℝ => F (r,y)) x

theorem part_meas (hF : Measurable F) (b u : ℝ) :
    Measurable (Function.uncurry (part b u F)) := by
  let S : Set (ℝ × Circle) := {z | z.1 ∈ stripe b u z.2}
  have he : Function.uncurry (part b u F) =
      S.indicator (fun z => F (z.1,z.2)) := by
    funext z
    rw [Function.uncurry_apply_pair,part,Set.indicator,Set.indicator]
    rfl
  rw [he]
  exact (hF.comp ((coe_meas.comp measurable_fst).prodMk measurable_snd)).indicator
    (stripe_meas measurable_fst measurable_snd b u)

theorem cell_volume (hF : Measurable F) (a b : ℝ) (e : Plane) :
    (∫⁻ z in cell a b e, F (liftProjection z)) = ∫⁻ U, F U ∂μ₀ := by
  have hf : Measurable ((cell a b e).indicator (fun z => F (liftProjection z))) := (hF.comp continuous_liftProjection.measurable).indicator (cell_meas a b e)
  rw [← lintegral_indicator (cell_meas a b e)]
  change (∫⁻ z, _ ∂(volume.prod volume : Measure Plane)) = _
  rw [lintegral_prod _ hf.aemeasurable]
  have he (x : ℝ) :
      (∫⁻ y : ℝ, (cell a b e).indicator (fun z => F (liftProjection z)) (x,y)) =
        ∫⁻ y : Circle, part b e.1 F x y := by
    have hj : Measurable (part b e.1 F x) :=
      (part_meas hF b e.1).comp (measurable_const.prodMk measurable_id)
    rw [← (AddCircle.measurePreserving_mk 1 (e.2+a*sine x-0.5)).lintegral_comp hj,
      ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro y
    change _ = (stripe a e.2 x).indicator (fun y : ℝ => part b e.1 F x y) y
    by_cases hy : y ∈ stripe a e.2 x
    · by_cases hx : x ∈ stripe b e.1 y
      · rw [Set.indicator_of_mem (show (x,y) ∈ cell a b e from ⟨hy,hx⟩),
          Set.indicator_of_mem hy,part,Set.indicator_of_mem hx]; rfl
      rw [Set.indicator_of_notMem (show (x,y) ∉ cell a b e from fun h => hx h.2),
        Set.indicator_of_mem hy,part,Set.indicator_of_notMem hx]
    rw [Set.indicator_of_notMem (show (x,y) ∉ cell a b e from fun h => hy h.1),
      Set.indicator_of_notMem hy]
  simp_rw [he]
  rw [lintegral_lintegral_swap (part_meas hF b e.1).aemeasurable,
    OAI.StandardMapEntropy.area,lintegral_prod_symm _ hF.aemeasurable]
  apply lintegral_congr
  intro y
  simp only [part]
  rw [lintegral_indicator (show MeasurableSet (stripe b e.1 y) from measurableSet_Ioc)]
  exact (AddCircle.measurePreserving_mk 1 (e.1+b*sine y-0.5)).lintegral_comp
    (hF.comp (measurable_id.prodMk measurable_const))

end StandardMapModerateThreshold.Steer

/-!
## Measurable moving intervals and stopped densities
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance

variable {k s t x : ℝ} {c w : ℕ → ℝ} {n : ℕ}

open Motion (Plane)

variable {z : Plane}

open Filter
open scoped Topology
variable {p : Params} {D : Set Plane}

open MeasureTheory
open scoped ENNReal
local notation "μ₀" => OAI.StandardMapEntropy.area
variable {a : ℝ} {G : Torus → ℝ≥0∞}

abbrev Marked := Plane × ℝ

def raw (k : ℝ) (p : Params) : Set Marked :=
  {w | liftProjection w.1 ∈ valid k p}

def space (k : ℝ) (p : Params) : Set Marked :=
  {w | w ∈ raw k p ∧ w.2 ∈ reach k w.1 p.t (mark k p w.1)}

def bias (a : ℝ) (z : Plane) := a * sine (liftProjection z).1

def offset (k t : ℝ) (n : ℕ) (a : ℝ) (w : Marked) :=
  w.2 + bias a (dest k w.1 t n w.2)

def zone (k t : ℝ) (n : ℕ) (a : ℝ) (z : Plane) :=
  {x | x ∈ reach k z t n ∧ |offset k t n a (z,x)| < 0.4923}

def takes (k : ℝ) (p : Params) (a : ℝ) : Set Marked :=
  {w | w ∈ raw k p ∧ w.2 ∈ zone k p.t (mark k p w.1) a w.1}

def pay (k : ℝ) (p : Params) (a : ℝ) :=
  (takes k p a).indicator (fun w => ENNReal.ofReal (density k w.1 p.t (mark k p w.1) w.2))

theorem raw_meas (hk : 0 ≤ k) (p : Params) : MeasurableSet (raw k p) :=
  (valid_meas hk p).preimage (continuous_liftProjection.measurable.comp measurable_fst)

theorem at_mark {α : Type*} [TopologicalSpace α] (hk : 0 ≤ k) {H : ℕ → Marked → α}
    {D : Set Marked} (hd : D ⊆ raw k p)
    (hc : ∀ n, ContinuousOn (H n) {w ∈ D | mark k p w.1 = n}) :
    ContinuousOn (fun w => H (mark k p w.1) w) D := by
  intro w hw
  have hn : ∀ᶠ v in 𝓝[D] w, mark k p v.1 = mark k p w.1 :=
    ((continuous_liftProjection.comp continuous_fst).continuousWithinAt (s:=D) (x:=w)).eventually
      (index_local hk (hd hw))
  refine ((hc _ w ⟨hw,rfl⟩).mono_of_mem_nhdsWithin
    (Filter.inter_mem self_mem_nhdsWithin hn)).congr_of_eventuallyEq ?_ rfl
  filter_upwards [hn] with v hv
  rw [hv]

theorem extend {α : Type*} [TopologicalSpace α] [Zero α] [MeasurableSpace α] [BorelSpace α]
    {D : Set Marked} {G : Marked → α} (hd : MeasurableSet D) (hc : ContinuousOn G D) :
    Measurable (D.indicator G) :=
  by classical exact hc.measurable_piecewise (continuousOn_const (c:=0)) hd

theorem edge_cont (hk : 1550 ≤ K k) (p : Params) {S : Plane → ℝ} (hc : Continuous S)
    (hs : ∀ z, |S z| ≤ 0.575) :
    ContinuousOn (fun w => along k w.1 p.t (mark k p w.1) (S w.1)) (raw k p) := by
  apply at_mark (H:=fun n w => along k w.1 p.t n (S w.1)) (kick_pos hk).le (Set.Subset.refl _)
  intro n
  apply along_cont (kick_pos hk).le continuous_fst (hc.comp continuous_fst) _ (fun _ _ => hs _)
  intro w hw
  rw [← hw.2]; exact valid_branch hk hw.1

theorem space_meas (hk : 1550 ≤ K k) (p : Params) : MeasurableSet (space k p) := by
  have hr := raw_meas (kick_pos hk).le p
  let H := fun (S : Plane → ℝ) => (raw k p).indicator (fun w => along k w.1 p.t (mark k p w.1) (S w.1))
  have he : space k p = raw k p ∩
      ({w | H (fun z => -radius k z) w ≤ w.2} ∩ {w | w.2 ≤ H (radius k) w}) := by
    ext w
    by_cases hw : w ∈ raw k p
    · simp only [space,reach,H,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_Icc,
        Set.indicator_of_mem hw]
    simp only [space,Set.mem_ofPred_eq,Set.mem_inter_iff,hw,false_and]
  rw [he]
  exact hr.inter ((measurableSet_le (extend hr (edge_cont hk p (radius_cont k).neg (fun z => by rw [Pi.neg_apply,abs_neg,abs_of_pos (radius_pos _ _)]; exact radius_le _ _))) measurable_snd).inter
    (measurableSet_le measurable_snd (extend hr (edge_cont hk p (radius_cont k) (fun z => by rw [abs_of_pos (radius_pos _ _)]; exact radius_le _ _)))))

theorem dest_cont (hk : 0 ≤ k) {D : Set Marked}
    (hh : ∀ w ∈ D, Branch k w.1 t n) (hr : ∀ w ∈ D, w.2 ∈ reach k w.1 t n) :
    ContinuousOn (fun w => dest k w.1 t n w.2) D :=
  (continuous_fst.fst.continuousOn.add
    (turn_cont hk continuous_fst continuous_snd hh hr)).prodMk
    (continuous_fst.snd.continuousOn.add continuous_snd.continuousOn)

theorem bias_cont (a : ℝ) : Continuous (bias a) :=
  continuous_const.mul (continuous_sine.comp continuous_liftProjection.fst)

theorem at_space {α : Type*} [TopologicalSpace α] (hk : 1550 ≤ K k) {H : ℕ → Marked → α}
    (hc : ∀ n (D : Set Marked), (∀ w ∈ D, Branch k w.1 p.t n) →
      (∀ w ∈ D, w.2 ∈ reach k w.1 p.t n) → ContinuousOn (H n) D) :
    ContinuousOn (fun w => H (mark k p w.1) w) (space k p) := by
  apply at_mark (D:=space k p) (p:=p) (H:=H) (kick_pos hk).le (fun _ h => h.1)
  intro n
  apply hc
  · intro w hw
    rw [← hw.2]
    exact valid_branch hk hw.1.1
  intro w hw
  rw [← hw.2]; exact hw.1.2

theorem takes_meas (hk : 1550 ≤ K k) (p : Params) (a : ℝ) :
    MeasurableSet (takes k p a) := by
  let H := fun w : Marked => offset k p.t (mark k p w.1) a w
  have hc : ContinuousOn H (space k p) := by
    apply at_space (H:=fun n => offset k p.t n a) hk
    intro n D hh hr
    exact continuous_snd.continuousOn.add
      ((bias_cont a).comp_continuousOn (dest_cont (kick_pos hk).le hh hr))
  have he : takes k p a = space k p ∩ {w | |(space k p).indicator H w| < 0.4923} := by
    ext w
    have hx : w ∈ takes k p a ↔ w ∈ space k p ∧ |H w| < 0.4923 := and_assoc.symm
    rw [hx,Set.mem_inter_iff]
    exact and_congr_right (fun hw => by rw [Set.mem_ofPred_eq,Set.indicator_of_mem hw])
  rw [he]
  have hm := space_meas hk p
  exact hm.inter (measurableSet_lt (extend hm hc).abs measurable_const)

theorem density_cont (hk : 0 ≤ k) {D : Set Marked}
    (hh : ∀ w ∈ D, Branch k w.1 t n) (hr : ∀ w ∈ D, w.2 ∈ reach k w.1 t n) :
    ContinuousOn (fun w => density k w.1 t n w.2) D := by
  have he := Motion.B_cont (Motion.vals_cont k) t n
  exact (he.comp continuous_fst).continuousOn.div
    (he.comp_continuousOn (dest_cont hk hh hr))
    (fun w hw => (hh w hw).dest_ne (hr w hw))

theorem pay_meas (hk : 1550 ≤ K k) (p : Params) (a : ℝ) : Measurable (pay k p a) := by
  apply extend (takes_meas hk p a)
  apply ENNReal.continuous_ofReal.comp_continuousOn
  exact (at_space (p:=p) (H:=fun n w => density k w.1 p.t n w.2) hk
    (fun _ _ => density_cont (kick_pos hk).le)).mono (fun _ h => ⟨h.1,h.2.1⟩)

end StandardMapModerateThreshold.Steer

/-!
## Core cuts on the two physical sections
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance

variable {k s t x : ℝ} {w : ℕ → ℝ}
variable {U : Torus}

open Motion (Plane)

variable {z v₁ : Plane}

open Filter
open scoped Topology
variable {p q : Params} {y : ℝ} {e d : Plane}

open MeasureTheory
open scoped ENNReal
local notation "μ₀" => OAI.StandardMapEntropy.area
variable {a b : ℝ}

def strip (k a b : ℝ) (p q : Params) (e : Plane) :=
  {d : Plane | (e-d,d.2) ∈ takes k p a ∧ ((e-d).swap,d.1) ∈ takes k q b}

theorem pay_proj (k a x : ℝ) (p : Params) (he : liftProjection z = liftProjection v₁) :
    pay k p a (z,x) = pay k p a (v₁,x) := by
  have ht : mark k p z = mark k p v₁ := congrArg (index k p) he
  have hr : (z,x) ∈ takes k p a ↔ (v₁,x) ∈ takes k p a := by
    simp only [takes,Set.mem_ofPred_eq,raw,zone,offset,bias,he,ht,reach_lift k _ _ he,
      dest_lift k _ _ _ he]
  by_cases hw : (z,x) ∈ takes k p a
  · rw [pay,Set.indicator_of_mem hw,Set.indicator_of_mem (hr.mp hw)]
    exact congrArg ENNReal.ofReal (by rw [ht,density_lift k _ _ _ he])
  rw [pay,Set.indicator_of_notMem hw,Set.indicator_of_notMem (mt hr.mpr hw)]

theorem strip_meas (hk : 1550 ≤ K k) (a b : ℝ) (p q : Params) (e : Plane) :
    MeasurableSet (strip k a b p q e) := by
  have hh : Measurable (fun d : Plane => e-d) := measurable_const.sub measurable_id
  exact ((takes_meas hk p a).preimage (hh.prodMk measurable_snd)).inter
    ((takes_meas hk q b).preimage ((measurable_swap.comp hh).prodMk measurable_fst))

theorem strip_sub (k a b : ℝ) (p q : Params) (e : Plane) :
    strip k a b p q e ⊆ slice k p q e := by
  intro d hd
  refine ⟨⟨hd.1.1,hd.2.1⟩,?_,?_⟩
  · rw [available,window,Set.mem_preimage,Prod.snd_sub,sub_sub_cancel]
    exact hd.1.2.1
  rw [available,window,Set.mem_preimage,Prod.snd_swap,Prod.fst_sub,sub_sub_cancel]
  exact hd.2.2.1

theorem endpt_dest (k : ℝ) (p : Params) (y : ℝ) (z : Plane) :
    endpt k p y z = dest k z p.t (mark k p z) (y-z.2) := by
  rw [dest,add_sub_cancel]; rfl

private theorem move_in {x y a s : ℝ} {u : Circle}
    (h : |s+a*sine u| < 0.4923) (hg : |x-(y-s)| ≤ 0.00766) :
    x ∈ stripe a y u := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  obtain ⟨h₃,h₄⟩ := abs_le.mp hg
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem strip_image (hk : 1550 ≤ K k) (a b : ℝ) (p q : Params) (e : Plane) :
    sweep k p q e '' strip k a b p q e ⊆ cell a b e := by
  rintro _ ⟨d,hd,rfl⟩
  have he := strip_sub k a b p q e hd
  have h₁ : |d.2 + bias a (endpt k p e.2 (e-d))| < 0.4923 := by
    rw [endpt_dest,Prod.snd_sub,sub_sub_cancel]
    exact hd.1.2.2
  have h₂ : |d.1 + bias b (endpt k q e.1 (e-d).swap)| < 0.4923 := by
    rw [endpt_dest,Prod.snd_swap,Prod.fst_sub,sub_sub_cancel]
    exact hd.2.2.2
  exact ⟨move_in h₁ (out_close hk (valid₂ he) (side₂ he)),
    move_in h₂ (out_close hk (valid₁ he) (side₁ he))⟩

def profit (k a b : ℝ) (p q : Params) (H : Torus → ℝ≥0∞) (U : Torus) (d : Plane) :=
  ENNReal.ofReal 0.999698 * (pay k p a (Flow.lift U,d.2) *
    pay k q b (Flow.lift U.swap,d.1)) * H U

variable {H : Torus → ℝ≥0∞}

theorem profit_meas (hk : 1550 ≤ K k) (hH : Measurable H) (a b : ℝ) (p q : Params) :
    Measurable (Function.uncurry (profit k a b p q H)) := by
  have h₁ : Measurable (fun w : Torus × Plane => (Flow.lift w.1,w.2.2)) :=
    (Flow.lift_meas.comp measurable_fst).prodMk measurable_snd.snd
  have h₂ : Measurable (fun w : Torus × Plane => (Flow.lift w.1.swap,w.2.1)) :=
    (Flow.lift_meas.comp (measurable_swap.comp measurable_fst)).prodMk measurable_snd.fst
  exact (measurable_const.mul (((pay_meas hk p a).comp h₁).mul
    ((pay_meas hk q b).comp h₂))).mul (hH.comp measurable_fst)

theorem profit_eq (k a b : ℝ) (p q : Params) (H : Torus → ℝ≥0∞) (z d : Plane) :
    profit k a b p q H (liftProjection z) d =
    ENNReal.ofReal 0.999698 * (pay k p a (z,d.2) * pay k q b (z.swap,d.1)) *
      H (liftProjection z) := by
  have he : liftProjection (Flow.lift (liftProjection z).swap) = liftProjection z.swap :=
    Flow.lift_proj _
  rw [profit,pay_proj _ _ _ _ (Flow.lift_proj (liftProjection z)),pay_proj _ _ _ _ he]

theorem profit_zero (hd : d ∉ strip k a b p q e) :
    profit k a b p q H (liftProjection (e-d)) d = 0 := by
  rw [profit_eq,pay,pay]
  by_cases he : (e-d,d.2) ∈ takes k p a
  · rw [Set.indicator_of_notMem (show ((e-d).swap,d.1) ∉ takes k q b from fun h =>
      hd ⟨he,h⟩),mul_zero,mul_zero,zero_mul]
  rw [Set.indicator_of_notMem he,zero_mul,mul_zero,zero_mul]

theorem profit_le (hk : 1550 ≤ K k) (hd : d ∈ strip k a b p q e) :
    profit k a b p q H (liftProjection (e-d)) d ≤
      ENNReal.ofReal |(jac k p q e d).det| * H (liftProjection (e-d)) := by
  have hs := strip_sub _ _ _ _ _ _ hd
  have hp := (valid_branch hk (valid₁ hs)).density_pos (x:=d.2) hd.1.2.1
  rw [profit_eq,pay,pay,Set.indicator_of_mem hd.1,Set.indicator_of_mem hd.2,
    ← ENNReal.ofReal_mul hp.le,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 0.999698)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (jac_lower hk hs)) _

end StandardMapModerateThreshold.Steer

/-!
## A weighted area inequality for a pair of stops
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance

variable {k t x r : ℝ} {n : ℕ}
variable {U V : Torus}

open Motion (Plane)

variable {z : Plane}

open Filter
open scoped Topology
variable {p q : Params} {y : ℝ} {e d f : Plane}

open MeasureTheory
open scoped ENNReal
local notation "μ₀" => OAI.StandardMapEntropy.area
variable {a b : ℝ} {F G : Torus → ℝ≥0∞}
variable {H : Torus → ℝ≥0∞}

def fiber (F : Torus → ℝ≥0∞) (y : Circle) := ∫⁻ x : Circle, F (x,y)
def mixFn (F G : Torus → ℝ≥0∞) (U V : Torus) := F (V.1,U.2) * G (V.2,U.1)
def value (F G : Torus → ℝ≥0∞) (U : Torus) := fiber G U.1 * fiber F U.2

theorem fiber_meas (hF : Measurable F) : Measurable (fiber F) :=
  Measurable.lintegral_prod_left (f:=fun x y => F (x,y)) hF

theorem mixFn_meas (hF : Measurable F) (hG : Measurable G) (U : Torus) :
    Measurable (mixFn F G U) :=
  (hF.comp (measurable_fst.prodMk measurable_const)).mul
    (hG.comp (measurable_snd.prodMk measurable_const))

theorem value_meas (hF : Measurable F) (hG : Measurable G) :
    Measurable (value F G) :=
  ((fiber_meas hG).comp measurable_fst).mul ((fiber_meas hF).comp measurable_snd)

theorem value_eq (hF : Measurable F) (hG : Measurable G) (U : Torus) :
    (∫⁻ V, mixFn F G U V ∂μ₀) = value F G U := by
  rw [value,mul_comm]
  exact lintegral_prod_mul
    (f:=fun x => F (x,U.2)) (g:=fun y => G (y,U.1))
    (hF.comp (measurable_id.prodMk measurable_const)).aemeasurable
    (hG.comp (measurable_id.prodMk measurable_const)).aemeasurable

theorem value_int (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ U, value F G U ∂μ₀) = (∫⁻ U, G U ∂μ₀) * (∫⁻ U, F U ∂μ₀) := by
  rw [OAI.StandardMapEntropy.area,lintegral_prod_symm G hG.aemeasurable,
    lintegral_prod_symm F hF.aemeasurable]
  exact lintegral_prod_mul (fiber_meas hG).aemeasurable (fiber_meas hF).aemeasurable

def Covered (k a b : ℝ) (p q : Params) (H F G : Torus → ℝ≥0∞) :=
  ∀ (e d : Plane), d ∈ strip k a b p q e →
    H (liftProjection (e-d)) ≤ F (liftProjection (endpt k p e.2 (e-d))) *
      G (liftProjection (endpt k q e.1 (e-d).swap))

theorem section_bound (hk : 1550 ≤ K k) (hF : Measurable F) (hG : Measurable G)
    (hc : Covered k a b p q H F G) (e : Plane) :
    (∫⁻ d, profit k a b p q H (liftProjection (e-d)) d) ≤ value F G (liftProjection e) := by
  let g := fun d => profit k a b p q H (liftProjection (e-d)) d
  have he : g = (strip k a b p q e).indicator g := by
    funext d
    by_cases hd : d ∈ strip k a b p q e
    · exact (Set.indicator_of_mem hd _).symm
    rw [Set.indicator_of_notMem hd]; exact profit_zero hd
  have hs := strip_meas hk a b p q e
  have ht := strip_sub k a b p q e
  change (∫⁻ d, g d) ≤ _
  conv_lhs => rw [he,lintegral_indicator hs]
  rw [← value_eq hF hG,← cell_volume (mixFn_meas hF hG _) a b e]
  refine le_trans ?_ (lintegral_mono_set (strip_image hk a b p q e))
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun _ hd => (jac_deriv hk (ht hd)).mono ht) ((injective hk p q e).mono ht)]
  exact setLIntegral_mono' hs (fun d hd => (profit_le hk hd).trans
    (mul_le_mul_right (hc e d hd) _))

theorem transport (g : Torus → Plane → ℝ≥0∞) (hm : Measurable (Function.uncurry g)) :
    (∫⁻ e in Motion.cell 0, ∫⁻ d, g (liftProjection (e-d)) d) =
      ∫⁻ u, ∫⁻ d, g u d ∂volume ∂μ₀ := by
  have := areaProbability
  have hj : Measurable (Function.uncurry
      (fun e d => g (liftProjection (e-d)) d)) :=
    hm.comp ((continuous_liftProjection.comp (continuous_fst.sub continuous_snd)).measurable.prodMk
      measurable_snd)
  rw [lintegral_lintegral_swap hj.aemeasurable]
  have ht (d : Plane) : ∫⁻ e in Motion.cell 0, g (liftProjection (e-d)) d =
      ∫⁻ u, g u d ∂μ₀ :=
    (Motion.translated d).lintegral_comp (hm.comp (measurable_id.prodMk (measurable_const (a := d))))
  simp_rw [ht]
  rw [← lintegral_lintegral_swap hm.aemeasurable]

theorem integrated (hk : 1550 ≤ K k) (hH : Measurable H) (hF : Measurable F)
    (hG : Measurable G) (hc : Covered k a b p q H F G) :
    (∫⁻ U, ∫⁻ d, profit k a b p q H U d ∂volume ∂μ₀) ≤
      (∫⁻ U, G U ∂μ₀) * (∫⁻ U, F U ∂μ₀) := by
  rw [← transport _ (profit_meas hk hH a b p q),← value_int hF hG,
    ← (Motion.cell_projection 0).lintegral_comp (value_meas hF hG)]
  exact lintegral_mono (section_bound hk hF hG hc)

def yieldAt (k a : ℝ) (p : Params) (U : Torus) :=
  ∫⁻ x : ℝ, pay k p a (Flow.lift U,x)

theorem profit_int (hk : 1550 ≤ K k) (a b : ℝ) (p q : Params)
    (H : Torus → ℝ≥0∞) (U : Torus) :
    (∫⁻ d, profit k a b p q H U d) =
      ENNReal.ofReal 0.999698 * (yieldAt k a p U * yieldAt k b q U.swap) * H U := by
  let f := fun x : ℝ => pay k p a (Flow.lift U,x)
  let g := fun y : ℝ => pay k q b (Flow.lift U.swap,y)
  have hf : Measurable f := (pay_meas hk p a).comp (measurable_const.prodMk measurable_id)
  have hg : Measurable g := (pay_meas hk q b).comp (measurable_const.prodMk measurable_id)
  have hi : Measurable (fun d : Plane => f d.2 * g d.1) :=
    (hf.comp measurable_snd).mul (hg.comp measurable_fst)
  change (∫⁻ d : Plane, ENNReal.ofReal 0.999698 * (f d.2*g d.1) * H U ∂volume.prod volume) = _
  rw [lintegral_mul_const (f:=fun d : Plane => ENNReal.ofReal 0.999698 * (f d.2*g d.1)) _ (measurable_const.mul hi),lintegral_const_mul _ hi]
  simp_rw [mul_comm (f _)]
  rw [lintegral_prod_mul hg.aemeasurable hf.aemeasurable,mul_comm (yieldAt ..)]
  rfl

def sectionMass (k t : ℝ) (n : ℕ) (a : ℝ) (z : Plane) :=
  ∫⁻ x in zone k t n a z, ENNReal.ofReal (density k z t n x)

theorem yield_eq (hk : 1550 ≤ K k) (a : ℝ) (hu : U ∈ valid k p) :
    yieldAt k a p U = sectionMass k p.t (index k p U) a (Flow.lift U) := by
  let z := Flow.lift U
  have he : liftProjection z = U := Flow.lift_proj _
  have hm : mark k p z = index k p U := congrArg (index k p) he
  have hz : ∀ x : ℝ, (z,x) ∈ raw k p := fun _ => show liftProjection z ∈ _ from he.symm ▸ hu
  have ht : zone k p.t (index k p U) a z = (fun x => (z,x)) ⁻¹' takes k p a := by
    ext x
    rw [Set.mem_preimage]
    exact ⟨fun h => ⟨hz x,by rw [hm]; exact h⟩,fun h => by rw [← hm]; exact h.2⟩
  have hs : MeasurableSet (zone k p.t (index k p U) a z) := by
    rw [ht]
    exact (takes_meas hk p a).preimage (measurable_const.prodMk measurable_id)
  rw [yieldAt,sectionMass,← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : (z,x) ∈ takes k p a
  · rw [pay,Set.indicator_of_mem hx,
      Set.indicator_of_mem (show x ∈ zone k p.t (index k p U) a z by rw [ht]; exact hx)]
    rw [hm]
  rw [pay,Set.indicator_of_notMem hx,
    Set.indicator_of_notMem (show x ∉ zone k p.t (index k p U) a z by rw [ht]; exact hx)]

variable {θ : ℝ}

def allowance (θ x : ℝ) : ℝ := if θ ≤ x then 1 else if θ ≤ 0.6 then 0.625 else 0.645

theorem allowance_mem (x : ℝ) : allowance θ x ∈ Set.Icc (0.625:ℝ) 1 := by
  unfold allowance
  split_ifs <;> norm_num

def credit (θ k : ℝ) (U : Torus) := allowance θ (steps (productDistance k U) 0)

theorem credit_meas (θ : ℝ) (hk : 0 ≤ k) : Measurable (credit θ k) := by
  have hh : Continuous (fun U => steps (productDistance k U) 0) := continuous_productDistance k hk _ _
  exact measurable_const.ite (measurableSet_le measurable_const hh.measurable) measurable_const

theorem credit_mem (θ k : ℝ) (U : Torus) : credit θ k U ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(by norm_num : (0:ℝ) ≤ 0.625).trans (allowance_mem _).1,(allowance_mem _).2⟩

def reduction (θ k : ℝ) (U : Torus) := credit θ k U * credit θ k U.swap

theorem reduction_meas (θ : ℝ) (hk : 0 ≤ k) : Measurable (reduction θ k) :=
  (credit_meas θ hk).mul ((credit_meas θ hk).comp measurable_swap)

theorem reduction_mem (θ k : ℝ) (U : Torus) : reduction θ k U ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (credit_mem _ _ _).1 (credit_mem _ _ _).1,
    (mul_le_of_le_one_right (credit_mem θ k U).1 (credit_mem θ k U.swap).2).trans (credit_mem θ k U).2⟩

def Minimum (θ k a r : ℝ) := ∀ {z : Plane} {t : ℝ} {n : ℕ},
  Branch k z t n → ENNReal.ofReal r * ENNReal.ofReal (credit θ k (liftProjection z)) ≤ sectionMass k t n a z

theorem area_bound {r' : ℝ} (hk : 1550 ≤ K k) (hH : Measurable H) (hF : Measurable F)
    (hG : Measurable G) (hc : Covered k a b p q H F G)
    (ha : Minimum θ k a r) (hb : Minimum θ k b r') :
    ENNReal.ofReal 0.999698 * (ENNReal.ofReal r * ENNReal.ofReal r') *
      (∫⁻ U in both k p q, ENNReal.ofReal (reduction θ k U) * H U ∂μ₀) ≤ (∫⁻ U, G U ∂μ₀) * (∫⁻ U, F U ∂μ₀) := by
  apply le_trans _ (integrated hk hH hF hG hc)
  have hm : Measurable (fun U => ENNReal.ofReal (reduction θ k U) * H U) :=
    (ENNReal.measurable_ofReal.comp (reduction_meas θ (kick_pos hk).le)).mul hH
  rw [← lintegral_const_mul _ hm]
  refine le_trans ?_ (setLIntegral_le_lintegral (both k p q) _)
  apply setLIntegral_mono' (both_meas (kick_pos hk).le p q)
  intro U hu
  have hu' : U.swap ∈ valid k q := hu.2
  rw [profit_int hk,yield_eq hk a hu.1,yield_eq hk b hu']
  have hz (p : Params) (V : Torus) (h : V ∈ valid k p) :
      Branch k (Flow.lift V) p.t (index k p V) := by
    apply branch hk
    rw [Flow.lift_proj]
    exact index_piece h
  have h₁ := ha (hz p U hu.1)
  have h₂ := hb (hz q U.swap hu')
  rw [Flow.lift_proj] at h₁ h₂
  rw [reduction,ENNReal.ofReal_mul (credit_mem _ _ _).1]
  apply le_trans _ (mul_le_mul_left (mul_le_mul_right (mul_le_mul' h₁ h₂) _) _)
  exact le_of_eq (by ac_rfl)

end StandardMapModerateThreshold.Steer
