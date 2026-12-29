module

public import StandardMapModerateThreshold.Shadow.Pivots
public import StandardMapModerateThreshold.Motion.AtLevel

/-!
# Local sections with the endpoint phase held fixed
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Shadow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k z u : ℝ} {p w : Plane} {i n : ℕ} {hk : 10000 ≤ K k}

open scoped Topology

def test (k : ℝ) (n : ℕ) (d : (Plane × ℝ) × ℝ) :=
  phases k (d.2,d.1.2) n - phases k d.1.1 n

theorem local_level {f : (Plane × ℝ) × ℝ → ℝ} {u : (Plane × ℝ) × ℝ}
    (hf : DifferentiableAt ℝ f u) (ht : ContDiffAt ℝ 1 f u)
    (he : fderiv ℝ f u (0,1) ≠ 0) :
    ∃ X : Plane × ℝ → ℝ, Tendsto X (𝓝 u.1) (𝓝 u.2) ∧
      ∀ᶠ z in 𝓝 u.1, f (z,X z) = f u := by
  have hd := ht.hasStrictFDerivAt hf.hasFDerivAt one_ne_zero
  let L := fderiv ℝ f u
  have hI : (L.comp (ContinuousLinearMap.inr ℝ (Plane × ℝ) ℝ)).IsInvertible := by
    have hh : L.comp (ContinuousLinearMap.inr ℝ (Plane × ℝ) ℝ) =
        L (0,1) • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp
    rw [hh]
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := (L (0,1))⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · ext; simp [L,he]
    ext; simp [L,he]
  exact ⟨_,hd.tendsto_implicitFunctionOfProdDomain hI,hd.eventually_apply_implicitFunctionOfProdDomain hI⟩

theorem smooth_phases (k : ℝ) (n : ℕ) : ContDiff ℝ 1 (fun p => phases k p n) := by
  have hh (i : ℕ) : ContDiff ℝ 1 (fun p : Plane => liftedOrbit k p.2 p.1 i) := by
    induction i using Nat.twoStepInduction with
    | zero => exact contDiff_snd
    | one => exact contDiff_fst
    | more i ha hb =>
      exact ((show ContDiff ℝ 1 (phi k) by unfold phi; fun_prop).comp hb).sub ha
  exact hh _

theorem local_test (p w : Plane) (h : (F (vals k w) n).re ≠ 0) :
    ∃ X : Plane × ℝ → ℝ, Tendsto X (𝓝 (p,w.2)) (𝓝 w.1) ∧
      ∀ᶠ z in 𝓝 (p,w.2), phases k (X z,z.2) n - phases k z.1 n =
        phases k w n - phases k p n := by
  let u := ((p,w.2),w.1)
  have ht : ContDiff ℝ 1 (test k n) :=
    ((smooth_phases k n).comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))).sub
      ((smooth_phases k n).comp (contDiff_fst.comp contDiff_fst))
  apply local_level (f := test k n) (u := u) (ht.differentiable one_ne_zero u) (ht.contDiffAt)
  have ha := ((phase_deriv k w n).1.comp u
    ((hasStrictFDerivAt_snd (p := u) (𝕜 := ℝ)).prodMk
      (hasStrictFDerivAt_snd.comp u hasStrictFDerivAt_fst))).sub
    ((phase_deriv k p n).1.comp u (hasStrictFDerivAt_fst.comp u hasStrictFDerivAt_fst))
  change HasStrictFDerivAt (test k n) _ u at ha
  rw [ha.hasFDerivAt.fderiv]
  change planeDual _ _ (1,0) - planeDual _ _ (0,0) ≠ (0:ℝ)
  simpa [planeDual_apply] using h

theorem Pass.implicit (h : Pass k p n) (hk : 10000 ≤ K k) (hw : Along k p w n)
    (hs : |w.2-p.2| < 0.5) :
    ∃ X : Plane × ℝ → ℝ, Tendsto X (𝓝 (p,w.2)) (𝓝 w.1) ∧
      ∀ᶠ z in 𝓝 (p,w.2), Along k z.1 (X z,z.2) n := by
  obtain ⟨X,hX,he⟩ := local_test p w (h.secure hk hw.1).ne
  have hq : Tendsto (fun z : Plane × ℝ => (X z,z.2)) (𝓝 (p,w.2)) (𝓝 w) :=
    hX.prodMk_nhds continuous_snd.continuousAt
  have hp : Tendsto (@Prod.fst Plane ℝ) (𝓝 (p,w.2)) (𝓝 p) := continuous_fst.continuousAt
  have hn : ∀ᶠ z in 𝓝 (p,w.2), Near k z.1 (X z,z.2) n := by
    apply (eventually_all_finite (finite_lt_nat n)).mpr
    intro i hi
    have hc := (smooth_phases k i).continuous
    have hh := ((hc.tendsto w).comp hq).sub ((hc.tendsto p).comp hp)
    exact ((tendsto_const_nhds.mul hh.abs).eventually
      (gt_mem_nhds ((h.tight hk hw hi).trans_lt
        (mul_lt_mul_of_pos_left hs (tol_pos i))))).mono fun _ hu => le_of_lt hu
  refine ⟨X,hX,?_⟩
  filter_upwards [hn,he] with z hz h'
  rw [hw.2,sub_self] at h'
  exact ⟨hz,sub_eq_zero.mp h'⟩

theorem closed (k : ℝ) (p : Plane) (n : ℕ) : IsClosed {w | Along k p w n} := by
  have hh : IsClosed {w | Near k p w n} := by
    simp only [Near,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le
      (continuous_const.mul (((smooth_phases k i).continuous.sub continuous_const).abs)) continuous_const
  exact hh.inter (isClosed_eq (smooth_phases k n).continuous continuous_const)

end StandardMapModerateThreshold.Shadow

/-!
## Continuation to every prescribed neighboring vertical coordinate
-/

namespace StandardMapModerateThreshold.Shadow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z s t : ℝ} {p w : Plane} {n : ℕ} {hk : 10000 ≤ K k}

open Metric

theorem Near.first (hw : Near k p w n) (hk : 10000 ≤ K k) (hn : 0 < n) :
    |w.1-p.1| ≤ 0.002 := by
  have ht := (le_mul_of_one_le_left (abs_nonneg _) (scale_high hk)).trans (hw 0 hn)
  rw [phases_zero,phases_zero] at ht
  exact ht.trans (by norm_num [tol])

private theorem cross {s t : Set ℝ} (hs : IsPreconnected s) (ht : IsClosed t)
    (h : ∀ y ∈ s, y ∈ t → t ∈ 𝓝 y) (he : (s ∩ t).Nonempty) : s ⊆ t := by
  have hh : s ∩ t ⊆ s ∩ interior t := fun _ hx =>
    ⟨hx.1,mem_interior_iff_mem_nhds.mpr (h _ hx.1 hx.2)⟩
  have hv : s ⊆ interior t ∪ tᶜ := fun x hx => (em (x ∈ t)).imp
    (fun hm => (hh (show x ∈ s ∩ t from ⟨hx,hm⟩)).2) id
  intro x hx
  by_contra hc
  obtain ⟨y,_,hy,hn⟩ := hs _ _ isOpen_interior ht.isOpen_compl hv (he.mono hh) ⟨x,hx,hc⟩
  exact hn (interior_subset hy)

theorem Pass.exists (h : Pass k p n) (hk : 10000 ≤ K k) (hy : |y-p.2| < 0.5) :
    ∃ x, Along k p (x,y) n := by
  let D := closedBall p 0.5 ∩ {w | Along k p w n}
  let T := Prod.snd '' D
  have ht : IsClosed T :=
    ((isCompact_closedBall _ _).inter_right (closed k p n)).image continuous_snd |>.isClosed
  have hd (w : Plane) (hw : Along k p w n) (hy : w.2 ∈ ball p.2 0.5) : w ∈ D := by
    refine ⟨?_,hw⟩
    rw [mem_closedBall,Prod.dist_eq,Real.dist_eq]
    exact max_le ((hw.1.first hk (by have := h.long; omega)).trans (by norm_num)) (mem_ball.mp hy).le
  have ho : ∀ z ∈ ball p.2 0.5, z ∈ T → T ∈ 𝓝 z := by
    rintro _ hz ⟨w,hw,rfl⟩
    obtain ⟨X,_,he⟩ := h.implicit hk hw.2 (by rwa [mem_ball,Real.dist_eq] at hz)
    have hc : Tendsto (fun z : ℝ => (p,z)) (𝓝 w.2) (𝓝 (p,w.2)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hc.eventually he,isOpen_ball.mem_nhds hz] with z he' hz'
    exact ⟨_,hd _ he' hz',rfl⟩
  have hp : p ∈ D := hd _ ⟨near_refl _ _ _,rfl⟩ (mem_ball_self (by norm_num))
  have hs : ball p.2 0.5 ⊆ T := cross (convex_ball _ _).isPreconnected ht ho
    ⟨p.2,mem_ball_self (by norm_num),p,hp,rfl⟩
  obtain ⟨w,hw,rfl⟩ := hs (show y ∈ ball p.2 0.5 by rwa [mem_ball,Real.dist_eq])
  exact ⟨w.1,hw.2⟩

open scoped Classical

def region (k : ℝ) (n : ℕ) (y : ℝ) := {p : Plane | Pass k p n ∧ |y-p.2| < 0.5}

def out (k : ℝ) (n : ℕ) (y : ℝ) (p : Plane) :=
  if h : ∃ x, Along k p (x,y) n then h.choose else p.1

def moved (k : ℝ) (n : ℕ) (y : ℝ) (p : Plane) : Plane := (out k n y p,y)

theorem moved_along (hk : 10000 ≤ K k) (hp : p ∈ region k n y) : Along k p (moved k n y p) n := by
  have he := hp.1.exists hk hp.2
  rw [moved,out,dite_eq_left he]
  exact he.choose_spec

theorem out_cont (hk : 10000 ≤ K k) (n : ℕ) (y : ℝ) :
    ContinuousOn (out k n y) (region k n y) := by
  intro p hp
  obtain ⟨X,ht,he⟩ := hp.1.implicit hk (moved_along hk hp) hp.2
  have hf : Tendsto (fun z : Plane => (z,y)) (𝓝[region k n y] p) (𝓝 (p,y)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.continuousAt.prodMk_nhds tendsto_const_nhds)
  refine (ht.comp hf).congr' ?_
  filter_upwards [hf.eventually he,self_mem_nhdsWithin] with w hw hw'
  exact (show Pass k w n from hw'.1).unique hk hw (moved_along hk hw') rfl

def jac (k : ℝ) (n : ℕ) (y : ℝ) (p : Plane) :=
  (F (vals k p) n).re / (F (vals k (moved k n y p)) n).re

def skew (k : ℝ) (n : ℕ) (y : ℝ) (p : Plane) :=
  (F (vals k p) n).im / (F (vals k (moved k n y p)) n).re

theorem out_diff (hk : 10000 ≤ K k) (hp : p ∈ region k n y) :
    HasFDerivWithinAt (out k n y) (planeDual (jac k n y p) (skew k n y p)) (region k n y) p := by
  have hw := moved_along hk hp
  apply section_deriv (fun w => phases k w n) _ _ _ _ _ _ _ _
    (phase_deriv k (moved k n y p) n).1 (phase_deriv k p n).1 (hp.1.secure hk hw.1).ne
    (out_cont hk n y p hp) _ hw.2
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (moved_along hk hw).2

end StandardMapModerateThreshold.Shadow

/-!
## Summing the changes of the inverse pivots
-/

namespace StandardMapModerateThreshold.Shadow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k : ℝ} {p w : Plane} {i n : ℕ} {hk : 10000 ≤ K k}

open Finset

variable {c d : ℕ → ℝ}

def loss (k : ℝ) (p : Plane) (n : ℕ) (c d : ℕ → ℝ) (i : ℕ) :=
  cap k p n i * |pivot d n i-pivot c n i|

theorem loss_nn (k : ℝ) (p : Plane) (n : ℕ) (c d : ℕ → ℝ) (i : ℕ) :
    0 ≤ loss k p n c d i := mul_nonneg (cap_bound _ _ _ _).1 (abs_nonneg _)

theorem slope_change (hc : Secure k p n c) (hd : Secure k p n d) (hi : i ≤ n) :
    |slope d n i - slope c n i| ≤ cap k p n i * loss k p n c d i := by
  rcases hi.eq_or_lt with rfl|hi
  · rw [slope_end,slope_end,sub_self,abs_zero]
    exact mul_nonneg (cap_bound _ _ _ _).1 (loss_nn _ _ _ _ _ _)
  have he : slope d n i - slope c n i =
      slope d n i * (slope c n i * (pivot c n i - pivot d n i)) := by
    linear_combination -slope d n i*(hc.inv hi) + slope c n i*(hd.inv hi)
  rw [he,abs_mul,abs_mul,abs_sub_comm (pivot c n i),loss]
  exact mul_le_mul (hd.bound hi) (mul_le_mul_of_nonneg_right (hc.bound hi) (abs_nonneg _))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (cap_bound _ _ _ _).1

theorem Pass.row_change (h : Pass k p n) (hc : Secure k p n c) (hd : Secure k p n d) (hi : i < n) :
    loss k p n c d i ≤ cap k p n i * |d i-c i| + 0.025 * loss k p n c d (i+1) := by
  have hh : |pivot d n i - pivot c n i| ≤
      |d i - c i| + cap k p n (i+1) * loss k p n c d (i+1) := by
    rw [pivot,pivot,sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add le_rfl (slope_change hc hd hi))
  have ht := mul_le_mul_of_nonneg_left hh (cap_bound k p n i).1
  rw [mul_add,← mul_assoc] at ht
  exact ht.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (h.pair i) (loss_nn _ _ _ _ _ _)))

def amount (k : ℝ) (p : Plane) (n : ℕ) (c d : ℕ → ℝ) :=
  ∑ i ∈ range (n-1), loss k p n c d (i+1)

theorem shift_sum (f : ℕ → ℝ) (h₀ : 0 ≤ f 0) (hn : f n = 0) :
    (∑ i ∈ range n, f (i+1)) ≤ ∑ i ∈ range n, f i := by
  have hh := sum_range_succ' f n
  rw [sum_range_succ,hn,add_zero] at hh
  exact hh.ge.trans' (le_add_of_nonneg_right h₀)

theorem Pass.total_change (h : Pass k p n) (hk : 10000 ≤ K k) (hw : Along k p w n) :
    amount k p n (vals k p) (vals k w) ≤ 0.04 * |w.2-p.2| := by
  let f (i) := loss k p n (vals k p) (vals k w) (i+1)
  have hn := h.long
  have he : f (n-1) = 0 := by
    unfold f
    rw [show n-1+1 = n by omega]
    simp [loss,cap]
  have hs := shift_sum f (loss_nn _ _ _ _ _ _) he
  have hi (i) (hi : i ∈ range (n-1)) :
      f i ≤ cap k p n (i+1)*(62840*tol (i+1))*|w.2-p.2| + 0.025*f (i+1) := by
    have hj : i+1 < n := by have := mem_range.mp hi; omega
    apply (h.row_change (h.secure hk (near_refl k p n)) (h.secure hk hw.1) hj).trans
    apply add_le_add _ le_rfl
    rw [mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (cap_bound _ _ _ _).1
    exact (change hk _ _).trans (mul_le_mul_of_nonneg_left (h.tight hk hw hj) (by norm_num))
  have ht := sum_le_sum hi
  rw [sum_add_distrib,← sum_mul,← mul_sum] at ht
  change (∑ i ∈ range (n-1), f i) ≤ _
  linarith only [ht,hs,mul_le_mul_of_nonneg_right h.total (abs_nonneg (w.2-p.2))]

theorem Pass.next_change (h : Pass k p n) (hk : 10000 ≤ K k) (hw : Along k p w n) :
    |slope (vals k w) n 1 - slope (vals k p) n 1| ≤ 0.0004*|w.2-p.2| := by
  have hn := h.long
  have he := slope_change (h.secure hk (near_refl _ _ _)) (h.secure hk hw.1) (by omega : 1 ≤ n)
  rw [cap_one h] at he
  have hh : loss k p n (vals k p) (vals k w) 1 ≤ amount k p n (vals k p) (vals k w) :=
    single_le_sum (f := fun i => loss k p n (vals k p) (vals k w) (i+1))
      (fun i _ => loss_nn _ _ _ _ _ _) (mem_range.mpr (by omega : 0 < n-1))
  linarith only [he,hh,h.total_change hk hw]

private theorem total_ratio {f g : ℕ → ℝ} (h : ∀ i ∈ range n, 0 ≤ f i ∧ 0 ≤ g i ∧ 1-f i ≤ g i) :
    1-(∑ i ∈ range n, f i) ≤ ∏ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := h n (mem_range.mpr n.lt_succ_self)
    have hn (i) (hi : i ∈ range n) := h i (mem_range.mpr ((mem_range.mp hi).trans n.lt_succ_self))
    have hp := prod_nonneg (fun i hi => (hn i hi).2.1)
    have hu := sum_nonneg (fun i hi => (hn i hi).1)
    have ht := ih hn
    rw [sum_range_succ,prod_range_succ]
    rcases le_total (g n) 1 with h'|h'
    · linarith only [mul_le_mul_of_nonneg_right ht he.2.1,he.2.2,mul_le_mul_of_nonneg_left h' hu]
    linarith only [ht,he.1,mul_le_mul_of_nonneg_left h' hp]

theorem Pass.tail_ratio (h : Pass k p n) (hk : 10000 ≤ K k) (hw : Along k p w n) :
    1 - 0.04*|w.2-p.2| ≤
      ∏ i ∈ range (n-1), |pivot (vals k p) n (i+1)| / |pivot (vals k w) n (i+1)| := by
  apply (sub_le_sub_left (h.total_change hk hw) _).trans
  apply total_ratio (f := fun i => loss k p n (vals k p) (vals k w) (i+1))
  intro i hi
  have hj : i+1 < n := by have := mem_range.mp hi; omega
  have hd := h.secure hk hw.1
  refine ⟨loss_nn _ _ _ _ _ _,by positivity,?_⟩
  rw [le_div_iff₀ (hd.pos hj),sub_mul,one_mul]
  have hl := hd _ hj
  rw [div_le_iff₀ (cap_pos _ _ hj)] at hl
  unfold loss
  linarith only [abs_sub_abs_le_abs_sub (pivot (vals k w) n (i+1)) (pivot (vals k p) n (i+1)),
    mul_le_mul_of_nonneg_right hl (abs_nonneg (pivot (vals k w) n (i+1) - pivot (vals k p) n (i+1)))]

end StandardMapModerateThreshold.Shadow

/-!
## The displacement of the first pivot
-/

namespace StandardMapModerateThreshold.Shadow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k z t : ℝ} {p w : Plane} {n : ℕ} {hk : 10000 ≤ K k}

def front (k : ℝ) (p : Plane) (n : ℕ) := pivot (vals k p) n 0

def tilt (k : ℝ) (p : Plane) (n : ℕ) :=
  phiSecond k p.1 / (potential k p.1*front k p n)

theorem Pass.large (h : Pass k p n) (hk : 10000 ≤ K k) :
    350 * highScale k ≤ |potential k p.1| := by
  have ht := h.start 0 (by decide) (by have := h.long; omega)
  exact ((lt_div_iff₀ (scale_pos hk)).mp (show 350 < _ from ht)).le

theorem Pass.lower (h : Pass k p n) (hk : 10000 ≤ K k) :
    349*highScale k ≤ |front k p n| ∧ 0 < potential k p.1*front k p n := by
  have hh := (h.secure hk (near_refl k p n)).bound (by have := h.long; omega : 1 < n)
  rw [cap_one h] at hh
  have hu := h.large hk
  have hr := scale_high hk
  change _ ≤ |potential k p.1 - slope (vals k p) n 1| ∧
    0 < potential k p.1 * (potential k p.1 - slope (vals k p) n 1)
  constructor
  · linarith only [abs_sub_abs_le_abs_sub (potential k p.1) (slope (vals k p) n 1),hh,hu,hr]
  rcases le_abs.mp hu with ha|ha
  · exact mul_pos (by linarith only [ha,hr]) (by linarith only [ha,hr,(abs_le.mp hh).2])
  exact mul_pos_of_neg_of_neg (by linarith only [ha,hr]) (by linarith only [ha,hr,(abs_le.mp hh).1])

theorem Pass.tilt_abs (h : Pass k p n) (hk : 10000 ≤ K k) : |tilt k p n| ≤ 0.52 := by
  have ht := h.lower hk
  have hr := scale_pos hk
  rw [tilt,abs_div,div_le_iff₀ (abs_pos.mpr ht.2.ne'),abs_mul]
  have hh : |phiSecond k p.1| ≤ 62840*highScale k :=
    (second_bound (kick_pos (by linarith only [hk] : 1550 ≤ K k)).le _).trans_eq
      (by change 6.284*M k = 62840*(M k/10000); ring)
  linarith only [hh, mul_le_mul (h.large hk) ht.1 (by positivity) (abs_nonneg _),
    mul_le_mul_of_nonneg_left (scale_high hk) hr.le,hr]

theorem Pass.corrections (h : Pass k p n) (hk : 10000 ≤ K k) (hw : Along k p w n)
    (hs : |w.2-p.2| ≤ 0.5) :
    |deltaV k p.1 (w.1-p.1)| ≤ 1.2*|w.2-p.2| ∧
    |rem k p.1 (w.1-p.1) - phiSecond k p.1*(w.1-p.1)^2/2| ≤ 0.0021*|w.2-p.2| := by
  have hc := (kick_pos (by linarith only [hk] : 1550 ≤ K k)).le
  have ht := h.first hk hw
  change (M k/10000)*|w.1-p.1| ≤ 0.00345*|w.2-p.2| at ht
  have hd : |w.1-p.1| ≤ 0.001725 := by
    have hh := (le_mul_of_one_le_left (abs_nonneg _) (scale_high hk)).trans (h.first hk hw)
    change _ ≤ 0.00345*_ at hh
    linarith only [hh,hs]
  have hm : 20*growthBase k*|w.1-p.1|^2 ≤ 1.2*|w.2-p.2| := by
    change 20*M k*|w.1-p.1|^2 ≤ _
    linarith only [mul_le_mul_of_nonneg_right ht (abs_nonneg (w.1-p.1)),
      mul_le_mul_of_nonneg_left hd (abs_nonneg (w.2-p.2)),abs_nonneg (w.2-p.2)]
  refine ⟨(potential_error hc _ _).trans hm,(rem_cubic hc _ _).trans ?_⟩
  rw [pow_succ,← mul_assoc]
  linarith only [mul_le_mul hm hd (abs_nonneg _) (by positivity),abs_nonneg (w.2-p.2)]

private theorem relative {A D E L H f g b d t : ℝ} (hh : 0 < A*D)
    (hd : 349 ≤ |D|) (he : E-D = H*d + f)
    (hs : A*d = t + b - g) (hl : L = H/(A*D)) (hb : |L| ≤ 0.52)
    (hf : |f| ≤ 1.201*|t|) (hg : |g-H*d^2/2| ≤ 0.0021*|t|)
    (ha : |b| ≤ 0.000035*|t|) :
    (E-D)/D ≤ L*t + 0.006*|t| := by
  have hp : 0 < |D| := by linarith only [hd]
  have ht : |f/D| ≤ 0.0035*|t| := by
    rw [abs_div,div_le_iff₀ hp]
    linarith only [hf,abs_nonneg t,mul_le_mul_of_nonneg_left hd (abs_nonneg t)]
  have hn : 0 ≤ L*(H*d^2/2) := by
    rw [hl,div_mul_eq_mul_div,mul_div_assoc',← mul_assoc,← sq]
    exact div_nonneg (by positivity) hh.le
  have h₁ : |L*b| ≤ 0.52*(0.000035*|t|) := by
    rw [abs_mul]
    exact mul_le_mul hb ha (abs_nonneg _) (by norm_num)
  have h₂ : |L*(g-H*d^2/2)| ≤ 0.52*(0.0021*|t|) := by
    rw [abs_mul]
    exact mul_le_mul hb hg (abs_nonneg _) (by norm_num)
  have hD := abs_pos.mp hp
  have hA : A ≠ 0 := left_ne_zero_of_mul hh.ne'
  have hr : (E-D)/D = L*(t+b-g)+f/D := by
    rw [he,← hs,hl,add_div]
    congr 1
    field_simp
  rw [hr]
  linarith only [hn,(abs_le.mp ht).2,(abs_le.mp h₁).2,(abs_le.mp h₂).1,abs_nonneg t]

theorem Pass.relative_first (h : Pass k p n) (hk : 10000 ≤ K k) (hw : Along k p w n)
    (hs : |w.2-p.2| ≤ 0.5) :
    (front k w n - front k p n)/front k p n ≤ tilt k p n * (w.2-p.2) + 0.006*|w.2-p.2| := by
  have hn := h.long
  have hf : |deltaV k p.1 (w.1-p.1) -
      (slope (vals k w) n 1 - slope (vals k p) n 1)| ≤ 1.201*|w.2-p.2| := by
    exact (abs_sub _ _).trans ((add_le_add (h.corrections hk hw hs).1 (h.next_change hk hw)).trans
      (by linarith only [abs_nonneg (w.2-p.2)]))
  have hb : |phases k w 1 - phases k p 1| ≤ 0.000035*|w.2-p.2| := by
    have hh := (le_mul_of_one_le_left (abs_nonneg _) (scale_high hk)).trans
      (h.tight hk hw (by omega : 1 < n))
    exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num [tol]) (abs_nonneg _))
  apply relative (h.lower hk).2 (by linarith only [(h.lower hk).1,scale_high hk])
    _ _ rfl (h.tilt_abs hk) hf (h.corrections hk hw hs).2 hb
  · simp only [front,pivot,vals,phases_zero,deltaV,add_sub_cancel]
    abel
  simp only [phases_succ,phases_zero,prev_zero,rem,add_sub_cancel]
  abel

private theorem inverse_bound {A B z : ℝ} (hA : 0 < |A|) (hh : |B-A| < |A|)
    (he : (B-A)/A ≤ z) : 1-z ≤ |A|/|B| := by
  have ht : |(B-A)/A| < 1 := by rw [abs_div,div_lt_one hA]; exact hh
  rw [sub_div,div_self (abs_pos.mp hA)] at he ht
  have hp : 0 < B/A := by linarith only [(abs_lt.mp ht).1]
  rw [← abs_of_pos hp,abs_div] at he
  have hb : 0 < |B| := abs_pos.mpr (left_ne_zero_of_mul
    (show B*A⁻¹ ≠ 0 from by rw [← div_eq_mul_inv]; exact hp.ne'))
  rw [show |A|/|B| = (|B|/|A|)⁻¹ by rw [inv_div]]
  rw [← one_div,le_div_iff₀ (div_pos hb hA)]
  have hd := (div_pos hb hA).le
  generalize |B|/|A| = d at *
  linarith only [sq_nonneg (1-d),mul_le_mul_of_nonneg_right he hd]

theorem Pass.first_ratio (h : Pass k p n) (hk : 10000 ≤ K k) (hw : Along k p w n)
    (hs : |w.2-p.2| ≤ 0.5) :
    1 - (tilt k p n*(w.2-p.2)+0.006*|w.2-p.2|) ≤ |front k p n|/|front k w n| := by
  have ht : 349 ≤ |front k p n| := by linarith only [(h.lower hk).1,scale_high hk]
  apply inverse_bound (by linarith only [ht]) _ (h.relative_first hk hw hs)
  have h₀ := hw.1.change hk (by have := h.long; omega : 0 < n)
  norm_num [tol] at h₀
  unfold front pivot
  rw [sub_sub_sub_comm]
  apply lt_of_le_of_lt (abs_sub _ _)
  change _ < |front k p n|
  linarith only [ht,h₀,hs,h.next_change hk hw]

end StandardMapModerateThreshold.Shadow

/-!
## Signed lower bound on the transported graph derivative
-/

namespace StandardMapModerateThreshold.Shadow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k y s : ℝ} {p w : Plane} {i n : ℕ} {hk : 10000 ≤ K k}

open Finset

theorem Pass.full_ratio (h : Pass k p n) (hk : 10000 ≤ K k) (hw : Along k p w n)
    (hs : |w.2-p.2| ≤ 0.5) :
    1 - 0.07*|w.2-p.2| - tilt k p n*(w.2-p.2) ≤
      |(F (vals k p) n).re / (F (vals k w) n).re| := by
  have hh := h.first_ratio hk hw hs
  have ht := h.tail_ratio hk hw
  have hd : 0 ≤ 1-0.04*|w.2-p.2| := by linarith only [hs]
  have hn : 0 < n := by have := h.long; omega
  have hp := h.tilt_abs hk
  have hu := mul_le_mul_of_nonneg_right hp (abs_nonneg (w.2-p.2))
  rw [← abs_mul] at hu
  have he : 1-(tilt k p n*(w.2-p.2)+0.006*|w.2-p.2|) ≤ 1.26 := by
    linarith only [(abs_le.mp hu).1,hs,abs_nonneg (w.2-p.2)]
  have replace (f : ℕ → ℝ) : (∏ i ∈ range n, f i) =
      (∏ i ∈ range (n-1), f (i+1)) * f 0 := by
    simpa [Nat.sub_add_cancel hn] using prod_range_succ' f (n-1)
  rw [(h.secure hk (near_refl _ _ _)).real,(h.secure hk hw.1).real,abs_div,
    abs_prod,abs_prod,← prod_div_distrib,replace]
  apply le_trans _ (mul_le_mul ht hh (by linarith only [(abs_le.mp hu).2,hs]) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right he (abs_nonneg (w.2-p.2)),abs_nonneg (w.2-p.2)]

def adjust (k : ℝ) (p : Plane) (n : ℕ) (s : ℝ) := 0.999 - 0.07*|s| - tilt k p n*s

theorem Pass.adjust_bound (h : Pass k p n) (hk : 10000 ≤ K k) (hs : |s| ≤ 0.5) :
    adjust k p n s ∈ Set.Icc 0 2 := by
  have hh := mul_le_mul_of_nonneg_right (h.tilt_abs hk) (abs_nonneg s)
  rw [← abs_mul] at hh
  rw [adjust]
  constructor <;> linarith only [hs,abs_nonneg s,(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem jac_bound (hk : 10000 ≤ K k) (hp : p ∈ region k n y) (hs : |s| ≤ 0.017) :
    adjust k p n (y-p.2) ≤ |jac k n y p + skew k n y p * s| := by
  have hh : 1 - 0.07*|y-p.2| - tilt k p n*(y-p.2) ≤ |jac k n y p| :=
    hp.1.full_ratio hk (moved_along hk hp) hp.2.le
  have hn : 0 < n := by have := hp.1.long; omega
  have he := (hp.1.secure hk (near_refl _ _ _))
  have hu := he.bound hn
  rw [cap_zero hp.1] at hu
  have hd : skew k n y p = jac k n y p * (-slope (vals k p) n 0) := by
    rw [skew,jac,he.imag,mul_div_right_comm]
  have ht := (abs_sub_abs_le_abs_sub (jac k n y p) (-(skew k n y p*s)))
  rw [abs_neg,abs_mul,sub_neg_eq_add] at ht
  have hv : |skew k n y p| * |s| ≤ |jac k n y p| * (1/100*0.017) := by
    rw [hd,abs_mul,abs_neg,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hu hs (abs_nonneg _) (by norm_num)) (abs_nonneg _)
  have hw := (hp.1.adjust_bound hk hp.2.le).2
  unfold adjust at hw ⊢
  linarith only [hh,hv,ht,hw]

end StandardMapModerateThreshold.Shadow
