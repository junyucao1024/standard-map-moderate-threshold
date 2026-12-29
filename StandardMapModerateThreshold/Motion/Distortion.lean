module

public import StandardMapModerateThreshold.Motion.Scaled
public import OAI.Dynamics.StandardMap.FixedPointContinuity

/-!
# Finite nonlinear boundary problems and uniform variation
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy
open Metric

def fixed (k L : ℝ) (c w q : ℕ → ℝ) (t s : ℝ) (n : ℕ) : Fin n → ℝ := by
  classical
  exact if h : ∃ X : Fin n → ℝ, ‖X‖ ≤ 0.625 ∧ action k L c w q t s n X = X then
    h.choose else 0

variable {k L t s u : ℝ} {w c q : ℕ → ℝ} {n i : ℕ}

theorem System.contract (h : System k L c w t n) (q : ℕ → ℝ) (s : ℝ) {X Y : Fin n → ℝ}
    (hX : ‖X‖ ≤ 0.625) (hY : ‖Y‖ ≤ 0.625) :
    ‖action k L c w q t s n X - action k L c w q t s n Y‖ ≤ 1/2 * ‖X-Y‖ := by
  have h₁ := h.action_sub q s s hX hY
  rw [sub_self,abs_zero] at h₁
  linarith only [h₁,norm_nonneg (X-Y)]

theorem System.exists (h : System k L c w t n) (q : ℕ → ℝ) (hs : |s| ≤ 0.5) :
    ∃ X : Fin n → ℝ, ‖X‖ ≤ 0.625 ∧ action k L c w q t s n X = X := by
  let T := action k L c w q t s n
  let D := closedBall (0 : Fin n → ℝ) 0.625
  have hm : Set.MapsTo T D D := by
    intro X hX
    rw [mem_closedBall_zero_iff] at hX ⊢
    refine (h.action_bound q s X).trans ?_
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hX 2,hs]
  have hc : ContractingWith (1/2:NNReal) (hm.restrict T D D) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro X Y
    have hd := h.contract q s (mem_closedBall_zero_iff.mp X.property)
      (mem_closedBall_zero_iff.mp Y.property)
    change ‖T (X:Fin n → ℝ) - T (Y:Fin n → ℝ)‖ ≤
      (↑(1/2:NNReal):ℝ) * ‖(X:Fin n → ℝ) - (Y:Fin n → ℝ)‖
    simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hd
  obtain ⟨X,hX,hf,_⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete hm
    (x := (0:Fin n → ℝ)) (by norm_num [D]) (edist_ne_top _ _)
  exact ⟨X,mem_closedBall_zero_iff.mp hX,hf⟩

theorem System.solution (h : System k L c w t n) (q : ℕ → ℝ) (hs : |s| ≤ 0.5) :
    ‖fixed k L c w q t s n‖ ≤ 0.625 ∧
      action k L c w q t s n (fixed k L c w q t s n) = fixed k L c w q t s n := by
  rw [fixed,dite_eq_left (h.exists q hs)]
  exact (h.exists q hs).choose_spec

theorem System.radius (h : System k L c w t n) (q : ℕ → ℝ) (hs : |s| ≤ 0.5) :
    ‖fixed k L c w q t s n‖ ≤ 1.25 * |s| := by
  obtain ⟨hb,he⟩ := h.solution q hs
  have ha := h.action_bound q s (fixed k L c w q t s n)
  rw [he] at ha
  linarith only [ha,mul_le_mul_of_nonneg_left hb (norm_nonneg (fixed k L c w q t s n)),
    norm_nonneg (fixed k L c w q t s n)]

theorem System.lip (h : System k L c w t n) (q : ℕ → ℝ) (hs : |s| ≤ 0.5) (hu : |u| ≤ 0.5) :
    ‖fixed k L c w q t s n - fixed k L c w q t u n‖ ≤ 1.6 * |s-u| := by
  obtain ⟨hX,h₁⟩ := h.solution q hs
  obtain ⟨hY,h₂⟩ := h.solution q hu
  have ha := h.action_sub q s u hX hY
  rw [h₁,h₂] at ha
  linarith only [ha]

def displ (k L : ℝ) (c w q : ℕ → ℝ) (t s : ℝ) (n : ℕ) :=
  coord L w (fixed k L c w q t s n)

def force (k L : ℝ) (c w q : ℕ → ℝ) (t s : ℝ) (n : ℕ) :=
  loads k L w q (fixed k L c w q t s n)

theorem System.displ_bound (h : System k L c w t n) (q : ℕ → ℝ) (hs : |s| ≤ 0.5) (i : ℕ) :
    |displ k L c w q t s n i| ≤ width L w i * (1.25*|s|) :=
  (coord_bound _ _ _ _).trans (mul_le_mul_of_nonneg_left (h.radius q hs) (width_pos _ _ _).le)

theorem System.displ_sub (h : System k L c w t n) (q : ℕ → ℝ) (hs : |s| ≤ 0.5)
    (hu : |u| ≤ 0.5) (i : ℕ) :
    |displ k L c w q t s n i-displ k L c w q t u n i| ≤ 0.005 * |s-u| := by
  refine (coord_sub _ _ _ _ _).trans ?_
  refine (mul_le_mul (h.width_bound h.toWeights i) (h.lip q hs hu)
    (norm_nonneg _) (by norm_num)).trans ?_
  linarith only [abs_nonneg (s-u)]

theorem System.displ_zero (h : System k L c w t n) (q : ℕ → ℝ) (i : ℕ) :
    displ k L c w q t 0 n i = 0 := by
  have he := h.displ_bound q (s := 0) (by norm_num) i
  simpa using he

theorem System.displ_eq (h : System k L c w t n) (q : ℕ → ℝ) (hs : |s| ≤ 0.5) (hi : i < n) :
    displ k L c w q t s n i =
      response c (slope c t n) n s (force k L c w q t s n) i := by
  have he := congrFun (h.solution q hs).2 ⟨i,hi⟩
  rw [displ,coord_apply L w _ hi,mul_comm,← he,action,div_mul_cancel₀ _ (width_pos _ _ _).ne']
  rfl

end StandardMapModerateThreshold.Motion

/-!
## Continuous dependence on the base orbit and shift
-/

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy

variable {α : Type*} [TopologicalSpace α] {D : Set α}
  {c w q : α → ℕ → ℝ} {s : α → ℝ} {k t L : ℝ} {n : ℕ}

theorem rows_cont (hc : ∀ i, Continuous (fun a => c a i)) (i : ℕ) :
    Continuous (fun a => F (c a) i) ∧ Continuous (fun a => P (c a) i) := by
  induction i with
  | zero => simp only [F_zero,P_zero]; exact ⟨continuous_const,continuous_const⟩
  | succ i ih =>
    simp only [F_succ,P_succ]
    exact ⟨((Complex.continuous_ofReal.comp (hc i)).mul ih.1).sub ih.2,ih.1⟩

theorem acc_cont (hw : ∀ i, Continuous (fun a => w a i)) (i : ℕ) :
    Continuous (fun a => acc (w a) i) :=
  continuous_finsetSum _ fun j _ => hw j

theorem width_cont (hw : ∀ i, Continuous (fun a => w a i)) (i : ℕ) :
    Continuous (fun a => width L (w a) i) := by
  have hh := acc_cont hw (i+1)
  unfold width core pw
  fun_prop

theorem B_cont (hc : ∀ i, Continuous (fun a => c a i)) (t : ℝ) (n : ℕ) :
    Continuous (fun a => B (c a) t n) :=
  (Complex.continuous_re.comp (rows_cont hc n).1).add
    (continuous_const.mul (Complex.continuous_re.comp (rows_cont hc n).2))

theorem spanSize_cont (hc : ∀ i, Continuous (fun a => c a i)) (L : ℝ) (n : ℕ) :
    Continuous (fun a => spanSize L (c a) n) :=
  (((rows_cont hc n).1.sub (continuous_const.mul (rows_cont hc n).2)).norm.log
    (fun a => (A_pos (c a) n).ne')).div_const L

theorem slope_cont (hc : ∀ i, Continuous (fun a => c a i))
    (ht : ∀ a ∈ D, B (c a) t n ≠ 0) :
    ContinuousOn (fun a => slope (c a) t n) D := by
  have hi := (Complex.continuous_im.comp (rows_cont hc n).1).add
    ((continuous_const (y := t)).mul (Complex.continuous_im.comp (rows_cont hc n).2))
  exact hi.neg.continuousOn.div (B_cont hc t n).continuousOn ht

theorem line_cont (hc : ∀ i, Continuous (fun a => c a i))
    (ht : ∀ a ∈ D, B (c a) t n ≠ 0) (i : ℕ) :
    ContinuousOn (fun a => line (c a) (slope (c a) t n) i) D :=
  (Complex.continuous_im.comp (rows_cont hc i).1).continuousOn.add
    ((slope_cont hc ht).mul (Complex.continuous_re.comp (rows_cont hc i).1).continuousOn)

theorem kernel_cont (hc : ∀ i, Continuous (fun a => c a i))
    (ht : ∀ a ∈ D, B (c a) t n ≠ 0) (i j : ℕ) :
    ContinuousOn (fun a => kernel (c a) (slope (c a) t n) i j) D := by
  unfold kernel
  split_ifs
  · exact (Complex.continuous_re.comp (rows_cont hc i).1).continuousOn.mul (line_cont hc ht j)
  exact (Complex.continuous_re.comp (rows_cont hc j).1).continuousOn.mul (line_cont hc ht i)

theorem loads_cont (hw : ∀ i, Continuous (fun a => w a i)) (hq : ∀ i, Continuous (fun a => q a i))
    (X : Fin n → ℝ) (i : Fin n) :
    Continuous (fun a => loads k L (w a) (q a) X i) := by
  simp only [loads,coord_apply L _ _ i.isLt,rem]
  have hf := (hq i).add ((width_cont (L := L) hw i).mul (continuous_const (y := X i)))
  have h₁ : Continuous (phi k) := continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_phi k x).continuousAt
  have h₂ : Continuous (potential k) := continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_potential k x).continuousAt
  exact ((h₁.comp hf).sub (h₁.comp (hq i))).sub ((h₂.comp (hq i)).mul
    ((width_cont hw i).mul continuous_const))

theorem action_cont (hc : ∀ i, Continuous (fun a => c a i)) (hw : ∀ i, Continuous (fun a => w a i))
    (hq : ∀ i, Continuous (fun a => q a i)) (hs : Continuous s)
    (ht : ∀ a ∈ D, B (c a) t n ≠ 0) (X : Fin n → ℝ) :
    ContinuousOn (fun a => action k L (c a) (w a) (q a) t (s a) n X) D := by
  apply continuousOn_pi.mpr
  intro i
  unfold action response
  refine ContinuousOn.div ?_ (width_cont hw i).continuousOn (fun a _ => (width_pos _ _ _).ne')
  refine ((line_cont hc ht i).mul hs.continuousOn).sub (continuousOn_finsetSum _ ?_)
  intro j hj
  exact (kernel_cont hc ht i j).mul
    (loads_cont hw hq X ⟨j,mem_range.mp hj⟩).continuousOn

theorem fixed_cont (hc : ∀ i, Continuous (fun a => c a i)) (hw : ∀ i, Continuous (fun a => w a i))
    (hq : ∀ i, Continuous (fun a => q a i)) (hs : Continuous s)
    (ht : ∀ a ∈ D, System k L (c a) (w a) t n) (hr : ∀ a ∈ D, |s a| ≤ 0.5) :
    ContinuousOn (fun a => fixed k L (c a) (w a) (q a) t (s a) n) D := by
  refine continuousOn_contractive_fixedPoints D {X | ‖X‖ ≤ 0.625}
    (fun a => action k L (c a) (w a) (q a) t (s a) n) _
    (fun a ha => ((ht a ha).solution _ (hr a ha)).1)
    (fun a ha => ((ht a ha).solution _ (hr a ha)).2)
    (fun a ha _ hx _ hy => (ht a ha).contract _ _ hx hy) ?_
  exact fun X _ => action_cont hc hw hq hs (fun a ha => (ht a ha).ne) X

theorem displ_cont (hc : ∀ i, Continuous (fun a => c a i)) (hw : ∀ i, Continuous (fun a => w a i))
    (hq : ∀ i, Continuous (fun a => q a i)) (hs : Continuous s)
    (ht : ∀ a ∈ D, System k L (c a) (w a) t n) (hr : ∀ a ∈ D, |s a| ≤ 0.5) (i : ℕ) :
    ContinuousOn (fun a => displ k L (c a) (w a) (q a) t (s a) n i) D := by
  unfold displ coord
  split_ifs with h
  · exact (width_cont hw i).continuousOn.mul
      (continuousOn_pi.mp (fixed_cont hc hw hq hs ht hr) ⟨i,h⟩)
  exact continuousOn_const

end StandardMapModerateThreshold.Motion

/-!
## Response as a shift of the lifted standard map
-/

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy

abbrev Plane := ℝ × ℝ

def phases (k : ℝ) (z : Plane) (i : ℕ) := liftedOrbit k z.2 z.1 (i+1)

def vals (k : ℝ) (z : Plane) (i : ℕ) := potential k (phases k z i)

def clip (L : ℝ) (c : ℕ → ℝ) (i : ℕ) := log (max (exp L/5) (|c i|+2)) / L

def level (k t : ℝ) (n : ℕ) (z : Plane) := phases k z n + t*liftedOrbit k z.2 z.1 n

def offset (k L : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (s : ℝ) :=
  displ k L (vals k z) (clip L (vals k z)) (phases k z) t s n

def graph (k L : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (s : ℝ) :=
  z.1 + offset k L z t n s 0

def moved (k L : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (s : ℝ) : Plane :=
  (graph k L z t n s, z.2+s)

abbrev Branch (k L : ℝ) (z : Plane) (t : ℝ) (n : ℕ) :=
  System k L (vals k z) (clip L (vals k z)) t n

def data (k L : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (s : ℝ) :=
  force k L (vals k z) (clip L (vals k z)) (phases k z) t s n

variable {z : Plane} {k L t s u : ℝ} {n i : ℕ}

theorem Branch.shifts (h : Branch k L z t n) (hs : |s| ≤ 0.5) (hi : i ≤ n) :
    phases k (moved k L z t n s) i = phases k z i +
      response (vals k z) (slope (vals k z) t n) n s (data k L z t n s) i ∧
    liftedOrbit k (z.2+s) (graph k L z t n s) i = liftedOrbit k z.2 z.1 i +
      prev (vals k z) (slope (vals k z) t n) n s (data k L z t n s) i := by
  induction i with
  | zero =>
    have hd := h.displ_eq (phases k z) hs (show 0 < n by have := h.long; omega)
    exact ⟨congrArg (z.1+·) hd,by rw [prev_zero]; rfl⟩
  | succ i ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    refine ⟨?_,by rw [prev_succ]; exact h₁⟩
    change phi k (phases k (moved k L z t n s) i) -
      liftedOrbit k (z.2+s) (graph k L z t n s) i = phi k (phases k z i) - liftedOrbit k z.2 z.1 i + _
    rw [response_step _ _ _ _ hi,h₁,h₂]
    have he : data k L z t n s i =
        rem k (phases k z i) (response (vals k z) (slope (vals k z) t n) n s (data k L z t n s) i) :=
      congrArg (rem k (phases k z i)) (h.displ_eq (phases k z) hs hi)
    rw [he,rem]
    change _ = _ + (potential k (phases k z i) * _ - _ + _)
    abel

theorem Branch.move (h : Branch k L z t n) (hs : |s| ≤ 0.5) (hi : i < n) :
    phases k (moved k L z t n s) i = phases k z i + offset k L z t n s i :=
  (h.shifts hs hi.le).1.trans (congrArg (phases k z i+·) (h.displ_eq _ hs hi).symm)

theorem Branch.constant (h : Branch k L z t n) (hs : |s| ≤ 0.5) :
    level k t n (moved k L z t n s) = level k t n z := by
  obtain ⟨h₁,h₂⟩ := h.shifts hs le_rfl
  rw [level,level,h₁,response_end h.toRetained]
  change _ + t * liftedOrbit k (z.2+s) (graph k L z t n s) n = _
  rw [h₂,mul_add,neg_mul]
  abel

theorem Branch.graph_zero (h : Branch k L z t n) : graph k L z t n 0 = z.1 := by
  rw [graph,offset,h.displ_zero,add_zero]

theorem Branch.graph_lip (h : Branch k L z t n) (hs : |s| ≤ 0.5) (hu : |u| ≤ 0.5) :
    |graph k L z t n s-graph k L z t n u| ≤ 0.005*|s-u| := by
  rw [graph,graph,add_sub_add_left_eq_sub]
  exact h.displ_sub _ hs hu _

theorem Branch.graph_small (h : Branch k L z t n) (hs : |s| ≤ 0.5) :
    |graph k L z t n s - z.1| ≤ 0.0025 := by
  have hh := h.graph_lip hs (u := 0) (by norm_num)
  rw [h.graph_zero,sub_zero] at hh
  linarith only [hh,hs]

theorem clip_cont {α : Type*} [TopologicalSpace α] {c : α → ℕ → ℝ}
    (hc : ∀ i, Continuous (fun a => c a i)) (L : ℝ) (i : ℕ) :
    Continuous (fun a => clip L (c a) i) :=
  ((continuous_const.max ((hc i).abs.add continuous_const)).log
    (fun _ => (lt_of_lt_of_le (by positivity : 0 < exp L/5) (le_max_left _ _)).ne')).div_const L

theorem lift_cont (k : ℝ) (i : ℕ) :
    Continuous (fun z : Plane => liftedOrbit k z.2 z.1 i) := by
  induction i using Nat.twoStepInduction with
  | zero => exact continuous_snd
  | one => exact continuous_fst
  | more i h₀ h₁ =>
    have hp : Continuous (phi k) := continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_phi k x).continuousAt
    exact (hp.comp h₁).sub h₀

theorem vals_cont (k : ℝ) (i : ℕ) : Continuous (fun z => vals k z i) := by
  have hp : Continuous (potential k) := continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_potential k x).continuousAt
  exact hp.comp (lift_cont k (i+1))

theorem graph_cont {α : Type*} [TopologicalSpace α] {D : Set α} {Z : α → Plane} {S : α → ℝ}
    (hz : Continuous Z) (hs : Continuous S) (hh : ∀ a ∈ D, Branch k L (Z a) t n)
    (hr : ∀ a ∈ D, |S a| ≤ 0.5) :
    ContinuousOn (fun a => graph k L (Z a) t n (S a)) D :=
  hz.fst.continuousOn.add (displ_cont (fun i => (vals_cont k i).comp hz)
    (fun i => (clip_cont (vals_cont k) L i).comp hz)
    (fun i => (lift_cont k (i+1)).comp hz) hs hh hr 0)

end StandardMapModerateThreshold.Motion

/-!
## Bounds for the perturbed transfer product and the real determinant ratio
-/

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy

structure Perturbed (L : ℝ) (c b w : ℕ → ℝ) (s : ℝ) (n : ℕ) : Prop extends Growth L c w n where
  shift : |s| ≤ 0.5
  floor : ∀ i, exp L/5 ≤ pw L (w i)
  diff : ∀ i, i < n → |b i - c i| ≤ 6.284 * exp L * (width L w i * (1.25 * |s|))

variable {L k s t : ℝ} {z : Plane} {b c w : ℕ → ℝ} {i j n : ℕ}

theorem Regime.pw_clip (h : Regime L) (c : ℕ → ℝ) (i : ℕ) :
    pw L (clip L c i) = max (exp L/5) (|c i|+2) := by
  have ht : 0 < max (exp L/5) (|c i|+2) := by positivity
  rw [pw,clip,mul_div_cancel₀ _ h.pos.ne',exp_log ht]

theorem Branch.perturbed (h : Branch k L z t n) (hs : |s| ≤ 0.5) :
    Perturbed L (vals k z) (vals k (moved k L z t n s)) (clip L (vals k z)) s n where
  toGrowth := h.toGrowth
  shift := hs
  floor i := by rw [h.pw_clip]; exact le_max_left _ _
  diff i hi := by
    rw [vals,h.move hs hi,vals]
    refine (step_bound h.kick _ _).trans ?_
    rw [h.base_eq]
    exact mul_le_mul_of_nonneg_left (h.displ_bound _ hs i) (by positivity)

theorem Perturbed.transfer (h : Perturbed L c b w s n) (hi : i < n) :
    |b i| + 1 ≤ (1+20*width L w i) * pw L (w i) := by
  have hs := mul_le_mul_of_nonneg_left h.shift
    (show 0 ≤ exp L * width L w i from mul_nonneg (exp_pos _).le (width_pos _ _ _).le)
  have hd := abs_sub_abs_le_abs_sub (b i) (c i)
  linarith only [h.ctrl i,h.diff i hi,hd,hs,
    mul_le_mul_of_nonneg_left (h.floor i) (width_pos L w i).le,
    mul_nonneg (exp_pos L).le (width_pos L w i).le]

theorem Perturbed.rows (h : Perturbed L c b w s n) (hi : i ≤ n) :
    ‖T b i‖ ≤ (1+22*∑ j ∈ range i, width L w j) * pw L (acc w i) := by
  induction i with
  | zero =>
    rw [acc_zero,pw_zero,range_zero,sum_empty,mul_zero,add_zero,one_mul]
    exact ContinuousLinearMap.norm_id_le
  | succ i ih =>
    refine (T_upper b i).trans ((mul_le_mul (h.transfer hi) (ih (by omega)) (norm_nonneg _)
      (mul_nonneg (by have := width_pos L w i; positivity) (pw_pos _ _).le)).trans ?_)
    rw [acc_succ,pw_add,sum_range_succ,mul_mul_mul_comm,mul_comm (pw L (w i))]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pw_pos _ _).le (pw_pos _ _).le)
    have ht := mul_le_mul_of_nonneg_left (h.sum_width h.toWeights i) (width_pos L w i).le
    linarith only [ht,width_pos L w i]

theorem Perturbed.F_bound (h : Perturbed L c b w s n) (hi : i ≤ n) :
    ‖F b i‖ ≤ 1.08 * pw L (acc w i) := by
  refine (F_le b i).trans ((h.rows hi).trans (mul_le_mul_of_nonneg_right ?_ (pw_pos _ _).le))
  linarith only [h.sum_width h.toWeights i]

theorem Perturbed.atom (h : Perturbed L c b w s n) (hi : i < n) :
    |b i-c i| *‖F b i‖*width L w i ≤ 8.5*|s| *mass L w i := by
  have hp := width_pos L w i
  have hq := pw_pos L (acc w i)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (h.diff i hi) (h.F_bound hi.le)
    (norm_nonneg _) (by positivity)) hp.le).trans ?_
  unfold mass
  linarith only [show 0 ≤ exp L * width L w i ^ 2 * |s| * pw L (acc w i) by positivity]

theorem Perturbed.atom_real (h : Perturbed L c b w s n) (ht : Retained c t n) (hi : i < n) :
    |(b i-c i)*(F b i).re * line c (slope c t n) i| ≤ 8.5*|s| *mass L w i := by
  rw [abs_mul,abs_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _))
    (h.line_bound ht hi) (abs_nonneg _) (by positivity)).trans (h.atom hi)

theorem Perturbed.B_bound (h : Perturbed L c b w s n) (ht : Retained c t n) :
    |B b t n / B c t n - 1| ≤ 0.81 * |s| := by
  rw [B_change b ht.ne,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi =>
    h.atom_real ht (mem_range.mp hi)).trans ?_)
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (h.whole h.toWeights n) (abs_nonneg s),abs_nonneg s]

theorem Perturbed.B_nonzero (h : Perturbed L c b w s n) (ht : Retained c t n) :
    0.59 ≤ B b t n / B c t n := by
  linarith only [(abs_le.mp (h.B_bound ht)).1,h.shift]

theorem Perturbed.ne (h : Perturbed L c b w s n) (ht : Retained c t n) :
    B b t n ≠ 0 := by
  intro he
  have hh := h.B_nonzero ht
  rw [he,zero_div] at hh
  norm_num at hh

theorem Perturbed.B_first (h : Perturbed L c b w s n) (ht : Retained c t n) :
    B b t n / B c t n ≤ 1 + (b 0 - c 0) * slope c t n + 0.017 * |s| := by
  have he : |∑ i ∈ Ico 1 n, (b i-c i)*(F b i).re*line c (slope c t n) i| ≤ 0.017*|s| := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi =>
      h.atom_real ht (mem_Ico.mp hi).2).trans ?_)
    rw [← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (h.omit h.toWeights n) (abs_nonneg s)]
  rw [sum_Ico_eq_sub _ (by have := h.long; omega),sum_range_one,F_zero,Complex.one_re,mul_one,
    line_zero] at he
  rw [B_change b ht.ne]
  linarith only [(abs_le.mp he).2]

end StandardMapModerateThreshold.Motion
