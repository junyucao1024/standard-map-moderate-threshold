module

public import StandardMapModerateThreshold.Steer.Screen

/-!
# Simultaneous selection with an arbitrary integrable weight
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (tape Retained)

variable {k s x r : ℝ} {i j p n m : ℕ} {wide : Bool}
variable {U : Torus}

open MeasureTheory
local notation "μ₀" => OAI.StandardMapEntropy.area

open scoped Classical
variable {f : Torus → ℝ} {E : Set Torus}

theorem select_set (hf : Integrable f μ₀) (hn : 0 ≤ f) (hE : MeasurableSet E)
    (S : ℕ → Set Torus) (hS : ∀ i, MeasurableSet (S i)) (hm : 0 < m)
    (h : ∀ U ∈ E, (#{i ∈ range m | U ∉ S i}:ℝ) ≤ x*m) :
    ∃ i ∈ range m, (1-x)*(∫ U in E, f U ∂μ₀) ≤ ∫ U in E ∩ S i, f U ∂μ₀ := by
  have hh : (∫ U in E, ((m:ℝ)*(1-x))*f U ∂μ₀) ≤
      ∫ U in E, ∑ i ∈ range m, (S i).indicator f U ∂μ₀ := by
    apply setIntegral_mono_on (hf.integrableOn.const_mul _)
      (integrable_finsetSum _ (fun i _ => (hf.indicator (hS i)).integrableOn)) hE
    intro U hU
    have he := card_filter_add_card_filter_not (s := range m) (fun i => U ∈ S i)
    rw [card_range] at he
    have he' := congrArg (Nat.cast (R := ℝ)) he
    rw [Nat.cast_add] at he'
    simp only [Set.indicator,← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [h U hU,he']) (hn U)
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hf.indicator (hS i)).integrableOn)]
    at hh
  simp_rw [setIntegral_indicator (hS _)] at hh
  apply exists_le_of_sum_le (nonempty_range_iff.mpr hm.ne')
  rwa [sum_const,card_range,nsmul_eq_mul,← mul_assoc]

theorem select (hk : 1550 ≤ K k) (hf : Integrable f μ₀) (hn : 0 ≤ f)
    (hE : MeasurableSet E) {Z : Torus → Torus} (hZ : Measurable Z) {p : Request}
    (hj : E ⊆ Z ⁻¹' start k p) :
    ∃ q : Params, q.toRequest = p ∧
      0.99756 * (∫ U in E, f U ∂μ₀) ≤ ∫ U in E ∩ Z ⁻¹' valid k q, f U ∂μ₀ := by
  let j := max 1024 p.m
  have hp := (kick_pos hk).le
  obtain ⟨i,hi,h₁⟩ := select_set (x:=0.00039) hf hn hE
    (fun i => Z ⁻¹' {U | Clear k p.wide p.m (theta p.wide j i) U})
    (fun _ => (clear_meas hp p _).preimage hZ) (ticks_pos j)
    (fun U _ => rejected k (Z U) p.wide p.m)
  let r := theta p.wide j i
  let D := E ∩ Z ⁻¹' {U | Clear k p.wide p.m r U}
  have hr : Between p.wide r := theta_mem _ hi
  have hb (U : Torus) (hU : U ∈ D) :
      (#{i ∈ range 488 | U ∉ Z ⁻¹' kept k p r (terminal i)}:ℝ) ≤ 0.00205*(488:ℕ) := by
    have hv := hj hU.1
    obtain ⟨n,hn,hf⟩ := exists_stop hv p.mem hr
    have hg := growth hk (runs hv p.mem hr hf)
    have he : {i ∈ range 488 | U ∉ Z ⁻¹' kept k p r (terminal i)} ⊆
        {i ∈ range 488 | ¬ Retained (tape k (Z U)) (terminal i) n} := by
      intro i hi
      rw [mem_filter] at hi ⊢
      exact ⟨hi.1,fun ht => hi.2 ⟨n,hn,hf,ht⟩⟩
    exact (Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card he).trans (rejection hg))).trans
      (by norm_num)
  obtain ⟨l,_,h₂⟩ := select_set (x:=0.00205) hf hn (hE.inter ((clear_meas hp p r).preimage hZ))
    (fun i => Z ⁻¹' kept k p r (terminal i)) (fun i => (kept_meas hp p r _).preimage hZ)
    (by decide : 0 < 488) hb
  refine ⟨⟨p,r,terminal l,hr⟩,rfl,?_⟩
  change _ ≤ ∫ U in D, f U ∂μ₀ at h₁
  rw [show D ∩ Z ⁻¹' kept k p r (terminal l) =
      E ∩ Z ⁻¹' valid k ⟨p,r,terminal l,hr⟩ from Set.ext fun _ =>
    ⟨fun h => ⟨h.1.1,⟨hj h.1.1,h.1.2⟩,h.2⟩,fun h => ⟨⟨h.1,h.2.1.2⟩,h.2.2⟩⟩] at h₂
  linarith only [h₁,h₂,integral_nonneg (μ:=(μ₀).restrict E) hn]

theorem select_both (hk : 1550 ≤ K k) (hf : Integrable f μ₀) (hn : 0 ≤ f) (i j : Request) :
    ∃ p q : Params, p.toRequest = i ∧ q.toRequest = j ∧
      0.99512 * (∫ U in joint k i j, f U ∂μ₀) ≤ ∫ U in both k p q, f U ∂μ₀ := by
  have he := joint_meas (kick_pos hk).le i j
  obtain ⟨p,hp,h₁⟩ := select hk hf hn he measurable_id
    (show joint k i j ⊆ id ⁻¹' start k i from Set.inter_subset_left)
  obtain ⟨q,hq,h₂⟩ := select hk hf hn (he.inter (valid_meas (kick_pos hk).le p))
    measurable_swap (show joint k i j ∩ valid k p ⊆ Prod.swap ⁻¹' start k j from
      fun _ h => h.1.2)
  refine ⟨p,q,hp,hq,?_⟩
  refine le_trans ?_ (setIntegral_mono_set hf.integrableOn
    (Filter.Eventually.of_forall hn)
    (s := joint k i j ∩ valid k p ∩ Prod.swap ⁻¹' valid k q)
    (Filter.Eventually.of_forall (fun _ h => ⟨h.1.2,h.2⟩)))
  change _ ≤ ∫ U in joint k i j ∩ valid k p, f U ∂μ₀ at h₁
  linarith only [h₁,h₂,integral_nonneg (μ:=(μ₀).restrict (joint k i j)) hn]

end StandardMapModerateThreshold.Steer

/-!
## Lifted solutions with the physical displacement restored
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (base tape_lift vals phases level slope)

variable {k s t : ℝ} {i n : ℕ}
variable {P : ℤ → ℝ}

open Motion (response prev rem Plane B)

variable {z : Plane}

def lengths (k : ℝ) (z : Plane) (n : ℕ) := weights k (liftProjection z) n

abbrev Branch (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) :=
  System k (base k) (vals k z) (lengths k z n) t n

def ξ (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (s : ℝ) :=
  displ k (base k) (vals k z) (lengths k z n) (phases k z) t s n

def data (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (s : ℝ) :=
  force k (base k) (vals k z) (lengths k z n) (phases k z) t s n

def graph (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (s : ℝ) := z.1 + ξ k z t n s 0

def along (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (s : ℝ) :=
  shift k (base k) (vals k z) (lengths k z n) (phases k z) t s n

def moved (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (s : ℝ) : Plane :=
  (graph k z t n s,z.2 + along k z t n s)

theorem branch (hk : 1550 ≤ K k) {P : Params} (h : liftProjection z ∈ piece k P n) :
    Branch k z P.t n := by
  have he := piece_system hk h
  rw [tape_lift] at he
  exact he

def radius (k : ℝ) (z : Plane) := reachSize (base k) (vals k z)

theorem radius_pos (k : ℝ) (z : Plane) : 0 < radius k z := reachSize_pos _ _

theorem radius_le (k : ℝ) (z : Plane) : radius k z ≤ 0.575 := reachSize_le _ _

theorem Branch.init (h : Branch k z t n) (hs : |s| ≤ 0.575) :
    |ξ k z t n s 0| ≤ pivot (base k) (vals k z) * (1.000102 * |s|) := h.head_radius _ hs

theorem Branch.small (h : Branch k z t n) (hs : |s| ≤ radius k z) :
    |graph k z t n s-z.1| ≤ 0.00766 := by
  rw [graph,add_sub_cancel_left]
  have hu := hs.trans (radius_le k z)
  apply (h.init hu).trans
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by norm_num)
  have he := mul_le_mul_of_nonneg_right h.size
    (mul_nonneg (sq_nonneg (pivot (base k) (vals k z))) (abs_nonneg s))
  have hh : 1554*(pivot (base k) (vals k z)^2*|s|) ≤ 0.1578 :=
    he.trans (by rw [← mul_assoc]; exact within hs)
  rw [mul_pow,mul_pow]
  linarith only [mul_le_mul hh hu (abs_nonneg _) (by norm_num)]

theorem Branch.shifts (h : Branch k z t n) (hs : |s| ≤ 0.575) (hi : i ≤ n) :
    phases k (moved k z t n s) i = phases k z i +
      response (vals k z) (slope (vals k z) t n) n s (data k z t n s) i ∧
    liftedOrbit k (z.2+along k z t n s) (graph k z t n s) i = liftedOrbit k z.2 z.1 i +
      prev (vals k z) (slope (vals k z) t n) n s (data k z t n s) i +
        (if i = 0 then rem k (phases k z 0) (ξ k z t n s 0) else 0) := by
  induction i with
  | zero =>
    have hd := h.displ_eq (phases k z) hs (show 0 < n by have := h.long; omega)
    refine ⟨congrArg (z.1+·) hd,?_⟩
    rw [Motion.prev_zero,ite_eq_left rfl,add_assoc]
    rfl
  | succ i ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    refine ⟨?_,by rw [ite_eq_right (Nat.succ_ne_zero _),add_zero,Motion.prev_succ]; exact h₁⟩
    change phi k (phases k (moved k z t n s) i) -
      liftedOrbit k (z.2+along k z t n s) (graph k z t n s) i =
      phi k (phases k z i) - liftedOrbit k z.2 z.1 i + _
    have hv : ξ k z t n s i = response (vals k z) (slope (vals k z) t n)
        n s (data k z t n s) i := h.displ_eq _ hs hi
    rw [Motion.response_step _ _ _ _ hi,h₁,h₂,← hv]
    have he : data k z t n s i =
        if i = 0 then 0 else rem k (phases k z i) (ξ k z t n s i) := rfl
    rw [he]
    change _ = _ + (potential k (phases k z i) * _ - _ + _)
    split_ifs with he'
    · subst i; rw [rem]; abel
    rw [rem]; abel

theorem Branch.move (h : Branch k z t n) (hs : |s| ≤ 0.575) (hi : i < n) :
    phases k (moved k z t n s) i = phases k z i + ξ k z t n s i :=
  (h.shifts hs hi.le).1.trans (congrArg (phases k z i+·) (h.displ_eq _ hs hi).symm)

theorem Branch.constant (h : Branch k z t n) (hs : |s| ≤ 0.575) :
    level k t n (moved k z t n s) = level k t n z := by
  obtain ⟨h₁,h₂⟩ := h.shifts hs le_rfl
  rw [ite_eq_right (by have := h.long; omega),add_zero] at h₂
  rw [level,level,h₁,Motion.response_end h.toRetained]
  change _ + t * liftedOrbit k (z.2+along k z t n s) (graph k z t n s) n = _
  rw [h₂,mul_add,neg_mul]
  abel

theorem Branch.edited (h : Branch k z t n) (hs : |s| ≤ radius k z) :
    Change (base k) (vals k z) (vals k (moved k z t n s)) (lengths k z n) s n := by
  have hs' := hs
  replace hs := hs.trans (radius_le k z)
  refine ⟨h.toGrowth,hs,hs',?_,?_⟩
  · rw [vals,vals,h.move hs (by have := h.long; omega)]
    apply (Motion.step_bound h.kick _ _).trans
    rw [h.base_eq]
    exact mul_le_mul_of_nonneg_left (h.init hs) (by positivity)
  intro i _ hi
  rw [vals,vals,h.move hs hi]
  apply (Motion.step_bound h.kick _ _).trans
  rw [h.base_eq]
  exact mul_le_mul_of_nonneg_left (h.displ_bound _ hs i) (by positivity)

theorem Branch.shifted (h : Branch k z t n) (hs : |s| ≤ radius k z) :
    Shift k (liftProjection z) (liftProjection (moved k z t n s)) s n := by
  rw [Shift,tape_lift,tape_lift]
  exact h.edited hs

theorem Branch.regular (h : Branch k z t n) (hs : |s| ≤ radius k z) :
    B (vals k (moved k z t n s)) t n ≠ 0 := (h.edited hs).ne h.toRetained

end StandardMapModerateThreshold.Steer

/-!
## Preservation of the five-site return at an early stop
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (pw pw_one acc phases)

variable {L k s t r : ℝ} {b w : ℕ → ℝ} {i j p n m : ℕ} {wide : Bool}
variable {U V : Torus}

open Motion (Plane)

variable {z : Plane}

theorem last_width (h : Base L) (hw : Pace w) (hi : 29 ≤ i) :
    width L w i ≤ (exp L ^ 11)⁻¹ := by
  have ht : 22.68 ≤ acc w (29+1) := (by norm_num : (22.68:ℝ) ≤ 0.756*((29+1:ℕ):ℝ)).trans
    (hw.head (by decide))
  have hx : pw L (-12) = (exp L ^ 12)⁻¹ := by
    rw [Motion.pw_neg,← pw_one L,← Motion.pw_nat]
    norm_num
  apply (h.decreasing hw hi).trans
  have hd : width L w 29 ≤ 1.017 * (pw L (-12)+pw L (-12)+pw L (-12)) := by
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (h.mono ?_)
      (h.mono ((min_le_right _ _).trans ?_))) (h.mono ?_)) (by norm_num)
    · change -0.73 * acc w (29+1) ≤ -12; linarith only [ht]
    · linarith only [ht]
    unfold slow
    linarith only [ht,Nat.cast_nonneg (α:=ℝ) (29+1)]
  apply hd.trans
  rw [hx]
  field_simp
  linarith only [h.size]

theorem Branch.near_end (h : Branch k z t n) (hs : |s| ≤ 0.575) (hi : 29 ≤ i) (hn : i < n) :
    dist (phases k (moved k z t n s) i) (phases k z i) ≤ (M k ^ 11)⁻¹ := by
  rw [h.move hs hn,Real.dist_eq,add_sub_cancel_left]
  apply (h.displ_bound (phases k z) hs i).trans
  change _ ≤ (growthBase k ^ 11)⁻¹
  rw [h.base_eq]
  exact (mul_le_of_le_one_right (width_pos _ _ _).le
    (by linarith only [hs] : 1.14*|s| ≤ 1)).trans (last_width h.toBase h.toPace hi)

theorem Branch.close_tail (h : Branch k z t n) (hs : |s| ≤ 0.575) {j : ℤ} (hj : j.natAbs ≤ 4) :
    dist (liftIter k (j+n) (moved k z t n s)) (liftIter k (j+n) z) ≤ (M k ^ 6)⁻¹ := by
  have hn := h.long
  rw [show j+(n:ℤ) = j+1+((n-1:ℕ):ℤ) by omega,liftIter_add,liftIter_add _ _ _ z]
  apply (liftIter_lipschitz k h.kick _ _ _).trans
  have hm := growthBase_ge_four k h.kick
  calc
    _ ≤ M k ^ 5 * (M k ^ 11)⁻¹ := by
      refine mul_le_mul (pow_le_pow_right₀ (by linarith only [hm] : 1 ≤ growthBase k)
        (by omega)) ?_ dist_nonneg (by change 0 ≤ growthBase k ^ 5; positivity)
      rw [liftIter_nat,liftIter_nat,Prod.dist_eq]
      apply max_le
      · exact h.near_end hs (i:=n-1) (by omega) (by omega)
      have he := h.near_end hs (i:=n-2) (by omega) (by omega)
      unfold phases at he
      rw [show n-2+1=n-1 by omega] at he
      exact he
    _ = _ := by
      change growthBase k ^ 5 * (growthBase k ^ 11)⁻¹ = (growthBase k ^ 6)⁻¹
      field_simp

theorem Branch.five (h : Branch k z t n) (hs : |s| ≤ 0.575)
    (hc : torusIter k n (liftProjection z) ∈ chi k) :
    torusIter k n (liftProjection (moved k z t n s)) ∈ R5 k := by
  obtain ⟨u,hu⟩ := hc
  refine ⟨u,hu.1,fun i hi hi' => hu.2.1 i (by omega) (by omega),?_⟩
  intro j hj hj'
  have ha : j.natAbs ≤ 4 := by omega
  have hb := hu.2.2 j (by omega) (by omega)
  simp only [ite_eq_left (show j.natAbs ≤ 5 by omega)] at hb
  have hm : 1554 ≤ M k := h.size.trans_eq h.base_eq.symm
  have hh : 0 < M k := by linarith only [hm]
  let U := torusIter k n (liftProjection z)
  let V := torusIter k n (liftProjection (moved k z t n s))
  have he : |v k V j - v k U j| ≤ 6.284 * M k * (M k ^ 6)⁻¹ := by
    unfold U V
    rw [v_shift,v_shift,v,v,q,q,← liftProjection_iter,← liftProjection_iter]
    let a := liftIter k (j+n) (moved k z t n s)
    let b := liftIter k (j+n) z
    change |potential k a.1 - potential k b.1| ≤ _
    have ht := Motion.step_bound h.kick b.1 (a.1-b.1)
    rw [add_sub_cancel] at ht
    apply ht.trans
    rw [← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left ((show dist a.1 b.1 ≤ dist a b by rw [Prod.dist_eq]; exact le_max_left _ _).trans (h.close_tail hs ha))
      (show 0 ≤ 6.284 * M k by positivity)
  have hr : residual k V u j = residual k U u j + (v k V j - v k U j)*u j := by
    rw [residual,residual,sub_mul]; abel
  change |residual k V u j| ≤ (M k ^ 4)⁻¹
  rw [hr]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  apply (add_le_add hb ((mul_le_of_le_one_right (abs_nonneg _)
    (hu.2.1 j (by omega) (by omega))).trans he)).trans
  have hi : (M k ^ 11)⁻¹ ≤ (M k ^ 5)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith only [hm]) (by decide))
  apply (add_le_add_left hi _).trans
  field_simp
  linarith only [hm]

def goal (k : ℝ) (p : Request) :=
  if p.a = 0 then Survey.marginal k p.wide p.m else torusIter k p.a ⁻¹' R5 k

variable {p : Params}

theorem move_stop (hk : 1550 ≤ K k) (h : liftProjection z ∈ piece k p n)
    (hs : |s| ≤ radius k z) :
    Stop k p.wide p.a p.r (liftProjection (moved k z p.t n s)) n :=
  Stop.stable h.2 ((branch hk h).shifted hs) h.1.1.2 p.bet (piece_spec h).1

theorem move_goal (hk : 1550 ≤ K k) (h : liftProjection z ∈ piece k p n)
    (hs : |s| ≤ radius k z) :
    liftProjection (moved k z p.t n s) ∈ goal k p.toRequest := by
  have ht := move_stop hk h hs
  unfold goal
  unfold Stop at ht
  split_ifs at * with ha
  · exact ht.marginal p.bet (piece_spec h).1
  have he : liftProjection z ∈ input k p.wide p.m p.a := h.1.1.1
  rw [input,Set.mem_ofPred_eq,ite_eq_right ha] at he
  rw [Set.mem_preimage,← ht]
  exact (branch hk h).five (hs.trans (radius_le _ _)) (by rw [ht]; exact he.2)

end StandardMapModerateThreshold.Steer

/-!
## Inversion of the physical shift on a stopped branch
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (base vals)

variable {k s t x : ℝ} {b : ℕ → ℝ} {i p n : ℕ}

open Motion (rem Plane)

variable {z : Plane}

open Filter
open scoped Topology
variable {u y : ℝ} {α : Type*} [TopologicalSpace α] {D : Set α} {Z : α → Plane} {S : α → ℝ}

theorem radius_cont (k : ℝ) : Continuous (radius k) := by
  have he := Motion.spanSize_cont (Motion.vals_cont k) (base k) 1
  have hp : Continuous (fun z => pivot (base k) (vals k z)) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.min he).neg))
  exact continuous_const.min (continuous_const.div (continuous_const.mul (hp.pow 2))
    (fun z => (mul_pos (exp_pos _) (pow_pos (pivot_pos _ _) _)).ne'))

def tube (k : ℝ) (z : Plane) : Set ℝ := Set.Icc (-radius k z) (radius k z)

theorem in_tube : s ∈ tube k z ↔ |s| ≤ radius k z := abs_le.symm

theorem tube_le : -radius k z ≤ radius k z := neg_le_self (radius_pos _ _).le

def reach (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) :=
  Set.Icc (along k z t n (-radius k z)) (along k z t n (radius k z))

def undo (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) :=
  Function.invFunOn (along k z t n) (tube k z)

def turn (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (x : ℝ) :=
  ξ k z t n (undo k z t n x) 0

theorem ξ_cont (hk : 0 ≤ k) (hz : Continuous Z) (hs : Continuous S)
    (hh : ∀ a ∈ D, Branch k (Z a) t n) (hr : ∀ a ∈ D, |S a| ≤ 0.575) :
    ContinuousOn (fun a => ξ k (Z a) t n (S a) 0) D :=
  displ_cont (fun i => (Motion.vals_cont k i).comp hz)
    (fun i => (weights_cont hk n i).comp (continuous_liftProjection.comp hz))
    (fun i => (Motion.lift_cont k (i+1)).comp hz) hs hh hr 0

theorem along_eq (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (s : ℝ) :
    along k z t n s = s + rem k z.1 (ξ k z t n s 0) := rfl

theorem along_cont (hk : 0 ≤ k) (hz : Continuous Z) (hs : Continuous S)
    (hh : ∀ a ∈ D, Branch k (Z a) t n) (hr : ∀ a ∈ D, |S a| ≤ 0.575) :
    ContinuousOn (fun a => along k (Z a) t n (S a)) D := by
  have hd := ξ_cont hk hz hs hh hr
  have hp : Continuous (phi k) := continuous_iff_continuousAt.mpr fun a =>
    (hasDerivAt_phi k a).continuousAt
  have hv := ((Motion.vals_cont k 0).comp hz).continuousOn (s:=D)
  have hx := hz.fst.continuousOn (s:=D)
  exact hs.continuousOn.add (((hp.comp_continuousOn (hx.add hd)).sub
    (hp.comp_continuousOn hx)).sub (hv.mul hd))

theorem Branch.dist (h : Branch k z t n) (hs : |s| ≤ radius k z) (hu : |u| ≤ radius k z) :
    |s-u| ≤ 125 * |along k z t n s - along k z t n u| := by
  have he : |along k z t n s - along k z t n u - (s-u)| ≤ 0.992*|s-u| :=
    h.change _ hs hu
  generalize along k z t n s - along k z t n u = a at *
  linarith only [he,abs_sub_abs_le_abs_sub (s-u) a,abs_sub_comm a (s-u)]

theorem Branch.strict (h : Branch k z t n) : StrictMonoOn (along k z t n) (tube k z) := by
  intro s hs u hu hl
  have he : |along k z t n s - along k z t n u - (s-u)| ≤ 0.992*|s-u| :=
    h.change _ (in_tube.mp hs) (in_tube.mp hu)
  rw [abs_of_neg (sub_neg.mpr hl)] at he
  linarith only [(abs_le.mp he).2,hl]

theorem Branch.range_eq (h : Branch k z t n) : along k z t n '' tube k z = reach k z t n := by
  refine Set.Subset.antisymm ?_ (intermediate_value_Icc tube_le (along_cont h.kick
    continuous_const continuous_id (fun _ _ => h) (fun _ hs => (in_tube.mp hs).trans (radius_le _ _))))
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨h.strict.monotoneOn (Set.left_mem_Icc.mpr tube_le) hs hs.1,
    h.strict.monotoneOn hs (Set.right_mem_Icc.mpr tube_le) hs.2⟩

theorem Branch.inverse (h : Branch k z t n) (hx : x ∈ reach k z t n) :
    |undo k z t n x| ≤ radius k z ∧ along k z t n (undo k z t n x) = x := by
  rw [← h.range_eq] at hx
  exact ⟨in_tube.mp (Function.invFunOn_mem hx),Function.invFunOn_eq hx⟩

theorem Branch.enter (h : Branch k z t n) (hs : |s| ≤ radius k z) :
    along k z t n s ∈ reach k z t n :=
  h.range_eq ▸ Set.mem_image_of_mem _ (in_tube.mpr hs)

theorem Branch.back (h : Branch k z t n) (hs : |s| ≤ radius k z) :
    undo k z t n (along k z t n s) = s :=
  h.strict.injOn.leftInvOn_invFunOn (in_tube.mpr hs)

theorem undo_cont (hk : 0 ≤ k) (hz : Continuous Z) (hx : Continuous S)
    (hh : ∀ a ∈ D, Branch k (Z a) t n) (hr : ∀ a ∈ D, S a ∈ reach k (Z a) t n) :
    ContinuousOn (fun a => undo k (Z a) t n (S a)) D := by
  intro a ha
  let u := undo k (Z a) t n (S a)
  obtain ⟨hu,he⟩ := (hh a ha).inverse (hr a ha)
  let v (b : α) := u / radius k (Z a) * radius k (Z b)
  have hv : Continuous v := continuous_const.mul ((radius_cont k).comp hz)
  have hu' : |u / radius k (Z a)| ≤ 1 := by
    rw [abs_div,abs_of_pos (radius_pos k (Z a)),div_le_iff₀ (radius_pos _ _),one_mul]
    exact hu
  have hbox (b : α) : |v b| ≤ radius k (Z b) := by
    unfold v
    rw [abs_mul,abs_of_pos (radius_pos k (Z b))]
    exact mul_le_of_le_one_left (radius_pos _ _).le hu'
  have heq : v a = u := div_mul_cancel₀ _ (radius_pos _ _).ne'
  have hf := along_cont hk hz hv hh (fun b _ => (hbox b).trans (radius_le _ _))
  have hl : Tendsto (fun b => 125 * |S b - along k (Z b) t n (v b)| + |v b - u|)
      (𝓝[D] a) (𝓝 0) := by
    have hd := ((hx.continuousWithinAt (s:=D) (x:=a)).sub (hf a ha)).abs.const_mul 125
    have ht := hd.add ((hv.continuousWithinAt (s:=D) (x:=a)).sub
      (continuous_const (y:=u)).continuousWithinAt).abs
    unfold ContinuousWithinAt at ht
    simp only [Pi.sub_apply,Pi.add_apply,heq,u,he,sub_self,abs_zero,mul_zero,add_zero] at ht
    exact ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hl
  filter_upwards [self_mem_nhdsWithin] with b hb
  obtain ⟨hub,heb⟩ := (hh b hb).inverse (hr b hb)
  rw [Real.dist_eq]
  apply (abs_sub_le _ (v b) u).trans
  have ht := (hh b hb).dist hub (hbox b)
  rw [heb] at ht
  exact add_le_add_left ht _

theorem turn_cont (hk : 0 ≤ k) (hz : Continuous Z) (hx : Continuous S)
    (hh : ∀ a ∈ D, Branch k (Z a) t n) (hr : ∀ a ∈ D, S a ∈ reach k (Z a) t n) :
    ContinuousOn (fun a => turn k (Z a) t n (S a)) D := by
  let E : Set (Plane × ℝ) := {p | Branch k p.1 t n ∧ |p.2| ≤ 0.575}
  have hc := ξ_cont hk continuous_fst continuous_snd (D:=E) (t:=t) (n:=n)
    (fun _ he => he.1) (fun _ he => he.2)
  let f : α → Plane × ℝ := fun a => (Z a,undo k (Z a) t n (S a))
  have hf : ContinuousOn f D := hz.continuousOn.prodMk (undo_cont hk hz hx hh hr)
  have he : Set.MapsTo f D E := fun a ha => ⟨hh a ha,(((hh a ha).inverse (hr a ha)).1).trans (radius_le _ _)⟩
  have hg := hc.comp hf he
  exact hg

theorem Branch.start (h : Branch k z t n) : along k z t n 0 = 0 := h.shift_zero _

theorem Branch.reset (h : Branch k z t n) : turn k z t n 0 = 0 := by
  have he := h.back (s:=0) (by rw [abs_zero]; exact (radius_pos _ _).le)
  rw [h.start] at he
  rw [turn,he,ξ,h.displ_zero]

theorem Branch.along_estimate (h : Branch k z t n) (hs : |s| ≤ 0.575) :
    |along k z t n s-s| ≤ 3.142 * (exp (base k) * pivot (base k) (vals k z)^2) * (1.000102^2 * s^2) := by
  rw [along_eq,add_sub_cancel_left]
  apply (Motion.rem_bound h.kick _ _).trans
  rw [h.base_eq]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (h.init hs) 2)
    (by positivity : 0 ≤ 3.142 * exp (base k))).trans
  rw [mul_pow,mul_pow,sq_abs]
  exact le_of_eq (by ring)

theorem Branch.along_bound (h : Branch k z t n) (hs : |s| ≤ 0.575) :
    |along k z t n s-s| ≤ 1.471*s^2 := by
  linarith only [h.along_estimate hs,mul_le_mul_of_nonneg_right h.pivot_mass (sq_nonneg s),sq_nonneg s]

theorem Branch.central (h : Branch k z t n) (hx : |x| ≤ 0.019) :
    x ∈ reach k z t n ∧ |turn k z t n x| ≤ 0.0179*|x| := by
  have hl := h.along_bound (s:=-0.02) (by norm_num)
  have hu := h.along_bound (s:=0.02) (by norm_num)
  have hm : x ∈ Set.Icc (along k z t n (-0.02)) (along k z t n 0.02) := by
    obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
    exact ⟨by linarith only [(abs_le.mp hl).2,hx₁],by linarith only [(abs_le.mp hu).1,hx₂]⟩
  obtain ⟨s,hs,rfl⟩ := intermediate_value_Icc (by norm_num) (along_cont h.kick
    continuous_const continuous_id (fun _ _ => h) (fun a ha =>
      (abs_le.mpr ha).trans (by norm_num))) hm
  have hb : |s| ≤ (0.02:ℝ) := abs_le.mpr hs
  have hd : |s| ≤ 0.575 := by linarith only [hb]
  have hd' : |s| ≤ radius k z := hb.trans ((by norm_num : (0.02:ℝ) ≤ 0.337).trans h.reach_ge)
  refine ⟨h.enter hd',?_⟩
  simp only [id_eq,turn,h.back hd']
  apply (h.init hd).trans
  apply (mul_le_mul_of_nonneg_right h.pivot_small (by positivity : 0 ≤ 1.000102 * |s|)).trans
  have he := h.along_bound hd
  rw [abs_sub_comm] at he
  have hw := mul_le_mul_of_nonneg_right hb (abs_nonneg s)
  rw [← sq,sq_abs] at hw
  linarith only [hw,(abs_sub_abs_le_abs_sub s _).trans he,abs_nonneg s]

end StandardMapModerateThreshold.Steer
