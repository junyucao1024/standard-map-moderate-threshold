module

public import StandardMapModerateThreshold.Finish.Funds
public import StandardMapModerateThreshold.Spill.Events

/-!
# The logarithmic charge of a terminal window
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Finish

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y s a w : ℝ}

open Finset Meter
open Prism (Pass depth Along)
open Relay (unit_pos unit_one)

variable {p w : Point} {n i j : ℕ} {hk : 1550 ≤ K k}
local notation "μ₀" => OAI.StandardMapEntropy.area

def cost (s : ℝ) :=
  max 0 ((s-0.68)/(0.85*Trail.tilt₁*128))

def raw (k : ℝ) (i : ℕ) (p : Point) :=
  ∑ a ∈ range 128, point k (depth k p (i+a)+0.00001)

def extra (k : ℝ) (i : ℕ) :=
  {p | Pass k p (i+128)}.indicator (fun p => cost (raw k i p))

theorem mono (hk : 1550 ≤ K k) (hx : 0 < x) (hy : x ≤ y) : point k y ≤ point k x := by
  have ht := Sharp.log_lower hk
  apply min_le_min le_rfl
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right
    (div_le_div_of_nonneg_right
      (log_le_log (zero_lt_one.trans_le (le_max_left _ _))
        (max_le_max le_rfl (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1554) hx hy)))
      (by linarith only [ht])) _) (by norm_num [Trail.tilt₁])

theorem depth_nn (hk : 1550 ≤ K k) (p : Point) (i : ℕ) : 0 ≤ depth k p i :=
  div_nonneg (abs_nonneg _) (Relay.unit_pos hk).le

theorem cost_mono : Monotone cost := by
  intro x y h
  exact max_le_max le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right h _)
    (by norm_num [Trail.tilt₁]))

theorem paid (hk : 1550 ≤ K k) (i : ℕ) : Pay (extra k i) := by
  refine Pay.ind ?_ (Spill.measurable_pass _ _)
  refine ⟨?_,fun _ => le_max_left _ _,cost (128*0.6),le_max_left _ _,?_⟩
  · have hc (a : ℕ) : Continuous (fun p => point k (depth k p (i+a)+0.00001)) := by
      have he := Spill.depth_cont k (i+a)
      have hn (p : Point) : depth k p (i+a)+0.00001 ≠ 0 :=
        (add_pos_of_nonneg_of_pos (depth_nn hk _ _) (by norm_num)).ne'
      unfold point
      apply continuous_const.min
      apply continuous_const.mul
      apply Continuous.sub _ continuous_const
      apply Continuous.div_const
      apply Continuous.log _ (fun p => (zero_lt_one.trans_le (le_max_left _ _)).ne')
      exact continuous_const.max (continuous_const.div (he.add continuous_const) hn)
    have ht : Continuous (raw k i) := continuous_finsetSum _ (fun a _ => hc a)
    exact (show Continuous (fun p => cost (raw k i p)) by unfold cost; fun_prop).measurable
  intro p
  apply cost_mono
  unfold raw
  refine (sum_le_sum (fun a (_ : a ∈ range 128) => min_le_left (0.6:ℝ)
    (Trail.tilt₁*(log (max 1 (1554/(depth k p (i+a)+0.00001)))/log (M k)-0.13)))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]; norm_num

theorem shift (k : ℝ) (p : Point) (i : ℕ) :
    depth k p (i+1) = depth k (advancePoint k p) i := by
  rw [Spill.depth_eq,Spill.depth_eq,advance_proj,Flow.level,
    Flow.level,v_shift,Nat.cast_succ]

theorem offset (k : ℝ) (i j : ℕ) (p : Point) :
    depth k p (i+j) = depth k ((advancePoint k)^[i] p) j := by
  induction i generalizing p with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply,← ih,show i+1+j=i+j+1 by omega,shift]

theorem total_sum (hk : 1550 ≤ K k) (n : ℕ) (p : Point) :
    (game hk).total k n p = ∑ i ∈ range n, point k (depth k p i) := by
  induction n generalizing p with
  | zero => simp [Program.total]
  | succ n ih =>
    simp only [Program.total,ih,sum_range_succ']
    rw [add_comm]
    simp only [shift]
    rfl

theorem raw_le (hk : 1550 ≤ K k) (hi : 8 ≤ i) (hp : Pass k p (i+128))
    (hw : Along k p w (i+128)) :
    raw k i p ≤ (game hk).total k 128 ((advancePoint k)^[i] w) := by
  rw [total_sum]
  unfold raw
  apply sum_le_sum
  intro a ha
  have hl := mem_range.mp ha
  have hj : i+a < i+128 := by omega
  have hv : |depth k w (i+a) - depth k p (i+a)| ≤ 0.00001 := by
    rw [depth,depth,← sub_div,abs_div,abs_of_pos (Relay.unit_pos hk)]
    exact (div_le_self (abs_nonneg _) (Relay.unit_one hk)).trans
      ((abs_abs_sub_abs_le_abs_sub _ _).trans
      ((hw.1.change hk hj).trans
        (by linarith only [Prism.tol_tail (by omega : 8 ≤ i+a)])))
  rw [← offset]
  apply mono hk
  · linarith only [(abs_le.mp hv).1,hp.safe (i+a) hj]
  linarith only [(abs_le.mp hv).2]

end StandardMapModerateThreshold.Finish

/-!
## Projection and mean of the terminal charge
-/

namespace StandardMapModerateThreshold.Finish

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y s t w : ℝ} {F : Point → ℝ}

open Finset Meter
open Signal (Live)
open Prism (Transfer Pass)

variable {p w : Point} {i : ℕ} {hk : 1550 ≤ K k} {hu : K k ≤ 10000}
local notation "μ₀" => OAI.StandardMapEntropy.area

theorem tangent (x : ℝ) : x - 0.68 ≤ 0.209*(0.9*exp x) := by
  have hl : 5.33 ≤ exp 1.68 := by
    rw [show (1.68:ℝ)=1+↑(4:ℕ)*0.17 by norm_num,exp_add,exp_natCast_mul]
    exact le_trans (by norm_num) (mul_le_mul exp_one_gt_d9.le
      (pow_le_pow_left₀ (by norm_num) (quadratic_le_exp_of_nonneg
        (by norm_num : (0:ℝ) ≤ 0.17)) 4) (by norm_num) (exp_pos _).le)
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (x-1.68)) (exp_pos 1.68).le
  rw [← exp_add,add_sub_cancel] at he
  rcases le_total x 0.68 with h|h
  · exact (sub_nonpos.mpr h).trans (by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h),(exp_pos x)]

theorem charge (ht : t ≤ x) (hf : 0 ≤ s) (he : 0.9 * exp (x-1.74 * s) ≤ y) :
    cost t ≤ 0.00524*y + 0.04354*s := by
  have hy : 0 ≤ y := (by positivity : 0 ≤ 0.9 * exp (x-1.74 * s)).trans he
  apply max_le (by positivity)
  rw [Trail.tilt₁,div_le_iff₀ (by norm_num)]
  linarith only [ht,hf,hy,he,tangent (x-1.74*s)]

def out (hk : 1550 ≤ K k) (p : Point) :=
  0.00524 * (game hk).entry k 128 p + 0.04354 * (game hk).fees k 128 p

theorem out_live (hk : 1550 ≤ K k) (hu : K k ≤ 10000) : Live (out hk) :=
  ((Live.const (by norm_num : (0:ℝ) ≤ 0.00524)).mul
    ((game hk).live (rule hk hu) 128)).add
      ((Live.const (by norm_num : (0:ℝ) ≤ 0.04354)).mul (restarts_mean hk hu 128).1)

theorem out_mean (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    avg₀ (out hk) ≤ 0.00784 := by
  have hi := ((game hk).live (rule hk hu) 128).toPay.int (μ:=μ₀) lift_meas.aemeasurable
  obtain ⟨hr,hs⟩ := restarts_mean hk hu 128
  have hj := hr.toPay.int (μ:=μ₀) lift_meas.aemeasurable
  have hh := start hk hu 128
  unfold avg₀ at *
  unfold out
  rw [integral_add (Integrable.const_mul hi _) (Integrable.const_mul hj _),
    integral_const_mul,integral_const_mul]
  linarith only [hh,hs]

theorem delay (k : ℝ) (i : ℕ) (hf : Live F) :
    Live (F ∘ (advancePoint k)^[i]) ∧ avg₀ (F ∘ (advancePoint k)^[i]) = avg₀ F := by
  induction i with
  | zero => exact ⟨hf,rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ,← Function.comp_assoc]
    exact ⟨later_live k ih.1,(avg_later k ih.1.period).trans ih.2⟩

theorem transfer (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (hi : 8 ≤ i) :
    Transfer k (i+128) (extra k i) (out hk ∘ (advancePoint k)^[i]) := by
  have hl := (delay k i (out_live hk hu)).1
  have ok (p : Point) (hp : 0 < extra k i p) : Pass k p (i+128) := by
    by_contra h; rw [extra,indicator_of_notMem h] at hp; exact lt_irrefl _ hp
  refine ⟨paid hk i,hl.toPay,hl.period,ok,?_⟩
  intro p w hp h
  rw [extra,indicator_of_mem (ok p hp)]
  exact charge (raw_le hk hi (ok p hp) h) ((restarts_mean hk hu 128).1.nn _)
    ((game hk).moment (rule hk hu) 128 _)

theorem trace (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (hi : 8 ≤ i) :
    Zoom.Trace 0.2 (extra k i) (1.05*0.00784) (1.054*0.00784) := by
  apply (transfer hk hu hi).trace hk
  exact (delay k i (out_live hk hu)).2.le.trans (out_mean hk hu)

end StandardMapModerateThreshold.Finish
