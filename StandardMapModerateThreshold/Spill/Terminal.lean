module

public import StandardMapModerateThreshold.Spill.Trace
public import StandardMapModerateThreshold.Later.Tail

/-!
# Detection of the first defective entry or pair
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Spill

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open Motion hiding slope tol target
open scoped Topology ENNReal

variable {k : ℝ} {i j n : ℕ} {hk : 1550 ≤ K k}
variable {p : Plane}

open Prism

local notation "μ₀" => OAI.StandardMapEntropy.area
def scan (k : ℝ) (n : ℕ) (p : Point) := ∑ i ∈ Finset.range n, event k i p

theorem scan_trace (hk : 1550 ≤ K k) (n : ℕ) :
    Zoom.Trace 0.2 (scan k n) (n*(1.05*0.00001353)) (n*(1.054*0.00001353)) := by
  induction n with
  | zero => simpa [show scan k 0 = fun _ => 0 by ext; simp [scan]] using Zoom.trace_zero 0.2
  | succ n ih =>
    simp only [show scan k (n+1) = fun p => scan k n p + event k n p by ext; simp [scan,Finset.sum_range_succ],Nat.cast_succ,add_mul,one_mul]
    exact Later.add ih (event_trace hk n)

def start (k : ℝ) (p : Point) := ∀ i < 9, cutoff i < depth k p i

def Clear (k : ℝ) (p : Point) (n : ℕ) := ∀ i < n, ¬ fault (depth k p i) (depth k p (i+1))

theorem Clear.safe (h : Clear k p n) (hi : i < n) : 0.0085 < depth k p i :=
  lt_of_not_ge fun he => h i hi (.inl he)

theorem Clear.pair (h : Clear k p n) (hi : i+1 < n) :
    5.42 < depth k p i * depth k p (i+1) :=
  lt_of_not_ge fun he => h i (by omega) (.inr ⟨h.safe (by omega : i < n),h.safe hi,he⟩)

theorem Clear.pass (h : Clear k p n) (hs : start k p) (hi : 8 ≤ i) (hn : i ≤ n) :
    Pass k p i := by
  refine ⟨hi,fun j hj _ => hs j hj,?_,?_⟩
  · intro j hj; linarith only [h.safe (hj.trans_le hn)]
  intro j hj
  linarith only [h.pair (hj.trans_le hn)]

theorem clear_of_lt (hk : 1550 ≤ K k) (hs : start k p) (ht : scan k n p < 1) : Clear k p n := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro he
    have hl : 8 ≤ i := by
      by_contra! h
      have hh (j : ℕ) (hj : j < 9) : 5.79 < depth k p j := by
        refine lt_of_le_of_lt ?_ (hs j hj)
        unfold cutoff; split_ifs <;> norm_num
      have hb := hh i (by omega)
      rcases he with hx|⟨_,_,hf⟩
      · linarith only [hx,hb]
      linarith only [hf,mul_le_mul hb.le (hh (i+1) (by omega)).le (by norm_num)
        (by linarith only [hb])]
    have hc : Clear k p i := fun j hj => ih j hj (hj.trans hi)
    have hp := hc.pass hs hl le_rfl
    have hb : event k i p ≤ scan k n p :=
      Finset.single_le_sum (f := fun j => event k j p)
        (fun j _ => (event_trace hk j).pay.nn p) (Finset.mem_range.mpr hi)
    rw [event,indicator_of_mem (show Pass k p i ∧ _ from ⟨hp,he⟩)] at hb
    exact ht.not_ge hb

end StandardMapModerateThreshold.Spill

/-!
## Testing the product at the boundary of the final window
-/

namespace StandardMapModerateThreshold.Spill

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open Motion hiding slope tol target
open scoped Topology ENNReal

variable {k x y z u a b : ℝ} {i n m : ℕ} {hk : 1550 ≤ K k}
variable {p w : Plane}

open Prism
open Later (below paid_below one_of_le)
local notation "μ₀" => OAI.StandardMapEntropy.area

def rectangle (k : ℝ) (n : ℕ) (a b : ℝ) :=
  {p | Pass k p n ∧ depth k p n ≤ a ∧ depth k p (n+1) ≤ b}.indicator
    (fun _ => (1:ℝ))

def areaCost (a b : ℝ) := (0.000415*a)*(0.000415*(b+0.00001))

theorem rectangle_trace (hk : 1550 ≤ K k) (n : ℕ) (ha : a ∈ Icc (0:ℝ) 210)
    (hb : b ∈ Icc (0:ℝ) 209) :
    Zoom.Trace 0.2 (rectangle k n a b) (1.05*areaCost a b) (1.054*areaCost a b) := by
  let f := fun p => below a (depth k p n) * below (b+0.00001) (depth k p (n+1))
  have ht : Transfer k n (rectangle k n a b) f := by
    have he (m : ℕ) (u : ℝ) : MeasurableSet {p | depth k p m ≤ u} :=
      measurableSet_le (depth_cont _ m).measurable measurable_const
    refine ⟨(pay_const zero_le_one).ind ((measurable_pass _ _).inter ((he _ _).inter (he _ _))),
      ((paid_below _).comp (depth_cont k n).measurable).mul
        ((paid_below _).comp (depth_cont k (n+1)).measurable),?_,?_,?_⟩
    · intro x y c d; simp only [f,depth_add]
    · intro p h
      by_contra hp
      rw [rectangle,indicator_of_notMem (show ¬ (Pass k p n ∧ depth k p n ≤ a ∧ depth k p (n+1) ≤ b) from fun he => hp he.1)] at h
      exact lt_irrefl _ h
    intro p w h hw
    by_cases hp : Pass k p n ∧ depth k p n ≤ a ∧ depth k p (n+1) ≤ b
    · have hu := abs_le.mp (nearby hk hp.1 hw)
      have hv : depth k w (n+1) ≤ b+0.00001 := by linarith only [hu.2,hp.2.2]
      rw [rectangle,indicator_of_mem hp]
      simp only [f,keep hw,one_of_le hp.2.1,one_of_le hv,one_mul,le_refl]
    rw [rectangle,indicator_of_notMem (show ¬ (Pass k p n ∧ depth k p n ≤ a ∧ depth k p (n+1) ≤ b) from hp)]
    exact mul_nonneg ((paid_below _).nn _) ((paid_below _).nn _)
  apply ht.trace hk
  rw [show ∫ z, f (lift z) ∂μ₀ = _ from adjacent k n (paid_below a) (paid_below (b+0.00001))]
  apply mul_le_mul (avg_below hk ha.1 ha.2)
    (avg_below hk (by linarith only [hb.1]) (by linarith only [hb.2])) _
    (mul_nonneg (by norm_num) ha.1)
  exact integral_nonneg fun _ => (paid_below _).nn _

theorem rectangle_full (h : Pass k p n) (ha : depth k p n ≤ a) (hb : depth k p (n+1) ≤ b) :
    rectangle k n a b p = 1 :=
  indicator_of_mem (show Pass k p n ∧ _ from ⟨h,ha,hb⟩) _

def finalCheck (k : ℝ) (n : ℕ) (p : Point) :=
  single k n (below 0.51) p + single k (n+1) (below 0.16) p +
    rectangle k n 7 60 p + rectangle k n 200 4.32 p

theorem final_trace (hk : 1550 ≤ K k) (n : ℕ) :
    Zoom.Trace 0.2 (finalCheck k n) (1.05*0.0005) (1.054*0.0005) := by
  have he (i : ℕ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 210) := single_trace hk i (paid_below a)
    (avg_below hk ha.1 ha.2)
  apply (Later.add (Later.add (Later.add
    (he n (a:=0.51) (by constructor <;> norm_num))
    (he (n+1) (a:=0.16) (by constructor <;> norm_num)))
    (rectangle_trace hk n (a:=7) (b:=60) (by constructor <;> norm_num) (by constructor <;> norm_num)))
    (rectangle_trace hk n (a:=200) (b:=4.32)
      (by constructor <;> norm_num) (by constructor <;> norm_num))).mono le_rfl <;> norm_num [areaCost]

private theorem terminal_product {x y : ℝ} (hx : 0.51 < x) (hy : 0.16 < y)
    (h₁ : ¬ (x ≤ 7 ∧ y ≤ 60)) (h₂ : ¬ (x ≤ 200 ∧ y ≤ 4.32)) :
    30.2 < x*y := by
  have hp : 0 ≤ x := by linarith only [hx]
  rcases le_or_gt x 7 with he|he
  · exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul hx.le (le_of_not_ge (fun h => h₁ ⟨he,h⟩)) (by norm_num) hp)
  rcases le_or_gt x 200 with ht|ht
  · exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul he.le (le_of_not_ge (fun h => h₂ ⟨ht,h⟩)) (by norm_num) hp)
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul ht.le hy.le (by norm_num) hp)

theorem final_ok (hk : 1550 ≤ K k) (h : Pass k p n) (h' : Pass k p (n+1))
    (ht : finalCheck k n p < 1) :
    0.51 < depth k p n ∧ 30.2 < depth k p n * depth k p (n+1) := by
  have h₁ := (single_trace hk n (paid_below 0.51) (avg_below hk (by norm_num) (by norm_num))).pay.nn p
  have h₂ := (single_trace hk (n+1) (paid_below 0.16) (avg_below hk (by norm_num) (by norm_num))).pay.nn p
  have h₃ := (rectangle_trace hk n (a:=7) (b:=60)
    (by constructor <;> norm_num) (by constructor <;> norm_num)).pay.nn p
  have h₄ := (rectangle_trace hk n (a:=200) (b:=4.32)
    (by constructor <;> norm_num) (by constructor <;> norm_num)).pay.nn p
  unfold finalCheck at ht
  have hx : 0.51 < depth k p n := lt_of_not_ge fun he => by
    have hv : single k n (below 0.51) p = 1 := by rw [single,indicator_of_mem h,one_of_le he]
    linarith only [ht,h₂,h₃,h₄,hv]
  refine ⟨hx, terminal_product hx (lt_of_not_ge fun he => ?_) (fun he => ?_) (fun he => ?_)⟩
  · have hv : single k (n+1) (below 0.16) p = 1 := by rw [single,indicator_of_mem h',one_of_le he]
    linarith only [ht,h₁,h₃,h₄,hv]
  · linarith only [ht,h₁,h₂,h₄,rectangle_full h he.1 he.2]
  linarith only [ht,h₁,h₂,h₃,rectangle_full h he.1 he.2]

end StandardMapModerateThreshold.Spill
