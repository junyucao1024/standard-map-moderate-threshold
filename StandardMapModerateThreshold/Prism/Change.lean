module

public import StandardMapModerateThreshold.Prism.Pivots

/-!
# Accumulated relative distortion of all pivots
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Prism

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open Motion hiding slope
open scoped Topology ENNReal

variable {k s : ℝ} {i n : ℕ} {hk : 1550 ≤ K k}
variable {p w : Plane}

open Shadow (slope pivot slope_end)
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
    loss k p n c d i ≤ cap k p n i * |d i-c i| + 0.343 * loss k p n c d (i+1) := by
  have hh : |pivot d n i - pivot c n i| ≤
      |d i - c i| + cap k p n (i+1) * loss k p n c d (i+1) := by
    rw [pivot,pivot,sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add le_rfl (slope_change hc hd hi))
  have ht := mul_le_mul_of_nonneg_left hh (cap_bound k p n i).1
  rw [mul_add,← mul_assoc] at ht
  exact ht.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (h.pair i) (loss_nn _ _ _ _ _ _)))

theorem Pass.total_change (h : Pass k p n) (hk : 1550 ≤ K k) (hw : Along k p w n) :
    ∑ i ∈ range n, loss k p n (vals k p) (vals k w) i ≤ 0.161 * |w.2-p.2| := by
  let f (i) := loss k p n (vals k p) (vals k w) i
  have he : f n = 0 := by
    unfold f
    simp [loss,cap]
  have hn : 0 < n := by have := h.long; omega
  have hs : (∑ i ∈ range n, f (i+1)) + f 0 = ∑ i ∈ range n, f i := by
    rw [← sum_range_succ',sum_range_succ,he,add_zero]
  have hi (i) (hi : i ∈ range n) :
      f i ≤ cap k p n i*(9766*tol i)*|w.2-p.2| + 0.343*f (i+1) := by
    have hj : i < n := mem_range.mp hi
    apply (h.row_change (h.secure hk (near_refl k p n)) (h.secure hk hw.1) hj).trans
    apply add_le_add _ le_rfl
    rw [mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (cap_bound _ _ _ _).1
    exact (change hk _ _).trans (mul_le_mul_of_nonneg_left (h.tight hk hw hj) (by norm_num))
  have ht := sum_le_sum hi
  rw [sum_add_distrib,← sum_mul,← mul_sum] at ht
  have hz : 0 ∈ range n := mem_range.mpr hn
  have hu := sum_le_sum (s:=(range n).erase 0) (fun i hi' => hi i (mem_of_mem_erase hi'))
  rw [sum_erase_eq_sub hz,sum_add_distrib,← sum_mul,sum_erase_eq_sub hz,
    ← mul_sum,sum_erase_eq_sub hz,cap_zero h,show tol 0 = 0.00345 by rfl] at hu
  have h₁ : 0 ≤ f 1 := loss_nn _ _ _ _ _ _
  change (∑ i ∈ range n, f i) ≤ _
  linarith only [abs_nonneg (w.2-p.2),ht,hs,hu,h₁,mul_le_mul_of_nonneg_right h.total (abs_nonneg (w.2-p.2))]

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

theorem Pass.full_ratio (h : Pass k p n) (hk : 1550 ≤ K k) (hw : Along k p w n) :
    1 - 0.161*|w.2-p.2| ≤
      ∏ i ∈ range n, |pivot (vals k p) n i| / |pivot (vals k w) n i| := by
  apply (sub_le_sub_left (h.total_change hk hw) _).trans
  apply total_ratio (f := fun i => loss k p n (vals k p) (vals k w) i)
  intro i hi
  have hj : i < n := mem_range.mp hi
  have hd := h.secure hk hw.1
  refine ⟨loss_nn _ _ _ _ _ _,by positivity,?_⟩
  rw [le_div_iff₀ (hd.pos hj),sub_mul,one_mul]
  have hl := hd _ hj
  rw [div_le_iff₀ (cap_pos _ _ hj)] at hl
  unfold loss
  linarith only [abs_sub_abs_le_abs_sub (pivot (vals k w) n i) (pivot (vals k p) n i),
    mul_le_mul_of_nonneg_right hl (abs_nonneg (pivot (vals k w) n i - pivot (vals k p) n i))]

end StandardMapModerateThreshold.Prism
