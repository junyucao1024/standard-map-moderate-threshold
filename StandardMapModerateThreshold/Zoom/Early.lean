module

public import StandardMapModerateThreshold.Zoom.Premium
public import StandardMapModerateThreshold.Decay.Cell

/-!
# The early contribution on both orientations of a cell
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Zoom

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Decay
open scoped Topology ENNReal

variable {k x y t a b r : ℝ} {i j n : ℕ} {hk : 10000 ≤ K k}

open Flow

theorem pay_sum {F : ℕ → ℝ → ℝ} (h : ∀ i, Pay (F i)) (s : Finset ℕ) :
    Pay (fun y => ∑ i ∈ s, F i y) := by
  induction s using Finset.induction_on with
  | empty => simpa using pay_const (X := ℝ) (C := 0) le_rfl
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

def group (A r : ℕ) := (Finset.range A).filter (fun i => i%26 = r)

theorem grouped (A r : ℕ) : Zoom.sparse (group A r) := by
  intro i hi j hj hij
  have he := (Finset.mem_filter.mp hi).2
  have he' := (Finset.mem_filter.mp hj).2
  omega

theorem earnings_sum (hk : 10000 ≤ K k) (x y : ℝ) {A n : ℕ} (hn : n ≤ A) :
    ∑ r ∈ Finset.range 26, earnings hk x (group A r) n y =
      ∑ i ∈ Finset.range n, early hk (left (slice x y)) i - 0.029*n := by
  have hh := Finset.sum_fiberwise_of_maps_to (s := Finset.range A) (t := Finset.range 26)
    (g := fun i => i%26) (fun i _ => Finset.mem_range.mpr (Nat.mod_lt i (by decide)))
    (fun i => if i < n then flag hk x i y-0.029 else 0)
  have ht : (Finset.range A).filter (fun i => i < n) = Finset.range n := by
    ext i
    simp only [Finset.mem_range,Finset.mem_filter]
    omega
  unfold earnings group
  rw [hh,← Finset.sum_filter,ht,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,mul_comm (n:ℝ)]
  rfl

theorem early_bound (hk : 10000 ≤ K k) (x : ℝ) (hab : firstSize (base k) ≤ b-a)
    (A : ℕ) :
    ∃ W, Pay W ∧ (∀ t, Counts hk (left (slice x t)) A (W t)) ∧
      (∫ t in Ico a b, W t) ≤ 315*(b-a) := by
  choose F hp hc hi using fun r => premium hk x hab (grouped A r)
  refine ⟨_,pay_sum hp (Finset.range 26),fun y n hn => ?_,?_⟩
  · rw [← sub_le_iff_le_add',← earnings_sum hk _ _ hn]
    exact Finset.sum_le_sum (fun r _ => hc r n y)
  rw [integral_finsetSum _ (fun r _ => (hp r).int_on measure_Ico_lt_top.ne)]
  apply (Finset.sum_le_sum (s := Finset.range 26) (fun r _ => hi r)).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  norm_num
  linarith only [hab,show 0 < firstSize (base k) from pw_pos _ _]

theorem early_payment (hk : 10000 ≤ K k) : Early hk := by
  intro x a b hab A
  obtain ⟨W,hw,hc,hi⟩ := early_bound hk x hab A
  exact ⟨W,hw,fun t _ => hc t,hi.trans (by
    linarith only [hab,show 0 < firstSize (base k) from pw_pos _ _])⟩

end StandardMapModerateThreshold.Zoom
