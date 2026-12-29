module

public import StandardMapModerateThreshold.Slope.Grid

/-!
# Weighted charges on the delayed grid
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Slope

open Real MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x H : ℝ} {d : ℤ → ℤ → ℝ} {g f : ℤ → ℝ}
variable {i j n : ℕ} {a t r : ℤ}

open Finset

structure EndPoint (t : Track) (H : ℝ) (n : ℕ) (e : ℕ → ℝ) (W : ℝ) where
  S : ℝ
  d : ℕ → ℝ
  height : H - 0.095 ≤ t.f n
  nonneg : 0 ≤ S
  pos : ∀ i < n, 0 ≤ d i
  total : ∑ i ∈ range n, d i ≤ S - H + 0.095
  early : ∀ i, 0 ≤ e i
  counted : ∑ i ∈ range (n-2340), t.quota i * e i ≤ 0.0251*((n-2340:ℕ):ℝ) + W

variable {t : Track} {H W : ℝ} {n : ℕ} {e f : ℕ → ℝ}

def pool (d : ℕ → ℝ) (j : ℕ) :=
  (∑ i ∈ range 128, d (j+2212+i))/128

theorem pool_pos {d : ℕ → ℝ} (hd : ∀ i < n, 0 ≤ d i) (h : j < n-2340) :
    0 ≤ pool d j := by
  apply div_nonneg _ (by norm_num)
  exact sum_nonneg fun i hi => hd _ (by have := mem_range.mp hi; omega)

theorem EndPoint.roll (a : EndPoint t H n e W) :
    ∑ j ∈ range (n-2340), pool a.d j ≤ a.S-H+0.095 := by
  unfold pool
  rw [← sum_div,sum_comm,div_le_iff₀ (by norm_num : (0:ℝ) < 128)]
  suffices hh : ∀ i ∈ range 128,
      ∑ j ∈ range (n-2340), a.d (j+2212+i) ≤ a.S-H+0.095 by
    apply (sum_le_sum hh).trans
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm,Nat.cast_ofNat]
  intro i hi
  let g (j : ℕ) := j+2212+i
  have ht : (range (n-2340)).image g ⊆ range n := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    simp only [Finset.mem_range,g] at hi hj ⊢
    omega
  have hh := sum_le_sum_of_subset_of_nonneg ht
    (f := a.d) fun i hi _ => a.pos i (mem_range.mp hi)
  rw [sum_image (by intro i _ j _; unfold g; omega : Set.InjOn g (Finset.range (n-2340)))] at hh
  exact hh.trans a.total

def EndPoint.pay (a : EndPoint t H n e W) (j : ℕ) :=
  e j + 10/17 * (if j < n-2340 then pool a.d j else 0)

theorem EndPoint.pay_nn (a : EndPoint t H n e W) (j : ℕ) : 0 ≤ a.pay j := by
  apply add_nonneg (a.early j)
  apply mul_nonneg (by norm_num)
  split
  · apply pool_pos a.pos; assumption
  exact le_rfl

theorem EndPoint.estimate (a : EndPoint t H n e W) :
    ∑ j ∈ range (n-2340), t.quota j * a.pay j ≤
      0.0251*((n-2340:ℕ):ℝ) + W + 10/17 * (a.S-H+0.095) := by
  have hb (j : ℕ) (hj : j ∈ range (n-2340)) :
      t.quota j*a.pay j ≤ t.quota j*e j + 10/17*pool a.d j := by
    rw [pay,ite_eq_left (mem_range.mp hj),mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left
      (mul_nonneg (by norm_num) (pool_pos a.pos (mem_range.mp hj))) (t.quota_le j))
  apply (sum_le_sum hb).trans
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add a.counted (mul_le_mul_of_nonneg_left a.roll (by norm_num))

def EndPoint.Pays (a : EndPoint t H n e W) (r : ℕ) (x : ℝ) :=
  ∃ j, t.Record 0.511 j ∧ t.near j r ∧ x ≤ e j + (10/17)*pool a.d j

theorem EndPoint.bill (a : EndPoint t H n e W) {r : ℕ} {x : ℝ}
    (hr : r ∈ grid H) (h : a.Pays r x) :
    ∃ j < n-2340, t.near j r ∧ x ≤ a.pay j := by
  obtain ⟨j,hj,hn,he⟩ := h
  have hh : j < n-2340 := by have := (Track.room a.height hr hj hn).2; omega
  exact ⟨j,hh,hn,by rw [pay,ite_eq_left hh]; exact he⟩

end StandardMapModerateThreshold.Slope
