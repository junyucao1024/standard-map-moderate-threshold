module

public import StandardMapModerateThreshold.Long.Window

/-!
# Centered windows shared by arrivals from either direction
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Long

open Real Finset OAI.StandardMapEntropy

variable {Λ : ℝ} {d : ℤ → ℤ → ℝ} {a b : ℤ} {R : ℕ}

def shared (d : ℤ → ℤ → ℝ) (R : ℕ) (i : ℤ) :=
  excess d (i-R+1) (i+R) / R

theorem shared_nn (p : Path Λ d) (R : ℕ) (i : ℤ) : 0 ≤ shared d R i := by
  rcases R with _|R
  · simp [shared]
  exact div_nonneg (p.loss.pos _ _ (by omega)) (Nat.cast_nonneg _)

theorem shared_rev (p : Path Λ d) (R : ℕ) :
    shared (flipPath d) R = backwards (shared d R) := by
  ext i
  rw [backwards,shared,shared,excess_reverse p,show -(i+R) = -i-1-R+1 by omega,
    show -(i-R+1) = -i-1+R by omega]

def piece (d : ℤ → ℤ → ℝ) (R : ℕ) (i : ℤ) (j : ℕ) :=
  incoming d (i-R+1) (i+j+1)

theorem piece_sum (p : Path Λ d) (hr : 0 < R) (i : ℤ) :
    (∑ j ∈ range R, piece d R i j) ≤ excess d (i-R+1) (i+R) := by
  rw [← p.increments (by omega : i-R+1 ≤ i+R)]
  have ht := seg_mono (fun j => p.incoming_nonneg (i-R+1) (j+1))
    (by omega : i-R+1 ≤ i) (le_refl (i+R))
  rw [seg_range] at ht
  exact ht

theorem piece_bound (p : Path Λ d) {j : ℕ} (hj : j < R) :
    seg (fun i => recent d (i+1) (R+j)) (a+R-1) b ≤
      seg (fun i => piece d R i j) a b := by
  have he : (fun i => recent d (i+1) (R+j)) = fun i => piece d R (i+ -(j:ℤ)) j := by
    ext i
    rw [recent,piece,show i+ -(j:ℤ)+↑j+1 = i+1 by omega,
      show i+1-↑(R+j:ℕ) = i+ -(j:ℤ)-R+1 by omega]
  rw [he,seg_translate (fun i => piece d R i j)]
  exact seg_mono (fun _ => p.incoming_nonneg _ _) (by omega) (by omega)

theorem sharing (p : Path Λ d) (hr : 0 < R) (a b : ℤ) :
    seg (fun i => localMean d (i+1) R R) (a+R-1) b ≤ seg (shared d R) a b := by
  unfold localMean shared seg
  rw [← sum_div,← sum_div,sum_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (sum_le_sum (fun j hj => piece_bound (a := a) (b := b) p
    (mem_range.mp hj))) ?_
  unfold seg
  rw [sum_comm]
  exact sum_le_sum fun i _ => piece_sum p hr i

theorem Mean.div {X : Torus → ℤ → ℝ} {m : ℝ} (h : Mean X m) (v : ℝ) :
    Mean (fun z i => X z i/v) (m/v) :=
  ⟨fun i => (h.int i).div_const _,fun i => by rw [MeasureTheory.integral_div,h.value]⟩

theorem Process.shared_mean {k : ℝ} {D : Torus → ℤ → ℤ → ℝ} (h : Process k D)
    (hr : 0 < R) :
    Mean (fun z => shared (D z) R) (totalLoss k (R+R-1)/R) := by
  have hm := ((h.moment (R+R-1)).reindex (fun i => i-R+1)).div R
  have he (i : ℤ) : i-R+1+↑(R+R-1:ℕ) = i+R := by omega
  simp only [he] at hm
  exact hm

theorem error_nn (h : 0 < Λ) (R : ℕ) : 0 ≤ err Λ R := by unfold err; positivity

def sharedFee (Λ : ℝ) (d : ℤ → ℤ → ℝ) (R : ℕ) (i : ℤ) :=
  shared d R i + err Λ R

theorem sharedFee_rev (p : Path Λ d) (R : ℕ) :
    sharedFee Λ (flipPath d) R = backwards (sharedFee Λ d R) := by
  ext i
  rw [sharedFee,shared_rev p,backwards,backwards,sharedFee]

theorem cost_shared (p : Path Λ d) (hr : 0 < R) (a b : ℤ) :
    seg (fun i => localMean d (i+1) R R + err Λ R) (a+R-1) b ≤ seg (sharedFee Λ d R) a b := by
  unfold sharedFee
  rw [seg_add,seg_add]
  exact add_le_add (sharing p hr a b)
    (seg_mono (fun _ => error_nn p.pos R) (by omega) le_rfl)

end StandardMapModerateThreshold.Long
