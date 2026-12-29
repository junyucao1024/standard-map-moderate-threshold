module

public import StandardMapModerateThreshold.Determinant.Identity
public import StandardMapModerateThreshold.Determinant.Run

/-!
# The determinant on the retained rows
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Det

open Matrix
open scoped ComplexConjugate
open Real

variable {n : ℕ} {w g : ℕ → ℝ} {L ρ : ℝ} {S T : Finset (Fin n)}

def rows (T : Finset (Fin n)) := T.image Fin.val

theorem mem_rows (i : Fin n) : i.val ∈ rows T ↔ i ∈ T := by simp [rows,Fin.val_inj]

def kept (T : Finset (Fin n)) (d : ℕ → ℂ) (j : ℕ) := if j ∈ rows T then d j else 1

def link (T : Finset (Fin n)) (j : ℕ) : ℂ :=
  if j ∈ rows T ∧ j+1 ∈ rows T then -1 else 0

def amount (T : Finset (Fin n)) (g : ℕ → ℝ) (j : ℕ) := if j ∈ rows T then g j else 0

def size (T : Finset (Fin n)) (w : ℕ → ℝ) (j : ℕ) := if j ∈ rows T then |w (j+1)| else 1

theorem cut_segment (w : ℕ → ℝ) (T : Finset (Fin n)) :
    cut (segment w n) T = tri (kept T (diag w n)) (link T) n := by
  ext i j
  simp only [cut,of_apply,Matrix.one_apply,segment,tri,kept,link,mem_rows]
  by_cases he : i.val = j.val
  · rw [Fin.ext he]
    simp
  rw [ite_eq_right he,ite_eq_right he,ite_eq_right (show i ≠ j by omega)]
  by_cases h : j.val+1 = i.val
  · simp [h,mem_rows,and_comm]
  by_cases h' : i.val+1 = j.val
  · simp [h,h',mem_rows]
  simp [h,h']

theorem kept_norm (j : ℕ) :
    size T w j ≤ ‖kept T (diag w n) j‖ := by
  unfold kept size
  split
  · have he : (diag w n j).re = w (j+1) := by
      unfold diag leftDiag
      split <;> split <;> simp
    rw [← he]
    exact Complex.abs_re_le_norm _
  simp

theorem amount_sum :
    (∑ j ∈ Finset.range n, amount T g j) = ∑ i ∈ T, g i.val := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [amount,mem_rows,Finset.sum_ite_mem,Finset.univ_inter]

/-- A row price that remains above the deletion threshold must have a
nonzero diagonal, and each pair of such neighbors must pay the pivot bound. -/
structure Prices (L ρ : ℝ) (w g : ℕ → ℝ) (n : ℕ) : Prop where
  scale : 0 < L
  positive : 0 < ρ
  diagonal : ∀ j < n, log ρ / L < g j → 0 < |w (j+1)| ∧ g j ≤ log |w (j+1)| / L
  pair : ∀ j, j+1 < n → log ρ / L < g j → log ρ / L < g (j+1) →
    4 ≤ |w (j+1)| * |w (j+2)| ∧
      g (j+1)+4/(|w (j+1)| * |w (j+2)|)/L ≤ log |w (j+2)| / L

theorem Prices.retained (h : Prices L ρ w g n) (ht : ∀ i ∈ T, log ρ / L < g i.val) :
    Run L (kept T (diag w n)) (link T) (size T w) (amount T g) n := by
  have ht' : ∀ j ∈ rows T, log ρ / L < g j := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact ht i hi
  refine ⟨h.scale,?_,fun j _ => kept_norm _,?_,?_⟩
  · intro j hj
    unfold size
    split
    · next he => exact (h.diagonal j hj (ht' j he)).1
    exact one_pos
  · intro j hj
    unfold size amount
    split
    · next he => exact (h.diagonal j hj (ht' j he)).2
    simp
  intro j hj ha
  have hh : j ∈ rows T ∧ j+1 ∈ rows T := by
    by_contra he
    exact ha (ite_eq_right he)
  rw [link,ite_eq_left hh,norm_neg,norm_one,amount,ite_eq_left hh.2,size,ite_eq_left hh.1,
    size,ite_eq_left hh.2]
  exact ⟨le_rfl,h.pair j hj (ht' _ hh.1) (ht' _ hh.2)⟩

theorem Prices.minor (h : Prices L ρ w g n) (hc : IsUnit (segment w n))
    (ht : ∀ i ∈ T, log ρ / L < g i.val) :
    ∑ i ∈ T, g i.val ≤ log (vol (segment w n) T) / L := by
  obtain ⟨hp,he⟩ := (h.retained ht).paid
  rw [amount_sum] at he
  rw [← cut_segment] at he hp
  exact he.trans (div_le_div_of_nonneg_right (log_le_log hp (principal_le hc T)) h.scale.le)

theorem Prices.stable (h : Prices L ρ w g n) (hc : IsUnit (segment w n))
    (hs : Stable (segment w n) S ρ) :
    ∑ i ∈ S, g i.val ≤ log (vol (segment w n) S) / L := by
  let T := S.filter (fun i => log ρ / L < g i.val)
  have ht : T ⊆ S := Finset.filter_subset _ _
  have h₁ : ∀ i ∈ T, log ρ / L < g i.val := fun _ hi => (Finset.mem_filter.mp hi).2
  have h₂ : ∀ i ∈ S \ T, g i.val ≤ log ρ / L := by
    intro i hi
    obtain ⟨hi,hj⟩ := Finset.mem_sdiff.mp hi
    exact le_of_not_gt (fun ha => hj (Finset.mem_filter.mpr ⟨hi,ha⟩))
  rw [← Finset.sum_sdiff ht]
  apply le_trans _ (delete_more hc h.positive h.scale hs ht)
  exact add_le_add (Finset.sum_le_sum h₂) (h.minor hc h₁)

theorem Prices.det_lower (h : Prices L ρ w g n) (hn : 0 < n)
    (hd : ∀ (i : Fin n) δ u, Pivot (segment w n) i δ u → δ < ρ → g i.val ≤ log δ / L) :
    ∑ j ∈ Finset.range n, g j ≤ log ‖(segment w n).det‖ / L := by
  rw [← Fin.sum_univ_eq_sum_range,← add_zero (log _ / L)]
  exact delete_small (segment_unit _ hn) (fun i => g i.val) hd
    (fun _ hs => (h.stable (segment_unit _ hn) hs).trans_eq (add_zero _).symm)

end StandardMapModerateThreshold.Det
