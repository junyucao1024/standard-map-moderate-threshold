module

public import StandardMapModerateThreshold.Expansion.Reduction

/-!
# A closed set separated from all matched points
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Oscillation

open Expansion Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z s t a B : ℝ} {h : ℕ} {u v : Arm k B}

def margin (k : ℝ) := 12.01/M k^2

theorem margin_pos (hk : 10000 ≤ K k) : 0 < margin k := by
  unfold margin; have := sizeP hk; positivity

theorem margin_le (hk : 10000 ≤ K k) : margin k ≤ 0.000000121 := by
  rw [margin,div_le_iff₀ (by have := sizeP hk; positivity : 0 < M k ^ 2)]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10000) (size_min hk) 2]

theorem margin_scale (hk : 10000 ≤ K k) : K k*margin k ≤ 0.00121 := by
  have hm := sizeP hk
  rw [margin,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have ht : K k ≤ M k := by rw [M_eq]; linarith only
  linarith only [ht,hm,mul_le_mul_of_nonneg_right (size_min hk) hm.le]

theorem kick_scale (hk : 10000 ≤ K k) : M k ≤ 1.0004*K k := by
  rw [M_eq]; linarith only [hk]

def free (u v : Arm k B) (a x : ℝ) :=
  {t | ∀ y ∈ patch k x, u.Hit v a y → margin k ≤ |t-y|}

theorem free_meas (u v : Arm k B) (a x : ℝ) : MeasurableSet (free u v a x) := by
  have he : free u v a x = ⋂ y, ⋂ (_ : y ∈ patch k x), ⋂ (_ : u.Hit v a y),
      {t | margin k ≤ |t-y|} := by
    ext t; simp [free]
  rw [he]
  exact (isClosed_iInter (fun _ => isClosed_iInter (fun _ => isClosed_iInter
    (fun _ => isClosed_le continuous_const (by fun_prop))))).measurableSet

theorem near_hit (ht : t ∉ free u v a x) :
    ∃ y ∈ patch k x, u.Hit v a y ∧ |t-y| ≤ margin k := by
  simp only [free,mem_ofPred_eq,not_forall,exists_prop,not_le] at ht
  obtain ⟨y,hy,h,h'⟩ := ht
  exact ⟨y,hy,h,h'.le⟩

def len (S : Set ℝ) (s t : ℝ) := volume.real (Ioo s t ∩ S)

theorem gap_of_len (u v : Arm k B) (a x : ℝ) {s t : ℝ}
    (hs : Ioo s t ⊆ patch k x)
    (h : 0.0321 * turns k ≤ len (free u v a x) s t) :
    Gap u v a x := by
  refine ⟨Ioo s t ∩ free u v a x,measurableSet_Ioo.inter (free_meas _ _ _ _),
    inter_subset_left.trans hs,h,?_⟩
  intro z hz y hy hm
  apply lt_of_lt_of_le _ (hz.2 y hy hm)
  rw [margin,fuzz]
  exact div_lt_div_of_pos_right (by norm_num) (pow_pos (sizeP u.hi) _)

theorem patch_convex (k x : ℝ) : Convex ℝ (patch k x) := by
  rw [patch_eq]; exact convex_Icc _ _

theorem patch_endpoints (hk : 10000 ≤ K k) (x : ℝ) :
    x-turns k/2 ∈ patch k x ∧ x+turns k/2 ∈ patch k x := by
  rw [patch_eq]
  have ht : x-turns k/2 ≤ x+turns k/2 := by linarith only [turns_pos hk]
  exact ⟨left_mem_Icc.mpr ht,right_mem_Icc.mpr ht⟩

theorem patch_diff (hs : s ∈ patch k x) (ht : t ∈ patch k x) : |s-t| ≤ turns k := by
  rw [patch_eq] at hs ht
  exact abs_le.mpr ⟨by linarith only [hs.1,ht.2],by linarith only [hs.2,ht.1]⟩

theorem between (hs : s ∈ patch k x) (ht : t ∈ patch k x) : Icc s t ⊆ patch k x := by
  rw [patch_eq] at hs ht ⊢
  exact Icc_subset_Icc hs.1 ht.2

end StandardMapModerateThreshold.Oscillation
