module

public import StandardMapModerateThreshold.Fields.Maximum
public import StandardMapModerateThreshold.Entropy.SingleStep

/-!
# Row weights and endpoint constraints

The high and low bands use different clipping constants. The cost
never contains the central row or either endpoint.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold

open MeasureTheory Set OAI.StandardMapEntropy

/-- Weight with floor `M / d`, where the band selects `d = 5` or `6`. -/
def rowWeight (d k : ℝ) (z : Torus) (i : ℤ) :=
  Real.log (max (M k / d) (|v k z i| + 2)) / Real.log (M k)

def rowNorm (k : ℝ) (z : Torus) (i : ℤ) := productDistance k z i (i+1)

theorem continuous_rowWeight (d k : ℝ) (i : ℤ) :
    Continuous (fun z => rowWeight d k z i) := by
  have hc := continuous_const (y := M k / d) |>.max
    ((continuous_v k i).abs.add (continuous_const (y := (2 : ℝ))))
  apply (hc.log ?_).div_const
  exact fun z => (lt_of_lt_of_le (by positivity : 0 < |v k z i| + 2)
    (le_max_right _ _)).ne'

theorem rowNorm_eq (k : ℝ) (z : Torus) (i : ℤ) :
    rowNorm k z i = Real.log ‖transferStep (v k z i)‖ / Real.log (M k) := by
  have h := productDistance_forward k (torusIter k i z) 0 1
  rw [one_step_transfer, productDistance_shift, Nat.cast_one, zero_add, zero_add,
    add_comm 1] at h
  exact h

theorem rowNorm_bounds {k : ℝ} (hk : 0 ≤ k) (z : Torus) (i : ℤ) :
    0 ≤ rowNorm k z i ∧ rowNorm k z i ≤ 1 := by
  refine ⟨productDistance_nonneg k hk z i (i+1), ?_⟩
  have h := productDistance_le k hk z i (i+1)
  simpa only [rowNorm, Int.cast_add, Int.cast_one, add_sub_cancel_left, abs_one] using h

theorem rowNorm_le_weight {k : ℝ} (hk : 0 ≤ k) (d : ℝ) (z : Torus) (i : ℤ) :
    rowNorm k z i ≤ rowWeight d k z i := by
  rw [rowNorm_eq, rowWeight]
  apply div_le_div_of_nonneg_right _ (log_growthBase_pos k hk).le
  have hn := (transferStep_area (v k z i)).singular_pair.choose_spec.2.2.2.2
  apply Real.log_le_log (zero_lt_one.trans_le hn)
  exact (transferStep_norm _).trans ((by linarith : |v k z i|+1 ≤ |v k z i|+2).trans
    (le_max_right _ _))

theorem v_le {k : ℝ} (hk : 0 ≤ k) (z : Torus) (i : ℤ) :
    |v k z i| ≤ K k + 2 := by
  have hc (x : OAI.StandardMapEntropy.Circle) : |cosine x| ≤ 1 := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact Real.abs_cos_le_one _
  have hK : 0 ≤ K k := by unfold K; positivity
  calc
    |v k z i| ≤ |(2 : ℝ)| + |K k * cosine (q k z i)| := abs_add_le _ _
    _ ≤ K k + 2 := by
      rw [abs_mul, abs_of_nonneg hK]
      have h := mul_le_of_le_one_right hK (hc (q k z i))
      norm_num
      linarith

theorem rowWeight_le {k d : ℝ} (hk : 0 ≤ k) (hd : 1 ≤ d) (z : Torus) (i : ℤ) :
    rowWeight d k z i ≤ 1 := by
  have hm : 0 < M k := lt_of_lt_of_le (by norm_num) (growthBase_ge_four k hk)
  rw [rowWeight, div_le_one (log_growthBase_pos k hk)]
  refine Real.log_le_log ((show 0 < |v k z i| + 2 by positivity).trans_le
    (le_max_right _ _)) (max_le (div_le_self hm.le hd) ?_)
  change |v k z i| + 2 ≤ K k + 4
  linarith [v_le hk z i]

def interiorRows (a b : ℕ) : Finset ℤ :=
  (Finset.Ioo (-(a : ℤ)) (b : ℤ)).erase 0

def rowSum (W : Torus → ℤ → ℝ) : Penalty :=
  fun a b z => ∑ i ∈ interiorRows a b, W z i

theorem continuous_rowSum {W : Torus → ℤ → ℝ}
    (hc : ∀ i, Continuous (fun z => W z i)) (a b : ℕ) :
    Continuous (rowSum W a b) :=
  continuous_finsetSum _ fun i _ => hc i

/-- The caps on the two paths may be different. -/
def caps (minimum leftCap rightCap : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc minimum leftCap ×ˢ Finset.Icc minimum rightCap

/-- The combined length cap is imposed before maximization. -/
def windows (minimum N : ℕ) : Finset (ℕ × ℕ) :=
  (caps minimum N N).filter fun p => p.1 + p.2 - 1 ≤ N

@[simp] theorem mem_caps {a b m s t : ℕ} :
    (a,b) ∈ caps m s t ↔ (m ≤ a ∧ a ≤ s) ∧ m ≤ b ∧ b ≤ t := by
  simp only [caps, Finset.mem_product, Finset.mem_Icc]

theorem mem_windows {a b m N : ℕ} (hm : 1 ≤ m) :
    (a,b) ∈ windows m N ↔ m ≤ a ∧ m ≤ b ∧ a + b - 1 ≤ N := by
  simp only [windows, Finset.mem_filter, mem_caps]
  omega

theorem windows_mono (m : ℕ) : Monotone (windows m) := by
  intro n N h
  rintro ⟨a,b⟩
  simp only [windows, Finset.mem_filter, mem_caps]
  omega

theorem windows_subset_caps (m N : ℕ) :
    windows m N ⊆ caps m (max m N) (max m N) := by
  rintro ⟨a,b⟩
  simp only [windows, Finset.mem_filter, mem_caps]
  omega

end StandardMapModerateThreshold
