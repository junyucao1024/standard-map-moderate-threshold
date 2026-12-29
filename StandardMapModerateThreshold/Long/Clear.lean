module

public import StandardMapModerateThreshold.Determinant.Reduced
public import StandardMapModerateThreshold.Long.Window

/-!
# A deterministic segment bound away from peaked rows
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Long

open Real Finset OAI.StandardMapEntropy
open MeasureTheory
local notation "μ₀" => OAI.StandardMapEntropy.area

def peaks (k : ℝ) := observe k ((chi k).indicator (1 : Torus → ℝ))
def cost (k : ℝ) := observe k (Det.reduced k)
def plain (k : ℝ) := observe k (ell k)

variable {k : ℝ} {u : Torus} {a b : ℤ}

theorem peaks_nn (k : ℝ) (u : Torus) (i : ℤ) : 0 ≤ peaks k u i :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem peaks_mean (k : ℝ) : Mean (peaks k) (OAI.StandardMapEntropy.area.real (chi k)) := by
  have hm : MeasurableSet (chi k) := peak_measurable _ _ _ _
  rw [← integral_indicator_one hm]
  exact observed k ((integrable_const _).indicator hm)

theorem cost_nn (hk : 1550 ≤ K k) (u : Torus) (i : ℤ) : 0 ≤ cost k u i :=
  Det.reduced_nn hk _

theorem cost_mean (hk : 1550 ≤ K k) : Mean (cost k) (∫ z, Det.reduced k z ∂μ₀) :=
  observed k (Det.reduced_int hk)

theorem penalty_zero {n : ℕ} (hp : seg (peaks k u) a (a+n) < 1) :
    Short.penalty k n (chi k) (torusIter k a u) = 0 := by
  apply sum_eq_zero
  intro i hi
  have hi' := mem_range.mp hi
  have hh := (seg_point (peaks_nn k u) (l := i+a) (by omega : a ≤ i+a)
    (by omega : (i:ℤ)+a < a+n)).trans_lt hp
  unfold peaks observe at hh
  rw [torusIter_add] at hh
  by_cases hm : torusIter k i (torusIter k a u) ∈ chi k
  · simp [hm] at hh
  rw [Set.indicator_of_notMem hm,mul_zero]

theorem clear_det (hk : 1550 ≤ K k) (hab : a < b) (hn : b ≤ a+580000)
    (hp : seg (peaks k u) a b < 1) :
    seg (plain k u) a b - seg (cost k u) a b ≤ Short.detLog k (productDistance k u a b) := by
  obtain ⟨n,hn',hn'',rfl⟩ : ∃ n : ℕ, 0 < n ∧ n ≤ 580000 ∧ b = a+n :=
    ⟨(b-a).toNat,by omega,by omega,by omega⟩
  have h := Det.reduced_bound hk (torusIter k a u) hn' hn''
  rw [penalty_zero hp,sub_zero,productDistance_shift,zero_add,add_comm (n:ℤ)] at h
  rw [plain,cost,seg_observe,seg_observe]
  exact h

theorem clear (hk : 1550 ≤ K k) (hab : a < b) (hn : b ≤ a+580000)
    (hp : seg (peaks k u) a b < 1) :
    seg (plain k u) a b - seg (cost k u) a b ≤ productDistance k u a b + 1/10 :=
  (clear_det hk hab hn hp).trans
    (Short.detLog_le hk (productDistance_nonneg k (kick_pos hk).le u a b))

end StandardMapModerateThreshold.Long
