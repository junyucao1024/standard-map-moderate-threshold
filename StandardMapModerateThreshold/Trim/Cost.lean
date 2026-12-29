module

public import StandardMapModerateThreshold.Trim.Average
public import StandardMapModerateThreshold.Bridge.Errors

/-!
# Mean cost of the short-interval error
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Trim

open Real MeasureTheory Set Filter Det
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k P : ℝ} {i n : ℕ} {z : Torus}

open Bond (bit)
open KernelMean (int_bit zero_set zero_null)
open Trim.Mean (toll_int toll_average)
open Long Bridge
local notation "μ₀" => OAI.StandardMapEntropy.area

theorem int_peak (k : ℝ) : Integrable (peakFee k) μ₀ :=
  ((((int_bit (P := wide k) (peak_measurable _ _ _ _)).const_mul _).add
    ((int_bit (P := R3 k) (peak_measurable _ _ _ _)).const_mul _)).add
    ((int_bit (P := R5 k) (peak_measurable _ _ _ _)).const_mul _)).sub
    ((int_bit (P := chi k) (peak_measurable _ _ _ _)).const_mul _)

theorem int_row (k : ℝ) : Integrable (rowFee k) μ₀ :=
  (int_peak k).add ((int_bit (zero_set k)).const_mul _)

theorem int_effective (k : ℝ) : Integrable (effective k) μ₀ :=
  (int_row k).add (toll_int k)

theorem peak_mean (k : ℝ) : (∫ z, peakFee k z ∂μ₀) =
    2.095*(μ₀).real (wide k) + 2*(μ₀).real (R3 k) + 7*(μ₀).real (R5 k) - 11.095*(μ₀).real (chi k) := by
  have h₀ := int_bit (P := wide k) (peak_measurable _ _ _ _)
  have h₁ := int_bit (P := R3 k) (peak_measurable _ _ _ _)
  have h₂ := int_bit (P := R5 k) (peak_measurable _ _ _ _)
  have h₃ := int_bit (P := chi k) (peak_measurable _ _ _ _)
  unfold peakFee
  have hb : Integrable (fun z => 2.095 * bit (wide k) z + 2 * bit (R3 k) z) μ₀ :=
    (h₀.const_mul _).add (h₁.const_mul _)
  have ha : Integrable (fun z => 2.095 * bit (wide k) z + 2 * bit (R3 k) z + 7 * bit (R5 k) z) μ₀ :=
    ((h₀.const_mul _).add (h₁.const_mul _)).add (h₂.const_mul _)
  rw [MeasureTheory.integral_sub ha (h₃.const_mul _),
    MeasureTheory.integral_add hb (h₂.const_mul _),
    MeasureTheory.integral_add (h₀.const_mul _) (h₁.const_mul _)]
  simp only [MeasureTheory.integral_const_mul,bit]
  unfold wide R3 R5 chi
  rw [integral_indicator_one (peak_measurable _ _ _ _),integral_indicator_one (peak_measurable _ _ _ _),
    integral_indicator_one (peak_measurable _ _ _ _),
    integral_indicator_one (peak_measurable _ _ _ _)]

theorem price_bound (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    1550*K k * ((∫ z, effective k z ∂μ₀) + 11.095*(μ₀).real (chi k)) ≤
      16.95 + 2.095*(1550*K k*(μ₀).real (wide k)) + 2 * (1550*K k*(μ₀).real (R3 k)) + 7 * (1550*K k*(μ₀).real (R5 k)) := by
  unfold effective
  rw [MeasureTheory.integral_add (int_row k) (toll_int k)]
  unfold rowFee
  rw [MeasureTheory.integral_add (int_peak k) ((int_bit (zero_set k)).const_mul _),
    MeasureTheory.integral_const_mul,zero_null hk,peak_mean]
  linarith only [toll_average hk hu]

variable {U₀ : Torus} {a₀ b₀ : ℤ}
def debit (k : ℝ) := observe k (effective k)
def shortCharge (k : ℝ) := 2000^2 * (∫ z, effective k z ∂μ₀)

theorem clear (hk : 1550 ≤ K k) (hab : a₀ < b₀) (hn : b₀ ≤ a₀+304)
    (hp : seg (peaks k U₀) a₀ b₀ < 1) :
    seg (plain k U₀) a₀ b₀ - seg (debit k U₀) a₀ b₀ ≤
      Short.detLog k (productDistance k U₀ a₀ b₀) + ((b₀:ℝ)-a₀)*0.005 := by
  obtain ⟨n,hn',hn'',rfl⟩ : ∃ n : ℕ, 0 < n ∧ n ≤ 304 ∧ b₀ = a₀+n :=
    ⟨(b₀-a₀).toNat,by omega,by omega,by omega⟩
  have h := bound hk (torusIter k a₀ U₀) hn' hn''
  rw [penalty_zero hp,sub_zero,productDistance_shift,zero_add,add_comm (n:ℤ)] at h
  have hd : seg (observe k (physical k) U₀) a₀ (a₀+n) ≤
      seg (fun i => debit k U₀ i + 0.005) a₀ (a₀+n) := seg_le fun _ _ _ => physical_effective _ _
  rw [seg_observe,seg_add,seg_const _ hab.le] at hd
  rw [plain,seg_observe]
  linarith only [hd,h]

end StandardMapModerateThreshold.Trim
