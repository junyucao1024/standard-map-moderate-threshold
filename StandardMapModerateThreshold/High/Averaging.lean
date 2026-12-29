module

public import StandardMapModerateThreshold.High.Removal
public import StandardMapModerateThreshold.Long.Expectation

/-!
# Integrating the full removal estimate
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long
open MeasureTheory
local notation "μ₀" => OAI.StandardMapEntropy.area
variable {k : ℝ} {N : ℕ}

def baseMean (k : ℝ) :=
  0.70*(totalLoss k 1799 / 900 + err (log (M k)) 900) +
  0.10*((totalLoss k 2999 - totalLoss k 1499) / 1500 + err (log (M k)) 1500)

theorem base_mean (hk : 1550 ≤ K k) :
    Mean (fun z => baseFee (log (M k)) (productDistance k z)) (baseMean k) := by
  have h₁ := (process hk).shared_mean (by decide : 0 < 900)
  have h₂ := ((process hk).window 1499 1500).translate 1
  have hs := ((h₁.add (Mean.constant (err (log (M k)) 900))).mul 0.70).add
    ((h₂.add (Mean.constant (err (log (M k)) 1500))).mul 0.10)
  simp only [Nat.cast_ofNat] at hs
  exact hs

def Rates.unitCost (m : Rates) := (1/0.189)*(m.z+m.e)+200*m.p

theorem Errors.quote_mean (h : Errors k) (hk : 1550 ≤ K k) :
    Mean (fun z => quote k z (h.z z)) h.rate.unitCost :=
  ((h.zm.add (cost_mean hk)).mul _).add ((peaks_mean k).mul _)

def Rates.fixed (m : Rates) := 0.024*m.y + 0.322*m.z + 1750*m.p

theorem Errors.row_mean (h : Errors k) (hk : 1550 ≤ K k) (hk' : 0 ≤ k) (N : ℕ) :
    Mean (fun z => rowTotal hk' N z (h.y z) (h.z z))
      (baseMean k + (h.rate.fixed + 1.4*(C hk' N/10^8))) := by
  have hm := (base_mean hk).add (chargeAt_mean hk' N h)
  rw [add_right_comm (0.024*h.my + 0.322*h.mz)] at hm
  exact hm

def totalCount (k : ℝ) (N : ℕ) := ∫ z, count k N z ∂μ₀

theorem count_mean (hk : 0 ≤ k) (N : ℕ) : Expectation (count k N) (totalCount k N) :=
  ⟨integrable_finsetSum (range N) (f := fun t => (doubleFailure k N t).indicator 1)
    (fun t _ => (integrable_const (1:ℝ)).indicator (measurable_doubleFailure hk N t)),rfl⟩

theorem Errors.quote_sum (h : Errors k) (hk : 1550 ≤ K k) (N : ℕ) :
    Expectation (fun z => seg (quote k z (h.z z)) (-201) (N+200))
      (((N:ℝ)+401)*h.rate.unitCost) := by
  have hh := (h.quote_mean hk).on (by omega : (-201:ℤ) ≤ N+200)
  rw [show ((N+200:ℤ):ℝ)-((-201:ℤ):ℝ) = N+401 by push_cast; ring] at hh
  exact hh

theorem Errors.average (h : Errors k) (hk : 10000 ≤ K k) (hk' : 0 ≤ k) (N : ℕ) :
    0.10*totalLoss k N ≤ 0.10*totalLoss k 3000 +
      (totalCount k N + 2*((N+401:ℝ)*h.rate.unitCost)) +
      N*(baseMean k + (h.rate.fixed + 1.4*(C hk' N/10^8))) := by
  have hl : 1550 ≤ K k := by linarith only [hk]
  have ht := (count_mean hk' N).add ((h.quote_sum hl N).mul 2)
  have hu := (((loss_exp hk' 3000).mul 0.10).add ht).add ((h.row_mean hl hk' N).start N)
  refine ((loss_exp hk' N).mul 0.10).le hu ?_
  filter_upwards [h.debts] with z hz
  exact (hz.remove_prefix hk hk' N).trans (add_le_add_left
    (add_le_add_right (hz.levy_total hk N) _) _)

end StandardMapModerateThreshold.High
