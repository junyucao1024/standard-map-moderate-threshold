module

public import StandardMapModerateThreshold.High.Marginal
public import StandardMapModerateThreshold.High.Weights
public import StandardMapModerateThreshold.Long.Clear
public import StandardMapModerateThreshold.Comparison.Ray

/-!
# The two interval debts and their first moments
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long
open MeasureTheory
local notation "μ₀" => OAI.StandardMapEntropy.area

structure Debts (k : ℝ) (u : Torus) (y z : ℤ → ℝ) : Prop where
  ypos : ∀ i, 0 ≤ y i
  zpos : ∀ i, 0 ≤ z i
  lower : ∀ {a b : ℤ}, a ≤ b → 0.89*((b:ℝ)-a)-36-seg y a b ≤ seg (plain k u) a b
  upper : ∀ {a b : ℤ}, a ≤ b → seg (clip k u) a b ≤ 0.028*((b:ℝ)-a)+36+seg z a b

structure Errors (k : ℝ) where
  y : Torus → ℤ → ℝ
  z : Torus → ℤ → ℝ
  my : ℝ
  mz : ℝ
  ym : Mean y my
  zm : Mean z mz
  hy : 10^8 * my ≤ 450
  hz : 10^8 * mz ≤ 435
  debts : ∀ᵐ u ∂μ₀, Debts k u (y u) (z u)

variable {k : ℝ} {u : Torus} {y z : ℤ → ℝ}

theorem Debts.weight (h : Debts k u y z) (hk : 10000 ≤ K k) {a b : ℤ} (hab : a ≤ b) :
    seg (rowWeight 5 k u) a b ≤ seg (plain k u) a b + 0.0282*((b:ℝ)-a)+36+seg z a b := by
  unfold plain
  linarith only [seg_weight hk u hab,h.upper hab]

theorem Debts.regular (h : Debts k u y z) (hk : 10000 ≤ K k) :
    Regular (log (M k)) (productDistance k u) (rowWeight 5 k u) y z (peaks k u) (cost k u) := by
  have hl : 1550 ≤ K k := by linarith only [hk]
  have hw (a b : ℤ) : seg (plain k u) a b ≤ seg (steps (productDistance k u)) a b :=
    seg_le fun i _ _ => log_le_step (kick_pos hl).le u i
  refine ⟨forward hl u,high_rows hk u,h.ypos,h.zpos,peaks_nn k u,cost_nn hl u,
    fun hab => (h.lower hab).trans (hw _ _),?_,?_⟩
  · intro a b hab
    exact (h.weight hk hab).trans (by gcongr; exact hw _ _)
  intro a b hab hb hp
  linarith only [h.weight hk hab.le,Long.clear hl hab (by omega) hp]

def Errors.rate (h : Errors k) : Rates :=
  ⟨h.my,h.mz,OAI.StandardMapEntropy.area.real (chi k),∫ u, Det.reduced k u ∂μ₀⟩

theorem Errors.sample (h : Errors k) (hk : 10000 ≤ K k) :
    Sample k (productDistance k) (rowWeight 5 k) h.y h.z (peaks k) (cost k) h.rate := by
  have hl : 1550 ≤ K k := by linarith only [hk]
  exact ⟨process hl,h.debts.mono (fun _ ht => ht.regular hk),h.ym,h.zm,peaks_mean k,cost_mean hl⟩

theorem log_10004 : log (10000+4) ≤ 9.22 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(10000+4)/(3^9/2))
  rw [log_div (by norm_num) (by norm_num),log_div (by norm_num) (by norm_num),log_pow] at h
  push_cast at h
  linarith only [h,log_three_lt_d9,log_two_gt_d9]

theorem reduced_high (hk : 10000 ≤ K k) : 10^8*(∫ u, Det.reduced k u ∂μ₀) ≤ 318 := by
  have hl : 1550 ≤ K k := by linarith only [hk]
  have hf := Det.fee_uniform hl (by norm_num) hk log_10004 (by norm_num)
  have hs : 9.1 ≤ log (M k) := by linarith only [high_log hk]
  rw [Det.reduced_mean hl, Det.factor,ite_eq_left hs]
  norm_num at hf
  linarith only [hf,five_mass hk]

theorem Errors.margin (h : Errors k) (hk : 10000 ≤ K k) : h.rate.adequate 10000 :=
  Rates.pays h.hy h.hz (peak_mass hk) (reduced_high hk)

theorem Errors.joint_bound (h : Errors k) (hk : 10000 ≤ K k) (hc : Coupling k)
    {N : ℕ} (hn : 300000 < N) :
    simultaneous k N ≤ 1.04 / 10^8 * ((x k N + 10000) / 0.32)^2 :=
  (h.sample hk).simultaneous_le (kick_pos (k := k) (by linarith only [hk])).le
    (h.margin hk) hc hn

end StandardMapModerateThreshold.High
