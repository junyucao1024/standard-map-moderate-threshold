module

public import StandardMapModerateThreshold.Balance.Rows
public import StandardMapModerateThreshold.Glide.Base

/-!
# Two thresholds and one moving cut
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Balance

open Real MeasureTheory Set Filter Long OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {ρ : ℝ} {d : ℤ → ℤ → ℝ} {w : ℤ → ℝ}
variable {i j m : ℕ} {a : ℤ}

def cut (j : ℕ) : ℕ := 51+j/10000

/-- The second test is only needed to enlarge a short interval of starts. -/
def reserve (wide : Bool) (j : ℕ) : ℝ :=
  if wide then min 431.12 (max 0 (0.23*((j:ℝ)-220))) else 0

def rate (wide : Bool) : ℝ := if wide then 0.603 else 0.601

def Out (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (a : ℤ) (wide : Bool)
    (ρ : ℝ) (j : ℕ) : Prop :=
  d a (a+j)-d a (a+cut j) ≤ ρ * bill d w (a+cut j) (a+j) + reserve wide j

def Seen (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (a : ℤ) (wide : Bool) (m : ℕ) :=
  ∃ j, 304 ≤ j ∧ j ≤ max 1024 m ∧ Out d w a wide (rate wide + 0.0001) j

def Late (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (a : ℤ) (wide : Bool) (m : ℕ) :=
  ∃ j, 304 ≤ j ∧ j ≤ max 1024 m ∧ Out d w a wide (rate wide) j

def prefixRate (hard : Bool) (i : ℕ) : ℝ := if hard then 0.778 else Glide.startRate i

theorem prefixRate_le (hard : Bool) (i : ℕ) : Glide.startRate i ≤ prefixRate hard i := by
  cases hard
  · exact le_rfl
  exact (Glide.startRate_bounds i).2.trans (by norm_num : (0.7365:ℝ) ≤ 0.778)

def Mature (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (a : ℤ) (hard : Bool := true) :=
  ∀ i : ℕ, 1 ≤ i → i ≤ 304 → prefixRate hard i*seg w a (a+i) ≤ d a (a+i)

def Fall (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (a : ℤ) (m : ℕ) :=
  ∃ j : ℕ, 1 ≤ j ∧ j ≤ max 1024 m ∧ d a (a+j) ≤ 0.601 * bill d w a (a+j)

variable {wide : Bool}

theorem cut_bound (j : ℕ) : (cut j:ℝ) ≤ 51 + 0.0001*j := by
  have h : 10000*cut j ≤ 510000+j := by unfold cut; omega
  have h' : 10000*(cut j:ℝ) ≤ 510000+j := by exact_mod_cast h
  linarith only [h']

theorem cut_lt (hj : 304 ≤ j) : cut j < j := by unfold cut; omega

theorem reserve_nonneg (j : ℕ) (wide : Bool) : 0 ≤ reserve wide j := by
  cases wide
  · exact le_rfl
  exact le_min (by norm_num) (le_max_left _ _)

theorem rate_bounds (wide : Bool) : 0.601 ≤ rate wide ∧ rate wide ≤ 0.603 := by
  cases wide <;> norm_num [rate]

variable {hard : Bool}

theorem Mature.strong (hm : Mature d w a hard) (hw : Budget d w 0.756)
    (hi : 1 ≤ i) (hj : i ≤ 304) (wide : Bool) :
    rate wide*bill d w a (a+i) + reserve wide i < d a (a+i) := by
  have hu := (bill_bound hw (show a ≤ a+i by omega)).2
  have he := hw.lower (show a ≤ a+i by omega)
  rw [Int.cast_add,Int.cast_natCast,add_sub_cancel_left] at he
  have hl : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hh : (i:ℝ) ≤ 304 := by exact_mod_cast hj
  have hp := (mul_le_mul_of_nonneg_right (((Glide.startRate_bounds i).1.trans (prefixRate_le hard i)))
    ((mul_nonneg (by norm_num) (Nat.cast_nonneg i)).trans he)).trans (hm _ hi hj)
  cases wide
  · change 0.601*_+0 < _
    linarith only [hl,he,hu,hp]
  change 0.603*_+min 431.12 (max 0 (0.23*((i:ℝ)-220))) < _
  rcases le_total (0.23*((i:ℝ)-220)) 0 with h|h
  · rw [max_eq_left h]
    linarith only [hl,he,hu,hp,min_le_right (431.12:ℝ) 0]
  rw [max_eq_right h]
  linarith only [hl,hh,he,hu,hp,min_le_right 431.12 (0.23*((i:ℝ)-220))]

theorem Mature.late {i : ℕ} (hm : Mature d w a hard) (hw : Budget d w 0.756)
    (hi : 1 ≤ i) (hj : i ≤ max 1024 m)
    (hf : d a (a+i) ≤ rate wide*bill d w a (a+i)+reserve wide i) :
    Late d w a wide m := by
  by_cases he : i ≤ 304
  · exact ((hm.strong hw hi he wide).not_ge hf).elim
  have he' := cut_lt (show 304 ≤ i by omega)
  by_cases h : Out d w a wide (rate wide) i
  · exact ⟨i,by omega,hj,h⟩
  have hh := bill_triangle d w (show a ≤ a+cut i by omega) (show a+cut i ≤ a+i by omega)
  have hr : 0 ≤ rate wide := (by norm_num : (0:ℝ) ≤ 0.601).trans (rate_bounds wide).1
  have hc : 1 ≤ cut i := by unfold cut; omega
  unfold Out at h
  have h' : d a (a+cut i) ≤ rate wide * bill d w a (a+cut i) := by
    linarith only [hf,h,mul_le_mul_of_nonneg_left hh hr]
  exact hm.late hw hc (he'.le.trans hj) (h'.trans
    (le_add_of_nonneg_right (reserve_nonneg _ wide)))
termination_by i
decreasing_by exact he'

theorem Mature.of_fall (hm : Mature d w a hard) (hw : Budget d w 0.756) (hf : Fall d w a m) :
    Late d w a false m := by
  obtain ⟨j,hj,hu,hf⟩ := hf
  exact hm.late hw hj hu (by simpa [reserve,rate] using hf)

end StandardMapModerateThreshold.Balance
