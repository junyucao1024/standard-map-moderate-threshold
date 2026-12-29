module

public import StandardMapModerateThreshold.Pressure.Count

/-!
# Forward and backward ratio bounds on either successful path
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Match

open Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y s t v a b r : ℝ} {c : ℕ → ℝ} {i j h : ℕ} {hk : 10000 ≤ K k}

def atRow (k : ℝ) (c : ℕ → ℝ) (j h : ℕ) := value k c (j+h)

theorem raw (hk : 10000 ≤ K k) (c : ℕ → ℝ) (i : ℕ) : value k c i ≤ |c i| :=
  div_le_self (abs_nonneg _) (scale_high hk)

theorem first_low (hw : Wide k c j) (hh : h < 12) : 6 < atRow k c j h := by
  rcases (show h ≤ 11 by omega).eq_or_lt with rfl|he
  · exact lt_trans (by norm_num) hw.bridge
  exact lt_of_le_of_lt (by unfold Decay.gate; split <;> norm_num) (hw.early _ he)

theorem middle (hw : Wide k c j) (hh : 12 ≤ h) (ht : h < 1512) :
    0.561 < atRow k c j h := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [atRow,← add_assoc]
  exact hw.rows i (by omega)

theorem adjacent (hw : Wide k c j) (hh : 12 ≤ h) (ht : h < 1511)
    (hu : min (atRow k c j h) (atRow k c j (h+1)) ≤ 12) :
    90 < max (atRow k c j h) (atRow k c j (h+1)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hh
  have he : atRow k c j (12+i) = site k c j i := by rw [atRow,← add_assoc]; rfl
  have hf : atRow k c j (12+i+1) = site k c j (i+1) := by
    rw [atRow,add_assoc,← add_assoc j]; rfl
  rw [he,hf] at hu ⊢
  exact lt_trans (by norm_num) (hw.pair i (by omega) hu)

theorem cone (hb : |b| ≤ s*|a|) (hv : s+t ≤ |v|) :
    t*|a| ≤ |v*a-b| := by
  have he := abs_sub_abs_le_abs_sub (v*a) b
  rw [abs_mul] at he
  linarith only [he,hb,mul_le_mul_of_nonneg_right hv (abs_nonneg a)]

def tilt (c : ℕ → ℝ) (i : ℕ) (s : ℝ) := |old c i| ≤ s*|speed c i|
def fall (c : ℕ → ℝ) (r : ℝ) (i : ℕ) (s : ℝ) := |line c r i| ≤ s*|lag c r i|

theorem tilt.bound (h : tilt c i s) (hv : s+t ≤ |c i|) :
    t*|speed c i| ≤ |speed c (i+1)| := by
  rw [speed_succ]
  exact cone h hv

theorem fall.bound (h : fall c r (i+1) s) (hv : s+t ≤ |c i|) :
    t*|line c r i| ≤ |lag c r i| := by
  simpa only [lag_succ,line_succ,sub_sub_cancel] using
    cone (a := line c r i) (b := line c r (i+1)) h hv

theorem initial (hr : (tr hk x y).Record 0.56 j) (hj : 0 < j) :
    tilt (coeff k x y) j 0.25 := by
  rcases j with _|j
  · omega
  rw [tilt,speed_record hr hj,old_succ]
  apply (show |speed (coeff k x y) j| ≤ speedAt k x y j from le_max_left _ _).trans
  exact (record_bound hr j.le_succ).trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((env_small hk x y j.lt_succ_self).trans (by norm_num))
      (speedAt_pos _ _ _ _).le)

theorem early_tilt (hk : 10000 ≤ K k) (hw : Wide k c j) (hi : tilt c j 0.25)
    (hh : h ≤ 12) : tilt c (j+h) 0.25 := by
  induction h with
  | zero => exact hi
  | succ h ih =>
    have hv := (first_low hw hh).trans_le (raw hk _ _)
    rw [← add_assoc,tilt,old_succ]
    linarith only [(ih (by omega)).bound (t := 4) (by linarith only [hv])]

theorem strong (h : tilt c i 2) (hv : 90 < |c i|) : tilt c (i+1) 0.012 := by
  rw [tilt,old_succ]
  linarith only [h.bound (t := 88) (by linarith only [hv]),abs_nonneg (speed c i)]

theorem forward (hk : 10000 ≤ K k) (hw : Wide k c j) (hi : tilt c j 0.25)
    (ht : h ≤ 1512) : tilt c (j+h) 2 := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    rcases le_or_gt h 12 with hh|hh
    · exact le_trans (early_tilt hk hw hi hh)
        (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
    have ht' : 12 ≤ i := by omega
    have hv := (middle hw ht' ht).trans_le (raw hk _ _)
    have hb : 0.5*|speed c (j+i)| ≤ |speed c (j+i+1)| := by
      rcases lt_or_ge 12 (atRow k c j i) with he|he
      · exact (ih i (by omega) (by omega)).bound
          (by linarith only [he.trans_le (raw hk _ _)])
      have h₀ : 12 < i := by
        by_contra! hn
        have hh : atRow k c j i = site k c j 0 := by rw [show i = 12 by omega]; rfl
        rw [hh] at he
        have ha := hw.first 0 (by decide)
        norm_num [Shadow.cutoff] at ha
        linarith only [ha,he]
      obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      have ha := adjacent hw (show 12 ≤ r by omega) (by omega) (min_le_of_right_le he)
      have hm := (lt_max_iff.mp ha).resolve_right (by linarith only [he])
      exact (strong (ih r (by omega) (by omega)) (hm.trans_le (raw hk _ _))).bound
        (by exact le_trans (by norm_num) hv.le)
    rw [Nat.succ_eq_add_one,← add_assoc,tilt,old_succ]
    linarith only [hb]

theorem backward (hk : 10000 ≤ K k) (hw : Wide k c j) (ht : tip c j r)
    (hl : 12 ≤ h) (hh : h ≤ 1512) :
    fall c r (j+h) 2 ∧ (h < 1512 → 90 < atRow k c j h → fall c r (j+h) 0.012) := by
  induction hh using Nat.decreasingInduction with
  | self => exact ⟨ht,fun he => (lt_irrefl _ he).elim⟩
  | of_succ h hh ih =>
    obtain ⟨hb,hb'⟩ := ih (by omega)
    rw [← add_assoc] at hb hb'
    constructor
    · have hu : 0.5*|line c r (j+h)| ≤ |lag c r (j+h)| := by
        rcases lt_or_ge 12 (atRow k c j h) with he|he
        · exact hb.bound (by linarith only [he.trans_le (raw hk _ _)])
        have hn : h < 1511 := by
          by_contra! hn
          rw [show h = 1511 by omega] at he
          exact hw.endpt.not_ge he
        have ht := adjacent hw hl hn (min_le_of_left_le he)
        have hv := (lt_max_iff.mp ht).resolve_left (by linarith only [he])
        exact (hb' (by omega) hv).bound
          (le_trans (by norm_num) ((middle hw hl hh).trans_le (raw hk _ _)).le)
      unfold fall
      linarith only [hu]
    intro _ he
    unfold fall
    linarith only [hb.bound (t := 88) (by linarith only [he.trans_le (raw hk _ _)]),
      abs_nonneg (line c r (j+h))]

theorem nonzero (ht : tilt c i 2) : 0 < |speed c i| := by
  by_contra! he
  apply (scale_pos c i).not_ge
  exact max_le he (le_trans ht (by linarith only [he]))

end StandardMapModerateThreshold.Match
