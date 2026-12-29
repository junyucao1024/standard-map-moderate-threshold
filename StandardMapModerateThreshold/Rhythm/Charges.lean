module

public import StandardMapModerateThreshold.Pilot.Count
public import StandardMapModerateThreshold.Match.Cone

/-!
# Forward and reverse propagation through short rows
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Rhythm

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y t a b r s : ℝ} {i j : ℕ} {hk : 1550 ≤ K k}

open Zoom (coeff speedAt speedAt_pos)
open Motion hiding tilt
open Glide
open Decay (speed old_succ)
open Lens (tr speed_record record_bound env_small)
open Trial (Wide)
open Relay (value unit_one)

variable {h : ℕ} {c : ℕ → ℝ}

open Match (tilt fall)

theorem raw (hk : 1550 ≤ K k) (c : ℕ → ℝ) (i : ℕ) : value k c i ≤ |c i| :=
  div_le_self (abs_nonneg _) (unit_one hk)

theorem row_pos (hk : 1550 ≤ K k) (hw : Wide k c j) (hh : h < 2212) :
    0 < |c (j+h)| := lt_of_lt_of_le (lt_trans (by norm_num) (hw.rows _ hh)) (raw hk _ _)

theorem pair (hk : 1550 ≤ K k) (hw : Wide k c j) (hh : h < 2211) :
    5.4 < |c (j+h)| * |c (j+(h+1))| :=
  (hw.pair h hh).trans_le (mul_le_mul (raw hk _ _) (raw hk _ _)
    (le_trans (by norm_num) (hw.rows _ (by omega)).le) (abs_nonneg _))

theorem initial (hr : (tr hk x y).Record 0.511 j) (hj : 0 < j) :
    tilt (coeff k x y) j 0.2 := by
  rcases j with _|j
  · omega
  rw [tilt,speed_record hr hj,old_succ]
  apply (show |speed (coeff k x y) j| ≤ speedAt k x y j from le_max_left _ _).trans
  exact (record_bound hr j.le_succ).trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((env_small hk x y j.lt_succ_self).trans (by norm_num))
      (speedAt_pos _ _ _ _).le)

theorem step (ha : tilt c i (0.247*|c i|)) (hi : 0 < |c i|) :
    tilt c (i+1) (1.33/|c i|) := by
  have hh := ha.bound (t:=0.753*|c i|) (by linarith only)
  rw [tilt,old_succ,div_mul_eq_mul_div,le_div_iff₀ hi]
  linarith only [hh,abs_nonneg (speed c (i+1))]

theorem step_size (ha : 0 < a) (hh : 5.4 < a*b) : 1.33/a ≤ 0.247*b := by
  rw [div_le_iff₀ ha]; linarith only [hh]

theorem forward (hk : 1550 ≤ K k) (hw : Wide k c j) (hi : tilt c j 0.2) (hh : h < 2212) :
    tilt c (j+h) (0.247*|c (j+h)|) := by
  induction h with
  | zero =>
    rw [Nat.add_zero]
    have he := (hw.first 0 (by decide)).trans_le (raw hk c _)
    exact (le_trans hi (mul_le_mul_of_nonneg_right (by rw [Nat.add_zero] at he; linarith only [he]) (abs_nonneg _)))
  | succ h ih =>
    have ht := row_pos hk hw (show h < 2212 by omega)
    rw [Nat.add_succ]
    exact le_trans (step (ih (by omega)) ht) (mul_le_mul_of_nonneg_right
      (step_size ht (pair hk hw (by omega))) (abs_nonneg _))

theorem back (hk : 1550 ≤ K k) (hw : Wide k c j) (ht : Slope.tip c j r)
    (hh : h < 2212) : fall c r (j+h) (1.6/|c (j+h)|) := by
  replace hh : h ≤ 2211 := by omega
  induction hh using Nat.decreasingInduction with
  | self =>
    have he := (hw.last.trans_le (raw hk c _))
    rw [Slope.tip,show j+2212-1=j+2211 by omega] at ht
    have hu := Match.fall.bound (i:=j+2211) (s:=0.375*|c (j+2211)|) (r:=r) (c:=c) ht
      (show 0.375*|c (j+2211)|+0.625*|c (j+2211)| ≤ _ by linarith only)
    rw [fall,div_mul_eq_mul_div,le_div_iff₀ (by linarith only [he])]
    linarith only [hu]
  | of_succ h hh ih =>
    have ha := row_pos hk hw (show h < 2212 by omega)
    have hb := row_pos hk hw (show h+1 < 2212 by omega)
    have he : 1.6/|c (j+(h+1))| ≤ 0.3*|c (j+h)| := by
      rw [div_le_iff₀ hb]; linarith only [pair hk hw (show h < 2211 by omega)]
    rw [← Nat.add_assoc] at he ih
    have hu := ih.bound (t:=0.625*|c (j+h)|) (by linarith only [ha,he])
    rw [fall,div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith only [hu]

private theorem refine_back (hk : 1550 ≤ K k) (hw : Wide k c j)
    {a b : ℝ} (hh : h < 2211) (hb : 0 < b) (hab : a*b ≤ 5.4*(b-1)) (ha : 0 ≤ a)
    (ih : fall c r (j+(h+1)) (a/|c (j+(h+1))|)) :
    fall c r (j+h) (b/|c (j+h)|) := by
  have hv := row_pos hk hw (show h+1 < 2212 by omega)
  have hu := row_pos hk hw (show h < 2212 by omega)
  have hp : 1 ≤ b := by linarith only [hab,mul_nonneg ha hb.le]
  have hg := mul_le_mul_of_nonneg_left (pair hk hw hh).le (sub_nonneg.mpr hp)
  have he : a/|c (j+(h+1))| + |c (j+h)|/b ≤ |c (j+h)| := by
    field_simp
    linarith only [hab,hg]
  rw [← Nat.add_assoc] at he ih
  have ht := ih.bound he
  rw [fall,div_mul_eq_mul_div,le_div_iff₀ hu]
  rw [div_mul_eq_mul_div,div_le_iff₀ hb] at ht
  linarith only [ht]

theorem tight_back (hk : 1550 ≤ K k) (hw : Wide k c j) (ht : Slope.tip c j r)
    (hh : h ≤ 2208) : fall c r (j+h) (1.35/|c (j+h)|) := by
  refine refine_back hk hw (a:=1.37) (by omega) (by norm_num) (by norm_num) (by norm_num) ?_
  refine refine_back hk hw (a:=1.43) (by omega) (by norm_num) (by norm_num) (by norm_num) ?_
  exact refine_back hk hw (a:=1.6) (by omega) (by norm_num) (by norm_num) (by norm_num)
    (back hk hw ht (by omega))

theorem nonzero (ht : tilt c i s) : 0 < |speed c i| := by
  by_contra! he
  apply (Decay.scale_pos c i).not_ge
  refine max_le he (le_trans ht ?_)
  rw [le_antisymm he (abs_nonneg _),mul_zero]

theorem lag_ne (ht : fall c r i s) : lag c r i ≠ 0 := by
  intro he
  have hl : line c r i = 0 := abs_nonpos_iff.mp (by simpa [fall,he] using ht)
  have hh := Decay.determinant c r i
  rw [he,hl,mul_zero,mul_zero,sub_zero] at hh
  exact zero_ne_one hh

end StandardMapModerateThreshold.Rhythm

/-!
## Growth thresholds in the intermediate range
-/

namespace StandardMapModerateThreshold.Rhythm

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y L : ℝ} {hk : 1550 ≤ K k}

open Motion hiding tilt
open Glide
open Slope (exp_div)
open Steer (base_exp base_rule)

def high (L : ℝ) := 1 - log 3/L
def low (L : ℝ) := 1 - log 17.7/L
def offset (L : ℝ) := log 24/L
def bonus (L : ℝ) := 1+low L-high L
def gap (L : ℝ) := high L-0.53

theorem high_bound (hL : Base L) : 0.85 ≤ high L ∧ high L ≤ 1 := by
  rw [high]
  constructor
  · rw [le_sub_comm,div_le_iff₀ hL.pos]
    linarith only [log_three_lt_d9,hL.log]
  exact sub_le_self _ (div_nonneg (log_nonneg (by norm_num)) hL.pos.le)

theorem gap_size (hL : Base L) : 0.32 ≤ gap L := by
  unfold gap
  linarith only [(high_bound hL).1]

theorem gap_pos (hL : Base L) : 0 < gap L := lt_of_lt_of_le (by norm_num) (gap_size hL)

theorem low_bound (hL : Base L) : 0.53 < low L ∧ low L < high L := by
  have hl := log_le_log (by norm_num : (0:ℝ)<17.7) (by norm_num : (17.7:ℝ) ≤ 3^3)
  rw [log_pow] at hl
  push_cast at hl
  rw [low,high]
  constructor
  · rw [lt_sub_comm,div_lt_iff₀ hL.pos]
    linarith only [hl,log_three_lt_d9,hL.log]
  exact sub_lt_sub_left (div_lt_div_of_pos_right (log_lt_log (by norm_num) (by norm_num)) hL.pos) _

theorem offset_sum (hL : Base L) : offset L + low L ∈ Icc 1 1.1 := by
  rw [offset,low,show ∀ x y : ℝ, x+(1-y) = 1+(x-y) by intros;ring,← sub_div]
  have hi := log_le_log (by norm_num : (0:ℝ)<24) (by norm_num : (24:ℝ) ≤ 2*17.7)
  rw [log_mul (by norm_num) (by norm_num)] at hi
  refine ⟨le_add_of_nonneg_right (div_nonneg
    (sub_nonneg.mpr (log_le_log (by norm_num) (by norm_num))) hL.pos.le),?_⟩
  rw [← le_sub_iff_add_le',div_le_iff₀ hL.pos]
  linarith only [hi,log_two_lt_d9,hL.log]

theorem offset_small (hL : Base L) : offset L + 0.53 ≤ 1 := by
  have hi := log_le_log (by norm_num : (0:ℝ)<24) (by norm_num : (24:ℝ) ≤ 3^3)
  rw [log_pow] at hi
  push_cast at hi
  rw [offset,← le_sub_iff_add_le,div_le_iff₀ hL.pos]
  linarith only [hi,log_three_lt_d9,hL.log]

theorem bonus_bound (hL : Base L) : low L ≤ bonus L ∧ bonus L ≤ high L := by
  have ht := log_le_log (by norm_num : (0:ℝ)<3^2) (by norm_num : (3:ℝ)^2 ≤ 17.7)
  rw [log_pow] at ht
  push_cast at ht
  unfold bonus
  refine ⟨by linarith only [(high_bound hL).2],?_⟩
  unfold low high
  have hh := div_le_div_of_nonneg_right ht hL.pos.le
  rw [mul_div_assoc] at hh
  linarith only [hh]

theorem low_double (hL : Base L) (hu : L ≤ 9.5) : low L - 2*gap L ≤ 0 := by
  unfold low gap high
  have h20 := log_le_log (by norm_num : (0:ℝ)<2^4) (by norm_num : (2:ℝ)^4 ≤ 17.7)
  rw [log_pow] at h20
  push_cast at h20
  have hh := hL.pos
  field_simp
  linarith only [h20,log_two_gt_d9,log_three_lt_d9,hu]

theorem base_upper (hk : 1550 ≤ K k) (hu : K k ≤ 10000) : base k ≤ 9.5 := by
  rw [← exp_le_exp,base_exp hk,M_eq,show (9.5:ℝ) = ↑(9:ℕ)*1+0.5 by norm_num,exp_add,exp_natCast_mul]
  have he := pow_le_pow_left₀ (by norm_num : 0 ≤ (2.7:ℝ)) (by linarith only [exp_one_gt_d9] : 2.7 ≤ exp 1) 9
  have hh : 1.5 ≤ exp 0.5 := by linarith only [add_one_le_exp 0.5]
  linarith only [mul_le_mul he hh (by norm_num) (by positivity),hu]

theorem pw_one (hk : 1550 ≤ K k) : pw (base k) 1 = M k := by rw [pw,mul_one,base_exp hk]

theorem pw_high (hk : 1550 ≤ K k) : pw (base k) (high (base k)) = M k / 3 := by
  rw [high,pw_sub,pw_one hk,exp_div (base_rule hk) (by norm_num)]

theorem pw_low (hk : 1550 ≤ K k) : pw (base k) (low (base k)) = M k / 17.7 := by
  rw [low,pw_sub,pw_one hk,exp_div (base_rule hk) (by norm_num)]

theorem pw_gap (hL : Base L) : pw L (-gap L) ≤ 3 * 0.032 := by
  rw [gap,high,show -(1-log 3/L-0.53) = log 3/L + -0.47 by ring,
    pw_add,exp_div hL (by norm_num)]
  exact mul_le_mul_of_nonneg_left (hL.cert 47 100 32 1000 (by decide) (by decide)
    (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num)

end StandardMapModerateThreshold.Rhythm

/-!
## Logarithmic growth of the maximum of consecutive speeds
-/

namespace StandardMapModerateThreshold.Rhythm

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y t L s : ℝ} {i j : ℕ} {hk : 1550 ≤ K k}
variable {T : Set ℝ}

open Zoom (coeff)
open Motion hiding tilt
open Glide
open Slope (Selected)
open Steer (base_rule)
open Decay (slice old label)
open Lens (tr)
open Trial (Wide)
open Relay (value unit unit_one unit_pos)
variable {h : ℕ} {c : ℕ → ℝ}

open Match (tilt)
open Decay (tau scale scale_pos scale_up)

structure Run (hk : 1550 ≤ K k) (x y : ℝ) (i j : ℕ) : Prop where
  upperK : K k ≤ 10000
  sel : Selected hk (slice y x) i j
  pos : 0 < j
  wide : Wide k (coeff k x y) j

def ht (L : ℝ) (c : ℕ → ℝ) (j h : ℕ) := tau L c (j+h)
def inc (L : ℝ) (c : ℕ → ℝ) (j h : ℕ) := ht L c j (h+1)-ht L c j h

variable (H : Run hk x y i j)
include H

theorem Run.first : tilt (coeff k x y) j 0.2 := initial H.sel.1 H.pos

theorem Run.ratio (hh : h < 2212) :
    tilt (coeff k x y) (j+h) (0.247*|coeff k x y (j+h)|) :=
  forward hk H.wide H.first hh

theorem Run.previous (hh : h < 2212) (hs : 1.33 ≤ value k (coeff k x y) (j+h)) :
    tilt (coeff k x y) (j+(h+1)) 1 := by
  have ht := row_pos hk H.wide hh
  rw [← Nat.add_assoc]
  exact (step (H.ratio hh) ht).trans (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ ht).mpr (by rw [one_mul]; exact hs.trans (raw hk _ _))) (abs_nonneg _))

theorem Run.range : ht (base k) (coeff k x y) j 0 ∈ Icc (label i-0.0025) (label i+1.0025) := by
  have hh := H.sel.2
  let T := tr hk x y
  refine ⟨hh.1,?_⟩
  exact hh.2.trans (by change label i + T.portion j + _ ≤ _; linarith only [T.portion_le j])

omit H in
theorem magnitude (hk : 1550 ≤ K k) (h : ℕ) :
    pw (base k) (ht (base k) (coeff k x y) j h) = scale (coeff k x y) (j+h) :=
  Slope.pw_tau (base_rule hk) _ _

omit H in
theorem factor (hk : 1550 ≤ K k) (h : ℕ) :
    pw (base k) (inc (base k) (coeff k x y) j h) * scale (coeff k x y) (j+h) =
      scale (coeff k x y) (j+h+1) := by
  rw [inc,pw_sub,magnitude hk,magnitude hk,div_mul_cancel₀ _ (scale_pos _ _).ne',← add_assoc]

omit H in
theorem lower (hk : 1550 ≤ K k) (ha : tilt (coeff k x y) (j+h) 1) :
    |coeff k x y (j+h)| - 1 ≤ pw (base k) (inc (base k) (coeff k x y) j h) := by
  apply le_of_mul_le_mul_right _ (scale_pos (coeff k x y) (j+h))
  rw [factor hk]
  rw [tilt,one_mul] at ha
  nth_rw 1 [scale]
  rw [max_eq_left ha]
  exact (Match.tilt.bound (s:=1) (by rw [tilt,one_mul]; exact ha)
    (by linarith only)).trans (le_max_left _ _)

omit H in
theorem upper (hk : 1550 ≤ K k) (x y : ℝ) (j : ℕ) (h : ℕ) : inc (base k) (coeff k x y) j h ≤ 1 := by
  rw [← (base_rule hk).iff,pw_one hk]
  apply le_of_mul_le_mul_right _ (scale_pos (coeff k x y) (j+h))
  rw [factor hk]
  have he : |coeff k x y (j+h)| ≤ K k + 2 :=
    v_le (kick_pos (by linarith only [hk])).le _ _
  exact (scale_up _ _).trans (mul_le_mul_of_nonneg_right (by rw [M_eq]; linarith only [he])
    (scale_pos _ _).le)

theorem Run.floor (hh : h < 2212) : 0 ≤ inc (base k) (coeff k x y) j h := by
  rw [← (base_rule hk).iff,pw_zero]
  apply le_of_mul_le_mul_right _ (scale_pos (coeff k x y) (j+h))
  rw [factor hk,one_mul]
  have ha := H.ratio hh
  have hb := ha.bound (t:=0.753*|coeff k x y (j+h)|) (by linarith only)
  unfold tilt at ha
  exact max_le (le_max_right _ _) (le_max_of_le_left
    (by linarith only [ha,hb,abs_nonneg (old (coeff k x y) (j+h))]))

def startRate (_ : ℕ) : ℝ := 0.18

theorem Run.start (hh : h < 12) :
    startRate h ≤ inc (base k) (coeff k x y) j h := by
  have ht : tilt (coeff k x y) (j+h) 1 := by
    cases h with
    | zero =>
      rw [Nat.add_zero]
      exact le_trans H.first (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
    | succ h => exact H.previous (by omega) (le_trans (by norm_num) (H.wide.first h (by omega)).le)
  rw [← (base_rule hk).iff]
  apply le_trans _ (lower hk ht)
  have hv := H.wide.first h (by omega)
  rw [value,lt_div_iff₀ (unit_pos hk)] at hv
  have he : pw (base k) (startRate h-1) ≤ 4.77/1554 :=
    (base_rule hk).cert 41 50 477 155400 (by norm_num) (by norm_num)
      (by decide +kernel) (by norm_num [startRate]) (by norm_num)
  rw [pw_sub,pw_one hk,div_le_iff₀ (by rw [M_eq]; linarith only [hk] : 0 < M k)] at he
  have hu := unit_one hk
  unfold unit at hv hu
  linarith only [he,hv,hu]

end StandardMapModerateThreshold.Rhythm

/-!
## Paying for a small step and its successor from a single count
-/

namespace StandardMapModerateThreshold.Rhythm

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y t u a b L s : ℝ} {i j n m : ℕ} {hk : 1550 ≤ K k}

open Zoom (coeff)
open Motion hiding tilt
open Glide
open Steer (base_rule)
open Relay (value unit_one)

variable {h : ℕ} {c : ℕ → ℝ} {v : ℝ}

open Meter (count count_pay count_mono)
open Pilot (point scoreAll)
open Finset

theorem level_bound {v' : ℝ} (hk : 1550 ≤ K k) (hh : |v| - 1 ≤ pw (base k) s)
    (hv : v' = |v| / (M k/1554)) (ht : s ≤ t)
    (hl : pw (base k) t ≤ M k * u) :
    v' + 0.0499 ≤ 1554 * u + 1.0499 := by
  have hr : 1 ≤ M k / 1554 := unit_one hk
  have hu := hh.trans (((base_rule hk).mono ht).trans hl)
  rw [hv,show 1554*u + 1.0499 = (1554*u+1)+0.0499 by ring]
  apply add_le_add_left
  rw [div_le_iff₀ (zero_lt_one.trans_le hr)]
  linarith only [hr,hu]

def reserve (k : ℝ) (c : ℕ → ℝ) (j i : ℕ) :=
  max 0 (count (value k c (j+(11+i))+0.0499)-3)

def price (k : ℝ) (c : ℕ → ℝ) (j i : ℕ) :=
  min 3 (point k c j i) + reserve k c j i

theorem price_nn (k : ℝ) (c : ℕ → ℝ) (j i : ℕ) : 0 ≤ price k c j i :=
  add_nonneg (le_min (by norm_num) (count_pay.nn _)) (le_max_left _ _)

theorem Run.bill (H : Run hk x y i j) :
    ∑ n ∈ Finset.range 2200, price k (coeff k x y) j n ≤ scoreAll k (coeff k x y) j := by
  let c := coeff k x y
  have ht : reserve k c j 0 = 0 := by
    unfold reserve
    apply max_eq_left
    apply sub_nonpos.mpr
    exact (count_mono (a:=2) (by linarith only [H.wide.first 11 (by decide)] :
      2 ≤ value k (coeff k x y) (j+11)+0.0499)).trans (by norm_num [count])
  have hh (n : ℕ) : (∑ q ∈ Finset.range n, price k c j q)+reserve k c j n =
      ∑ q ∈ Finset.range n, point k c j q := by
    induction n with
    | zero => simpa using ht
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ,← ih,price]
      have he : reserve k c j (n+1) = max 0 (point k c j n-3) := by
        rw [reserve,show 11+(n+1) = 12+n by omega]; rfl
      rw [he]
      rcases le_total (point k c j n) 3 with h|h
      · rw [min_eq_right h,max_eq_left (sub_nonpos.mpr h)]; ring
      rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]; ring
  exact (le_add_of_nonneg_right (show 0 ≤ reserve k c j 2200 from le_max_left _ _)).trans_eq (hh 2200)

theorem thresholds (hk : 1550 ≤ K k) (hK : K k ≤ 10000)
    (hh : |v| - 1 ≤ pw (base k) s) (hv : u = |v| / (M k/1554))
    (ht : s < high (base k)) (hs : 0 ≤ s) :
    ∃ m : ℕ, (m:ℝ)+1 ≤ min 3 (count (u+0.0499)) ∧
      low (base k)-s ≤ m * gap (base k) := by
  let L := base k
  have hL := base_rule hk
  rcases le_total (low L) s with hl|hl
  · have ha := level_bound hk hh hv ht.le (u := 1/3) (by rw [pw_high hk]; exact le_of_eq (by ring))
    refine ⟨0,le_min (by norm_num) ?_,by push_cast; linarith only [hl]⟩
    exact le_trans (b:=count 519.1) (by norm_num [count]) (count_mono (by linarith only [ha]))
  rcases le_total (low L-gap L) s with he|he
  · have ha := level_bound hk hh hv hl (u := 1/17.7) (by rw [pw_low hk]; exact le_of_eq (by ring))
    refine ⟨1,le_min (by norm_num) ?_,by push_cast; linarith only [he]⟩
    exact le_trans (b:=count 88.85) (by norm_num [count]) (count_mono (by linarith only [ha]))
  have ha := level_bound hk hh hv he (u:=1/17.7*(3*0.032)) (by
    rw [sub_eq_add_neg,pw_add,pw_low hk]
    refine (mul_le_mul_of_nonneg_left (pw_gap hL)
      (div_nonneg (by rw [M_eq]; linarith only [hk]) (by norm_num) : 0 ≤ M k/17.7)).trans_eq ?_
    ring)
  refine ⟨2,le_min (by norm_num) ?_,by push_cast; linarith only [hs,low_double hL (base_upper hk hK)]⟩
  exact le_trans (b:=count 9.48) (by norm_num [count]) (count_mono (by linarith only [ha]))

theorem Run.paid (H : Run hk x y i j) (hn : n < 2193)
    (ht : inc (base k) (coeff k x y) j (12+n) < high (base k)) :
    ∃ m : ℕ, (m:ℝ)+1 ≤ price k (coeff k x y) j n ∧
      low (base k)-inc (base k) (coeff k x y) j (12+n) ≤ m * gap (base k) := by
  have hs := H.floor (show 12+n < 2212 by omega)
  rcases le_or_gt 1.33 (value k (coeff k x y) (j+(11+n))) with he|he
  · have hh := H.previous (by omega) he
    rw [show 11+n+1 = 12+n by omega] at hh
    obtain ⟨m,ha,hb⟩ := thresholds hk H.upperK (lower hk hh)
      (u:=value k (coeff k x y) (j+(12+n))) rfl ht hs
    exact ⟨m,ha.trans (le_add_of_nonneg_right (le_max_left _ _)),hb⟩
  refine ⟨2,?_,by push_cast; linarith only [hs,low_double (base_rule hk) (base_upper hk H.upperK)]⟩
  apply le_trans _ (le_add_of_nonneg_left (le_min (by norm_num) (count_pay.nn _)))
  apply le_max_of_le_right
  have ha := count_mono (b:=1.38) (show value k (coeff k x y) (j+(11+n))+0.0499 ≤ 1.38 by
    linarith only [he])
  rw [show count 1.38 = 6 by norm_num [count]] at ha
  push_cast; linarith only [ha]

end StandardMapModerateThreshold.Rhythm
