module

public import StandardMapModerateThreshold.Match.Cone

/-!
# The growth thresholds for selecting steps
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Match

open Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y L : ℝ} {hk : 10000 ≤ K k}

def high (L : ℝ) := 1 - log 2.25/L
def low (L : ℝ) := 1 - log 16/L
def offset (L : ℝ) := log 30/L
def bonus (L : ℝ) := 1+low L-high L
def gap (L : ℝ) := high L-0.56

theorem high_bound (hL : Regime L) : 0.91 ≤ high L ∧ high L ≤ 1 := by
  have hh : log 2.25 = log 3*2-log 2*2 := by
    rw [show (2.25:ℝ) = 3^2/2^2 by norm_num,log_div (by norm_num) (by norm_num),
      log_pow,log_pow]
    push_cast; ring
  rw [high]
  constructor
  · rw [le_sub_comm,div_le_iff₀ hL.pos]
    linarith only [hh,log_two_gt_d9,log_three_lt_d9,hL.base]
  exact sub_le_self _ (div_nonneg (log_nonneg (by norm_num)) hL.pos.le)

theorem gap_size (hL : Regime L) : 0.35 ≤ gap L := by
  unfold gap
  linarith only [(high_bound hL).1]

theorem gap_pos (hL : Regime L) : 0 < gap L := lt_of_lt_of_le (by norm_num) (gap_size hL)

theorem low_bound (hL : Regime L) : 0.56 < low L ∧ low L < high L := by
  have hl : log 16 = 4*log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num,log_pow]
    norm_num
  rw [low,high]
  constructor
  · rw [lt_sub_comm,div_lt_iff₀ hL.pos]
    linarith only [hl,log_two_lt_d9,hL.base]
  exact sub_lt_sub_left (div_lt_div_of_pos_right (log_lt_log (by norm_num) (by norm_num)) hL.pos) _

theorem offset_sum (hL : Regime L) : offset L + low L ∈ Icc 1 1.08 := by
  rw [offset,low,show ∀ x y : ℝ, x+(1-y) = 1+(x-y) by intros;ring,← sub_div]
  have hi := log_le_log (by norm_num : (0:ℝ)<30) (by norm_num : (30:ℝ) ≤ 2*16)
  rw [log_mul (by norm_num) (by norm_num)] at hi
  refine ⟨le_add_of_nonneg_right (div_nonneg
    (sub_nonneg.mpr (log_le_log (by norm_num) (by norm_num))) hL.pos.le),?_⟩
  rw [← le_sub_iff_add_le',div_le_iff₀ hL.pos]
  linarith only [hi,log_two_lt_d9,hL.base]

theorem offset_small (hL : Regime L) : offset L + 0.56 ≤ 1 := by
  have hi := log_le_log (by norm_num : (0:ℝ)<30) (by norm_num : (30:ℝ) ≤ 2^5)
  rw [log_pow] at hi
  push_cast at hi
  rw [offset,← le_sub_iff_add_le,div_le_iff₀ hL.pos]
  linarith only [hi,log_two_lt_d9,hL.base]

theorem bonus_bound (hL : Regime L) : low L ≤ bonus L ∧ bonus L ≤ high L := by
  have ht := log_le_log (by norm_num : (0:ℝ)<2.25^2) (by norm_num : (2.25:ℝ)^2 ≤ 16)
  rw [log_pow] at ht
  push_cast at ht
  unfold bonus
  refine ⟨by linarith only [(high_bound hL).2],?_⟩
  unfold low high
  have hh := div_le_div_of_nonneg_right ht hL.pos.le
  rw [mul_div_assoc] at hh
  linarith only [hh]

theorem low_gap (hL : Regime L) : low L - 3*gap L ≤ -0.32 := by
  have ht := log_le_log (by norm_num : (0:ℝ)<2.25^3) (by norm_num : (2.25:ℝ)^3 ≤ 16)
  rw [log_pow] at ht
  push_cast at ht
  unfold low gap high
  have hh := div_le_div_of_nonneg_right ht hL.pos.le
  rw [mul_div_assoc] at hh
  linarith only [hh]

theorem pw_one (hk : 10000 ≤ K k) : pw (base k) 1 = M k := by rw [pw,mul_one,exp_base hk]

theorem pw_high (hk : 10000 ≤ K k) : pw (base k) (high (base k)) = M k / 2.25 := by
  rw [high,pw_sub,pw_one hk,exp_div (regime hk) (by norm_num)]

theorem pw_low (hk : 10000 ≤ K k) : pw (base k) (low (base k)) = M k / 16 := by
  rw [low,pw_sub,pw_one hk,exp_div (regime hk) (by norm_num)]

theorem pw_gap (hL : Regime L) : pw L (-gap L) ≤ 2.25 * 0.0175 := by
  rw [gap,high,show -(1-log 2.25/L-0.56) = log 2.25/L + -0.44 by ring,
    pw_add,exp_div hL (by norm_num)]
  exact mul_le_mul_of_nonneg_left (hL.pow_cert 11 25 7 400 (by decide) (by decide)
    (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num)

end StandardMapModerateThreshold.Match

/-!
## Logarithms of the outgoing speeds after the record
-/

namespace StandardMapModerateThreshold.Match

open Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y s t u L : ℝ} {c : ℕ → ℝ} {i j h : ℕ} {hk : 10000 ≤ K k}

structure Run (hk : 10000 ≤ K k) (x y : ℝ) (i j : ℕ) : Prop where
  sel : Selected hk (slice y x) i j
  pos : 0 < j
  wide : Wide k (coeff k x y) j

def ht (L : ℝ) (c : ℕ → ℝ) (j h : ℕ) := log |speed c (j+h)| / L
def inc (L : ℝ) (c : ℕ → ℝ) (j h : ℕ) := ht L c j (h+1)-ht L c j h

variable (H : Run hk x y i j)
include H

theorem Run.first : tilt (coeff k x y) j 0.25 := initial H.sel.1 H.pos

theorem Run.ratio (hh : h ≤ 1512) : tilt (coeff k x y) (j+h) 2 :=
  forward hk H.wide H.first hh

theorem Run.nz (hh : h ≤ 1512) : 0 < |speed (coeff k x y) (j+h)| :=
  nonzero (H.ratio hh)

theorem Run.range : ht (base k) (coeff k x y) j 0 ∈ Icc (label i-0.002) (label i+1.002) := by
  rw [ht,Nat.add_zero,speed_record (hk := hk) H.sel.1 H.pos]
  exact H.sel.2

theorem Run.scale (hh : h ≤ 1512) :
    pw (base k) (ht (base k) (coeff k x y) j h) = |speed (coeff k x y) (j+h)| :=
  exp_div (regime hk) (H.nz hh)

theorem Run.factor (hh : h < 1512) :
    pw (base k) (inc (base k) (coeff k x y) j h) * |speed (coeff k x y) (j+h)| =
      |speed (coeff k x y) (j+h+1)| := by
  rw [inc,pw_sub,H.scale hh,H.scale hh.le,div_mul_cancel₀ _ (H.nz hh.le).ne',Nat.succ_eq_add_one,← add_assoc]

theorem Run.lower (hh : h < 1512) (ha : tilt (coeff k x y) (j+h) s) :
    |coeff k x y (j+h)| - s ≤ pw (base k) (inc (base k) (coeff k x y) j h) := by
  apply le_of_mul_le_mul_right _ (H.nz hh.le)
  rw [H.factor hh]
  exact ha.bound (by linarith only)

theorem Run.upper (hh : h < 1512) : inc (base k) (coeff k x y) j h ≤ 1 := by
  rw [← (regime hk).iff,pw_one hk]
  apply le_of_mul_le_mul_right _ (H.nz hh.le)
  rw [H.factor hh,speed_succ]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have he : |coeff k x y (j+h)| ≤ K k + 2 :=
    v_le (kick_pos (by linarith only [hk])).le _ _
  have hl := mul_le_mul_of_nonneg_right he (abs_nonneg (speed (coeff k x y) (j+h)))
  rw [M_eq]
  have hr := H.ratio hh.le
  unfold tilt at hr
  linarith only [hr,hl]

theorem Run.floor (hh : h < 1512) : -0.08 ≤ inc (base k) (coeff k x y) j h := by
  have hv := H.ratio hh
  rw [tilt,Nat.succ_eq_add_one,← add_assoc,old_succ,← H.factor hh] at hv
  rw [← (regime hk).iff]
  apply le_trans ((regime hk).pow_cert (y := 0.5) 2 25 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num))
  apply le_of_mul_le_mul_right _ (H.nz hh.le)
  linarith only [hv]

theorem Run.gain (hh : h < 12) (hu : t+0.25 ≤ atRow k (coeff k x y) j h)
    (ht : pw (base k) (u-1) ≤ t/10000) :
    u ≤ inc (base k) (coeff k x y) j h := by
  have hv := early_tilt hk H.wide H.first hh.le
  have hm : 0 < M k/10000 := Shadow.scale_pos hk
  rw [atRow,value,le_div_iff₀ hm] at hu
  rw [← (regime hk).iff]
  apply le_trans _ (H.lower (by omega) hv)
  rw [pw_sub,pw_one hk,div_le_iff₀ (by rw [M_eq]; linarith only [hk] : 0 < M k)] at ht
  have hr := scale_high hk
  unfold highScale at *
  linarith only [ht,hu,hr]

def startRate (h : ℕ) : ℝ := if h < 4 then 0.1875 else if h < 11 then 0.275 else 0.4375

theorem Run.start (hh : h < 12) :
    startRate h ≤ inc (base k) (coeff k x y) j h := by
  rw [startRate]
  split
  next he =>
    apply H.gain hh (t := 5.75) _
    · exact (regime hk).pow_cert 13 16 575 1000000 (by norm_num) (by norm_num)
        (by decide +kernel) (by norm_num) (by norm_num)
    have ha := H.wide.early h (by omega)
    rw [Decay.gate,ite_eq_left he] at ha
    exact le_trans (by norm_num) ha.le
  next he =>
    split
    next hi =>
      apply H.gain hh (t := 15.75) _
      · exact (regime hk).pow_cert 29 40 1575 1000000 (by norm_num) (by norm_num)
          (by decide +kernel) (by norm_num) (by norm_num)
      have ha := H.wide.early h hi
      rw [Decay.gate,ite_eq_right he] at ha
      exact le_trans (by norm_num) ha.le
    next hn =>
      rw [show h = 11 by omega]
      apply H.gain (by decide) (t := 89.75) _
      · exact (regime hk).pow_cert 9 16 8975 1000000 (by norm_num) (by norm_num)
          (by decide +kernel) (by norm_num) (by norm_num)
      exact le_trans (by norm_num) H.wide.bridge.le

end StandardMapModerateThreshold.Match

/-!
## Paying for low gains from the four depth cutoffs
-/

namespace StandardMapModerateThreshold.Match

open Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y s t u v L : ℝ} {i j n h : ℕ} {hk : 10000 ≤ K k}

open Pressure

theorem level_bound {v' : ℝ} (hk : 10000 ≤ K k) (hh : |v| - 2 ≤ pw (base k) s)
    (hv : v' = |v| / (M k/10000)) (ht : s ≤ t)
    (hl : pw (base k) t ≤ M k * u) :
    v' + 0.00001 ≤ 10000 * u + 2.00001 := by
  have hr : 1 ≤ M k / 10000 := scale_high hk
  have hu := hh.trans (((regime hk).mono ht).trans hl)
  rw [hv,show 10000*u + 2.00001 = (10000*u+2)+0.00001 by ring]
  apply add_le_add_left
  rw [div_le_iff₀ (zero_lt_one.trans_le hr)]
  linarith only [hr,hu]

theorem thresholds (hk : 10000 ≤ K k) (hh : |v| - 2 ≤ pw (base k) s)
    (hv : u = |v| / (M k/10000)) (ht : s < high (base k)) (hs : -0.08 ≤ s) :
    ∃ m : ℕ, count (u+0.00001) = (m:ℝ)+1 ∧
      low (base k)-s ≤ m * gap (base k) := by
  let L := base k
  have hL := regime hk
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  have he : u+0.00001 ≤ 4450 := by
    have ha := level_bound hk hh hv ht.le (u := 1/2.25) (by rw [pw_high hk]; exact le_of_eq (by ring))
    linarith only [ha]
  have ha : u+0.00001 ≤ 630 ∨ low L ≤ s := by
    rcases le_total (low L) s with hl|hl
    · exact Or.inr hl
    have hu := level_bound hk hh hv hl (u := 1/16)
      (by rw [pw_low hk]; exact le_of_eq (by ring))
    exact Or.inl (by linarith only [hu])
  have hb : u+0.00001 ≤ 28 ∨ low L-gap L ≤ s := by
    rcases le_total (low L-gap L) s with hl|hl
    · exact Or.inr hl
    have hu := level_bound hk hh hv hl (u := 2.25*0.0175/16) (by
      rw [sub_eq_add_neg,pw_add,pw_low hk]
      exact (mul_le_mul_of_nonneg_left (pw_gap hL) (by positivity : 0 ≤ M k/16)).trans_eq (by ring))
    exact Or.inl (by linarith only [hu])
  have hc : u+0.00001 ≤ 4 ∨ low L-2*gap L ≤ s := by
    rcases le_total (low L-2*gap L) s with hl|hl
    · exact Or.inr hl
    have hu := level_bound hk hh hv hl (u := (2.25*0.0175)^2/16) (by
      rw [show low L-2*gap L = low L+2*(-gap L) by ring,pw_add,← pw_sq,pw_low hk]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pw_pos _ _).le (pw_gap hL) 2)
        (by positivity : 0 ≤ M k/16)).trans_eq (by ring))
    exact Or.inl (by linarith only [hu])
  rw [count]
  split
  · refine ⟨3,by norm_num,?_⟩
    push_cast
    linarith only [low_gap hL,hs]
  next h =>
    have hf : low (base k)-2*gap (base k) ≤ s := hc.resolve_left h
    split
    · refine ⟨2,by norm_num,?_⟩
      push_cast; linarith only [hf]
    next h =>
      have hf : low (base k)-gap (base k) ≤ s := hb.resolve_left h
      split
      · refine ⟨1,by norm_num,?_⟩
        push_cast; linarith only [hf]
      next h =>
        exact ⟨0,by norm_num,by simpa using sub_nonpos.mpr (ha.resolve_left h)⟩

theorem Run.paid (H : Run hk x y i j) (hn : n < 1498)
    (he : inc (base k) (coeff k x y) j (12+n) < high (base k)) :
    ∃ m : ℕ, points (coeff k x y) j k n = (m:ℝ)+1 ∧
      low (base k) - inc (base k) (coeff k x y) j (12+n) ≤ m * gap (base k) := by
  have hh := show 12+n < 1512 by omega
  apply thresholds hk (H.lower hh (H.ratio hh.le)) _ he (H.floor hh)
  rw [site,value,add_assoc]

end StandardMapModerateThreshold.Match

/-!
## Growth records with a setback at the beginning of the test
-/

namespace StandardMapModerateThreshold.Match

open Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y L : ℝ} {i j n h : ℕ} {hk : 10000 ≤ K k}

open Finset

variable {Y : ℝ} {S P : ℕ → ℝ}

def marker (L : ℝ) (S : ℕ → ℝ) : ℕ → ℝ
  | 0 => S 0 + offset L
  | n+1 => max (S (n+1)) (marker L S n + 0.56)

def levelAt (S : ℕ → ℝ) (i : ℕ) := S (12+i)
def gainAt (S : ℕ → ℝ) (i : ℕ) := levelAt S (i+1)-levelAt S i
def cut (L : ℝ) (S : ℕ → ℝ) (i : ℕ) := marker L S (11+i)
def wait (L : ℝ) (S : ℕ → ℝ) (i : ℕ) := cut L S i + low L - levelAt S i
def target (L : ℝ) (S : ℕ → ℝ) (i : ℕ) := max (levelAt S i) (cut L S i + bonus L)

def Useful (L : ℝ) (S : ℕ → ℝ) (i : ℕ) :=
  high L ≤ gainAt S i ∧ wait L S i ≤ 0

structure Trip (L Y : ℝ) (S P : ℕ → ℝ) : Prop where
  reg : Regime L
  initial : S 0 ∈ Icc (Y-0.002) (Y+1.002)
  step : ∀ h < 1512, S (h+1)-S h ≤ 1
  early : ∀ h < 12, startRate h ≤ S (h+1)-S h
  paid : ∀ n < 1498, gainAt S n < high L →
    ∃ m : ℕ, P n = (m:ℝ)+1 ∧ low L-gainAt S n ≤ m * gap L
  nn : ∀ n, 0 ≤ P n

theorem Run.trip (H : Run hk x y i j) : Trip (base k) (label i) (ht (base k) (coeff k x y) j)
    (Pressure.points (coeff k x y) j k) := by
  refine ⟨regime hk,H.range,fun _ => H.upper,fun _ => H.start,?_,fun _ => Pressure.count_pay.nn _⟩
  intro n hn
  rw [gainAt,levelAt,levelAt,← add_assoc]
  exact H.paid hn

theorem cut_step (L : ℝ) (S : ℕ → ℝ) (n : ℕ) :
    cut L S (n+1) = max (levelAt S n) (cut L S n + 0.56) := by
  rw [cut,← add_assoc,marker,cut,levelAt,show 11+n+1 = 12+n by omega]

theorem marker_ge (hL : Regime L) (S : ℕ → ℝ) (i : ℕ) : S i ≤ marker L S i := by
  cases i with
  | zero => exact le_add_of_nonneg_right (div_nonneg (log_nonneg (by norm_num)) hL.pos.le)
  | succ i => rw [marker]; exact le_max_left _ _

theorem marker_step (L : ℝ) (S : ℕ → ℝ) (h : i ≤ n) :
    marker L S i + ((n:ℝ)-i)*0.56 ≤ marker L S n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [Nat.cast_succ,marker]
    apply le_max_of_le_right
    linarith only [ih]

theorem marker_start (L : ℝ) (S : ℕ → ℝ) (i : ℕ) :
    S 0 + offset L + i*0.56 ≤ marker L S i := by
  simpa only [marker,Nat.cast_zero,sub_zero] using marker_step L S (Nat.zero_le i)

variable (H : Trip L Y S P)
include H

theorem Trip.top (hn : n ≤ 1512) : S n ≤ S 0 + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]; linarith only [ih (by omega),H.step n hn]

theorem Trip.cap (hn : n ≤ 1512) (hp : 1 ≤ n) : marker L S n ≤ S 0 + n := by
  induction n, hp using Nat.le_induction with
  | base =>
    rw [marker,marker]
    exact max_le (H.top hn) (by push_cast; linarith only [offset_small H.reg])
  | succ n _ ih =>
    rw [marker]
    exact max_le (H.top hn) (by rw [Nat.cast_succ]; linarith only [ih (by omega)])

theorem Trip.entry : target L S 0 ≤ Y+13.002 := by
  have h₁ := H.top (by decide : 12 ≤ 1512)
  have h₂ := H.cap (by decide : 11 ≤ 1512) (by decide)
  have h₃ := (bonus_bound H.reg).2.trans (high_bound H.reg).2
  norm_num at h₁ h₂
  change max (S 12) (marker L S 11 + bonus L) ≤ _
  exact max_le (by linarith only [h₁,H.initial.2]) (by linarith only [h₂,h₃,H.initial.2])

theorem Trip.start_wait : wait L S 0 ≤ 4.2 := by
  have ht (i : ℕ) (hi : i ≤ 11) :
      marker L S i - S i ≤ offset L + ∑ n ∈ range i, (0.56-startRate n) := by
    induction i with
    | zero => simp [marker]
    | succ i ih =>
      have hpos : 0 ≤ offset L := div_nonneg (log_nonneg (by norm_num)) H.reg.pos.le
      have hs (j : ℕ) : 0 ≤ 0.56-startRate j := by unfold startRate; split_ifs <;> norm_num
      rw [sub_le_iff_le_add,marker]
      apply max_le (le_add_of_nonneg_left (add_nonneg hpos (sum_nonneg fun n _ => hs n)))
      rw [sum_range_succ]
      linarith only [ih (by omega),H.early i (by omega)]
  have hs := ht 11 le_rfl
  have he := H.early 11 (by decide)
  norm_num [sum_range_succ,startRate] at hs he
  change marker L S 11 + low L - S 12 ≤ _
  linarith only [hs,he,(offset_sum H.reg).2]

end StandardMapModerateThreshold.Match

/-!
## How many steps meet both growth requirements
-/

namespace StandardMapModerateThreshold.Match

open Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {s L : ℝ} {i n h : ℕ}

open Finset
open scoped Classical

variable {Y : ℝ} {S P : ℕ → ℝ}

def debt (L : ℝ) (S : ℕ → ℝ) (i : ℕ) := ⌈wait L S i / gap L⌉₊

theorem debt_ge (hL : Regime L) (S : ℕ → ℝ) (n : ℕ) :
    wait L S n ≤ debt L S n * gap L := (div_le_iff₀ (gap_pos hL)).mp (Nat.le_ceil _)

theorem debt_le (hL : Regime L) (hw : wait L S i ≤ (n:ℝ)*gap L) :
    debt L S i ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ (gap_pos hL)).mpr hw)

theorem debt_hi (hL : Regime L) (hi : high L ≤ gainAt S i) :
    wait L S (i+1) ≤ max 0 (wait L S i-gap L) := by
  rw [wait,cut_step,← max_add_add_right,← max_sub_sub_right]
  apply max_le
  · apply le_max_of_le_left
    unfold gainAt at hi
    linarith only [hi,(low_bound hL).2]
  apply le_max_of_le_right
  unfold wait gap
  unfold gainAt at hi
  linarith only [hi]

theorem debt_lo (hL : Regime L) (he : low L - gainAt S i ≤ n * gap L) :
    debt L S (i+1) ≤ debt L S i + n := by
  apply debt_le hL
  rw [wait,cut_step,← max_add_add_right,← max_sub_sub_right,Nat.cast_add,add_mul]
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (debt L S i)) (gap_pos hL).le
  have hd := debt_ge hL S i
  unfold wait at hd
  unfold gainAt at he
  exact max_le (by linarith only [he,hn]) (by linarith only [he,hd,(low_bound hL).1])

theorem debt_drop (hL : Regime L) (hi : high L ≤ gainAt S i) (he : 0 < wait L S i) :
    debt L S (i+1)+1 ≤ debt L S i := by
  have hl : 0 < debt L S i := Nat.ceil_pos.mpr (div_pos he (gap_pos hL))
  suffices hh : debt L S (i+1) ≤ debt L S i - 1 by omega
  apply debt_le hL
  apply (debt_hi hL hi).trans
  refine max_le (mul_nonneg (Nat.cast_nonneg _) (gap_pos hL).le) ?_
  rw [Nat.cast_sub hl,Nat.cast_one,sub_mul,one_mul]
  exact sub_le_sub_right (debt_ge hL S i) _

def good (L : ℝ) (S : ℕ → ℝ) := (range 1498).filter (Useful L S)
def bad (L : ℝ) (S : ℕ → ℝ) := (range 1498).filter fun i => ¬ Useful L S i

variable (H : Trip L Y S P)
include H

theorem Trip.single (hi : i < 1498) :
    (debt L S (i+1) : ℝ) + (if Useful L S i then 0 else 1) ≤ debt L S i + P i := by
  rcases le_or_gt (high L) (gainAt S i) with hh|hh
  · by_cases he : Useful L S i
    · have ht : debt L S (i+1) ≤ 0 := debt_le H.reg ((debt_hi H.reg hh).trans
        (by simp [sub_nonpos.mpr (he.2.trans (gap_pos H.reg).le)]))
      rw [ite_eq_left he,Nat.eq_zero_of_le_zero ht,Nat.cast_zero,zero_add]
      exact add_nonneg (Nat.cast_nonneg _) (H.nn _)
    rw [ite_eq_right he]
    have hn : 0 < wait L S i := lt_of_not_ge fun hw => he ⟨hh,hw⟩
    exact le_trans (by exact_mod_cast debt_drop H.reg hh hn) (le_add_of_nonneg_right (H.nn _))
  obtain ⟨n,he,hl⟩ := H.paid i hi hh
  rw [ite_eq_right (show ¬Useful L S i from fun h => hh.not_ge h.1),he,← add_assoc]
  exact add_le_add_left (by exact_mod_cast debt_lo H.reg hl) _

theorem Trip.unavailable : ((bad L S).card:ℝ) ≤ 12 + ∑ i ∈ range 1500, P i := by
  have hb : debt L S 0 ≤ 12 := debt_le H.reg (by
    push_cast; linarith only [H.start_wait,gap_size H.reg])
  have h₀ : ∀ n ≤ 1498, (debt L S n:ℝ) + ∑ i ∈ range n, (if Useful L S i then (0:ℝ) else 1)
      ≤ 12 + ∑ i ∈ range n, P i := by
    intro n hn
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ]
      linarith only [ih (by omega),H.single (by omega : n < 1498)]
  have hh := h₀ 1498 le_rfl
  have he : ((bad L S).card:ℝ) = ∑ i ∈ range 1498, (if Useful L S i then (0:ℝ) else 1) := by
    rw [bad,← sum_boole (R := ℝ)]
    simp only [ite_not]
  rw [he]
  have ht := sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 1498 ≤ 1500))
    (fun i _ _ => H.nn i)
  linarith only [ht,hh,Nat.cast_nonneg (α := ℝ) (debt L S 1498)]

theorem Trip.useful : 1486 ≤ ((good L S).card : ℝ) + ∑ i ∈ range 1500, P i := by
  have hh : (good L S).card + (bad L S).card = 1498 :=
    (card_filter_add_card_filter_not (s := range 1498) (Useful L S)).trans (card_range _)
  have hu : ((good L S).card:ℝ) + (bad L S).card = 1498 := by exact_mod_cast hh
  linarith only [hu,H.unavailable]

end StandardMapModerateThreshold.Match
