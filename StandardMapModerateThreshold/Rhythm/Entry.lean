module

public import StandardMapModerateThreshold.Rhythm.Cross

/-!
# Selecting the tests five positions apart, in either orientation
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Rhythm

open Later Zoom Glide Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {x y a L : ℝ} {i j n h : ℕ}

open Finset

variable {Y : ℝ} {S T P Q : ℕ → ℝ}

def sum (P Q : ℕ → ℝ) :=
  (∑ i ∈ range 2200, P i) + (∑ i ∈ range 2200, Q i)

/-- In the comparable case halve the physical test interval. -/
def adjust (L x y : ℝ) :=
  if pw L x ≤ 10*pw L y then x + log 2/L else x

theorem adjust_range (hL : Base L) (x y : ℝ) : adjust L x y ∈ Icc x (x+0.1) := by
  unfold adjust
  have hp : 0 < L := by linarith only [hL.log]
  split
  · exact ⟨le_add_of_nonneg_right (by positivity),add_le_add_right
      ((div_le_iff₀ hp).mpr (by linarith only [hL.log,log_two_lt_d9])) _⟩
  exact ⟨le_rfl,by linarith only⟩

/-- Clip the larger height at half a guaranteed step above the smaller one. -/
def top (L : ℝ) (S T : ℕ → ℝ) (i j : ℕ) :=
  min (adjust L (max (levelAt S (i+1)) (levelAt T (j+1)))
      (min (levelAt S (i+1)) (levelAt T (j+1))))
    (min (levelAt S (i+1)) (levelAt T (j+1)) + high L/2)

theorem top_symm (L : ℝ) (S T : ℕ → ℝ) (i j : ℕ) :
    top L S T i j = top L T S j i := by
  rw [top,top,max_comm,min_comm (levelAt S _)]

theorem top_range (hL : Base L) (hh : Near L S T i j) (hi : i ∈ good L S) :
    levelAt S i + high L ≤ top L S T i j ∧
      top L S T i j ≤ levelAt S (i+1) + high L/2 := by
  have he := (good_spec hi).2.1
  unfold gainAt at he
  have hd := (high_bound hL).1
  unfold top
  rw [← min_add_add_right]
  constructor
  · exact le_min (le_trans (le_max_of_le_left (by linarith only [he])) (adjust_range hL _ _).1)
      (le_min (by linarith only [he,hd]) (by linarith only [hh.1]))
  exact min_le_of_right_le (min_le_left _ _)

structure Pairing (L : ℝ) (S T P Q : ℕ → ℝ) (f g : ℕ → ℕ) : Prop where
  one : ∀ n : ℕ, 5*n+sum P Q < 2150 → f n ∈ good L S
  two : ∀ n : ℕ, 5*n+sum P Q < 2150 → g n ∈ good L T
  close : ∀ n : ℕ, 5*n+sum P Q < 2150 →
    Near L S T (f n) (g n)
  skip : ∀ n : ℕ, 5*(↑(n+1:ℕ):ℝ)+sum P Q < 2150 →
    top L S T (f n) (g n) + (5*high L-high L/2) ≤ top L S T (f (n+1)) (g (n+1))

theorem orientation (H : Trip L Y S P) (G : Trip L Y T Q)
    (he : target L S 2193 ≤ target L T 2193) :
    ∃ f g, Pairing L S T P Q f g := by
  let A := paired L S T
  have hA := paired_sub L S T
  let f := fun n : ℕ => dates A (5*n)
  have ht (n : ℕ) (hn : 5*(n:ℝ)+sum P Q < 2150) : 5*n < A.card := by
    have hh : 5*(n:ℝ) < (A.card:ℝ) := by
      have ha : 2150 ≤ (A.card:ℝ)+sum P Q := count H G he
      linarith only [ha,hn]
    exact_mod_cast hh
  have hm (n : ℕ) (hn : 5*(n:ℝ)+sum P Q < 2150) :
      ∃ j ∈ good L T, Near L S T (f n) j ∧ levelAt S (f n+1) ≤ levelAt T (j+1) + high L/2 :=
    mate G (date_mem (ht n hn))
  choose! g hg hc using hm
  refine ⟨f,g,fun n hn => order hA (ht n hn),hg,fun n hn => (hc n hn).1,?_⟩
  intro n hn
  have hs := ht (n+1) hn
  rw [Nat.mul_succ] at hs
  have hh := gaps H.reg hA hs
  rw [← Nat.mul_succ] at hh
  have hu : 5*(n:ℝ)+sum P Q < 2150 := by push_cast at hn; linarith only [hn]
  have hb := (hc (n+1) hn).2
  change aim L S (f n) + _ ≤ aim L S (f (n+1)) at hh
  unfold aim at hh
  push_cast at hh
  have hu' := (top_range H.reg (hc n hu).1 (order hA (ht n hu))).2
  have hs' : levelAt S (f (n+1)+1) ≤ top L S T (f (n+1)) (g (n+1)) := by
    rw [top,← min_add_add_right]
    exact le_min ((le_max_left _ _).trans (adjust_range H.reg _ _).1) (le_min (by linarith only [(high_bound H.reg).1]) hb)
  linarith only [hu',hh,hs']

theorem pairing (H : Trip L Y S P) (G : Trip L Y T Q) : ∃ f g, Pairing L S T P Q f g := by
  rcases le_total (target L S 2193) (target L T 2193) with he|he
  · exact orientation H G he
  obtain ⟨g,f,h⟩ := orientation G H he
  have hh : sum P Q = sum Q P := add_comm _ _
  refine ⟨f,g,?_,?_,?_,?_⟩
  · rw [hh]; exact h.two
  · rw [hh]; exact h.one
  · intro n hn
    rw [hh] at hn
    exact ⟨(h.close n hn).2,(h.close n hn).1⟩
  intro n hn
  rw [hh] at hn
  rw [top_symm,top_symm L S T]; exact h.skip n hn

theorem end_bounds (H : Trip L Y S P) (hi : i ∈ good L S) :
    levelAt S (i+1) ∈ Icc (Y+7) (Y+2211.0025) := by
  obtain ⟨ht,hu⟩ := good_spec hi
  have hl := start_aim H.reg H.initial.1 hu
  unfold aim at hl
  refine ⟨by linarith only [hl,(high_bound H.reg).1],?_⟩
  have he : 12+(i+1) ≤ 2210 := by omega
  have hg := H.top (by omega : 12+(i+1) ≤ 2212)
  have hh : ((12+(i+1):ℕ):ℝ) ≤ 2210 := by exact_mod_cast he
  unfold levelAt
  linarith only [hh,hg,H.initial.2]

end StandardMapModerateThreshold.Rhythm

/-!
## Converting matched heights to ordered interval lengths
-/

namespace StandardMapModerateThreshold.Rhythm

open Later Zoom Glide Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open Decay (label)
open Slope (exp_div mesh)
open Steer (base_rule)
open Trial (Duo matched)
open Pilot (loss)
open scoped Topology ENNReal

variable {k x y s t a b L : ℝ} {d : ℕ → ℝ} {i j n h l : ℕ} {hk : 1550 ≤ K k}
variable {S T P Q : ℕ → ℝ} {f g : ℕ → ℕ} {Y : ℝ}

def spacing (L : ℝ) := 141*pw L (-4.5)

def length (L w : ℝ) := 18*pw L (-w)
def minimum (L Y : ℝ) := pw L (-Y-2212)

theorem spacing_pos (L : ℝ) : 0 < spacing L := mul_pos (by norm_num) (pw_pos _ _)
theorem spacing_small (hL : Base L) : spacing L ≤ 6.5e-13 := by
  have he : pw L (-4.5) ≤ 1/220000000000000 := hL.cert 9 2 1 220000000000000
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [spacing]; linarith only [he]

theorem size_pos (L w : ℝ) : 0 < length L w := mul_pos (by norm_num) (pw_pos _ _)

theorem skip_step (hL : Base L) (he : a+(5*high L-high L/2) ≤ b) :
    1.0001 * length L b ≤ spacing L * length L a := by
  have ht : pw L (-b) ≤ pw L (-4.5+ (-a) + 4.5*(log 3/L)) := by
    apply hL.mono
    unfold high at he
    linarith only [he]
  have hs : pw L (4.5*(log 3/L)) ≤ 140.4 := by
    rw [← sq_le_sq₀ (pw_pos _ _).le (by norm_num),pw_sq,show (2:ℝ)*(4.5*(log 3/L)) =
      ↑(9:ℕ)*(log 3/L) by push_cast; ring,pw_nat,exp_div hL (by norm_num)]
    norm_num
  rw [pw_add,pw_add] at ht
  rw [length,length,spacing]
  have hp := mul_pos (pw_pos L (-4.5)) (pw_pos L (-a))
  linarith only [ht,hp,mul_le_mul_of_nonneg_left hs hp.le]

theorem top_bounds (H : Trip L Y S P) (G : Trip L Y T Q) (hi : i ∈ good L S)
    (hj : j ∈ good L T) : top L S T i j ∈ Icc (Y+7) (Y+2211.11) := by
  refine ⟨le_min ((le_max_of_le_left (end_bounds H hi).1).trans (adjust_range H.reg _ _).1) ?_,
    min_le_of_left_le ((adjust_range H.reg _ _).2.trans
      ((add_le_add_left (max_le (end_bounds H hi).2 (end_bounds G hj).2) _).trans
      (by linarith only)))⟩
  exact (le_min (end_bounds H hi).1 (end_bounds G hj).1).trans
    (le_add_of_nonneg_right (by linarith only [(high_bound H.reg).1]))

theorem min_size (hL : Base L) (hw : s ≤ Y+2211.11) :
    minimum L Y ≤ length L s :=
  (hL.mono (show -Y-2212 ≤ -s by linarith only [hw])).trans
    (le_mul_of_one_le_left (pw_pos _ _).le (by norm_num))

theorem max_size (h : Duo hk x t a b i j l) (hw : label i+7 ≤ s) :
    length (base k) s ≤ 0.001*(b-a) := by
  have hr := base_rule hk
  apply le_of_mul_le_mul_right _ h.pair.initial_pos
  have hd : length (base k) s * Decay.initial k (Decay.slice x t) j l ≤ pw (base k) (-5) := by
    apply (mul_le_mul_of_nonneg_left h.pair.scale.2 (size_pos _ _).le).trans
    rw [length,mul_assoc,← pw_add]
    apply le_trans (b:=18*pw (base k) (-6)) (mul_le_mul_of_nonneg_left (hr.mono (by linarith only [hw])) (by norm_num))
    exact (by linarith only [Slope.bound_power hr (by norm_num : (-6:ℝ)+1 ≤ -5),pw_pos (base k) (-6)])
  have he : pw (base k) (-5) ≤ 0.0000001 :=
    hr.cert 3 1 1 10000000 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [mul_assoc 0.001]
  linarith only [h.size.1,hd,he]

def history (k x y : ℝ) (j : ℕ) := ht (base k) (coeff k x y) j

def pairedHeight (k x y : ℝ) (j l n h : ℕ) :=
  top (base k) (history k x y j) (history k x (mirror k x y) l) n h

def Local (hk : 1550 ≤ K k) := ∀ ⦃x t a b y : ℝ⦄ ⦃i j l n h : ℕ⦄,
    Duo hk x t a b i j l → y ∈ Ico a b → matched k x j l y →
    n ∈ good (base k) (history k x y j) → h ∈ good (base k) (history k x (mirror k x y) l) →
    Near (base k) (history k x y j) (history k x (mirror k x y) l) n h →
    Pilot.test k x a b j l y (3*mesh (base k) i) (spacing (base k))
      (length (base k) (pairedHeight k x y j l n h))

theorem runs (hu : K k ≤ 10000) (h : Duo hk x t a b i j l) (hy : y ∈ Ico a b) (hs : matched k x j l y) :
    Run hk x y i j ∧ Run hk x (mirror k x y) i l :=
  ⟨⟨hu,h.neg.select (Ico_subset_Icc_self hy),h.neg.seed.positive,hs.1⟩,
    ⟨hu,h.pos.select (flip_mem k x (Ico_subset_Icc_self hy)),h.pos.seed.positive,hs.2.1⟩⟩

theorem Local.exclusions (hu : K k ≤ 10000) (hl : Local hk) : Pilot.Exclusions hk := by
  intro x t a b i j l h
  refine ⟨minimum (base k) (label i),spacing (base k),pw_pos _ _,spacing_pos _,?_⟩
  intro y hy hs
  obtain ⟨h₁,h₂⟩ := runs hu h hy hs
  obtain ⟨f,g,hp⟩ := pairing h₁.trip h₂.trip
  have he : sum (price k (coeff k x y) j) (price k (coeff k x (mirror k x y)) l) ≤
      Pilot.loss k x j l y := add_le_add h₁.bill h₂.bill
  have trans {d : ℝ} (hn : d+Pilot.loss k x j l y < 2150) :=
    lt_of_le_of_lt (add_le_add_right he d) hn
  let w := fun n => pairedHeight k x y j l (f n) (g n)
  have hw (n : ℕ) (hn : 5*(n:ℝ)+Pilot.loss k x j l y < 2150) :
      w n ∈ Icc (label i + 7) (label i+2211.11) :=
    top_bounds h₁.trip h₂.trip (hp.one n (trans hn)) (hp.two n (trans hn))
  refine ⟨fun n => length (base k) (w n),fun n hn => min_size (base_rule hk) (hw n hn).2,
    fun hn => max_size h (hw 0 (by simpa using hn)).1,
    fun n hn => skip_step (base_rule hk) (hp.skip n (trans hn)),?_⟩
  exact fun n hn => hl h hy hs (hp.one n (trans hn)) (hp.two n (trans hn)) (hp.close n (trans hn))

end StandardMapModerateThreshold.Rhythm

/-!
## Speed bounds at and before each selected step
-/

namespace StandardMapModerateThreshold.Rhythm

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y r L : ℝ} {i j n m : ℕ} {hk : 1550 ≤ K k}

open Zoom (coeff speedAt)
open Motion hiding tilt
open Glide
open Slope (exp_div)
open Steer (base_rule)
open Decay (slice speed old old_succ)
open Lens (record_bound)

variable {h l : ℕ} {c d : ℕ → ℝ}

open Decay (scale scale_pos)
open Lens (weight)

def date (j n : ℕ) := j + (12+n)
def row (k x y : ℝ) (m i : ℕ) :=
  acc (weight k x y) m - acc (weight k x y) (i+1)

def amp (k x y : ℝ) (m i : ℕ) := 17.7/M k * pw (base k) (-0.511 * row k x y m i)

def decay (k x y : ℝ) (m i : ℕ) := pw (base k) (-0.019 * row k x y m i)

def gauge (k x y : ℝ) (m i : ℕ) := max (decay k x y m i) 0.05

theorem row_weights (hk : 1550 ≤ K k) (x y : ℝ) : Slope.Walls (base k) (coeff k x y) (weight k x y) :=
  Slope.orbit_rows hk (slice y x)

theorem upper_acc (H : Slope.Walls L d c) (j n : ℕ) : acc c (j+n) ≤ acc c j + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,acc_succ,Nat.cast_succ]
    linarith only [H.hi (j+n),ih]

theorem row_amp (hk : 1550 ≤ K k) (x y : ℝ) (m i : ℕ) :
    amp k x y m i = pw (base k) (-low (base k) - 0.511 * row k x y m i) := by
  rw [sub_eq_add_neg,pw_add,pw_neg,pw_low hk,inv_div,amp,neg_mul]

theorem row_padding (hk : 1550 ≤ K k) (x y : ℝ) (i : ℕ) :
    0.511 * (1 - weight k x y i) + log 20 / base k ≤ offset (base k) + 0.209 := by
  have h : log 20 / base k ≤ offset (base k) := div_le_div_of_nonneg_right
    (log_le_log (by norm_num) (by norm_num : (20:ℝ) ≤ 24)) (base_rule hk).pos.le
  linarith only [h,(row_weights hk x y).lo i]

structure Entry (k x y : ℝ) (m : ℕ) : Prop where
  hi : 1550 ≤ K k
  nz : 0 < |speed (coeff k x y) m|
  lo : |speed (coeff k x y) (m+1)| ≤ M k * |speed (coeff k x y) m|
  fast : M k * |speed (coeff k x y) m| ≤ 3 * |speed (coeff k x y) (m+1)|
  before : ∀ i < m, |speed (coeff k x y) i| ≤ |speed (coeff k x y) m| * amp k x y m i * gauge k x y m i

variable (H : Run hk x y i j) (hg : n ∈ good (base k) (history k x y j))
include hg

theorem pick :
    high (base k) ≤ inc (base k) (coeff k x y) j (12+n) ∧
    marker (base k) (history k x y j) (11+n) + low (base k) ≤
      history k x y j (12+n) := by
  have hv := (good_spec hg).2
  have hr := hv.1
  rw [gainAt,levelAt,levelAt,← add_assoc] at hr
  exact ⟨hr,sub_nonpos.mp hv.2⟩

omit hg in
theorem current (hk : 1550 ≤ K k) (hs : 0 < inc (base k) (coeff k x y) j h) :
    scale (coeff k x y) (j+(h+1)) = |speed (coeff k x y) (j+(h+1))| := by
  have hu : scale (coeff k x y) (j+h) < scale (coeff k x y) (j+(h+1)) := by
    rw [← magnitude hk,← magnitude hk,← not_le,(base_rule hk).iff]
    exact not_le.mpr (sub_pos.mp hs)
  apply max_eq_left
  suffices he : |old (coeff k x y) (j+(h+1))| < scale (coeff k x y) (j+(h+1)) from
    ((lt_max_iff.mp he).resolve_right (lt_irrefl _)).le
  apply lt_of_le_of_lt _ hu
  rw [← Nat.add_assoc,old_succ]
  exact le_max_left _ _

theorem at_pick (hk : 1550 ≤ K k) :
    scale (coeff k x y) (date j n) = |speed (coeff k x y) (date j n)| ∧
    scale (coeff k x y) (date j n+1) = |speed (coeff k x y) (date j n+1)| := by
  obtain ⟨ht,hw⟩ := pick hg
  have hl : 0 < low (base k) := lt_trans (by norm_num) (low_bound (base_rule hk)).1
  have hh := marker_ge (base_rule hk) (history k x y j) (11+n)
  constructor
  · rw [date,show 12+n = 11+n+1 by omega]
    apply current hk
    rw [inc,show 11+n+1 = 12+n by omega]
    exact sub_pos.mpr ((lt_of_le_of_lt hh (lt_add_of_pos_right _ hl)).trans_le hw)
  rw [date,add_assoc]
  exact current hk (hl.trans_le ((low_bound (base_rule hk)).2.le.trans ht))

include H
omit H in
theorem follow (hk : 1550 ≤ K k) (hl : l ≤ 11+n) :
    |speed (coeff k x y) (j+l)| ≤ |speed (coeff k x y) (date j n)| *
      amp k x y (date j n) (j+l) * decay k x y (date j n) (j+l) := by
  have hn := (good_spec hg).1
  have hs := (pick hg).2
  have ha := marker_step (base k) (history k x y j) hl
  have hb := marker_ge (base_rule hk) (history k x y j) l
  have hr : row k x y (date j n) (j+l) ≤ ((11+n:ℕ):ℝ)-l := by
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le hl
    have h := upper_acc (row_weights hk x y) (j+l+1) r
    rw [show j+l+1+r = date j n by unfold date; omega] at h
    rw [row,e,Nat.cast_add]
    linarith only [h]
  apply (show |speed (coeff k x y) (j+l)| ≤ scale (coeff k x y) (j+l) from le_max_left _ _).trans
  rw [← (at_pick hg hk).1,date,← magnitude hk,← magnitude hk,
    row_amp hk,decay,← pw_add,← pw_add]
  apply (base_rule hk).mono
  change history k x y j l ≤ history k x y j (12+n)+_+_
  unfold date at hr
  linarith only [ha,hb,hr,hs,Nat.cast_le (α:=ℝ) |>.mpr hl]

theorem Run.prefix (hl : l < j) :
    |speed (coeff k x y) l| ≤ |speed (coeff k x y) (date j n)| *
      amp k x y (date j n) l * 0.05 := by
  have hn := (good_spec hg).1
  have hs := (pick hg).2
  have ht : |speed (coeff k x y) l| ≤ speedAt k x y j * Lens.envelope k x y j l :=
    (le_max_left _ _).trans (record_bound (hk := hk) H.sel.1 hl.le)
  apply ht.trans
  rw [show (0.05:ℝ) = pw (base k) (-(log 20 / base k)) by
        rw [pw_neg,exp_div (base_rule hk) (by norm_num)]; norm_num,
    show speedAt k x y j = pw (base k) (history k x y j 0) from (magnitude (x:=x) (y:=y) (j:=j) hk 0).symm,
    ← (at_pick hg hk).1,date,← magnitude hk,row_amp hk,Lens.envelope,← pw_add,← pw_add,← pw_add]
  apply (base_rule hk).mono
  have ha := marker_start (base k) (history k x y j) (11+n)
  have hb := upper_acc (row_weights hk x y) j (12+n)
  change history k x y j 0 + _ ≤ history k x y j (12+n)+_+_
  rw [row,acc_succ]
  push_cast at ha hb
  linarith only [hs,ha,hb,row_padding hk x y l,Nat.cast_nonneg (α:=ℝ) n]

theorem Run.entry : Entry k x y (date j n) := by
  obtain ⟨hh,he⟩ := at_pick hg hk
  have hp := lt_of_lt_of_eq (scale_pos _ _) hh
  have hu := (base_rule hk).mono (upper hk x y j (12+n))
  have ht := (base_rule hk).mono (pick hg).1
  rw [pw_one hk] at hu
  rw [pw_high hk] at ht
  have hf : pw (base k) (inc (base k) (coeff k x y) j (12+n)) *
      |speed (coeff k x y) (date j n)| = |speed (coeff k x y) (date j n+1)| := by
    rw [← hh,← he,date,factor hk]
  refine ⟨hk,hp,hf.symm.le.trans (mul_le_mul_of_nonneg_right hu hp.le),?_,?_⟩
  · rw [← hf,← div_le_iff₀' (by norm_num : (0:ℝ)<3),mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right ht hp.le
  intro l hl
  rcases lt_or_ge l j with hj|hj
  · exact (H.prefix hg hj).trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (mul_nonneg hp.le (by
        have : 0 < M k := by rw [M_eq]; linarith only [hk]
        exact mul_nonneg (by positivity) (pw_pos _ _).le)))
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hj
  apply le_trans (follow hg hk _)
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _)
      (mul_nonneg hp.le (by
        have : 0 < M k := by rw [M_eq]; linarith only [hk]
        exact mul_nonneg (by positivity) (pw_pos _ _).le))
  unfold date at hl
  omega

end StandardMapModerateThreshold.Rhythm
