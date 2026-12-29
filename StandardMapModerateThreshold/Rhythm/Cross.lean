module

public import StandardMapModerateThreshold.Rhythm.Charges

/-!
# Growth records with a setback at the beginning of the test
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Rhythm

open Later Zoom Glide Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open Decay (label)
open scoped Topology ENNReal

variable {k x y L : ℝ} {i j n h : ℕ} {hk : 1550 ≤ K k}

open Finset

variable {Y : ℝ} {S P : ℕ → ℝ}

def marker (L : ℝ) (S : ℕ → ℝ) : ℕ → ℝ
  | 0 => S 0 + offset L
  | n+1 => max (S (n+1)) (marker L S n + 0.53)

def levelAt (S : ℕ → ℝ) (i : ℕ) := S (12+i)
def gainAt (S : ℕ → ℝ) (i : ℕ) := levelAt S (i+1)-levelAt S i
def cut (L : ℝ) (S : ℕ → ℝ) (i : ℕ) := marker L S (11+i)
def wait (L : ℝ) (S : ℕ → ℝ) (i : ℕ) := cut L S i + low L - levelAt S i
def target (L : ℝ) (S : ℕ → ℝ) (i : ℕ) := max (levelAt S i) (cut L S i + bonus L)

def Useful (L : ℝ) (S : ℕ → ℝ) (i : ℕ) :=
  high L ≤ gainAt S i ∧ wait L S i ≤ 0

structure Trip (L Y : ℝ) (S P : ℕ → ℝ) : Prop where
  reg : Base L
  initial : S 0 ∈ Icc (Y-0.0025) (Y+1.0025)
  step : ∀ h < 2212, S (h+1)-S h ≤ 1
  early : ∀ h < 12, startRate h ≤ S (h+1)-S h
  paid : ∀ n < 2193, gainAt S n < high L →
    ∃ m : ℕ, (m:ℝ)+1 ≤ P n ∧ low L-gainAt S n ≤ m * gap L
  nn : ∀ n, 0 ≤ P n

theorem Run.trip (H : Run hk x y i j) : Trip (base k) (label i) (ht (base k) (coeff k x y) j)
    (price k (coeff k x y) j) := by
  refine ⟨Steer.base_rule hk,H.range,fun h _ => upper hk _ _ _ h,fun _ => H.start,?_,fun _ => price_nn _ _ _ _⟩
  intro n hn
  rw [gainAt,levelAt,levelAt,← add_assoc]
  exact H.paid hn

theorem cut_step (L : ℝ) (S : ℕ → ℝ) (n : ℕ) :
    cut L S (n+1) = max (levelAt S n) (cut L S n + 0.53) := by
  rw [cut,← add_assoc,marker,cut,levelAt,show 11+n+1 = 12+n by omega]

theorem marker_ge (hL : Base L) (S : ℕ → ℝ) (i : ℕ) : S i ≤ marker L S i := by
  cases i with
  | zero => exact le_add_of_nonneg_right (div_nonneg (log_nonneg (by norm_num)) hL.pos.le)
  | succ i => rw [marker]; exact le_max_left _ _

theorem marker_step (L : ℝ) (S : ℕ → ℝ) (h : i ≤ n) :
    marker L S i + ((n:ℝ)-i)*0.53 ≤ marker L S n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [Nat.cast_succ,marker]
    apply le_max_of_le_right
    linarith only [ih]

theorem marker_start (L : ℝ) (S : ℕ → ℝ) (i : ℕ) :
    S 0 + offset L + i*0.53 ≤ marker L S i := by
  simpa only [marker,Nat.cast_zero,sub_zero] using marker_step L S (Nat.zero_le i)

variable (H : Trip L Y S P)
include H

theorem Trip.top (hn : n ≤ 2212) : S n ≤ S 0 + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]; linarith only [ih (by omega),H.step n hn]

theorem Trip.cap (hn : n ≤ 2212) (hp : 1 ≤ n) : marker L S n ≤ S 0 + n := by
  induction n, hp using Nat.le_induction with
  | base =>
    rw [marker,marker]
    exact max_le (H.top hn) (by push_cast; linarith only [offset_small H.reg])
  | succ n _ ih =>
    rw [marker]
    exact max_le (H.top hn) (by rw [Nat.cast_succ]; linarith only [ih (by omega)])

theorem Trip.entry : target L S 0 ≤ Y+13.0025 := by
  have h₁ := H.top (by decide : 12 ≤ 2212)
  have h₂ := H.cap (by decide : 11 ≤ 2212) (by decide)
  have h₃ := (bonus_bound H.reg).2.trans (high_bound H.reg).2
  norm_num at h₁ h₂
  change max (S 12) (marker L S 11 + bonus L) ≤ _
  exact max_le (by linarith only [h₁,H.initial.2]) (by linarith only [h₂,h₃,H.initial.2])

theorem Trip.start_wait : wait L S 0 ≤ 4.8 := by
  have ht (i : ℕ) (hi : i ≤ 11) :
      marker L S i - S i ≤ offset L + ∑ n ∈ range i, (0.53-startRate n) := by
    induction i with
    | zero => simp [marker]
    | succ i ih =>
      have hpos : 0 ≤ offset L := div_nonneg (log_nonneg (by norm_num)) H.reg.pos.le
      have hs (j : ℕ) : 0 ≤ 0.53-startRate j := by norm_num [startRate]
      rw [sub_le_iff_le_add,marker]
      apply max_le (le_add_of_nonneg_left (add_nonneg hpos (sum_nonneg fun n _ => hs n)))
      rw [sum_range_succ]
      linarith only [ih (by omega),H.early i (by omega)]
  have hs := ht 11 le_rfl
  have he := H.early 11 (by decide)
  norm_num [sum_range_succ,startRate] at hs he
  change marker L S 11 + low L - S 12 ≤ _
  linarith only [hs,he,(offset_sum H.reg).2]

end StandardMapModerateThreshold.Rhythm

/-!
## How many steps meet both growth requirements
-/

namespace StandardMapModerateThreshold.Rhythm

open Later Zoom Glide Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {s L : ℝ} {i n h : ℕ}

open Finset
open scoped Classical

variable {Y : ℝ} {S P : ℕ → ℝ}

def debt (L : ℝ) (S : ℕ → ℝ) (i : ℕ) := ⌈wait L S i / gap L⌉₊

theorem debt_ge (hL : Base L) (S : ℕ → ℝ) (n : ℕ) :
    wait L S n ≤ debt L S n * gap L := (div_le_iff₀ (gap_pos hL)).mp (Nat.le_ceil _)

theorem debt_le (hL : Base L) (hw : wait L S i ≤ (n:ℝ)*gap L) :
    debt L S i ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ (gap_pos hL)).mpr hw)

theorem debt_hi (hL : Base L) (hi : high L ≤ gainAt S i) :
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

theorem debt_lo (hL : Base L) (he : low L - gainAt S i ≤ n * gap L) :
    debt L S (i+1) ≤ debt L S i + n := by
  apply debt_le hL
  rw [wait,cut_step,← max_add_add_right,← max_sub_sub_right,Nat.cast_add,add_mul]
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (debt L S i)) (gap_pos hL).le
  have hd := debt_ge hL S i
  unfold wait at hd
  unfold gainAt at he
  exact max_le (by linarith only [he,hn]) (by linarith only [he,hd,(low_bound hL).1])

theorem debt_drop (hL : Base L) (hi : high L ≤ gainAt S i) (he : 0 < wait L S i) :
    debt L S (i+1)+1 ≤ debt L S i := by
  have hl : 0 < debt L S i := Nat.ceil_pos.mpr (div_pos he (gap_pos hL))
  suffices hh : debt L S (i+1) ≤ debt L S i - 1 by omega
  apply debt_le hL
  apply (debt_hi hL hi).trans
  refine max_le (mul_nonneg (Nat.cast_nonneg _) (gap_pos hL).le) ?_
  rw [Nat.cast_sub hl,Nat.cast_one,sub_mul,one_mul]
  exact sub_le_sub_right (debt_ge hL S i) _

def good (L : ℝ) (S : ℕ → ℝ) := (range 2193).filter (Useful L S)
def bad (L : ℝ) (S : ℕ → ℝ) := (range 2193).filter fun i => ¬ Useful L S i

variable (H : Trip L Y S P)
include H

theorem Trip.single (hi : i < 2193) :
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
  rw [ite_eq_right (show ¬Useful L S i from fun h => hh.not_ge h.1)]
  have hh' : (debt L S (i+1):ℝ) ≤ debt L S i+(n:ℝ) := by exact_mod_cast debt_lo H.reg hl
  linarith only [hh',he]

theorem Trip.unavailable : ((bad L S).card:ℝ) ≤ 16 + ∑ i ∈ range 2200, P i := by
  have hb : debt L S 0 ≤ 16 := debt_le H.reg (by
    push_cast; linarith only [H.start_wait,gap_size H.reg])
  have h₀ : ∀ n ≤ 2193, (debt L S n:ℝ) + ∑ i ∈ range n, (if Useful L S i then (0:ℝ) else 1)
      ≤ 16 + ∑ i ∈ range n, P i := by
    intro n hn
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ]
      linarith only [ih (by omega),H.single (by omega : n < 2193)]
  have hh := h₀ 2193 le_rfl
  have he : ((bad L S).card:ℝ) = ∑ i ∈ range 2193, (if Useful L S i then (0:ℝ) else 1) := by
    rw [bad,← sum_boole (R := ℝ)]
    simp only [ite_not]
  rw [he]
  have ht := sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 2193 ≤ 2200))
    (fun i _ _ => H.nn i)
  linarith only [ht,hh,Nat.cast_nonneg (α := ℝ) (debt L S 2193)]

theorem Trip.useful : 2177 ≤ ((good L S).card : ℝ) + ∑ i ∈ range 2200, P i := by
  have hh : (good L S).card + (bad L S).card = 2193 :=
    (card_filter_add_card_filter_not (s := range 2193) (Useful L S)).trans (card_range _)
  have hu : ((good L S).card:ℝ) + (bad L S).card = 2193 := by exact_mod_cast hh
  linarith only [hu,H.unavailable]

end StandardMapModerateThreshold.Rhythm

/-!
## Monotone levels and a reset at each available step
-/

namespace StandardMapModerateThreshold.Rhythm

open Later Zoom Glide Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {x a L : ℝ} {i j n h : ℕ}

open Finset
open scoped Classical

variable {Y : ℝ} {S P : ℕ → ℝ}

def aim (L : ℝ) (S : ℕ → ℝ) (i : ℕ) := levelAt S (i+1)-high L/2

theorem mono (hL : Base L) (S : ℕ → ℝ) : Monotone (target L S) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [target,target,cut_step]
  have hb := (low_bound hL).1.trans_le (bonus_bound hL).1
  apply le_max_of_le_right
  exact max_le (by linarith only [hb,le_max_left (levelAt S n) (cut L S n+0.53)])
    (by linarith only [le_max_right (levelAt S n) (cut L S n+0.53)])

theorem reset (hL : Base L) (hu : Useful L S i) : target L S (i+1) = levelAt S (i+1) := by
  have hw := hu.2
  have hh := hu.1
  unfold wait at hw
  unfold gainAt at hh
  rw [target,cut_step,max_eq_left (a := levelAt S i) (by linarith only [hw,(low_bound hL).1]),
    max_eq_left (by linarith only [hh,(bonus_bound hL).2])]

theorem spaced (hL : Base L) (_hi : Useful L S i) (hj : Useful L S j) (he : i < j) :
    aim L S i + high L ≤ aim L S j := by
  rcases (show i+1 ≤ j from he).eq_or_lt with hj'|hj'
  · subst j
    rw [aim,aim]
    have ht := hj.1
    unfold gainAt at ht
    linarith only [ht]
  have hh : levelAt S i.succ ≤ cut L S j := by
    have hd := marker_step L S (show 12+(i+1) ≤ 11+j by omega)
    have h : ((12+(i+1):ℕ):ℝ) ≤ ((11+j:ℕ):ℝ) :=
      by exact_mod_cast (show 12+(i+1) ≤ 11+j by omega)
    exact (marker_ge hL S (12+(i+1))).trans ((le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr h) (by norm_num : (0:ℝ) ≤ 0.53))).trans hd)
  obtain ⟨hj,hw⟩ := hj
  unfold wait at hw
  unfold gainAt at hj
  unfold aim
  change levelAt S (i+1) ≤ cut L S j at hh
  linarith only [hj,hw,hh,(low_bound hL).1]

theorem start_aim (hL : Base L) (hy : Y-0.0025 ≤ S 0) (hi : Useful L S i) :
    Y+6.95 ≤ aim L S i := by
  have hm := marker_start L S (11+i)
  rw [Nat.cast_add] at hm
  obtain ⟨ht,hw⟩ := hi
  unfold wait cut at hw
  unfold gainAt at ht
  unfold aim
  push_cast at hm
  linarith only [hy,hm,hw,ht,(offset_sum hL).1,(high_bound hL).1,(high_bound hL).2,Nat.cast_nonneg (α := ℝ) i]

theorem end_aim (hL : Base L) (hi : i ∈ good L S) : aim L S i ≤ target L S 2193 := by
  have hl := (mem_filter.mp hi).2
  apply le_trans _ (mono hL S (show i+1 ≤ 2193 from mem_range.mp (mem_filter.mp hi).1))
  rw [reset hL hl]
  exact sub_le_self _ (by linarith only [(high_bound hL).1])

theorem Trip.step_bound (H : Trip L Y S P) (hi : i < 2193) : gainAt S i ≤ 1 := by
  rw [gainAt,levelAt,levelAt,← add_assoc]
  exact H.step _ (by omega)

theorem Trip.skipped (H : Trip L Y S P) (hi : i < 2193) (hf : ¬ Useful L S i) :
    target L S (i+1) ≤ target L S i + high L := by
  have hx : levelAt S i ≤ target L S i := le_max_left _ _
  have hy : cut L S i + bonus L ≤ target L S i := le_max_right _ _
  rw [target,cut_step,← max_add_add_right]
  apply max_le
  · rcases lt_or_ge (gainAt S i) (high L) with ht|ht
    · unfold gainAt at ht; linarith only [ht,hx]
    have hw : 0 < wait L S i := lt_of_not_ge fun h => hf ⟨ht,h⟩
    unfold wait at hw
    unfold bonus at hy
    have hu := H.step_bound hi
    unfold gainAt at hu
    linarith only [hw,hy,hu]
  exact max_le (add_le_add hx (bonus_bound H.reg).2) (by linarith only [hy,(high_bound H.reg).1])

def crossed (L : ℝ) (S : ℕ → ℝ) (x : ℝ) (i : ℕ) :=
  target L S i < x ∧ x ≤ target L S (i+1)

theorem crossing (hh : target L S 0 < x) (ht : x ≤ target L S n) :
    ∃ i < n, crossed L S x i := by
  induction n with
  | zero => exact (hh.not_ge ht).elim
  | succ n ih =>
    rcases lt_or_ge (target L S n) x with hl|hl
    · exact ⟨n,by omega,hl,ht⟩
    obtain ⟨i,hi,he⟩ := ih hl
    exact ⟨i,by omega,he⟩

end StandardMapModerateThreshold.Rhythm

/-!
## Counting pairs of useful steps on the two paths
-/

namespace StandardMapModerateThreshold.Rhythm

open Later Zoom Glide Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {L : ℝ} {i j n : ℕ}

open Finset
open scoped Classical

variable {Y : ℝ} {S P T Q : ℕ → ℝ} {s' : Finset ℕ}

theorem good_spec (hi : i ∈ good L S) : i < 2193 ∧ Useful L S i :=
  ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩

theorem order (hs : s' ⊆ good L S) (hi : i < s'.card) :
    dates s' i ∈ good L S := hs (date_mem hi)

theorem gaps (hL : Base L) (hs : s' ⊆ good L S) (hij : i+n < s'.card) :
    aim L S (dates s' i) + n * high L ≤ aim L S (dates s' (i+n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : i+n < s'.card := by omega
    have he : dates s' (i+n) < dates s' (i+n.succ) := by
      rw [dates,dates,dite_eq_left h₁,dite_eq_left hij]
      exact (s'.orderEmbOfFin rfl).strictMono (show
        (⟨i+n,h₁⟩ : Fin s'.card) < ⟨i+n.succ,hij⟩ by exact Nat.lt_succ_self _)
    have hh := spaced hL (good_spec (order hs h₁)).2 (good_spec (order hs hij)).2 he
    rw [Nat.cast_succ]
    linarith only [ih h₁,hh]

def later (L : ℝ) (S T : ℕ → ℝ) :=
  (good L S).filter fun i => target L T 0 < aim L S i

def paired (L : ℝ) (S T : ℕ → ℝ) :=
  (later L S T).filter fun i => ∃ j ∈ good L T, crossed L T (aim L S i) j

theorem paired_sub (L : ℝ) (S T : ℕ → ℝ) : paired L S T ⊆ good L S :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem lost_start (H : Trip L Y S P) (G : Trip L Y T Q) :
    (good L S).card ≤ (later L S T).card + 8 := by
  let D := (good L S).filter fun i => ¬ target L T 0 < aim L S i
  have hd : D ⊆ good L S := filter_subset _ _
  have hh : D.card ≤ 8 := by
    by_contra! he
    have hl := start_aim H.reg H.initial.1 (good_spec (order hd (show 0 < D.card by omega))).2
    have ht := gaps H.reg hd (show 0+8 < D.card from he)
    have hu : aim L S (dates D 8) ≤ target L T 0 :=
      le_of_not_gt (mem_filter.mp (date_mem he)).2
    norm_num at ht
    linarith only [ht,hu,hl,(high_bound H.reg).1,G.entry]
  have hv : (later L S T).card + D.card = (good L S).card :=
    card_filter_add_card_filter_not _
  omega

theorem lost_middle (H : Trip L Y S P) (G : Trip L Y T Q)
    (he : target L S 2193 ≤ target L T 2193) :
    (later L S T).card ≤ (paired L S T).card + (bad L T).card := by
  let D := (later L S T).filter fun i => ¬ ∃ j ∈ good L T, crossed L T (aim L S i) j
  have hd : D ⊆ good L S := (filter_subset _ _).trans (filter_subset _ _)
  have hh (i : ℕ) (hi : i ∈ D) : ∃ j ∈ bad L T, crossed L T (aim L S i) j := by
    obtain ⟨hi',hn⟩ := mem_filter.mp hi
    have hx := (mem_filter.mp hi').2
    obtain ⟨j,hj,hc⟩ := crossing hx ((end_aim H.reg (hd hi)).trans he)
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,fun hu =>
      hn ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hu⟩,hc⟩⟩,hc⟩
  choose! f hf ht using hh
  have hj (i : ℕ) (hi : i ∈ D) (j : ℕ) (hj : j ∈ D) (hu : i < j) : f i ≠ f j := by
    intro he
    have hm := (ht i hi).1
    rw [he] at hm
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (hf j hj)
    have hs := G.skipped (mem_range.mp h₁) h₂
    have hh := spaced H.reg (good_spec (hd hi)).2 (good_spec (hd hj)).2 hu
    linarith only [hs,hm,hh,(ht j hj).2]
  have hn : D.card ≤ (bad L T).card := by
    apply card_le_card_of_injOn f (fun i hi => hf i hi)
    intro i hi j hj' he
    exact le_antisymm (le_of_not_gt fun ht => hj j hj' i hi ht he.symm)
      (le_of_not_gt fun ht => hj i hi j hj' ht he)
  have hv : (paired L S T).card + D.card = (later L S T).card :=
    card_filter_add_card_filter_not _
  omega

theorem count (H : Trip L Y S P) (G : Trip L Y T Q)
    (he : target L S 2193 ≤ target L T 2193) :
    2150 ≤ (paired L S T).card + ((∑ i ∈ range 2200, P i)+(∑ i ∈ range 2200, Q i)) := by
  have ha : ((good L S).card:ℝ) ≤ (later L S T).card + 8 := by exact_mod_cast lost_start H G
  have hb : ((later L S T).card:ℝ) ≤ (paired L S T).card + (bad L T).card :=
    by exact_mod_cast lost_middle H G he
  linarith only [ha,hb,H.useful,G.unavailable]

def Near (L : ℝ) (S T : ℕ → ℝ) (i j : ℕ) :=
  levelAt S i + high L/2 ≤ levelAt T (j+1) ∧
    levelAt T j + high L/2 ≤ levelAt S (i+1)

theorem mate (G : Trip L Y T Q) (hi : i ∈ paired L S T) :
    ∃ j ∈ good L T, Near L S T i j ∧ levelAt S (i+1) ≤ levelAt T (j+1) + high L/2 := by
  obtain ⟨j,hj,hl,hu⟩ := (mem_filter.mp hi).2
  have ht : levelAt T j ≤ target L T j := le_max_left _ _
  rw [reset G.reg (good_spec hj).2] at hu
  unfold aim at hl hu
  have hf := (good_spec (paired_sub L S T hi)).2.1
  unfold gainAt at hf
  exact ⟨j,hj,⟨by linarith only [hf,hu],by linarith only [ht,hl]⟩,by linarith only [hu]⟩

end StandardMapModerateThreshold.Rhythm
