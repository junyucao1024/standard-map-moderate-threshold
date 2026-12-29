module

public import StandardMapModerateThreshold.Match.Available

/-!
# Monotone levels and a reset at each available step
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Match

open Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {x a L : ℝ} {i j n h : ℕ}

open Finset
open scoped Classical

variable {Y : ℝ} {S P : ℕ → ℝ}

def aim (S : ℕ → ℝ) (i : ℕ) := levelAt S (i+1)-0.5

theorem mono (hL : Regime L) (S : ℕ → ℝ) : Monotone (target L S) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [target,target,cut_step]
  have hb := (low_bound hL).1.trans_le (bonus_bound hL).1
  apply le_max_of_le_right
  exact max_le (by linarith only [hb,le_max_left (levelAt S n) (cut L S n+0.56)])
    (by linarith only [le_max_right (levelAt S n) (cut L S n+0.56)])

theorem reset (hL : Regime L) (hu : Useful L S i) : target L S (i+1) = levelAt S (i+1) := by
  have hw := hu.2
  have hh := hu.1
  unfold wait at hw
  unfold gainAt at hh
  rw [target,cut_step,max_eq_left (a := levelAt S i) (by linarith only [hw,(low_bound hL).1]),
    max_eq_left (by linarith only [hh,(bonus_bound hL).2])]

theorem spaced (hL : Regime L) (_hi : Useful L S i) (hj : Useful L S j) (he : i < j) :
    aim S i + high L ≤ aim S j := by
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
      (mul_nonneg (sub_nonneg.mpr h) (by norm_num : (0:ℝ) ≤ 0.56))).trans hd)
  obtain ⟨hj,hw⟩ := hj
  unfold wait at hw
  unfold gainAt at hj
  unfold aim
  change levelAt S (i+1) ≤ cut L S j at hh
  linarith only [hj,hw,hh,(low_bound hL).1]

theorem start_aim (hL : Regime L) (hy : Y-0.002 ≤ S 0) (hi : Useful L S i) :
    Y+7.568 ≤ aim S i := by
  have hm := marker_start L S (11+i)
  rw [Nat.cast_add] at hm
  obtain ⟨ht,hw⟩ := hi
  unfold wait cut at hw
  unfold gainAt at ht
  unfold aim
  push_cast at hm
  linarith only [hy,hm,hw,ht,(offset_sum hL).1,(high_bound hL).1,Nat.cast_nonneg (α := ℝ) i]

theorem end_aim (hL : Regime L) (hi : i ∈ good L S) : aim S i ≤ target L S 1498 := by
  have hl := (mem_filter.mp hi).2
  apply le_trans _ (mono hL S (show i+1 ≤ 1498 from mem_range.mp (mem_filter.mp hi).1))
  rw [reset hL hl]
  exact sub_le_self _ (by norm_num)

theorem Trip.step_bound (H : Trip L Y S P) (hi : i < 1498) : gainAt S i ≤ 1 := by
  rw [gainAt,levelAt,levelAt,← add_assoc]
  exact H.step _ (by omega)

theorem Trip.skipped (H : Trip L Y S P) (hi : i < 1498) (hf : ¬ Useful L S i) :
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

end StandardMapModerateThreshold.Match

/-!
## Counting pairs of useful steps on the two paths
-/

namespace StandardMapModerateThreshold.Match

open Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {L : ℝ} {i j n : ℕ}

open Finset
open scoped Classical

variable {Y : ℝ} {S P T Q : ℕ → ℝ} {s' : Finset ℕ}

theorem good_spec (hi : i ∈ good L S) : i < 1498 ∧ Useful L S i :=
  ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩

theorem order (hs : s' ⊆ good L S) (hi : i < s'.card) :
    dates s' i ∈ good L S := hs (date_mem hi)

theorem gaps (hL : Regime L) (hs : s' ⊆ good L S) (hij : i+n < s'.card) :
    aim S (dates s' i) + n * high L ≤ aim S (dates s' (i+n)) := by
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
  (good L S).filter fun i => target L T 0 < aim S i

def paired (L : ℝ) (S T : ℕ → ℝ) :=
  (later L S T).filter fun i => ∃ j ∈ good L T, crossed L T (aim S i) j

theorem paired_sub (L : ℝ) (S T : ℕ → ℝ) : paired L S T ⊆ good L S :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem lost_start (H : Trip L Y S P) (G : Trip L Y T Q) :
    (good L S).card ≤ (later L S T).card + 6 := by
  let D := (good L S).filter fun i => ¬ target L T 0 < aim S i
  have hd : D ⊆ good L S := filter_subset _ _
  have hh : D.card ≤ 6 := by
    by_contra! he
    have hl := start_aim H.reg H.initial.1 (good_spec (order hd (show 0 < D.card by omega))).2
    have ht := gaps H.reg hd (show 0+6 < D.card from he)
    have hu : aim S (dates D 6) ≤ target L T 0 :=
      le_of_not_gt (mem_filter.mp (date_mem he)).2
    norm_num at ht
    linarith only [ht,hu,hl,(high_bound H.reg).1,G.entry]
  have hv : (later L S T).card + D.card = (good L S).card :=
    card_filter_add_card_filter_not _
  omega

theorem lost_middle (H : Trip L Y S P) (G : Trip L Y T Q)
    (he : target L S 1498 ≤ target L T 1498) :
    (later L S T).card ≤ (paired L S T).card + (bad L T).card := by
  let D := (later L S T).filter fun i => ¬ ∃ j ∈ good L T, crossed L T (aim S i) j
  have hd : D ⊆ good L S := (filter_subset _ _).trans (filter_subset _ _)
  have hh (i : ℕ) (hi : i ∈ D) : ∃ j ∈ bad L T, crossed L T (aim S i) j := by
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
    (he : target L S 1498 ≤ target L T 1498) :
    1468 ≤ (paired L S T).card + ((∑ i ∈ range 1500, P i)+(∑ i ∈ range 1500, Q i)) := by
  have ha : ((good L S).card:ℝ) ≤ (later L S T).card + 6 := by exact_mod_cast lost_start H G
  have hb : ((later L S T).card:ℝ) ≤ (paired L S T).card + (bad L T).card :=
    by exact_mod_cast lost_middle H G he
  linarith only [ha,hb,H.useful,G.unavailable]

theorem mate (G : Trip L Y T Q) (hi : i ∈ paired L S T) :
    ∃ j ∈ good L T, |levelAt S (i+1) - levelAt T (j+1)| ≤ 0.5 := by
  obtain ⟨j,hj,hl,hu⟩ := (mem_filter.mp hi).2
  have hs := G.step_bound (good_spec hj).1
  have ht : levelAt T j ≤ target L T j := le_max_left _ _
  rw [reset G.reg (good_spec hj).2] at hu
  unfold aim at hl hu
  unfold gainAt at hs
  exact ⟨j,hj,abs_le.mpr ⟨by linarith only [hl,hs,ht],by linarith only [hu]⟩⟩

end StandardMapModerateThreshold.Match

/-!
## Selecting the tests three positions apart, in either orientation
-/

namespace StandardMapModerateThreshold.Match

open Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {L : ℝ} {i j n h : ℕ}

open Finset

variable {Y : ℝ} {S T P Q : ℕ → ℝ}

def sum (P Q : ℕ → ℝ) :=
  (∑ i ∈ range 1500, P i) + (∑ i ∈ range 1500, Q i)

def top (S T : ℕ → ℝ) (i j : ℕ) := max (levelAt S (i+1)) (levelAt T (j+1))

structure Pairing (L : ℝ) (S T P Q : ℕ → ℝ) (f g : ℕ → ℕ) : Prop where
  one : ∀ n : ℕ, 3*n+sum P Q < 1468 → f n ∈ good L S
  two : ∀ n : ℕ, 3*n+sum P Q < 1468 → g n ∈ good L T
  close : ∀ n : ℕ, 3*n+sum P Q < 1468 →
    |levelAt S (f n+1) - levelAt T (g n+1)| ≤ 0.5
  skip : ∀ n : ℕ, 3*(↑(n+1:ℕ):ℝ)+sum P Q < 1468 →
    top S T (f n) (g n) + (3*high L-0.5) ≤ top S T (f (n+1)) (g (n+1))

theorem orientation (H : Trip L Y S P) (G : Trip L Y T Q)
    (he : target L S 1498 ≤ target L T 1498) :
    ∃ f g, Pairing L S T P Q f g := by
  let A := paired L S T
  have hA := paired_sub L S T
  let f := fun n : ℕ => dates A (3*n)
  have ht (n : ℕ) (hn : 3*(n:ℝ)+sum P Q < 1468) : 3*n < A.card := by
    have hh : 3*(n:ℝ) < (A.card:ℝ) := by
      have ha : 1468 ≤ (A.card:ℝ)+sum P Q := count H G he
      linarith only [ha,hn]
    exact_mod_cast hh
  have hm (n : ℕ) (hn : 3*(n:ℝ)+sum P Q < 1468) :
      ∃ j ∈ good L T, |levelAt S (f n+1) - levelAt T (j+1)| ≤ 0.5 :=
    mate G (date_mem (ht n hn))
  choose! g hg hc using hm
  refine ⟨f,g,fun n hn => order hA (ht n hn),hg,hc,?_⟩
  intro n hn
  have hs := ht (n+1) hn
  rw [Nat.mul_succ] at hs
  have hh := gaps H.reg hA hs
  rw [← Nat.mul_succ] at hh
  have hu : 3*(n:ℝ)+sum P Q < 1468 := by push_cast at hn; linarith only [hn]
  have hb := (abs_le.mp (hc n hu)).1
  change aim S (f n) + _ ≤ aim S (f (n+1)) at hh
  unfold aim at hh
  push_cast at hh
  unfold top
  apply le_max_of_le_left
  rw [← max_add_add_right]
  exact max_le (by linarith only [hh]) (by linarith only [hh,hb])

theorem pairing (H : Trip L Y S P) (G : Trip L Y T Q) : ∃ f g, Pairing L S T P Q f g := by
  rcases le_total (target L S 1498) (target L T 1498) with he|he
  · exact orientation H G he
  obtain ⟨g,f,h⟩ := orientation G H he
  have hh : sum P Q = sum Q P := add_comm _ _
  refine ⟨f,g,?_,?_,?_,?_⟩
  · rw [hh]; exact h.two
  · rw [hh]; exact h.one
  · intro n hn
    rw [hh] at hn
    rw [abs_sub_comm]; exact h.close n hn
  intro n hn
  rw [hh] at hn
  simpa only [top,max_comm] using h.skip n hn

theorem end_bounds (H : Trip L Y S P) (hi : i ∈ good L S) :
    levelAt S (i+1) ∈ Icc (Y+8) (Y+1511.002) := by
  obtain ⟨ht,hu⟩ := good_spec hi
  have hl := start_aim H.reg H.initial.1 hu
  unfold aim at hl
  refine ⟨by linarith only [hl],?_⟩
  have he : 12+(i+1) ≤ 1510 := by omega
  have hg := H.top (by omega : 12+(i+1) ≤ 1512)
  have hh : ((12+(i+1):ℕ):ℝ) ≤ 1510 := by exact_mod_cast he
  unfold levelAt
  linarith only [hh,hg,H.initial.2]

end StandardMapModerateThreshold.Match

/-!
## Converting matched heights to ordered interval lengths
-/

namespace StandardMapModerateThreshold.Match

open Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y s t a b L : ℝ} {i j n h l : ℕ} {hk : 10000 ≤ K k}
variable {S T P Q : ℕ → ℝ} {f g : ℕ → ℕ} {Y : ℝ}

def spacing (L : ℝ) := 11.5*pw L (-2.5)
def length (L w : ℝ) := pw L (0.5-w)
def minimum (L Y : ℝ) := pw L (-Y-1512)

theorem spacing_pos (L : ℝ) : 0 < spacing L := mul_pos (by norm_num) (pw_pos _ _)
theorem spacing_small (hL : Regime L) : spacing L ≤ 0.000000002 := by
  have he : pw L (-2.5) ≤ 1/10000000000 := hL.pow_cert 5 2 1 10000000000
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [spacing]; linarith only [he]

theorem size_pos (L w : ℝ) : 0 < length L w := pw_pos _ _

theorem skip_step (hL : Regime L) (he : a+(3*high L-0.5) ≤ b) :
    1.0001 * length L b ≤ spacing L * length L a := by
  have ht : pw L (0.5-b) ≤ pw L (-2.5+ (0.5-a) + (↑(3:ℕ)*(log 2.25/L))) := by
    apply hL.mono
    push_cast
    unfold high at he
    linarith only [he]
  rw [pw_add,pw_nat,exp_div hL (by norm_num),pw_add] at ht
  rw [length,length,spacing]
  linarith only [ht,mul_pos (pw_pos L (-2.5)) (pw_pos L (0.5-a))]

theorem top_bounds (H : Trip L Y S P) (G : Trip L Y T Q) (hi : i ∈ good L S)
    (hj : j ∈ good L T) : top S T i j ∈ Icc (Y+8) (Y+1511.002) :=
  ⟨le_max_of_le_left (end_bounds H hi).1,max_le (end_bounds H hi).2 (end_bounds G hj).2⟩

theorem min_size (hL : Regime L) (hw : s ≤ Y+1511.002) :
    minimum L Y ≤ length L s := hL.mono (by linarith only [hw])

theorem max_size (h : Duo hk x t a b i j l) (hw : label i+8 ≤ s) :
    length (base k) s ≤ 0.001*(b-a) := by
  have hr := regime hk
  apply le_of_mul_le_mul_right _ h.pair.initial_pos
  have hd : length (base k) s * Decay.initial k (slice x t) j l ≤ pw (base k) (-6) := by
    apply (mul_le_mul_of_nonneg_left h.pair.scale.2 (size_pos _ _).le).trans
    rw [length,← pw_add]
    exact hr.mono (by linarith only [hw])
  have he : pw (base k) (-6) ≤ 0.0000001 :=
    hr.pow_cert 2 1 1 10000000 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [mul_assoc 0.001]
  linarith only [h.size.1,hd,he]

def history (k x y : ℝ) (j : ℕ) := ht (base k) (coeff k x y) j

def pairedHeight (k x y : ℝ) (j l n h : ℕ) :=
  top (history k x y j) (history k x (mirror k x y) l) n h

def Local (hk : 10000 ≤ K k) := ∀ ⦃x t a b y : ℝ⦄ ⦃i j l n h : ℕ⦄,
    Duo hk x t a b i j l → y ∈ Ico a b → success k x j l y →
    n ∈ good (base k) (history k x y j) → h ∈ good (base k) (history k x (mirror k x y) l) →
    |levelAt (history k x y j) (n+1) - levelAt (history k x (mirror k x y) l) (h+1)| ≤ 0.5 →
    Pressure.test k x a b j l y (3*mesh (base k) i) (spacing (base k))
      (length (base k) (pairedHeight k x y j l n h))

theorem runs (h : Duo hk x t a b i j l) (hy : y ∈ Ico a b) (hs : success k x j l y) :
    Run hk x y i j ∧ Run hk x (mirror k x y) i l :=
  ⟨⟨h.neg.select (Ico_subset_Icc_self hy),h.neg.seed.positive,hs.1⟩,
    ⟨h.pos.select (flip_mem k x (Ico_subset_Icc_self hy)),h.pos.seed.positive,hs.2.1⟩⟩

theorem Local.exclusions (hl : Local hk) : Pressure.Exclusions hk := by
  intro x t a b i j l h
  refine ⟨minimum (base k) (label i),spacing (base k),pw_pos _ _,spacing_pos _,?_⟩
  intro y hy hs
  obtain ⟨h₁,h₂⟩ := runs h hy hs
  obtain ⟨f,g,hp⟩ := pairing h₁.trip h₂.trip
  let w := fun n => pairedHeight k x y j l (f n) (g n)
  have hw (n : ℕ) (hn : 3*(n:ℝ)+Pressure.loss k x j l y < 1468) :
      w n ∈ Icc (label i + 8) (label i+1511.002) :=
    top_bounds h₁.trip h₂.trip (hp.one n hn) (hp.two n hn)
  refine ⟨fun n => length (base k) (w n),fun n hn => min_size (regime hk) (hw n hn).2,
    fun hn => max_size h (hw 0 (by simpa using hn)).1,
    fun n hn => skip_step (regime hk) (hp.skip n hn),?_⟩
  exact fun n hn => hl h hy hs (hp.one n hn) (hp.two n hn) (hp.close n hn)

end StandardMapModerateThreshold.Match

/-!
## Outgoing speed and backward envelopes at a selected date
-/

namespace StandardMapModerateThreshold.Match

open Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y r : ℝ} {c : ℕ → ℝ} {i j n h l : ℕ} {hk : 10000 ≤ K k}

def date (j n : ℕ) := j + (12+n)
def row (k x y : ℝ) (m i : ℕ) :=
  acc (weight k x y) m - acc (weight k x y) (i+1)

def amp (k x y : ℝ) (m i : ℕ) := 16/M k * pw (base k) (-0.56 * row k x y m i)

theorem row_weights (hk : 10000 ≤ K k) (x y : ℝ) : Weights (weight k x y) :=
  (reading_rows hk (slice y x)).toWeights

theorem upper_acc (H : Weights c) (j n : ℕ) : acc c (j+n) ≤ acc c j + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,acc_succ,Nat.cast_succ]
    linarith only [H.hi (j+n),ih]

theorem row_amp (hk : 10000 ≤ K k) (x y : ℝ) (m i : ℕ) :
    amp k x y m i = pw (base k) (-low (base k) - 0.56 * row k x y m i) := by
  rw [sub_eq_add_neg,pw_add,pw_neg,pw_low hk,inv_div,amp,neg_mul]

theorem row_padding (hk : 10000 ≤ K k) (x y : ℝ) (i : ℕ) :
    0.56 * (1 - weight k x y i) ≤ offset (base k) := by
  have hl : 1 - weight k x y i ≤ offset (base k) := by
    rw [← (regime hk).iff,pw_sub,pw_one hk,wall_eq hk,offset,
      exp_div (regime hk) (by norm_num),div_le_iff₀ (wall_pos _ _ _ _)]
    linarith only [wall_base k x y i,wall_pos k x y i]
  linarith only [hl,(row_weights hk x y).hi i]

structure Entry (k x y : ℝ) (m : ℕ) : Prop where
  hi : 10000 ≤ K k
  nz : 0 < |speed (coeff k x y) m|
  lo : |speed (coeff k x y) (m+1)| ≤ M k * |speed (coeff k x y) m|
  fast : M k * |speed (coeff k x y) m| ≤ 2.25 * |speed (coeff k x y) (m+1)|
  before : ∀ i < m, |speed (coeff k x y) i| ≤ |speed (coeff k x y) m| * amp k x y m i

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

include H

theorem Run.follow (hl : l ≤ 11+n) :
    |speed (coeff k x y) (j+l)| ≤ |speed (coeff k x y) (date j n)| *
      amp k x y (date j n) (j+l) := by
  have hn := (good_spec hg).1
  have hs := (pick hg).2
  have ha := marker_step (base k) (history k x y j) hl
  have hb := marker_ge (regime hk) (history k x y j) l
  have hr : row k x y (date j n) (j+l) ≤ ((11+n:ℕ):ℝ)-l := by
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le hl
    have h := upper_acc (row_weights hk x y) (j+l+1) r
    rw [show j+l+1+r = date j n by unfold date; omega] at h
    rw [row,e,Nat.cast_add]
    linarith only [h]
  rw [date,← H.scale (show l ≤ 1512 by omega),← H.scale (show 12+n ≤ 1512 by omega),
    row_amp hk,← pw_add]
  apply (regime hk).mono
  change history k x y j l ≤ history k x y j (12+n)+_
  unfold date at hr
  linarith only [ha,hb,hr,hs]

theorem Run.prefix (hl : l < j) :
    |speed (coeff k x y) l| ≤ |speed (coeff k x y) (date j n)| *
      amp k x y (date j n) l := by
  have hn := (good_spec hg).1
  have hs := (pick hg).2
  have ht : |speed (coeff k x y) l| ≤ speedAt k x y j * envelope k x y j l :=
    (le_max_left _ _).trans (record_bound (hk := hk) H.sel.1 hl.le)
  apply ht.trans
  rw [← speed_record (hk := hk) H.sel.1 H.pos,← Nat.add_zero j,
    ← H.scale (by decide : 0 ≤ 1512),Nat.add_zero,date,
    ← H.scale (show 12+n ≤ 1512 by omega),row_amp hk,Zoom.envelope,← pw_add,← pw_add]
  apply (regime hk).mono
  have ha := marker_start (base k) (history k x y j) (11+n)
  have hb := upper_acc (row_weights hk x y) j (12+n)
  change history k x y j 0 + _ ≤ history k x y j (12+n)+_
  rw [row,acc_succ]
  push_cast at ha hb
  linarith only [hs,ha,hb,row_padding hk x y l]

theorem Run.entry : Entry k x y (date j n) := by
  have hn := (good_spec hg).1
  have h : 12+n < 1512 := by omega
  have hp := H.nz h.le
  have hl := (regime hk).mono (H.upper h)
  have hh := (regime hk).mono (pick hg).1
  rw [pw_one hk] at hl
  rw [pw_high hk] at hh
  constructor
  · exact hk
  · exact hp
  · exact (H.factor h).symm.le.trans (mul_le_mul_of_nonneg_right hl hp.le)
  · rw [date,← H.factor h,← div_le_iff₀' (by norm_num : (0:ℝ)<2.25),mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hh hp.le
  intro l hl
  rcases lt_or_ge l j with hj|hj
  · exact H.prefix hg hj
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hj
  apply H.follow hg
  unfold date at hl
  omega

end StandardMapModerateThreshold.Match
