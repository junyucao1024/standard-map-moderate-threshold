module

public import StandardMapModerateThreshold.Decay.Records

/-!
# Record crossings on an integer height grid
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Slope

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Finset
open scoped Classical

/-- Date zero in a record process denotes the initial tangent pair at
positions one and zero. The row joining dates n and n+1 is at position n+1. -/
structure Track where
  f : ℕ → ℝ
  B : ℕ → ℝ
  start : f 0 = 0
  zero : B 0 = 0
  up : ∀ n, f (n+1) - f n ≤ B (n+1) - B n
  lo : ∀ n, 0.756 ≤ B (n+1) - B n
  hi : ∀ n, B (n+1) - B n ≤ 1

open Decay (ceiling ceiling_le_iff le_ceiling ceiling_mono ceiling_next label label_count)

namespace Track

variable (t : Track)

def discount (c : ℝ) (n : ℕ) := t.f n - c*t.B n
def Record (c : ℝ) (n : ℕ) := ∀ i ≤ n, t.discount c i ≤ t.discount c n
def Earned (r j : ℕ) := ∀ i < j,
  0.485*(t.f j-label r) ≤ t.discount 0.515 j - t.discount 0.515 i

def Seen (r : ℕ) := ∃ j, 0 < j ∧ t.Record 0.515 j ∧
  ceiling t.f (j-1) ≤ label r ∧ label r ≤ t.f j ∧ t.Earned r j

theorem B_mono : Monotone t.B :=
  monotone_nat_of_le_succ (fun i => by linarith only [t.lo i])

theorem step (n : ℕ) : t.f (n+1) ≤ t.f n + 1 := by
  linarith only [t.up n,t.hi n]

theorem growth {i n : ℕ} (h : i ≤ n) :
    t.f n ≤ t.f i + ((n:ℝ)-i) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [Nat.cast_succ]; linarith only [ih,t.step n]

theorem width {r : ℕ} (h : t.Seen r) :
    ∃ j, 0 < j ∧ t.Record 0.515 j ∧ t.f j ∈ Set.Icc (label r) (label r+1) ∧ t.Earned r j := by
  obtain ⟨_|j,hj,hr,hl,hu,hp⟩ := h
  · omega
  exact ⟨_,hj,hr,⟨hu,(t.step j).trans
    (add_le_add_left ((le_ceiling t.f (le_refl j)).trans hl) 1)⟩,hp⟩

theorem past {j i : ℕ} {c : ℝ} (hr : t.Record c j) (hc : 0 ≤ c) (hij : i ≤ j) :
    t.f i ≤ t.f j := by
  have h := hr i hij
  unfold discount at h
  linarith only [h,mul_le_mul_of_nonneg_left (t.B_mono hij) hc]

theorem paid_step (n : ℕ) :
    ceiling (t.discount 0.515) (n+1) - ceiling (t.discount 0.515) n ≤
      0.485 * (ceiling t.f (n+1) - ceiling t.f n) := by
  have hf := ceiling_mono t.f (Nat.le_succ n)
  have hd : ceiling t.f n ≤ ceiling (t.discount 0.515) n + 0.515 * t.B n := by
    refine ceiling_le_iff.mpr fun i hi => ?_
    have h := le_ceiling (t.discount 0.515) hi
    unfold discount at h ⊢
    linarith only [h,t.B_mono hi]
  have hs : ceiling t.f (n+1) ≤ ceiling t.f n + (t.B (n+1)-t.B n) := by
    rw [ceiling_next]; apply max_le
    · linarith only [t.lo n]
    linarith only [t.up n,le_ceiling t.f (le_refl n)]
  rw [ceiling_next (t.discount _),← max_sub_sub_right]
  apply max_le
  · linarith only [hf]
  unfold discount at hd ⊢
  linarith only [hs,hd,le_ceiling t.f (le_refl (n+1))]

theorem discount_le (n : ℕ) :
    ceiling t.f n - 0.515*t.B n ≤ ceiling (t.discount 0.515) n := by
  rw [sub_le_iff_le_add]
  refine ceiling_le_iff.mpr fun i hi => ?_
  have h := le_ceiling (t.discount 0.515) hi
  unfold discount at h ⊢
  linarith only [h,t.B_mono hi]

/-- Charge each new missed level at the first crossing of its height.
Only the rise of the ordinary maximum is charged on a nonrecord date. -/
theorem lost (n : ℕ) (s : Finset ℕ)
    (h : ∀ r ∈ s, 0 < label r ∧ label r ≤ ceiling t.f n ∧ ¬t.Seen r) :
    (s.card:ℝ) ≤ 4096*(ceiling t.f n - ceiling (t.discount 0.515) n * (200/97)) + n := by
  induction n generalizing s with
  | zero =>
    have hs : s = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      obtain ⟨hl,hr,_⟩ := h i hi
      simp [t.start] at hr
      exact hl.not_ge hr
    simp [hs,discount,t.start,t.zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    let g := t.discount 0.515
    let edge := ceiling t.f (n+1) -
      (ceiling g (n+1) - ceiling g n) * (200/97)
    have ha : ceiling t.f n ≤ edge := by
      unfold edge g
      linarith only [t.paid_step n]
    have he (i) (hi : i ∈ s) : label i ≤ edge := by
      have hh := h i hi
      by_contra! ht
      have hd : ceiling g n < ceiling g (n+1) := by
        unfold edge at ht
        linarith only [ht,hh.2.1]
      have hf : ceiling t.f n < label i := ha.trans_lt ht
      have hc : ceiling g n < g (n+1) := by
        rw [ceiling_next] at hd
        exact (lt_max_iff.mp hd).resolve_left (lt_irrefl _)
      have hu : ceiling t.f (n+1) = t.f (n+1) := by
        have h' := hh.2.1
        rw [ceiling_next] at h' ⊢
        exact max_eq_right (hf.le.trans ((le_max_iff.mp h').resolve_left hf.not_ge))
      refine hh.2.2 ⟨n+1,n.succ_pos,?_,hf.le,hh.2.1.trans_eq hu,?_⟩
      · intro m hm
        rcases hm.eq_or_lt with rfl|hm
        · exact le_rfl
        exact (le_ceiling g (Nat.le_of_lt_succ hm)).trans hc.le
      intro m hm
      change _ ≤ g (n+1) - g m
      unfold edge at ht
      rw [hu,ceiling_next g,max_eq_right hc.le] at ht
      linarith only [ht,le_ceiling g (Nat.le_of_lt_succ hm)]
    have hh := ih (s.filter fun i => label i ≤ ceiling t.f n) fun i hi => by
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      exact ⟨(h i hi).1,hi',(h i hi).2.2⟩
    have hu := label_count (s := s.filter fun i => ¬label i ≤ ceiling t.f n)
      ha fun i hi => by
        obtain ⟨hi,hi'⟩ := mem_filter.mp hi
        exact ⟨le_of_not_ge hi',he _ hi⟩
    have hc := congrArg Nat.cast (α := ℕ) (β := ℝ)
      (card_filter_add_card_filter_not (s := s) (fun i => label i ≤ ceiling t.f n))
    rw [Nat.cast_add] at hc
    unfold edge g at hu
    linarith only [hc,hh,hu]

theorem missed (n : ℕ) (s : Finset ℕ)
    (h : ∀ r ∈ s, 0 < label r ∧ label r ≤ t.f n ∧ ¬t.Seen r) :
    (s.card:ℝ) / 4096 ≤ (103/97)*(t.B n - t.f n) + n/4096 := by
  have hh := t.lost n s fun r hr => ⟨(h r hr).1,
    (h r hr).2.1.trans (le_ceiling _ le_rfl),(h r hr).2.2⟩
  linarith only [hh,t.discount_le n,le_ceiling t.f (le_refl n)]

end Track

end StandardMapModerateThreshold.Slope

/-!
## Activation and multiplicity of a common pair of records
-/

namespace StandardMapModerateThreshold.Slope

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Finset
open Decay (label label_count)
open scoped Classical

def grid (H : ℝ) := Icc (21*4096) ⌊4096*(H-2344)⌋₊

theorem mem_grid {i : ℕ} {H : ℝ} :
    i ∈ grid H ↔ 21 ≤ label i ∧ label i ≤ H-2344 := by
  rw [grid,mem_Icc,label,le_div_iff₀ (by norm_num),div_le_iff₀ (by norm_num),mul_comm 4096]
  have hh : 21*4096 ≤ i ↔ (21:ℝ)*4096 ≤ i := by norm_cast
  rw [hh]
  by_cases hi : (21:ℝ)*4096 ≤ i
  · simp only [hi,true_and]
    exact (Nat.le_floor_iff' (by intro he; rw [he,Nat.cast_zero] at hi; norm_num at hi))
  simp [hi]

theorem grid_size (H : ℝ) : H-2365 ≤ ((grid H).card:ℝ)/4096 := by
  have hf := Nat.lt_floor_add_one (4096*(H-2344))
  have hu : (⌊4096*(H-2344)⌋₊:ℝ) + 1 ≤ ((grid H).card:ℝ)+21*4096 := by
    unfold grid
    rw [Nat.card_Icc]
    exact_mod_cast (show ⌊4096*(H-2344)⌋₊+1 ≤ (⌊4096*(H-2344)⌋₊+1-21*4096)+21*4096 by omega)
  linarith only [hf,hu]

theorem grid_cap {H : ℝ} (h : 0 ≤ H) : ((grid H).card:ℝ) / 4096 ≤ H := by
  rcases lt_or_ge H 2365 with hH|hH
  · have ht : grid H = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      obtain ⟨hl,hr⟩ := mem_grid.mp hi
      linarith only [hH,hl,hr]
    simpa only [ht,card_empty,Nat.cast_zero,zero_div] using h
  have hh := label_count (s := grid H) (by linarith only [hH] : 21 ≤ H-2344)
    (fun _ hi => mem_grid.mp hi)
  linarith only [hh]

variable {t u : Track} {n m r j : ℕ} {H : ℝ}

def Track.lift (t : Track) (j : ℕ) :=
  t.discount 0.511 j - Decay.ceiling (t.discount 0.511) (j-1)

def Track.portion (t : Track) (j : ℕ) := min 1 (max 0 (t.lift j * (200/97)))
def Track.quota (t : Track) (j : ℕ) := min 1 (max 0.05 (t.portion j + 0.006))

theorem Track.portion_nn (t : Track) (j : ℕ) : 0 ≤ t.portion j :=
  le_min zero_le_one (le_max_left _ _)

theorem Track.portion_le (t : Track) (j : ℕ) : t.portion j ≤ 1 := min_le_left _ _

theorem Track.le_quota (t : Track) (j : ℕ) : 0.05 ≤ t.quota j :=
  le_min (by norm_num) (le_max_left _ _)

theorem Track.quota_le (t : Track) (j : ℕ) : t.quota j ≤ 1 := min_le_left _ _

theorem Track.portion_quota (t : Track) (j : ℕ) :
    t.portion j + 0.006 ≤ 1.006*t.quota j := by
  by_cases h : 1 ≤ max 0.05 (t.portion j + 0.006)
  · rw [Track.quota,min_eq_left h]; linarith only [t.portion_le j]
  rw [Track.quota,min_eq_right (le_of_not_ge h)]
  linarith only [le_max_right 0.05 (t.portion j + 0.006),t.portion_nn j]

def Track.near (t : Track) (j r : ℕ) :=
  t.f j ∈ Set.Icc (label r-0.0025) (label r+t.portion j+0.0025)

theorem Track.covers (t : Track) (H : ℝ) (j : ℕ) :
    (({r ∈ grid H | t.near j r}).card:ℝ) ≤ 1.006*t.quota j*4096 := by
  have h := label_count (s := {r ∈ grid H | t.near j r})
    (by linarith only [t.portion_nn j] : t.f j-t.portion j-0.0025 ≤ t.f j+0.0025) fun i hi => by
      obtain ⟨hl,hu⟩ := (mem_filter.mp hi).2
      constructor <;> linarith only [hl,hu]
  linarith only [h,t.portion_quota j]

theorem Track.room (ht : H-0.095 ≤ t.f n) (hi : r ∈ grid H)
    (hj : t.Record 0.511 j) (hn : t.near j r) :
    20 ≤ t.f j ∧ j + 2340 < n := by
  obtain ⟨hl,hr⟩ := mem_grid.mp hi
  obtain ⟨hv,hw⟩ := hn
  have he : t.f j + 2342 < t.f n := by linarith only [ht,hw,hr,t.portion_le j]
  have hn' : j ≤ n := le_of_not_ge fun h => by
    linarith only [he,t.past hj (by norm_num) h]
  have hh : (j:ℝ)+2340 < n := by linarith only [t.growth hn',he]
  exact ⟨by linarith only [hl,hv],by exact_mod_cast hh⟩

theorem Track.unseen (ht : H-0.095 ≤ t.f n) :
    (({i ∈ grid H | ¬t.Seen i}).card:ℝ) / 4096 ≤
      (103/97)*(t.B n - H + 0.095) + n/4096 := by
  refine (t.missed n _ ?_).trans (by linarith only [ht])
  intro r hr
  obtain ⟨hr,h⟩ := mem_filter.mp hr
  obtain ⟨hl,hu⟩ := mem_grid.mp hr
  exact ⟨by linarith only [hl],by linarith only [hu,ht],h⟩

theorem Track.height_le (t : Track) (a : ℕ) : t.f a ≤ a := by
  simpa only [t.start,Nat.cast_zero,zero_add,sub_zero] using t.growth (Nat.zero_le a)

theorem Track.height_B (t : Track) (a : ℕ) : t.f a ≤ t.B a := by
  induction a with
  | zero => rw [t.start,t.zero]
  | succ n ih => linarith only [ih,t.up n]

theorem lower {D : ℕ → ℝ} (ht : H-0.095 ≤ t.f n) (hu : H-0.095 ≤ u.f m)
    (hd : ∀ i ∈ grid H, 0 ≤ D i) (hd' : ∀ i ∈ grid H, t.Seen i → u.Seen i → 1 ≤ D i) :
    H - 2367 - (206/97)*((t.B n+u.B m)/2-H) - ((n:ℝ)+m)/4096 ≤
      (∑ i ∈ grid H, D i)/4096 := by
  have he : ((grid H).card:ℝ) ≤
      (∑ i ∈ grid H, D i) + ({i ∈ grid H | ¬t.Seen i}.card:ℝ) +
      ({i ∈ grid H | ¬u.Seen i}.card:ℝ) := by
    let e (v : Track) (i : ℕ) := if ¬v.Seen i then (1:ℝ) else 0
    have hh (v) : (∑ i ∈ grid H, e v i) = ({i ∈ grid H | ¬v.Seen i}.card:ℝ) := by
      simp only [e,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [← hh,← hh,← sum_add_distrib,← sum_add_distrib]
    rw [show ((grid H).card:ℝ) = ∑ _i ∈ grid H, (1:ℝ) by rw [sum_const,nsmul_eq_mul,mul_one]]
    apply sum_le_sum
    intro i hi
    unfold e
    split_ifs with h₁ h₂
    · simpa only [add_zero] using hd' i hi h₁ h₂
    · linarith only [hd i hi]
    · linarith only [hd i hi]
    linarith only [hd i hi]
  linarith only [he,grid_size H,Track.unseen ht,Track.unseen hu]

def allot (t : Track) (n : ℕ) (p : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ range n, if t.near j r then p j else 0

theorem allot_nn {p : ℕ → ℝ} (h : ∀ j, 0 ≤ p j) :
    0 ≤ allot t n p r :=
  sum_nonneg fun j _ => ite_nonneg (h j) le_rfl

theorem allot_at {p : ℕ → ℝ} (h : ∀ j, 0 ≤ p j) (hj : j < n) (hr : t.near j r) :
    p j ≤ allot t n p r := by
  have hs (i : ℕ) (_ : i ∈ range n) : 0 ≤ if t.near i r then p i else 0 :=
    ite_nonneg (h i) le_rfl
  simpa only [ite_eq_left hr,allot] using! single_le_sum hs (mem_range.mpr hj)

theorem allot_total {p : ℕ → ℝ} (h : ∀ j, 0 ≤ p j) :
    (∑ r ∈ grid H, allot t n p r)/4096 ≤ 1.006*(∑ j ∈ range n, t.quota j*p j) := by
  unfold allot
  rw [sum_comm,sum_div,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right (t.covers H i) (h i)]

theorem upper {p q D S : ℕ → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (hs : ∀ i ∈ grid H, S i < D i →
      (∃ j < n, t.near j i ∧ D i-S i ≤ p j) ∨
      (∃ j < m, u.near j i ∧ D i-S i ≤ q j)) :
    (∑ i ∈ grid H, (D i - S i))/4096 ≤
      1.006*((∑ j ∈ range n, t.quota j*p j) + ∑ j ∈ range m, u.quota j*q j) := by
  have ht (i) (hi : i ∈ grid H) : D i-S i ≤ allot t n p i + allot u m q i := by
    rcases le_or_gt (D i) (S i) with h|h
    · exact (sub_nonpos.mpr h).trans (add_nonneg (allot_nn hp) (allot_nn hq))
    rcases hs i hi h with ⟨j,hj,hn,h'⟩|⟨j,hj,hn,h'⟩
    · exact le_add_of_le_of_nonneg (h'.trans (allot_at hp hj hn)) (allot_nn hq)
    exact le_add_of_nonneg_of_le (allot_nn hp) (h'.trans (allot_at hq hj hn))
  have hh := sum_le_sum ht
  rw [sum_add_distrib] at hh
  linarith only [hh,allot_total (H := H) (t := t) (n := n) hp,
    allot_total (H := H) (t := u) (n := m) hq]

end StandardMapModerateThreshold.Slope
