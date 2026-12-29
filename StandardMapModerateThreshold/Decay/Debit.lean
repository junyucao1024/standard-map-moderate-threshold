module

public import StandardMapModerateThreshold.Decay.Records

/-!
# Activation and multiplicity of a common pair of records
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Decay

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Finset
open scoped Classical

def grid (H : ℝ) := Icc (13*4096) ⌊4096*(H-1516)⌋₊

theorem mem_grid {i : ℕ} {H : ℝ} :
    i ∈ grid H ↔ 13 ≤ label i ∧ label i ≤ H-1516 := by
  rw [grid,mem_Icc,label,le_div_iff₀ (by norm_num),div_le_iff₀ (by norm_num),mul_comm 4096]
  have hh : 13*4096 ≤ i ↔ (13:ℝ)*4096 ≤ i := by norm_cast
  rw [hh]
  by_cases hi : (13:ℝ)*4096 ≤ i
  · simp only [hi,true_and]
    exact (Nat.le_floor_iff' (by intro he; rw [he,Nat.cast_zero] at hi; norm_num at hi))
  simp [hi]

theorem grid_size (H : ℝ) : H-1529 ≤ ((grid H).card:ℝ)/4096 := by
  have hf := Nat.lt_floor_add_one (4096*(H-1516))
  have hu : (⌊4096*(H-1516)⌋₊:ℝ) + 1 ≤ ((grid H).card:ℝ)+13*4096 := by
    unfold grid
    rw [Nat.card_Icc]
    exact_mod_cast (show ⌊4096*(H-1516)⌋₊+1 ≤ (⌊4096*(H-1516)⌋₊+1-13*4096)+13*4096 by omega)
  linarith only [hf,hu]

theorem grid_cap {H : ℝ} (h : 0 ≤ H) : ((grid H).card:ℝ) / 4096 ≤ H := by
  rcases lt_or_ge H 1529 with hH|hH
  · have ht : grid H = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      obtain ⟨hl,hr⟩ := mem_grid.mp hi
      linarith only [hH,hl,hr]
    simpa only [ht,card_empty,Nat.cast_zero,zero_div] using h
  have hh := label_count (s := grid H) (by linarith only [hH] : 13 ≤ H-1516)
    (fun _ hi => mem_grid.mp hi)
  linarith only [hh]

variable {t u : Track} {n m r j : ℕ} {H : ℝ}

def Track.near (t : Track) (j r : ℕ) :=
  t.f j ∈ Set.Icc (label r-0.002) (label r+1.002)

theorem Track.covers (t : Track) (H : ℝ) (j : ℕ) :
    (({r ∈ grid H | t.near j r}).card:ℝ) ≤ 1.005*4096 := by
  have h := label_count (s := {r ∈ grid H | t.near j r})
    (by linarith only : t.f j-1.002 ≤ t.f j+0.002) fun i hi => by
      obtain ⟨hl,hu⟩ := (mem_filter.mp hi).2
      constructor <;> linarith only [hl,hu]
  linarith only [h]

theorem Track.room (ht : H-0.08 ≤ t.f n) (hi : r ∈ grid H)
    (hj : t.Record 0.56 j) (hn : t.near j r) :
    12 ≤ t.f j ∧ j + 1512 < n := by
  obtain ⟨hl,hr⟩ := mem_grid.mp hi
  obtain ⟨hv,hw⟩ := hn
  have he : t.f j + 1514 < t.f n := by linarith only [ht,hw,hr]
  have hn' : j ≤ n := le_of_not_ge fun h => by
    linarith only [he,t.past hj (by norm_num) h]
  have hh : (j:ℝ)+1512 < n := by linarith only [t.growth hn',he]
  exact ⟨by linarith only [hl,hv],by exact_mod_cast hh⟩

theorem Track.unseen (ht : H-0.08 ≤ t.f n) :
    (({i ∈ grid H | ¬t.Seen i}).card:ℝ) / 4096 ≤
      (563/437)*(t.B n - H + 0.08) + n/4096 := by
  refine (t.missed n _ ?_).trans (by linarith only [ht])
  intro r hr
  obtain ⟨hr,h⟩ := mem_filter.mp hr
  obtain ⟨hl,hu⟩ := mem_grid.mp hr
  exact ⟨by linarith only [hl],by linarith only [hu,ht],h⟩

theorem lower {D : ℕ → ℝ} (ht : H-0.08 ≤ t.f n) (hu : H-0.08 ≤ u.f m)
    (hd : ∀ i ∈ grid H, 0 ≤ D i) (hd' : ∀ i ∈ grid H, t.Seen i → u.Seen i → 1 ≤ D i) :
    H - 1531 - (1126/437)*((t.B n+u.B m)/2-H) - ((n:ℝ)+m)/4096 ≤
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
    (∑ r ∈ grid H, allot t n p r)/4096 ≤ 1.005*(∑ j ∈ range n, p j) := by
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
      1.005*((∑ j ∈ range n, p j) + ∑ j ∈ range m, q j) := by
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

end StandardMapModerateThreshold.Decay

/-!
## Comparison at an arbitrary pair of endpoint dates
-/

namespace StandardMapModerateThreshold.Decay

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Finset

structure EndPoint (t : Track) (H : ℝ) (n : ℕ) (e : ℕ → ℝ) (W : ℝ) where
  S : ℝ
  d : ℕ → ℝ
  height : H - 0.08 ≤ t.f n
  nonneg : 0 ≤ S
  pos : ∀ i < n, 0 ≤ d i
  total : ∑ i ∈ range n, d i ≤ S - H + 0.08
  early : ∀ i, 0 ≤ e i
  counted : ∑ i ∈ range n, e i ≤ 0.029*n + W

variable {t u : Track} {H W V : ℝ} {n m : ℕ} {e f : ℕ → ℝ}

def EndPoint.pay (a : EndPoint t H n e W) (j : ℕ) :=
  e j + 5/8 * (if j+1512 < n then a.d (j+1512) else 0)

theorem EndPoint.pay_nn (a : EndPoint t H n e W) (j : ℕ) : 0 ≤ a.pay j := by
  apply add_nonneg (a.early j)
  apply mul_nonneg (by norm_num)
  split
  · apply a.pos; assumption
  exact le_rfl

theorem EndPoint.estimate (a : EndPoint t H n e W) :
    ∑ j ∈ range n, a.pay j ≤ 0.029*n + W + 5/8 * (a.S-H+0.08) := by
  unfold pay
  rw [sum_add_distrib,← mul_sum,← sum_filter]
  refine add_le_add a.counted (mul_le_mul_of_nonneg_left (le_trans ?_ a.total) (by norm_num))
  let s := (range n).filter fun j => j+1512 < n
  let g (i : ℕ) := i+1512
  have ht : s.image g ⊆ range n := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (mem_filter.mp hi).2
  have hh := sum_le_sum_of_subset_of_nonneg ht
    (f := a.d) fun i hi _ => a.pos i (mem_range.mp hi)
  rwa [sum_image (by intro i _ j _; unfold g; omega : Set.InjOn g s)] at hh

def EndPoint.Pays (a : EndPoint t H n e W) (r : ℕ) (x : ℝ) :=
  ∃ j, t.Record 0.56 j ∧ t.near j r ∧ x ≤ e j + (5/8)*a.d (j+1512)

theorem EndPoint.bill (a : EndPoint t H n e W) {r : ℕ} {x : ℝ}
    (hr : r ∈ grid H) (h : a.Pays r x) :
    ∃ j < n, t.near j r ∧ x ≤ a.pay j := by
  obtain ⟨j,hj,hn,he⟩ := h
  have hh := (Track.room a.height hr hj hn).2
  exact ⟨j,by omega,hn,by rw [pay,ite_eq_left hh]; exact he⟩

def ticket (D S : ℝ) := 0.06*S - 0.023*D - 0.000001

theorem ticket_sum {D S : ℕ → ℝ} {Z : ℝ} (h : 0 ≤ H)
    (hz : ∑ i ∈ grid H, ticket (D i) (S i) ≤ 4096*1524*Z) :
    0.37*((∑ i ∈ grid H, D i)/4096) - 0.6*((∑ i ∈ grid H, (D i-S i))/4096)
      ≤ 15240*Z + 0.00001*H := by
  unfold ticket at hz
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul] at hz
  rw [sum_sub_distrib]
  linarith only [hz,grid_cap h]

def reimbursement (W V Z : ℝ) := (1540*0.37+0.603*(W+V)+15240*Z)/2.077

private theorem balance {B A l Z D E : ℝ} (hh : 0 ≤ H)
    (hb : 0 ≤ B) (ha : 0 ≤ A) (hl : 0 ≤ l)
    (hd : H - 1531 - (1126/437)*(B/2-H) - l/4096 ≤ D)
    (he : E ≤ 1.005*(0.029*l + W + V + 5/8*(A-2*H+0.16)))
    (hz : 0.37*D - 0.6*E ≤ 15240*Z + 0.00001*H) :
    H - (0.46*B+0.363*A+0.017*(l+1))/2 ≤ reimbursement W V Z := by
  rw [reimbursement,le_div_iff₀ (by norm_num : (0:ℝ)<2.077)]
  linarith only [hh,hb,ha,hl,hd,he,hz]

theorem comparison (a : EndPoint t H n e W) (b : EndPoint u H m f V)
    {D S : ℕ → ℝ} {Z : ℝ} (hh : 0 ≤ H)
    (hd : ∀ i ∈ grid H, 0 ≤ D i) (hd' : ∀ i ∈ grid H, t.Seen i → u.Seen i → 1 ≤ D i)
    (hs : ∀ i ∈ grid H, S i < D i → a.Pays i (D i-S i) ∨ b.Pays i (D i-S i))
    (hz : ∑ i ∈ grid H, ticket (D i) (S i) ≤ 4096*1524*Z) :
    H - (0.46*(t.B n + u.B m)+0.363*(a.S+b.S)+0.017*(n + (m:ℝ)+1))/2 ≤
      reimbursement W V Z := by
  have hu := upper a.pay_nn b.pay_nn (H := H) (t := t) (u := u) (D := D) (S := S)
    (n := n) (m := m) fun i hi h => (hs i hi h).imp (a.bill hi) (b.bill hi)
  have hb (v : Track) (j : ℕ) : 0 ≤ v.B j := v.zero ▸ v.B_mono (Nat.zero_le j)
  exact balance hh (add_nonneg (hb _ _) (hb _ _)) (add_nonneg a.nonneg b.nonneg)
    (by positivity) (lower a.height b.height hd hd')
    (by linarith only [hu,a.estimate,b.estimate]) (ticket_sum hh hz)

end StandardMapModerateThreshold.Decay
