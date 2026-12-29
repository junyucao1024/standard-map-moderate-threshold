module

public import StandardMapModerateThreshold.Turn.Bands

/-!
# Alternation of the signed half-period tests
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Scorecard

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z t a b r s B : ℝ}

open Beam Ripple Swing Twist
open Oscillation (zeros zeros_card zero_mem)
open Comparable (parity)

variable {f : ℝ → ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}
variable {l : ℤ}
variable {F : Track u x} {G : Track v x}
open Turn
open Finset
variable {Q : Polynomial ℝ}

def Good (P : Polynomial ℝ) (u v : Arm k B) (l : ℤ) (a b : ℝ) :=
  ∀ z ∈ Ioo a b, Signed P u v z (-parity l)

open Classical in
def flag (P : Polynomial ℝ) (u v : Arm k B) (l : ℤ) (a b : ℝ) : ℝ :=
  if Good P u v l a b then 1 else 0

def rank (P : Polynomial ℝ) := Swing.index (zeros P)

theorem rank_mono (P : Polynomial ℝ) : Monotone (rank P) := index_mono _

theorem rank_cap (P : Polynomial ℝ) (a b : ℝ) :
    rank P b-rank P a ≤ (P.natDegree:ℝ) :=
  (index_le _ _ _).trans (Nat.cast_le.mpr (zeros_card P))

theorem rank_rise (hs : s < t) (hz : z ∈ Ioo s t) (hp : z ∈ zeros P) :
    1 ≤ rank P t-rank P s := by
  obtain ⟨Q,hq,h⟩ := localize (zeros P) hs.le
  rw [rank,← hq]
  exact_mod_cast Finset.Nonempty.card_pos ⟨z,h z hz hp⟩

structure Pin (P : Polynomial ℝ) (u v : Arm k B) (l : ℤ) (a b z : ℝ) : Prop where
  mem : z ∈ Ioo a b
  fail : Good P u v l a b ∨ ¬Signed P u v z (-parity l)

theorem pin (P : Polynomial ℝ) (u v : Arm k B) (l : ℤ) (hab : a < b) :
    ∃ z, Pin P u v l a b z := by
  by_cases h : Good P u v l a b
  · obtain ⟨z,hz⟩ := exists_between hab
    exact ⟨z,hz,Or.inl h⟩
  unfold Good at h
  push Not at h
  obtain ⟨z,hz,hh⟩ := h
  exact ⟨z,hz,Or.inr hh⟩

theorem Pin.unit (_h : Pin P u v l a b z) : 0 ≤ flag P u v l a b := by
  unfold flag; split <;> norm_num

theorem Window_nonzero (H : Window F a b) (hz : z ∈ Icc a b) : u.joint z ≠ 0 :=
  mul_ne_zero (u.head_ne (H.onTrack z hz).bound)
    (abs_pos.mp ((mul_pos (by norm_num) u.posρ).trans_le (H.onTrack z hz).low))

theorem rise_if_opposite (J : Pair F G a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s < t) (h : ¬ Signed P u v s (-parity l))
    (h' : ¬ Signed P u v t (-parity (l+1))) : 1 ≤ rank P t-rank P s := by
  let f := fun z => -parity l * (P.eval z / weight u v z)
  have hl : f s < 0 := lt_of_not_ge (fun he => h ⟨dir l,he⟩)
  have hr : 0 < f t := by
    have he : -parity (l+1) * (P.eval t / weight u v t) < 0 :=
      lt_of_not_ge (fun he => h' ⟨dir _,he⟩)
    rw [Comparable.parity_succ,neg_neg] at he
    dsimp only [f]; rw [neg_mul]; exact neg_pos.mpr he
  have hc : ContinuousOn f (Icc s t) := by
    have hw : Continuous (weight u v) :=
      (u.head_cont.mul u.flux_cont).mul (v.head_cont.mul v.flux_cont)
    apply continuousOn_const.mul (P.continuous.continuousOn.div hw.continuousOn _)
    intro z hz
    have hz' := Icc_subset_Icc hs.1 ht.2 hz
    exact mul_ne_zero (Window_nonzero J.slow hz') (Window_nonzero J.fast hz')
  obtain ⟨z,hz,hf⟩ := intermediate_value_Ioo hst.le hc (show (0:ℝ) ∈ _ from ⟨hl,hr⟩)
  have hp : P ≠ 0 := by
    intro hp; unfold f at hl; simp [hp] at hl
  apply rank_rise hst hz
  have hg := (mul_eq_zero.mp hf).resolve_left (left_ne_zero_of_mul hl.ne)
  apply (zero_mem hp).mpr
  have hz' := Icc_subset_Icc hs.1 ht.2 (Ioo_subset_Icc_self hz)
  exact (div_eq_zero_iff.mp hg).resolve_right
    (mul_ne_zero (Window_nonzero J.slow hz') (Window_nonzero J.fast hz'))

theorem pin_add (J : Pair F G s t) (hs : a ∈ Icc s t) (ht : b ∈ Icc s t)
    (hp : Pin P u v l a y r) (hq : Pin P u v (l+1) y b z) :
    1 ≤ flag P u v l a y + flag P u v (l+1) y b + (rank P z-rank P r) := by
  have h := hp.mem.2.trans hq.mem.1
  have hr := rank_mono P h.le
  have ht' := hp.unit
  have hs' := hq.unit
  rcases hp.fail with h₁|h₁
  · have he : flag P u v l a y = 1 := by rw [flag,ite_eq_left h₁]
    linarith only [hr,he,hs']
  rcases hq.fail with h₂|h₂
  · have he : flag P u v (l+1) y b = 1 := by rw [flag,ite_eq_left h₂]
    linarith only [hr,he,ht']
  have he := rise_if_opposite J
    ⟨hs.1.trans hp.mem.1.le,(h.le.trans hq.mem.2.le).trans ht.2⟩
    ⟨hs.1.trans (hp.mem.1.le.trans h.le),hq.mem.2.le.trans ht.2⟩ h h₁ h₂
  linarith only [he,ht',hs']

end StandardMapModerateThreshold.Scorecard

/-!
## Packing consecutive half-periods in an ordered interval
-/

namespace StandardMapModerateThreshold.Scorecard

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z a b s B : ℝ} {i j n : ℕ}

open Beam Ripple Swing Twist

variable {f : ℝ → ℝ} {d w : ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}
variable {l : ℤ}
variable {F : Track u x} {G : Track v x}
open Turn
open Finset (range sum_range_succ)
variable {τ : ℕ → ℝ}

structure Table (F : Track u x) (G : Track v x) (a b : ℝ) (l : ℤ)
    (n : ℕ) (τ : ℕ → ℝ) : Prop extends Pair F G a b where
  inside : ∀ i ≤ n, τ i ∈ Icc a b
  phase : ∀ i ≤ n, F.f (τ i) = ((l:ℝ)+i)/2-0.25

theorem table (J : Pair F G a b) (hh : 1 ≤ F.f b-F.f a) :
    ∃ (l : ℤ) (n : ℕ) (τ : ℕ → ℝ), Table F G a b l n τ ∧
      F.f b-F.f a ≤ (n:ℝ)/2+1 := by
  let l := ⌈2*F.f a+0.5⌉
  let j := ⌊2*F.f b+0.5⌋
  have hl : 2*F.f a+0.5 ≤ (l:ℝ) := Int.le_ceil _
  have hl' : (l:ℝ) < 2*F.f a+0.5+1 := Int.ceil_lt_add_one _
  have hj : (j:ℝ) ≤ 2*F.f b+0.5 := Int.floor_le _
  have hj' : 2*F.f b+0.5 < (j:ℝ)+1 := Int.lt_floor_add_one _
  have hi : l ≤ j := by exact_mod_cast (show (l:ℝ) ≤ j by linarith only [hl',hj',hh])
  let n := (j-l).toNat
  have hn : (n:ℝ) = (j:ℝ)-l := by
    unfold n
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hi)]
    push_cast; rfl
  have find (i : ℕ) : ∃ z : ℝ, i ≤ n → z ∈ Icc a b ∧ F.f z = ((l:ℝ)+i)/2-0.25 := by
    by_cases he : i ≤ n
    · have hp : (i:ℝ) ≤ n := Nat.cast_le.mpr he
      obtain ⟨z,hz,hf⟩ := J.slow.curve.surject (z:=((l:ℝ)+i)/2-0.25)
        ⟨by linarith only [hl,Nat.cast_nonneg (α:=ℝ) i],by linarith only [hj,hn,hp]⟩
      exact ⟨z,fun _ => ⟨hz,hf⟩⟩
    exact ⟨a,fun h => (he h).elim⟩
  choose τ hτ using find
  exact ⟨l,n,τ,⟨J,fun i hi => (hτ i hi).1,fun i hi => (hτ i hi).2⟩,
    by linarith only [hl',hj',hn]⟩

namespace Table
variable (J : Table F G a b l n τ)
include J

theorem ordered (h : i ≤ j) (hj : j ≤ n) : τ i ≤ τ j := by
  apply (J.slow.curve.rise.le_iff_le (J.inside _ (h.trans hj)) (J.inside _ hj)).mp
  rw [J.phase i (h.trans hj),J.phase j hj]
  gcongr

theorem step (hi : i < n) : τ i < τ (i+1) := by
  apply (J.slow.curve.rise.lt_iff_lt (J.inside _ hi.le) (J.inside _ hi)).mp
  rw [J.phase i hi.le,J.phase (i+1) hi,Nat.cast_succ]
  linarith only

theorem between (hi : i < n) : Pair F G (τ i) (τ (i+1)) :=
  J.sub (J.inside i hi.le).1 (J.step hi).le (J.inside (i+1) hi).2

theorem faces (hi : i < n) :
    ordinate F (l+i) (τ i) = -0.25 ∧ ordinate F (l+i) (τ (i+1)) = 0.25 := by
  rw [ordinate,ordinate,J.phase _ hi.le,J.phase (i+1) hi]
  push_cast
  constructor <;> ring
end Table

def tallies (P : Polynomial ℝ) (u v : Arm k B) (l : ℤ) (τ : ℕ → ℝ) (i : ℕ) :=
  flag P u v (l+i) (τ i) (τ (i+1))

theorem line_sum (d : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (d (i+1) - d i) = d n-d 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; abel

theorem adjacent (d w : ℕ → ℝ) (hn : ∀ i, d i ≥ 0)
    (he : ∀ i < n, 1 ≤ d i + d (i+1) + (w (i+1)-w i)) :
    (n:ℝ) ≤ 2*(∑ i ∈ range (n+1), d i) + (w n-w 0) := by
  have hl := Finset.sum_le_sum (s:=range n) (fun i hi => he i (Finset.mem_range.mp hi))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,Finset.sum_add_distrib,
    line_sum,Finset.sum_add_distrib] at hl
  have hr := line_sum d n
  rw [Finset.sum_sub_distrib] at hr
  rw [sum_range_succ]
  linarith only [hr,hl,hn n,hn 0]

theorem Table.count (J : Table F G a b l n τ) (P : Polynomial ℝ) :
    (n:ℝ) ≤ 2*(∑ i ∈ range n, tallies P u v l τ i) + 1 + (rank P b-rank P a) := by
  have hr := rank_mono P J.ab
  cases n with
  | zero => rw [Finset.range_zero,Finset.sum_empty,Nat.cast_zero]; linarith only [hr]
  | succ n =>
    have find (i : ℕ) : ∃ z, i ≤ n → Pin P u v (l+i) (τ i) (τ (i+1)) z := by
      by_cases he : i ≤ n
      · obtain ⟨z,hz⟩ := pin P u v (l+i) (J.step (Nat.lt_succ_of_le he))
        exact ⟨z,fun _ => hz⟩
      exact ⟨0,fun hi => (he hi).elim⟩
    choose z hz using find
    have hb : z n ≤ b :=
      (hz n le_rfl).mem.2.le.trans (J.inside (n+1) le_rfl).2
    have ha : a ≤ z 0 :=
      (J.inside 0 (Nat.zero_le _)).1.trans (hz 0 (Nat.zero_le _)).mem.1.le
    have hi : ∀ i, 0 ≤ tallies P u v l τ i := by
      intro i; unfold tallies flag; split <;> norm_num
    have hh := adjacent (n:=n) _ (fun i => rank P (z i)) hi (by
      intro i h
      have ht := hz (i+1) h
      rw [Nat.cast_succ,← add_assoc] at ht
      have hm := pin_add J.toPair (J.inside i (by omega)) (J.inside (i+1+1) (by omega))
        (hz i h.le) ht
      unfold tallies
      rw [Nat.cast_succ,← add_assoc]
      exact hm)
    rw [Nat.cast_succ]
    linarith only [hh,rank_mono P ha,rank_mono P hb]

end StandardMapModerateThreshold.Scorecard

/-!
## Integer crossings witnessed by a large local velocity ratio
-/

namespace StandardMapModerateThreshold.Scorecard

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b s B : ℝ}

open Beam Ripple Swing Twist
open Oscillation (zero_mem)

variable {g f : ℝ → ℝ}
variable {u v : Arm k B}
variable {F : Track u x} {G : Track v x}
open Turn

variable {Q : Polynomial ℝ}

structure Event (F : Track u x) (G : Track v x) (a b : ℝ) : Prop where
  cross : Cross F G a b
  witness : ∃ z ∈ Icc a b, 0.917*G.g z < F.g z

def cost (F : Track u x) (_G : Track v x) (Q : Polynomial ℝ) (a b : ℝ) :=
  0.0906*(F.f b-F.f a) + 0.761*(rank Q b-rank Q a)

structure Metering (F : Track u x) (G : Track v x) (Q : Polynomial ℝ) (a b : ℝ)
    : Prop extends Pair F G a b where
  exact_test : ∀ z ∈ Icc a b, 0 < Q.eval z ↔ 0.917*G.g z < F.g z
  strict_test : ∀ z ∈ Icc a b, Q.eval z < 0 ↔ F.g z < 0.917*G.g z

theorem cost_add (F : Track u x) (G : Track v x) (Q : Polynomial ℝ) (s t z : ℝ) :
    cost F G Q s t = cost F G Q s z + cost F G Q z t := by unfold cost; ring

theorem cost_nn (J : Pair F G a b) (Q : Polynomial ℝ) : 0 ≤ cost F G Q a b := by
  unfold cost; linarith only [J.slow.curve.ends,rank_mono Q J.ab]

namespace Metering
variable (H : Metering F G Q a b)
include H

theorem subinterval (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : Metering F G Q s t :=
  ⟨H.sub hs hst ht,fun _ hz => H.exact_test _ (Icc_subset_Icc hs ht hz),
    fun _ hz => H.strict_test _ (Icc_subset_Icc hs ht hz)⟩

theorem paid (hr : ∀ z ∈ Ioo a b, 0.917*G.g z ≤ F.g z) :
    offset F G b-offset F G a ≤ cost F G Q a b := by
  have he (z : ℝ) (h : z ∈ Ioo a b) : G.g z ≤ 1.0906 * F.g z := by
    have hh := Ioo_subset_Icc_self h
    have hw := hr _ h
    linarith only [hw,(H.fast.onTrack _ hh).pos]
  have ht := SpanWeight.right H.fast.curve H.slow.curve he
  unfold offset cost
  linarith only [ht,rank_mono Q H.ab]

theorem charge_left (ha : 0 < Q.eval a) (hb : Q.eval b < 0) :
    0.761 ≤ cost F G Q a b := by
  obtain ⟨z,hz,hq⟩ := intermediate_value_Ioo' H.ab Q.continuous.continuousOn
    (show (0:ℝ) ∈ _ from ⟨hb,ha⟩)
  have hp : Q ≠ 0 := fun h => by simp [h] at ha
  have hr := rank_rise (hz.1.trans hz.2) hz ((zero_mem hp).mpr hq)
  unfold cost; linarith only [hr,H.slow.curve.ends]

theorem charge_right (ha : Q.eval a < 0) (hb : 0 < Q.eval b) :
    0.761 ≤ cost F G Q a b := by
  obtain ⟨z,hz,hq⟩ := intermediate_value_Ioo H.ab Q.continuous.continuousOn
    (show (0:ℝ) ∈ _ from ⟨ha,hb⟩)
  have hp : Q ≠ 0 := fun h => by simp [h] at ha
  have hr := rank_rise (hz.1.trans hz.2) hz ((zero_mem hp).mpr hq)
  unfold cost; linarith only [hr,H.slow.curve.ends]

theorem gap (ha : 0 < Q.eval a) (hb : 0 < Q.eval b) :
    offset F G b-offset F G a ≤ cost F G Q a b ∨ 1.522 ≤ cost F G Q a b := by
  by_cases h : ∀ z ∈ Ioo a b, 0.917*G.g z ≤ F.g z
  · exact Or.inl (H.paid h)
  push Not at h
  obtain ⟨z,hz,hh⟩ := h
  have he := (H.strict_test _ (Ioo_subset_Icc_self hz)).mpr hh
  right
  rw [cost_add F G Q a b z]
  linarith only [(H.subinterval le_rfl hz.1.le hz.2.le).charge_left ha he,
    (H.subinterval hz.1.le hz.2.le le_rfl).charge_right he hb]

theorem edge (he : 0 < Q.eval a ∨ 0 < Q.eval b) :
    offset F G b-offset F G a ≤ cost F G Q a b ∨ 0.761 ≤ cost F G Q a b := by
  by_cases h : ∀ z ∈ Ioo a b, 0.917*G.g z ≤ F.g z
  · exact Or.inl (H.paid h)
  push Not at h
  obtain ⟨z,hz,hh⟩ := h
  have hp := (H.strict_test _ (Ioo_subset_Icc_self hz)).mpr hh
  right
  have hl := H.subinterval le_rfl hz.1.le hz.2.le
  have hr := H.subinterval hz.1.le hz.2.le le_rfl
  rw [cost_add F G Q a b z]
  rcases he with he|he
  · exact (hl.charge_left he hp).trans (le_add_of_nonneg_right (cost_nn hr.toPair Q))
  exact (hr.charge_right hp he).trans (le_add_of_nonneg_left (cost_nn hl.toPair Q))

end Metering

end StandardMapModerateThreshold.Scorecard
