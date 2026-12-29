module

public import StandardMapModerateThreshold.Scorecard.Crossing

/-!
# Accounting for successive crossings without counting polynomial multiplicities
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Scorecard

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z t a b s B : ℝ} {i j n : ℕ}

open Beam Ripple Swing Twist

variable {f : ℝ → ℝ} {m : ℝ}
variable {u v : Arm k B}
variable {l m' : ℤ}
variable {F : Track u x} {G : Track v x}
open Turn
open Finset (range sum_range_succ)
variable {Q : Polynomial ℝ} {τ : ℕ → ℝ}

structure Mark (F : Track u x) (G : Track v x) (Q : Polynomial ℝ)
    (a b z : ℝ) (m : ℤ) : Prop where
  mem : z ∈ Icc a b
  high : 0 < Q.eval z
  start : offset F G a < (m:ℝ)
  finish : (m:ℝ) < offset F G b
  local_bound : |offset F G z - (m:ℝ)| ≤ 0.261

def Marked (F : Track u x) (G : Track v x) (Q : Polynomial ℝ) (a b : ℝ) :=
  ∃ z m, Mark F G Q a b z m

theorem mark (H : Metering F G Q a b) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b)
    (hd : F.f t-F.f s = 0.492) (he : Event F G s t) :
    Marked F G Q a b := by
  obtain ⟨⟨m,hm,hm'⟩,z,hz,h⟩ := he
  have J := H.subinterval hs hst ht
  have hx := Icc_subset_Icc hs ht hz
  have hl := H.mono (left_mem_Icc.mpr H.ab) (show s ∈ Icc a b from
    ⟨hs,hst.trans ht⟩) hs
  have hr := H.mono (show t ∈ Icc a b from ⟨hs.trans hst,ht⟩) (right_mem_Icc.mpr H.ab) ht
  refine ⟨z,m,hx,(H.exact_test _ hx).mpr h,hl.trans_lt hm,hm'.trans_le hr,?_⟩
  have he : 0.654*(G.f t-G.f s) ≤ F.f t-F.f s := by
    rw [← J.fast.curve.length,← J.slow.curve.length,← integral_const_mul]
    exact setIntegral_mono_on (J.fast.curve.int.const_mul _) J.slow.curve.int measurableSet_Ioo
      fun _ hy => J.tight (by linarith only [hd]) hz h.le (Ioo_subset_Icc_self hy)
  have ho : offset F G t-offset F G s ≤ 0.261 := by unfold offset; linarith only [hd,he]
  have h₁ := J.mono (left_mem_Icc.mpr hst) hz hz.1
  have h₂ := J.mono hz (right_mem_Icc.mpr hst) hz.2
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,hm,hm',ho]

theorem first (H : Metering F G Q a b) (he : Mark F G Q s t z l)
    (hz : z ∈ Icc a b) (hs : offset F G a < (l:ℝ)) :
    offset F G z - l ≤ cost F G Q a z := by
  rcases (H.subinterval le_rfl hz.1 hz.2).edge (Or.inr he.high) with h|h
  · linarith only [hs,h]
  linarith only [h,(abs_le.mp he.local_bound).2]

theorem last (H : Metering F G Q a b) (he : Mark F G Q s t z l)
    (hz : z ∈ Icc a b) (ht : (l:ℝ) < offset F G b) :
    l - offset F G z ≤ cost F G Q z b := by
  rcases (H.subinterval hz.1 hz.2 le_rfl).edge (Or.inl he.high) with h|h
  · linarith only [ht,h]
  linarith only [h,(abs_le.mp he.local_bound).1]

theorem next_mark (H : Metering F G Q y z)
    (h₁ : Mark F G Q a b y l) (h₂ : Mark F G Q s t z m') (hm : l < m') :
    1 + (offset F G z - m') ≤ cost F G Q y z + (offset F G y - l) := by
  rcases H.gap h₁.high h₂.high with h|h
  · have hi : (l:ℝ)+1 ≤ m' := by exact_mod_cast Int.add_one_le_of_lt hm
    linarith only [hi,h]
  linarith only [h,(abs_le.mp h₁.local_bound).1,(abs_le.mp h₂.local_bound).2]

open Classical in
def token (F : Track u x) (G : Track v x) (Q : Polynomial ℝ) (s t : ℝ) : ℝ :=
  if Marked F G Q s t then 1 else 0

def tally (F : Track u x) (G : Track v x) (Q : Polynomial ℝ) (τ : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ range i, token F G Q (τ j) (τ (j+1))

theorem Table.record (J : Table F G a b l n τ) (H : Metering F G Q a b) (hi : i ≤ n) :
    tally F G Q τ i ≤ 0 ∨
      ∃ (j : ℕ) (z : ℝ) (m : ℤ), j < i ∧ Mark F G Q (τ j) (τ (j+1)) z m ∧
        tally F G Q τ i + (offset F G z - m) ≤ 1 + cost F G Q a z := by
  induction i with
  | zero => left; simp [tally]
  | succ i ih =>
    have he : tally F G Q τ (i+1) =
        tally F G Q τ i + token F G Q (τ i) (τ (i+1)) := sum_range_succ _ _
    by_cases ht : Marked F G Q (τ i) (τ (i+1))
    · rw [token,ite_eq_left ht] at he
      obtain ⟨z,m,h⟩ := ht
      refine Or.inr ⟨i,z,m,Nat.lt_succ_self i,h,?_⟩
      have hs := J.inside i (by omega)
      have hz := Icc_subset_Icc hs.1 (J.inside (i+1) hi).2 h.mem
      rcases ih (by omega) with hl|⟨j,y,o,hj,hy,hl⟩
      · have hh := first H h hz ((H.mono (left_mem_Icc.mpr H.ab) hs hs.1).trans_lt h.start)
        linarith only [he,hl,hh]
      have ht := J.inside (j+1) (by omega)
      have hp := J.ordered (show j+1 ≤ i from hj) (by omega)
      have hm : o < m := by
        exact_mod_cast hy.finish.trans_le (H.mono ht hs hp) |>.trans h.start
      have hc := H.subinterval ((J.inside j (by omega)).1.trans hy.mem.1)
        (hy.mem.2.trans (hp.trans h.mem.1)) hz.2
      have hh := next_mark hc hy h hm
      rw [cost_add F G Q a z y]
      linarith only [he,hl,hh]
    rw [token,ite_eq_right ht,add_zero] at he
    rw [he]
    rcases ih (by omega) with h|⟨j,y,o,hj,hy,hl⟩
    · exact Or.inl h
    exact Or.inr ⟨j,y,o,by omega,hy,hl⟩

theorem Table.tokens (J : Table F G a b l n τ) (H : Metering F G Q a b) :
    tally F G Q τ n ≤ 1 + cost F G Q a b := by
  rcases J.record H (le_refl n) with he|⟨j,z,m,hj,h,he⟩
  · linarith only [he,cost_nn H.toPair Q]
  have ht := J.inside (j+1) hj
  have hz := Icc_subset_Icc (J.inside j hj.le).1 ht.2 h.mem
  have hh := last H h hz (h.finish.trans_le (H.mono ht (right_mem_Icc.mpr H.ab) ht.2))
  rw [cost_add F G Q a b z]
  linarith only [he,hh]

end StandardMapModerateThreshold.Scorecard

/-!
## The three sign tests on a complete half-turn
-/

namespace StandardMapModerateThreshold.Scorecard

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b s R D B : ℝ} {i n : ℕ}

open Beam Ripple Swing Twist
open Oscillation (cosine collar zeros)
open Comparable (parity parity_sign)

variable {g f : ℝ → ℝ} {S : Set ℝ} {d p q σ w : ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}
variable {l : ℤ} {c A : ℝ}
variable {F : Track u x} {G : Track v x}
open Turn

variable {R Q : Polynomial ℝ} {τ : ℕ → ℝ}

def Check (F : Track u x) (G : Track v x) (P : Polynomial ℝ) (S : Set ℝ) (c : ℝ) :=
  ∀ t, F.Active t → G.Active t → t ∉ S →
    ∀ σ, Signed P u v t σ → σ*cosine (F.f t) ≤ -0.002 →
    ∀ q ∈ Icc (0:ℝ) 1, F.g t ≤ q*G.g t → View F G σ c q t

theorem check (hc : c ∈ Icc (0:ℝ) 32)
    (hp : TrialSign u v w x (c*(F.dir*G.dir)) P)
    (hv : vacant u v w x ⊆ S) (hr : collar (zeros P) (margin k) ⊆ S) : Check F G P S c := by
  intro t ht ht' hs σ he ha q hq hl
  exact view ht ht' hc hp hl hq he (mt (@hv t) hs) (mt (@hr t) hs) ha

structure Slot (F : Track u x) (G : Track v x) (a b : ℝ) (l : ℤ) : Prop
    extends Pair F G a b where
  left : ordinate F l a = -0.25
  right : ordinate F l b = 0.25

theorem Table.slot (J : Table F G a b l n τ) (hi : i < n) :
    Slot F G (τ i) (τ (i+1)) (l+i) :=
  ⟨J.between hi,(J.faces hi).1,(J.faces hi).2⟩

namespace Slot
variable (H : Slot F G a b l)
include H

theorem lane (hm : MeasurableSet S) (hc : Check F G P S c) (hg : Good P u v l a b) :
    ∃ s t : ℝ, a ≤ s ∧ t ≤ b ∧ Lane F G l S c s t := by
  have he := H.left
  have hf := H.right
  rw [ordinate] at he hf
  obtain ⟨s,hs,hs'⟩ := H.slow.curve.surject (z:=(l:ℝ)/2 - 0.246)
    ⟨by linarith only [he],by linarith only [hf]⟩
  obtain ⟨t,ht,ht'⟩ := H.slow.curve.surject (z:=(l:ℝ)/2 + 0.246)
    ⟨by linarith only [he],by linarith only [hf]⟩
  have hst := (H.slow.curve.rise.le_iff_le hs ht).mp (by linarith only [hs',ht'])
  refine ⟨s,t,hs.1,ht.2,⟨H.sub hs.1 hst ht.2,by rw [ordinate,hs']; ring,
    by rw [ordinate,ht']; ring,hm,?_⟩⟩
  intro z hz hn
  have hz' := Ioo_subset_Ioo hs.1 ht.2 hz
  have h := Ioo_subset_Icc_self hz'
  apply hc z (H.slow.onTrack _ h) (H.fast.onTrack _ h) hn _ (hg _ hz')
  have hv : |ordinate F l z| ≤ 0.246 := by
    have h₁ := H.slow.curve.rise hs h hz.1
    have h₂ := H.slow.curve.rise h ht hz.2
    rw [ordinate,abs_le]
    constructor <;> linarith only [hs',ht',h₁,h₂]
  have hi := inside hv
  rw [← centering] at hi
  linarith only [hi]

theorem score (hm : MeasurableSet S) (hq : Metering F G Q a b)
    (hc : Check F G P S c) (hg : Good P u v l a b)
    (he : Earn (-parity l) c d) (hd : d ≤ 0.163) :
    d ≤ span F.g S a b + 0.163 * token F G Q a b := by
  obtain ⟨s,t,hs,ht,J⟩ := H.lane hm hc hg
  have hl := SpanWeight.sub H.slow.curve hm hs ht J.ab
  obtain ⟨p,q,hp,hq',hr,hb⟩ := he
  unfold token
  split
  · linarith only [SpanWeight.nn H.slow.curve S,hd]
  next hn =>
    by_contra! hh
    have ht' := J.large_or_cross hp hq' hb hr hd (by linarith only [hh,hl])
    exact hn (mark hq hs J.ab ht J.width ⟨ht'.1,ht'.2⟩)

end Slot

structure Trio (F : Track u x) (G : Track v x) (P Q R : Polynomial ℝ)
    (S : Set ℝ) : Prop where
  meas : MeasurableSet S
  one : Check F G P S 4.75
  two : Check F G Q S 7.5
  three : Check F G R S 21

def grade (P Q R : Polynomial ℝ) (u v : Arm k B) (l : ℤ) (a b : ℝ) :=
  0.051*flag P u v l a b + 0.055*flag Q u v l a b + 0.057*flag R u v l a b

theorem grade_one (P : Polynomial ℝ) (u v : Arm k B) (l : ℤ) (a b : ℝ) :
    flag P u v l a b ≤ 1 := by unfold flag; split <;> norm_num

variable {D : Polynomial ℝ}

theorem Slot.pay (H : Slot F G a b l) (h : Trio F G P Q R S) (hq : Metering F G D a b) :
    grade P Q R u v l a b ≤ span F.g S a b + 0.163 * token F G D a b := by
  let A := span F.g S a b + 0.163 * token F G D a b
  have nn : 0 ≤ A := by
    unfold A token
    split <;> linarith only [SpanWeight.nn H.slow.curve S]
  have p₁ := grade_one P u v l a b
  have p₂ := grade_one Q u v l a b
  have p₃ := grade_one R u v l a b
  change grade _ _ _ _ _ _ _ _ ≤ A
  unfold grade
  rcases parity_sign l with hl|hl
  · have pay {P : Polynomial ℝ} {c d : ℝ} (hc : Check F G P S c)
        (hg : Good P u v l a b) (he : Earn (-1) c d) (hd : d ≤ 0.163) : d ≤ A :=
      H.score h.meas hq hc hg (by rw [hl]; exact he) hd
    by_cases hr : Good R u v l a b
    · linarith only [p₁,p₂,p₃,pay h.three hr center3 (by norm_num)]
    have hr' : flag R u v l a b = 0 := by rw [flag,ite_eq_right hr]
    by_cases hh : Good Q u v l a b
    · linarith only [p₁,p₂,hr',pay h.two hh center2 (by norm_num)]
    have hh' : flag Q u v l a b = 0 := by rw [flag,ite_eq_right hh]
    by_cases hp : Good P u v l a b
    · linarith only [p₁,hh',hr',pay h.one hp center1 (by norm_num)]
    have hp' : flag P u v l a b = 0 := by rw [flag,ite_eq_right hp]
    linarith only [hp',hh',hr',nn]
  have pay {P : Polynomial ℝ} {c d : ℝ} (hc : Check F G P S c)
      (hg : Good P u v l a b) (he : Earn 1 c d) (hd : d ≤ 0.163) : d ≤ A :=
    H.score h.meas hq hc hg (by rw [hl,neg_neg]; exact he) hd
  by_cases hp : Good P u v l a b
  · linarith only [p₁,p₂,p₃,pay h.one hp edge1 (by norm_num)]
  have hp' : flag P u v l a b = 0 := by rw [flag,ite_eq_right hp]
  by_cases hh : Good Q u v l a b
  · linarith only [hp',p₂,p₃,pay h.two hh edge2 (by norm_num)]
  have hh' : flag Q u v l a b = 0 := by rw [flag,ite_eq_right hh]
  by_cases hr : Good R u v l a b
  · linarith only [hp',hh',p₃,pay h.three hr edge3 (by norm_num)]
  have hr' : flag R u v l a b = 0 := by rw [flag,ite_eq_right hr]
  linarith only [hp',hh',hr',nn]

end StandardMapModerateThreshold.Scorecard

/-!
## A uniform estimate in the slower phase coordinate
-/

namespace StandardMapModerateThreshold.Scorecard

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x t a b s R D B : ℝ} {i n : ℕ}

open Beam Ripple Swing Twist

variable {g f : ℝ → ℝ} {S : Set ℝ} {d : ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}
variable {l : ℤ}
variable {F : Track u x} {G : Track v x}
open Turn
open Finset (range)

variable {R Q : Polynomial ℝ} {τ : ℕ → ℝ}
variable {D : Polynomial ℝ}

theorem Table.spans (J : Table F G a b l n τ) (h : MeasurableSet S) :
    ∑ i ∈ range n, span F.g S (τ i) (τ (i+1)) ≤ span F.g S a b := by
  let d := fun i => span F.g S a (τ i)
  have hh (i : ℕ) (hi : i ∈ range n) :
      span F.g S (τ i) (τ (i+1)) = d (i+1)-d i := by
    have hi' := Finset.mem_range.mp hi
    have ht := SpanWeight.tiles J.slow.curve h le_rfl (J.inside _ hi'.le).1
      (J.step hi').le (J.inside _ hi').2
    unfold d; linarith only [ht]
  rw [Finset.sum_congr rfl hh,line_sum]
  have hs := (J.inside 0 (Nat.zero_le _)).1
  have ht := J.inside n le_rfl
  exact (sub_le_self _ (SpanWeight.nn (J.slow.curve.sub le_rfl
    (J.inside 0 (Nat.zero_le _)).2 hs) S)).trans
      (SpanWeight.sub J.slow.curve h le_rfl ht.2 ht.1)

def price (P Q R : Polynomial ℝ) (t : ℝ) :=
  0.0255*rank P t + 0.0275*rank Q t + 0.0285*rank R t

theorem price_mono (P Q R : Polynomial ℝ) : Monotone (price P Q R) := by
  intro s t h
  unfold price; linarith only [rank_mono P h,rank_mono Q h,rank_mono R h]

theorem Table.bill (J : Table F G a b l n τ) (h : Trio F G P Q R S)
    (H : Metering F G D a b) :
    0.0815*n ≤ span F.g S a b + 0.2445 + 0.163*cost F G D a b +
      (price P Q R b-price P Q R a) := by
  have he := Finset.sum_le_sum (s:=range n) (fun i hi => (J.slot (Finset.mem_range.mp hi)).pay
    h (H.subinterval (J.inside i (Finset.mem_range.mp hi).le).1
    (J.step (Finset.mem_range.mp hi)).le (J.inside (i+1) (Finset.mem_range.mp hi)).2))
  simp only [grade,Finset.sum_add_distrib,← Finset.mul_sum] at he
  have h₁ := J.count P
  have h₂ := J.count Q
  have h₃ := J.count R
  have h₄ := J.tokens H
  unfold tallies at h₁ h₂ h₃
  unfold tally at h₄
  unfold price
  linarith only [he,h₁,h₂,h₃,h₄,J.spans h.meas]

theorem phase_bound (h : Trio F G P Q R S) (H : Metering F G D a b) :
    0.148232*(F.f b-F.f a) - span F.g S a b ≤
      0.4075 + (price P Q R b-price P Q R a) + 0.124043*(rank D b-rank D a) := by
  rcases le_total 1 (F.f b-F.f a) with he|he
  · obtain ⟨l,n,τ,J,hj⟩ := table H.toPair he
    have hh := J.bill h H
    unfold cost at hh
    linarith only [hh,hj]
  linarith only [he,SpanWeight.nn H.slow.curve S,price_mono P Q R H.ab,rank_mono D H.ab]

end StandardMapModerateThreshold.Scorecard
