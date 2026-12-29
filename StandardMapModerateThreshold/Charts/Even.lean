module

public import StandardMapModerateThreshold.Charts.Cover
public import StandardMapModerateThreshold.Certificate.Direct

/-!
# The two even-label charts

Same-sign pairs are read in order of increasing modulus. For a mixed
pair the negative coordinate always comes first, including when the
right-hand side of the phase equation is negative.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Charts

open MeasureTheory Set Cert OAI.StandardMapEntropy
open scoped ENNReal

def EvenRange (t w : Bool) (d : ℝ) : Prop :=
  d ∈ Icc (-14:ℝ) 24 ∧
    if w then t = false ∧ 0 ≤ d else if t then d ≤ 0 else 2 ≤ d

def negSet (w : Bool) (d : ℝ) : Set Plane :=
  {p | w = true ∧ p.1 ∈ Icc (0:ℝ) 2 ∧ p.2 ∈ Icc (0:ℝ) 600 ∧ 2*p.2 ≤ p.1^2/2-d}

def evenSet (t w : Bool) (k u s r d δ b : ℝ) :=
  zone (.even t true w) k u s r d δ b ∪ zone (.even t false w) k u s r d δ b ∪
  patch k (-u) s r (negSet w d) ∪ edges k u s r

def evenBill (t w : Bool) (k u s r d δ b : ℝ) :=
  volume.real (slice (.even t true w) k u s r d δ b) +
  volume.real (slice (.even t false w) k u s r d δ b) +
  volume.real (negSet w d) + 0.0018

variable {k u s r d b x a c : ℝ} {j : ℕ} {t w : Bool}

theorem negSet_negative (w : Bool) (d : ℝ) : Negative d (negSet w d) := by
  refine ⟨?_,fun _ h => h.2.1,fun _ h => ⟨h.2.2.1.1,h.2.2.2⟩⟩
  simp only [negSet,Set.ofPred_and]
  apply MeasurableSet.inter (MeasurableSet.const _)
  apply MeasurableSet.inter (measurable_fst measurableSet_Icc)
  apply MeasurableSet.inter (measurable_snd measurableSet_Icc)
  exact measurableSet_le (by fun_prop) (by fun_prop)

theorem negSet_finite (w : Bool) (d : ℝ) : volume (negSet w d) ≠ ∞ :=
  ne_top_of_le_ne_top (rect_finite 0 2 0 600) (measure_mono fun _ h => ⟨h.2.1,h.2.2.1⟩)

theorem negSet_empty (d : ℝ) : volume.real (negSet false d) = 0 := by
  simp [negSet]

theorem Turn.even_cost (e : Turn k j u s r d b) (t w : Bool) :
    cost k (evenSet t w k u s r d (parity j) b) ≤ evenBill t w k u s r d (parity j) b := by
  apply (cost_union _ _ _).trans
  refine add_le_add ?_ (edge_cost e.K_pos e.orientation e.center e.previous)
  apply (cost_union _ _ _).trans
  refine add_le_add ?_ (patch_measure e.K_pos e.orientation.neg e.center e.previous
    (negSet_negative _ _).measurable (negSet_finite _ _))
  exact (cost_union _ _ _).trans (add_le_add (e.zone_cost _) (e.zone_cost _))

structure Regular (x a c : ℝ) : Prop where
  central : |x| ≤ 2
  away : 0.00001 < |x|
  left : 0.0001 ≤ |a|
  right : 0.0001 ≤ |c|

namespace Point

variable (p : Point k j u s r d b x a c)
include p

theorem good_or_edges (ho : |a| ≤ |c|) :
    Regular x a c ∨ loc k u s r x a ∈ edges k u s r := by
  have ha : |a| ≤ 12.01 := (p.small.elim id (ho.trans ·)).trans (by norm_num)
  by_cases hb : |a| ≤ 0.0001 ∨ 2 ≤ |x| ∨ |x| ≤ 0.00001
  · exact .inr (mem_edges p.lower p.turn.orientation p.turn.center p.turn.previous p.center ha hb)
  push Not at hb
  exact .inl ⟨hb.2.1.le,hb.2.2,hb.1.le,hb.1.le.trans ho⟩

theorem even_link (hp : parity j = 1) (hb : b = sgn t) :
    a+c = sgn t * (phase (K k) (2*u) x-d) := by
  simpa only [hp,one_mul,hb,add_comm c] using p.link

theorem even_nonneg (hp : parity j = 1) (hb : b = sgn t) (hd : EvenRange t false d)
    (hx : |x| ≤ 2) : -0.000005 ≤ a+c := by
  rw [p.even_link hp hb]
  cases t
  · have hd' : 2 ≤ d := hd.2
    have hu := phase_upper p.turn.K_pos (2*u) x
    have he := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at he
    norm_num [sgn]
    linarith only [hd',hu,he]
  have hd' : d ≤ 0 := hd.2
  have hl := (phase_small p.lower p.turn.orientation p.center).1
  norm_num [sgn]
  linarith only [hd',hl]

theorem even_positive (hp : parity j = 1) (hb : b = sgn t) (_hd : EvenRange t w d)
    (h : Regular x a c) (ha : 0.0001 ≤ a) (hc : 0.0001 ≤ c) (ho : a ≤ c) :
    loc k u s r x a ∈ zone (.even t true w) k u s r d (parity j) b := by
  have hx : 0 ≤ x := by
    rcases lt_abs.mp h.away with e|e
    · linarith only [e]
    linarith only [e,p.positive ha hc]
  have hl := p.even_link hp hb
  have hc' : c ≤ 600 := (abs_le.mp p.second).2
  have hg : Geometry (.even t true w) (phase (K k) (2*u)) d x a a c :=
    ⟨⟨by norm_num [B]; linarith only [ha],ho,hc'⟩,hl,rfl⟩
  exact p.turn.mem_zone p.lower (m := .even t true w) ⟨hp,hb⟩
    ⟨hx,(abs_le.mp h.central).2⟩ ⟨ha,(abs_le.mp p.first).2⟩ trivial hg p.first p.second
    (by simpa [Mode.leftSign,sgn]) (by simpa [Mode.rightSign,sgn]) p.peak

theorem even_negative (hp : parity j = 1) (hb : b = sgn t) (hd : EvenRange t w d)
    (h : Regular x a c) (ha : a ≤ -0.0001) (hc : c ≤ -0.0001) (ho : c ≤ a) :
    loc k u s r x a ∈ patch k (-u) s r (negSet w d) := by
  have hw : w = true := by
    cases w
    · linarith only [p.even_nonneg hp hb hd h.central,ha,hc]
    rfl
  have ht : t = false := by rw [hw] at hd; exact hd.2.1
  have hx : x ≤ 0 := by
    rcases lt_abs.mp h.away with e|e
    · linarith only [e,p.negative ha hc]
    linarith only [e]
  have hl := p.even_link hp hb
  simp [ht,sgn] at hl
  have hn : (-x,-a) ∈ negSet w d := by
    refine ⟨hw,⟨neg_nonneg.mpr hx,by linarith only [(abs_le.mp h.central).1]⟩,
      ⟨by linarith only [ha],by linarith only [(abs_le.mp p.first).1]⟩,?_⟩
    dsimp
    rw [neg_sq]
    linarith only [ho,hl,phase_upper p.turn.K_pos (2*u) x]
  rw [← loc_neg k u s r x a]
  exact mem_patch p.lower p.turn.orientation.neg p.turn.center p.turn.previous
    (by rw [abs_neg]; exact p.center.trans (by norm_num))
    (by rw [abs_neg]; exact p.first.trans (by norm_num)) hn

theorem even_height (hp : parity j = 1) (hb : b = sgn t) (hd : EvenRange t w d)
    (hx : |x| ≤ 1.0001) :
    (Mode.even t false w).vertical d (-a) := by
  rcases p.small with h|h
  · have h₁ : -a ≤ 12.01 := by linarith only [(abs_le.mp h).1]
    cases w
    · exact h₁
    exact ⟨by linarith only [h₁],fun _ => h₁⟩
  have h₁ := (abs_le.mp h).2
  cases w
  · change -a ≤ 12.01
    linarith only [p.even_nonneg hp hb hd (hx.trans (by norm_num)),h₁]
  have ht : t = false := hd.2.1
  have hd' : 0 ≤ d := hd.2.2
  have hl := p.even_link hp hb
  simp [ht,sgn] at hl
  have hu := phase_upper p.turn.K_pos (2*u) x
  have he := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at he
  constructor
  · linarith only [hd',he,h₁,hl,hu]
  intro hm
  linarith only [hm,he,h₁,hl,hu]

theorem even_mixed (hp : parity j = 1) (hb : b = sgn t) (hd : EvenRange t w d)
    (ha : a ≤ -0.0001) (hc : 0.0001 ≤ c) :
    loc k u s r x a ∈ zone (.even t false w) k u s r d (parity j) b := by
  have ha' : 0.0001 ≤ (sgn false:ℝ)*a := by simp [sgn]; linarith only [ha]
  have hc' : 0.0001 ≤ (sgn true:ℝ)*c := by simpa [sgn]
  have hx := p.mixed (i := false) ha' hc'
  have hg : Geometry (.even t false w) (phase (K k) (2*u)) d x (-a) a c := by
    refine ⟨(neg_neg _).symm,by linarith only [p.even_link hp hb],fun _ =>
      ⟨by norm_num [B]; linarith only [hc],(abs_le.mp p.second).2⟩⟩
  exact p.turn.mem_zone p.lower (m := .even t false w) ⟨hp,hb⟩ hx
    ⟨by linarith only [ha],by linarith only [(abs_le.mp p.first).1]⟩
    (p.even_height hp hb hd hx) hg p.first p.second ha' hc' p.peak

theorem even_ordered (hp : parity j = 1) (hb : b = sgn t) (hd : EvenRange t w d)
    (ho : |a| ≤ |c|) :
    loc k u s r x a ∈ both k (evenSet t w k u s r d (parity j) b) := by
  rcases p.good_or_edges ho with h|he
  · rcases le_abs.mp h.left with ha|ha <;> rcases le_abs.mp h.right with hc|hc
    · have ho' : a ≤ c := by
        rwa [abs_of_pos (by linarith only [ha] : 0 < a),
          abs_of_pos (by linarith only [hc] : 0 < c)] at ho
      exact .inl (.inl (.inl (.inl (p.even_positive hp hb hd h ha hc ho'))))
    · have he := p.turn.rev_loc p.link
      rw [hp,one_mul] at he
      apply Or.inr
      rw [mem_preimage,he]
      exact .inl (.inl (.inr ((p.swap_even hp).even_mixed hp hb hd
        (by linarith only [hc]) ha)))
    · exact .inl (.inl (.inl (.inr (p.even_mixed hp hb hd (by linarith only [ha]) hc))))
    have ho' : c ≤ a := by
      rw [abs_of_neg (by linarith only [ha] : a < 0),
        abs_of_neg (by linarith only [hc] : c < 0)] at ho
      exact neg_le_neg_iff.mp ho
    exact .inl (.inl (.inr (p.even_negative hp hb hd h (by linarith only [ha])
      (by linarith only [hc]) ho')))
  exact .inl (.inr he)

theorem even_cover (hp : parity j = 1) (hb : b = sgn t) (hd : EvenRange t w d) :
    loc k u s r x a ∈ both k (evenSet t w k u s r d (parity j) b) := by
  rcases le_total |a| |c| with h|h
  · exact p.even_ordered hp hb hd h
  have he := p.turn.rev_loc p.link
  rw [hp,one_mul] at he
  apply rev_both.mp
  rw [he]
  exact (p.swap_even hp).even_ordered hp hb hd h

end Point

end StandardMapModerateThreshold.Charts
