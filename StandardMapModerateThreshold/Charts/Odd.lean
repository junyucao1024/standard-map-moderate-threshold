module

public import StandardMapModerateThreshold.Charts.Even

/-!
# Odd-label sectors and change of order

Reversal changes the orientation and both neighboring signs. Thus
two negative neighbors may be read as positive. For opposite signs
the new first coordinate is the one with smaller modulus.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Charts

open MeasureTheory Set Real Cert OAI.StandardMapEntropy
open scoped ENNReal

def full (k u s r d δ : ℝ) : Set Plane :=
  {p | p.1 ∈ Icc (0:ℝ) 2 ∧ p.2 ∈ Icc 0.0001 12.01 ∧ eligible .same k u s r d δ 1 p}

def oddSet (k u s r d δ : ℝ) :=
  draw .same k u s r d (full k u s r d δ) ∪
  zone (.opposite true) k u s r d δ 1 ∪ zone (.opposite false) k u s r d δ 1 ∪
  edges k u s r

def oddBill (k u s r d δ : ℝ) :=
  volume.real (full k u s r d δ) +
  volume.real (slice (.opposite true) k u s r d δ 1) +
  volume.real (slice (.opposite false) k u s r d δ 1) + 0.0018

variable {k u s r d x y a c δ : ℝ} {j : ℕ}

theorem full_meas (hk : 0 < K k) (u s r d δ : ℝ) : MeasurableSet (full k u s r d δ) :=
  (measurable_fst measurableSet_Icc).inter ((measurable_snd measurableSet_Icc).inter
    (eligible_meas hk .same u s r d δ 1))

theorem full_finite : volume (full k u s r d δ) ≠ ∞ :=
  ne_top_of_le_ne_top (rect_finite 0 2 0.0001 12.01)
    (measure_mono fun _ h => ⟨h.1,h.2.1⟩)

theorem Turn.full_feasible (e : Turn k j u s r d 1) (hk : 1550 ≤ K k) (hp : parity j = -1) :
    full k u s r d (parity j) ⊆
      region .same (phase (K k) (2*u)) (Cert.potential (K k) (2*u)) d := by
  rintro ⟨x,y⟩ h
  obtain ⟨hg,ha,hc,hl,hr,hz⟩ := h.2.2
  exact e.in_region hk (m := .same) ⟨hp,rfl⟩
    ((Mode.small (m := .same) h.1).trans (by norm_num)) hg ha hc hl hr hz

theorem Turn.odd_cost (e : Turn k j u s r d 1) :
    cost k (oddSet k u s r d (parity j)) ≤ oddBill k u s r d (parity j) := by
  apply (cost_union _ _ _).trans
  refine add_le_add ?_ (edge_cost e.K_pos e.orientation e.center e.previous)
  apply (cost_union _ _ _).trans
  refine add_le_add ?_ (e.zone_cost _)
  exact (cost_union _ _ _).trans (add_le_add
    (draw_cost e.K_pos e.orientation e.center e.previous _ _ (full_meas e.K_pos _ _ _ _ _)
      full_finite) (e.zone_cost _))

namespace Point

variable (p : Point k j u s r d 1 x a c)
include p

theorem odd_link (hp : parity j = -1) : c-a = phase (K k) (2*u) x-d := by
  simpa only [hp,neg_one_mul,one_mul,← sub_eq_add_neg] using p.link

theorem odd_positive (hp : parity j = -1) (h : Regular x a c)
    (ha : 0.0001 ≤ a) (hc : 0.0001 ≤ c) :
    loc k u s r x a ∈ oddSet k u s r d (parity j) := by
  have hx : 0 ≤ x := by
    rcases lt_abs.mp h.away with e|e
    · linarith only [e]
    linarith only [e,p.positive ha hc]
  let y := min a c
  have hy : y ∈ Icc 0.0001 12.01 := by
    refine ⟨le_min ha hc,?_⟩
    rcases p.small with e|e
    · exact (min_le_left _ _).trans ((abs_le.mp e).2.trans (by norm_num))
    exact (min_le_right _ _).trans ((abs_le.mp e).2.trans (by norm_num))
  have hg : Geometry .same (phase (K k) (2*u)) d x y a c := by
    have he := p.odd_link hp
    have he' : d-phase (K k) (2*u) x = a-c := by linarith only [he]
    rw [Geometry,he',← he]
    unfold y
    rcases le_total a c with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      simp
    rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    simp
  have hm : (x,y) ∈ full k u s r d (parity j) := by
    refine ⟨⟨hx,(abs_le.mp h.central).2⟩,hy,?_⟩
    have he := Matches.link (m := .same) (δ := parity j) (b := 1) ⟨hp,rfl⟩ hg
    simp only [eligible,left_eq hg,← he,add_sub_cancel_right]
    exact ⟨hg,p.first,p.second,by simpa [Mode.leftSign,sgn],by simpa [Mode.rightSign,sgn],p.peak⟩
  apply Or.inl
  apply Or.inl
  apply Or.inl
  apply mem_patch p.lower p.turn.orientation p.turn.center p.turn.previous
    (h.central.trans (by norm_num)) (p.first.trans (by norm_num))
  rw [mem_preimage,ordinate_eq hg]
  exact hm

theorem odd_mixed (hp : parity j = -1) (ho : |a| ≤ |c|) (h : Regular x a c)
    (i : Bool) (ha : a = sgn i*|a|) (hc : c = sgn (!i)*|c|) :
    loc k u s r x a ∈ zone (.opposite i) k u s r d (parity j) 1 := by
  have ha' : 0.0001 ≤ sgn i*a := by
    rw [ha,(Sign.sign i).cancel]
    exact h.left
  have hc' : 0.0001 ≤ sgn (!i)*c := by
    rw [hc,(Sign.sign (!i)).cancel]
    exact h.right
  have he : |a|+|c| = sgn i*(d-phase (K k) (2*u) x) := by
    have hl := p.odd_link hp
    cases i <;> norm_num [sgn] at ha hc ⊢ <;> linarith only [ha,hc,hl]
  have hg : Geometry (.opposite i) (phase (K k) (2*u)) d x |a| a c :=
    ⟨|c|,⟨by norm_num [B]; linarith only [h.left],ho,p.second⟩,he,ha,hc⟩
  exact p.turn.mem_zone p.lower (m := .opposite i) ⟨hp,rfl⟩ (p.mixed ha' hc')
    ⟨h.left,p.first⟩ trivial hg p.first p.second ha' hc' p.peak

theorem odd_ordered (hp : parity j = -1) (ho : |a| ≤ |c|) :
    loc k u s r x a ∈ oddSet k u s r d (parity j) ∨
    rev k (loc k u s r x a) ∈ oddSet k (-u) s (-r) d (parity j) := by
  rcases p.good_or_edges ho with h|he
  · rcases le_abs.mp h.left with ha|ha <;> rcases le_abs.mp h.right with hc|hc
    · exact .inl (p.odd_positive hp h ha hc)
    · have e := p.odd_mixed hp ho h true
        (by simp [sgn,abs_of_pos (by linarith only [ha] : 0 < a)])
        (by simp [sgn,abs_of_neg (by linarith only [hc] : c < 0)])
      exact .inl (.inl (.inl (.inr e)))
    · have e := p.odd_mixed hp ho h false
        (by simp [sgn,abs_of_neg (by linarith only [ha] : a < 0)])
        (by simp [sgn,abs_of_pos (by linarith only [hc] : 0 < c)])
      exact .inl (.inl (.inr e))
    have h' : Regular (-x) (-c) (-a) := by
      constructor <;> rw [abs_neg]
      · exact h.central
      · exact h.away
      · exact h.right
      exact h.left
    rw [p.turn.rev_loc_odd (c := c) hp (by rw [one_mul]; exact p.odd_link hp)]
    exact .inr ((p.swap_odd hp).odd_positive hp h' hc ha)
  exact .inl (.inr he)

end Point

end StandardMapModerateThreshold.Charts
