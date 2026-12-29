module

public import StandardMapModerateThreshold.Charts.Uniform
public import StandardMapModerateThreshold.Certificate.OuterRows

/-!
# A common rectangle for the four exterior charts
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Outer

open MeasureTheory Set Real Low Cert OAI.StandardMapEntropy Charts
open scoped ENNReal

variable {k x y a c s r u d b : ℝ} {j : ℕ} {m : Mode}

def base (m : Mode) (k u s r d δ b : ℝ) : Set Plane :=
  {p | m.horizontal p.1 ∧ p.2 ∈ Icc 0.0001 24.01 ∧ eligible m k u s r d δ b p}

def sector (m : Mode) (k u s r d δ b : ℝ) : Set Torus :=
  draw m k u s r d (base m k u s r d δ b)

def panels (m m' : Mode) (k u s r d δ b : ℝ) : Set Torus :=
  sector m k u s r d δ b ∪ sector m' k u s r d δ b ∪ margins k u s r 24.01

variable {δ : ℝ} {m' : Mode}

theorem base_meas (hk : 0 < K k) (m : Mode) (u s r d δ b : ℝ) :
    MeasurableSet (base m k u s r d δ b) := by
  have hh : MeasurableSet {p : Plane | m.horizontal p.1} := by
    cases m with
    | same => exact measurable_fst measurableSet_Icc
    | opposite => exact measurableSet_le measurable_fst.abs measurable_const
    | even _ i _ =>
      cases i
      · exact measurableSet_le measurable_fst.abs measurable_const
      exact measurable_fst measurableSet_Icc
  exact hh.inter ((measurable_snd measurableSet_Icc).inter (eligible_meas hk m u s r d δ b))

theorem base_finite : volume (base m k u s r d δ b) ≠ ∞ :=
  ne_top_of_le_ne_top (rect_finite (-2) 2 0.0001 24.01)
    (measure_mono fun _ h => ⟨abs_le.mp (Mode.small (m := m) h.1),h.2.1⟩)

theorem mem_sector (p : Point k j u s r d b x a c 24.005)
    (hm : Matches m (parity j) b) (hh : m.horizontal x) (hy : y ∈ Icc 0.0001 24.01)
    (hg : Geometry m (phase (K k) (2*u)) d x y a c)
    (hl : 0.0001 ≤ sgn m.leftSign*a) (hr : 0.0001 ≤ sgn m.rightSign*c) :
    loc k u s r x a ∈ sector m k u s r d (parity j) b := by
  apply mem_patch p.lower p.turn.orientation p.turn.center p.turn.previous
    (p.center.trans (by norm_num)) p.first
  rw [mem_preimage,ordinate_eq hg]
  refine ⟨hh,hy,?_⟩
  have he := hm.link hg
  simp only [eligible,left_eq hg,← he,add_sub_cancel_right]
  exact ⟨hg,p.first,p.second,hl,hr,p.peak⟩

variable {D : Iv}

theorem sector_paid (h : Turn k j u s r d b) (hk : 1550 ≤ K k)
    (hm : Matches m (parity j) b) (hd : Fits D d) {n : ℕ} (hw : Cert.Outer.claim m D n) :
    Charts.cost k (sector m k u s r d (parity j) b) ≤ n/(B:ℝ) := by
  have hb := base_meas h.K_pos m u s r d (parity j) b
  apply (draw_cost h.K_pos h.orientation h.center h.previous m d hb base_finite).trans
  have hf : base m k u s r d (parity j) b ⊆
      region m (phase (K k) (2*u)) (Cert.potential (K k) (2*u)) d := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hg,ha,hc,hl,hr,hz⟩ := hp.2.2
    exact h.in_region hk hm ((Mode.small (m := m) hp.1).trans (by norm_num)) hg ha hc hl hr hz
  have hy : ∀ p ∈ base m k u s r d (parity j) b, Fits ⟨1,240100⟩ p.2 := by
    intro p hp
    have hh := hp.2.1
    norm_num [Fits,Box,B]
    constructor <;> linarith only [hh.1,hh.2]
  have he := hw (trig_model m hk (by rw [abs_mul,h.orientation.abs]; norm_num))
    hd hb hf (fun _ hp => Mode.fitX hp.1) hy
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (by positivity) B_pos.le))

theorem panels_paid (h : Turn k j u s r d b) (hk : 1550 ≤ K k)
    (hm : Matches m (parity j) b) (hm' : Matches m' (parity j) b)
    (hd : Fits D d) (hw : Cert.Outer.sumPrice m m' D) :
    Charts.cost k (panels m m' k u s r d (parity j) b) ≤ 2.363 := by
  obtain ⟨a,c,ha,hc,hn⟩ := hw
  apply (cost_union _ _ _).trans
  apply (add_le_add ((cost_union _ _ _).trans
    (add_le_add (sector_paid h hk hm hd ha) (sector_paid h hk hm' hd hc)))
    (margin_cost (by norm_num) h.K_pos h.orientation h.center h.previous)).trans
  rw [← add_div,← Nat.cast_add]
  exact (add_le_add_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) B_pos.le) _).trans
    (by norm_num [B])

end StandardMapModerateThreshold.Outer

/-!
## Ordering first neighbors in the exterior region
-/

namespace StandardMapModerateThreshold.Outer

open MeasureTheory Set Real Low Cert OAI.StandardMapEntropy Charts
open scoped ENNReal

variable {k x a c s r u d b : ℝ} {j : ℕ} {t : Bool} {z : Torus}

def below (k : ℝ) := {z ∈ R5 k | |v k z (-1)| ≤ 24 ∨ |v k z 1| ≤ 24}

def pairAt (k s r : ℝ) (z : Torus) :=
  ∀ u, Sign u → ∃ x a, |x| ≤ 2.00001 ∧ |a| ≤ 24.005 ∧ loc k u s r x a = z

theorem below_cost {S : ℝ → ℝ → Set Torus} {U : ℝ} (hk : 1550 ≤ K k)
    (h : ∀ s r, Sign s → Sign r → ∀ z, z ∈ R5 k → pairAt k s r z → z ∈ both k (four S))
    (hU : ∀ s, Sign s → Charts.cost k (S s s) + Charts.cost k (S s (-s)) ≤ U) :
    scaled k (below k) * π^2 ≤ U := by
  apply cost_four _ hU
  have single (z : Torus) (hz : z ∈ R5 k) (hv : |v k z (-1)| ≤ 24) :
      z ∈ both k (four S) := by
    obtain ⟨s,r,hs,hr,hp⟩ := local_pair_at (R := 24.005) (by norm_num) (by norm_num)
      (by norm_num) hk hz hv
    exact h s r hs hr z hz hp
  rintro z ⟨hz,hv|hv⟩
  · exact single z hz hv
  apply rev_both.mp
  exact single _ (rev_peak hz) (by rw [rev_v,neg_neg]; exact hv)

def side (t : Bool) (d : ℝ) := if t then d ∈ Icc (-570:ℝ) (-6) else d ∈ Icc (16:ℝ) 570

theorem side.size (hd : side t d) : |d| ≤ 570 := by
  cases t <;> simp only [side,Bool.false_eq_true,↓reduceIte,mem_Icc,abs_le] at hd ⊢ <;>
    constructor <;> linarith only [hd.1,hd.2]

theorem side.sign (hd : side t d) (hk : 1550 ≤ K k) (hu : Sign u) (hx : |x| ≤ 2.00001) :
    5 ≤ sgn t*(phase (K k) (2*u) x-d) := by
  have he := phase_small hk hu hx
  cases t
  · have h : 16 ≤ d := hd.1
    norm_num [sgn]
    linarith only [h,he.2]
  have h : d ≤ -6 := hd.2
  norm_num [sgn]
  linarith only [h,he.1]

theorem pairAt.point (h : pairAt k s r z) (hk : 1550 ≤ K k)
    (hz : z ∈ R5 k) (e : Turn k j u s r d b) (hd : side t d) :
    ∃ x a c, Point k j u s r d b x a c 24.005 ∧ loc k u s r x a = z := by
  obtain ⟨x,a,hx,ha,he⟩ := h _ e.orientation
  let g := phase (K k) (2*u) x
  refine ⟨x,a,b*(g-d)-parity j*a,⟨e,hk,hx,ha.trans (by norm_num),?_,.inl ha,
    sub_add_cancel _ _,by rw [he]; exact hz⟩,he⟩
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,e.sign.abs,(parity_sign j).abs,one_mul,one_mul]
  have ht := phase_small hk e.orientation hx
  have hg : |g| ≤ 2.1 := abs_le.mpr
    ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  linarith only [abs_sub g d,ha,hd.size,hg]

abbrev Sample (k : ℝ) (j : ℕ) (u s r d b x a c : ℝ) :=
  Point k j u s r d b x a c 24.005

theorem narrow_left (p : Sample k j u s r d b x a c) (ho : |a| ≤ |c|) :
    |a| ≤ 24.01 :=
  (p.small.elim id (ho.trans ·)).trans (by norm_num)

theorem regular (p : Sample k j u s r d b x a c) (ho : |a| ≤ |c|) :
    Regular x a c ∨ loc k u s r x a ∈ margins k u s r 24.01 := by
  by_cases hb : |a| ≤ 0.0001 ∨ 2 ≤ |x| ∨ |x| ≤ 0.00001
  · exact .inr (mem_margins (by norm_num) p.lower p.turn.orientation p.turn.center
      p.turn.previous p.center (narrow_left p ho) hb)
  push Not at hb
  exact .inl ⟨hb.2.1.le,hb.2.2,hb.1.le,hb.1.le.trans ho⟩

theorem first_quadrant (p : Sample k j u s r d b x a c) (h : Regular x a c)
    (ha : 0.0001 ≤ a) (hc : 0.0001 ≤ c) : x ∈ Icc (0:ℝ) 2 := by
  refine ⟨?_,(abs_le.mp h.central).2⟩
  rcases lt_abs.mp h.away with e|e
  · linarith only [e]
  linarith only [e,p.positive ha hc]

end StandardMapModerateThreshold.Outer
