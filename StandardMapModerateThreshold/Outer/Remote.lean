module

public import StandardMapModerateThreshold.Outer.Cover

/-!
# The nearest half-integer and large detunings
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Outer

open MeasureTheory Set Real Low Cert OAI.StandardMapEntropy Charts
open scoped ENNReal

variable {k x y a c s r u d b : ℝ} {j : ℕ} {m : Mode}

/-- The endpoints are allowed, so a tie between nearest half-integers needs no convention. -/
def closest (j : ℕ) (k : ℝ) := |K k - j*π| ≤ π/2

theorem exists_closest (hk : 1550 ≤ K k) : ∃ j, closest j k := by
  have hp : 0 < K k := by linarith only [hk]
  let j := ⌊K k / π + 1/2⌋₊
  have h₁ := Nat.floor_le (by positivity : 0 ≤ K k / π + 1/2)
  have h₂ : K k/π+1/2 < j+1 := Nat.lt_floor_add_one _
  change (j:ℝ) ≤ K k/π+1/2 at h₁
  have ha := (le_div_iff₀ pi_pos).mp (show (j:ℝ)-1/2 ≤ K k/π by linarith only [h₁])
  have hb := (div_le_iff₀ pi_pos).mp (show K k/π ≤ (j:ℝ)+1/2 by linarith only [h₂])
  exact ⟨j,abs_le.mpr ⟨by linarith only [ha],by linarith only [hb]⟩⟩

def remote (j : ℕ) (k : ℝ) := closest j k ∧ 280 ≤ |detuning j k|

theorem offset (e : Turn k j u s r d b) (hj : remote j k) :
    554 ≤ |d| ∧ |d| ≤ 1.58*K k+6 := by
  have ht : |2*(1+parity j)*s*r| ≤ 4 := by
    rw [abs_mul,e.previous.abs,mul_one,abs_mul,e.center.abs,mul_one,abs_mul]
    have h := abs_add_le 1 (parity j)
    rw [(parity_sign j).abs] at h
    norm_num at h ⊢
    linarith only [h]
  have he : |d-2*detuning j k| ≤ 6 := by
    rw [e.offset,sub_right_comm,add_sub_cancel_right]
    exact (abs_sub _ _).trans ((add_le_add (by norm_num : |(2:ℝ)| ≤ 2) ht).trans (by norm_num))
  have hdet : |2*detuning j k| ≤ 1.58*K k := by
    rw [detuning,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),abs_mul,abs_of_pos e.K_pos,mul_comm]
    exact mul_le_mul_of_nonneg_right (hj.1.trans (by linarith only [pi_lt_d4])) e.K_pos.le
  have h₁ := (abs_abs_sub_abs_le _ _).trans he
  have hl := hj.2
  have h₂ := (abs_le.mp h₁).1
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)] at h₂
  exact ⟨by linarith only [hl,h₂],by linarith only [hdet,(abs_le.mp h₁).2]⟩

theorem potential_gap (hk : 1550 ≤ K k) (hu : Sign u) (hx : |x| ≤ 1.82*K k)
    :
    (|x|-|Cert.potential (K k) (2*u) x|)*6 ≤ 1.83^2*(|x|+2) := by
  have hp : 0 < K k := by linarith only [hk]
  have he : |x-2*u| ≤ |x|+2 := (abs_sub _ _).trans (by rw [abs_mul,hu.abs]; norm_num)
  have hl := he.trans (by linarith only [hx,hk] : |x|+2 ≤ 1.83*K k)
  have hb := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hl 2) he (abs_nonneg _) (sq_nonneg _)
  have hs := (abs_sub_abs_le_abs_sub x (Cert.potential (K k) (2*u) x))
  rw [abs_sub_comm] at hs
  have hf := (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 6*K k^2)).trans
    (potential_error hp _ _)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < K k^2)
  linarith only [hf,hb]

theorem potential_far (hk : 1550 ≤ K k) (hu : Sign u)
    (hx : |x| ≤ 1.82*K k) {l : ℝ} (hl : l ≤ 420) (hp : l ≤ 0.92*|x| - 0.2) :
    l ≤ |Cert.potential (K k) (2*u) x| := by
  rcases le_total |x| 1000 with h|h
  · have he := potential_diff hk hu (le_refl |x|)
    have hc := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : 0 ≤ |x| + 2)
        (add_le_add_left h 2) 2) (by positivity : 0 ≤ |x|+2)
    have hg := abs_sub_abs_le_abs_sub x (Cert.potential (K k) (2*u) x)
    rw [abs_sub_comm] at hg
    linarith only [he,hc,hg,hp,abs_nonneg x]
  have he := potential_gap hk hu hx
  linarith only [he,h,hl]

theorem phase_far (hk : 1550 ≤ K k) (e : Turn k j u s r d b) (hj : remote j k)
    {L l m : ℝ} (hx : |x| ≤ L) (ha : |a| ≤ 370 - ((L+2)^2/2+6))
    (h : y = b * (phase (K k) (2*u) x-d)-parity j*a)
    (hl : l ≤ 420) (hl' : l ≤ 0.92*m - 0.2)
    (hm : m ≤ 554 - ((L+2)^2/2+|a|)) :
    l ≤ |Cert.potential (K k) (2*u) y| := by
  have h₀ := phase_size e.K_pos e.orientation hx
  have hy : |y+b*d| ≤ (L+2)^2/2 + |a| := by
    rw [h, mul_sub, sub_right_comm,sub_add_cancel]
    apply (abs_sub _ _).trans
    rw [abs_mul,e.sign.abs,one_mul,abs_mul,(parity_sign j).abs,one_mul]
    exact add_le_add_left h₀ _
  rw [← sub_neg_eq_add] at hy
  have hj' := (abs_abs_sub_abs_le _ _).trans hy
  rw [abs_neg,abs_mul,e.sign.abs,one_mul,abs_le] at hj'
  have hd := offset e hj
  exact potential_far hk e.orientation
    (by linarith only [hk,ha,hj'.2,hd.2]) hl (by linarith only [hm,hl',hj'.1,hd.1])

theorem distant_neighbors (hk : 1550 ≤ K k) (e : Turn k j u s r d b) (hj : remote j k)
    (hx : |x| ≤ 2.00001) (ha : |a| ≤ 24.005) :
    420 ≤ |v k (loc k u s r x a) 1| ∧ 190 ≤ |v k (loc k u s r x a) (-2)| := by
  let c := b*(phase (K k) (2*u) x-d)-parity j*a
  have he : c + parity j*a = b*(phase (K k) (2*u) x-d) := sub_add_cancel _ _
  have h₀ : q k (loc k u s r x a) 0 = pt k u s x := q_zero _ _
  have h₁ : q k (loc k u s r x a) (-1) = pt k u r a := prev _ _
  have h₂ := (e.swap.arm (.inr rfl) h₀ h₁).snd
  constructor
  · rw [v,e.forward he,potential_at e.K_pos e.orientation e.next.center,
      abs_mul,e.orientation.abs,one_mul]
    exact phase_far (m := 500) hk e hj hx (by linarith only [ha]) rfl
      le_rfl (by norm_num) (by linarith only [ha])
  rw [show (-2:ℤ) = -1*2 by decide,h₂,abs_mul,e.orientation.abs,one_mul]
  exact phase_far (m := 210) hk e hj ha (a := x) (by linarith only [hx]) rfl
    (by norm_num) (by norm_num) (by linarith only [hx])

end StandardMapModerateThreshold.Outer

/-!
## A direct slice estimate beyond the last certificate
-/

namespace StandardMapModerateThreshold.Outer

open MeasureTheory Set Real Low Cert OAI.StandardMapEntropy Charts
open scoped ENNReal

variable {k x y a s r d b : ℝ} {j : ℕ} {z : Torus}

theorem inverse_close {v w : ℝ} (hw : |w| ≤ 1)
    (he : |v*w-1| ≤ 0.0111) : |w-1/v| ≤ 0.0113 := by
  have hv : 0.988 ≤ |v| := by
    have h := mul_le_mul_of_nonneg_left hw (abs_nonneg v)
    rw [← abs_mul,mul_one] at h
    linarith only [le_abs_self (v*w),h,(abs_le.mp he).1]
  have h₀ : v ≠ 0 := abs_pos.mp (by linarith only [hv])
  apply le_of_mul_le_mul_left _ (abs_pos.mpr h₀)
  rw [← abs_mul,mul_sub,mul_div_cancel₀ _ h₀]
  linarith only [he,hv]

theorem near_inverse (hk : 1550 ≤ K k) (e : Turn k j 1 s r d b) (hj : remote j k)
    (hx : |x| ≤ 2.00001) (ha : |a| ≤ 24.005) (hz : loc k 1 s r x a ∈ R5 k) :
    |x - 1 / Cert.potential (K k) (2*1) a| ≤ 0.0162 ∧
    (3 ≤ |a| → |x - 1 / Cert.potential (K k) (2*1) a| ≤ 0.0086) := by
  obtain ⟨f,hf⟩ := hz
  obtain ⟨h₁,h₂⟩ := distant_neighbors hk e hj hx ha
  have hε := resid_le hk
  have hh : (M k ^ 4)⁻¹ ≤ 0.000001 := hε.trans (by norm_num [ε])
  have hi : |f 1| ≤ 0.0048 := by
    have h := (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans
      (hf.bound (i := 1) (by decide) (by decide))
    linarith only [h,hh]
  have hj' : |f (-2)| ≤ 0.011 := by
    have h := (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans
      (hf.bound (i := -2) (by decide) (by decide))
    linarith only [h,hh]
  have hc := hf.2.2 (-1) (by decide) (by decide)
  have h₀ : q k (loc k 1 s r x a) 0 = pt k 1 s x := q_zero _ _
  have h₃ : q k (loc k 1 s r x a) (-1) = pt k 1 r a := prev _ _
  rw [residual,show (-1:ℤ)-1 = -2 by decide,neg_add_cancel,hf.1,v,h₃,
    potential_at e.K_pos Sign.one e.previous,one_mul] at hc
  have hd : |Cert.potential (K k) (2*1) a*f (-1)-1| ≤ 0.0111 := by
    rw [abs_le] at hc hj' ⊢
    constructor <;> linarith only [hc,hj',hh]
  have hw := inverse_close (hf.2.1 (-1) (by decide) (by decide)) hd
  have he := center_close hk Sign.one (hx.trans (by norm_num))
    (PeakField.center hf hk Sign.one e.center h₀)
  rw [one_mul,one_mul] at he
  rw [abs_le] at hw he hi
  refine ⟨abs_le.mpr ⟨by linarith only [hw,he,hi],by linarith only [hw,he,hi]⟩,?_⟩
  intro ha'
  let v := Cert.potential (K k) (2*1) a
  have hv : 2.99 ≤ |v| := by
    have hd : |v-a| * 14415000 ≤ (24.005+2)^3 := potential_diff hk Sign.one ha
    linarith only [ha',hd,abs_sub_abs_le_abs_sub a v,abs_sub_comm a v]
  have ht : |f (-1)-1/v| ≤ 0.00375 := by
    have he' : |v| * |f (-1)-1/v| ≤ 0.0111 := by
      rw [← abs_mul,mul_sub,mul_div_cancel₀ _ (abs_pos.mp (by linarith only [hv]))]
      exact hd
    linarith only [he',mul_le_mul_of_nonneg_right hv (abs_nonneg (f (-1)-1/v))]
  change |x-1/v| ≤ _
  rw [abs_le] at ht ⊢
  constructor <;> linarith only [ht,he,hi]

def direct (k s r : ℝ) : Set Plane :=
  {p | |p.1| ≤ 2.00001 ∧ |p.2| ≤ 24.005 ∧ loc k 1 s r p.1 p.2 ∈ R5 k}

theorem direct_meas (k s r : ℝ) : MeasurableSet (direct k s r) := by
  have h : Continuous (fun p : Plane => loc k 1 s r p.1 p.2) :=
    ((continuous_pt _ _ _).comp continuous_fst).prodMk ((continuous_pt _ _ _).comp continuous_snd)
  exact (measurableSet_le measurable_fst.abs measurable_const).inter
    ((measurableSet_le measurable_snd.abs measurable_const).inter
    ((peak_measurable _ _ _ _).preimage h.measurable))

theorem direct_area (hk : 1550 ≤ K k) (e : Turn k j 1 s r d b) (hj : remote j k) :
    Charts.cost k (patch k 1 s r (direct k s r)) ≤ 1.073 := by
  have hm := direct_meas k s r
  let S := direct k s r
  have hh (x y : ℝ) (h : (x,y) ∈ S) := near_inverse hk e hj h.1 h.2.1 h.2.2
  have hl := area_by_width
    (hm.inter (measurableSet_le measurable_snd.abs (measurable_const (a:= (3:ℝ)))))
    ⟨-30000,30000⟩ 324 (by
      intro p hp
      have ha := abs_le.mp hp.2
      norm_num [Fits,Box,B]
      constructor <;> linarith only [ha.1,ha.2]) (by
      intro x y z hx hz
      have h := abs_le.mp (hh x y hx.1).1
      have g := abs_le.mp (hh z y hz.1).1
      have ht : |z-x| ≤ 0.0324 := abs_le.mpr ⟨by linarith only [h,g],by linarith only [h,g]⟩
      norm_num [B]
      linarith only [ht])
  have hu := area_by_width
    (hm.inter (measurableSet_le (measurable_const (a:= (3:ℝ))) measurable_snd.abs))
    ⟨-240050,240050⟩ 172 (by
      intro p hp
      have ha := abs_le.mp hp.1.2.1
      norm_num [Fits,Box,B]
      constructor <;> linarith only [ha.1,ha.2]) (by
      intro x y z hx hz
      have h := abs_le.mp ((hh x y hx.1).2 hx.2)
      have g := abs_le.mp ((hh z y hz.1).2 hz.2)
      have ht : |z-x| ≤ 0.0172 := abs_le.mpr ⟨by linarith only [h,g],by linarith only [h,g]⟩
      norm_num [B]
      linarith only [ht])
  have he : volume S ≤ Cert.cost (pay 324 60000 + pay 172 480100) := by
    rw [cost_add]
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add hl hu))
    intro p hp
    rcases le_total |p.2| 3 with h|h
    · exact .inl ⟨hp,h⟩
    exact .inr ⟨hp,h⟩
  have hf : volume (direct k s r) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top he
  apply (patch_measure e.K_pos Sign.one e.center e.previous hm hf).trans
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans
  norm_num [Cert.cost,pay,Iv.len,B,Cert.up,ENNReal.toReal_ofReal]

theorem remote_total (hk : 1550 ≤ K k) (hj : remote j k) :
    scaled k (below k) * π^2 ≤ 2.146 := by
  apply below_cost (S := fun s r => patch k 1 s r (direct k s r)) hk
  · intro s r hs hr z hz h
    obtain ⟨x,a,hx,ha,rfl⟩ := h 1 Sign.one
    apply Or.inl
    apply four_mem hs hr
    exact mem_patch hk Sign.one hs hr (hx.trans (by norm_num)) (ha.trans (by norm_num)) ⟨hx,ha,hz⟩
  intro s hs
  have h (r : ℝ) (hr : Sign r) : Charts.cost k (patch k 1 s r (direct k s r)) ≤ 1.073 :=
    direct_area hk (j := j) (b := 1*parity j*r*s)
      (d := 2+2*detuning j k-2*(1+parity j)*s*r)
      ⟨by linarith only [hk],Sign.one,hs,hr,rfl,rfl⟩ hj
  exact (add_le_add (h _ hs) (h _ hs.neg)).trans (by norm_num)

end StandardMapModerateThreshold.Outer
