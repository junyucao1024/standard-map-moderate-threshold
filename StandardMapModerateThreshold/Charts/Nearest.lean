module

public import StandardMapModerateThreshold.Charts.Sample

/-!
# Nearest quarter and the first two coordinates

All charts use the same real representative, making the signs independent
of the eventual choice of orientation.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Charts

open Real Set Cert OAI.StandardMapEntropy

def coord (k u s t : ℝ) := u*(2-Γ k*(s*t-1/4))

variable {k u s r t x : ℝ}

theorem coord_lift (hu : Sign u) (hs : Sign s) (hk : 0 < K k) (x : ℝ) :
    coord k u s (lift k u s x) = x := by
  unfold coord lift
  rw [hs.cancel,add_sub_cancel_left,mul_div_cancel₀ _ (Γ_pos hk).ne',
    sub_sub_cancel,hu.cancel]

theorem lift_coord (hu : Sign u) (hs : Sign s) (hk : 0 < K k) (t : ℝ) :
    lift k u s (coord k u s t) = t := by
  unfold coord lift
  rw [hu.cancel,sub_sub_cancel,mul_div_cancel_left₀ _ (Γ_pos hk).ne',
    add_sub_cancel,hs.cancel]

theorem coord_range (hu : Sign u) (hk : 0 < K k) (ht : s*t ∈ Icc (0:ℝ) (1/2)) :
    |(coord k u s t - 2*u)/K k| ≤ π/2 := by
  have he : (coord k u s t - 2*u)/K k = u*(2*π*(1/4 - s*t)) := by
    rw [coord,Γ]
    field_simp
    ring
  rw [he,abs_mul,hu.abs,one_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  have hd : |1/4-s*t| ≤ 1/4 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  linarith only [mul_le_mul_of_nonneg_left hd pi_pos.le]

/-- The sign may be fixed before the orientation. -/
theorem nearest (hk : 0 < K k) (p : OAI.StandardMapEntropy.Circle) :
    ∃ s : ℝ, Sign s ∧ ∀ u : ℝ, Sign u → ∃ x : ℝ, pt k u s x = p ∧ |(x-2*u)/K k| ≤ π/2 := by
  let t := AddCircle.equivIoc (1:ℝ) (-(1/2)) p
  have ex : ∃ s : ℝ, Sign s ∧ s*t.val ∈ Icc (0:ℝ) (1/2) := by
    rcases le_total 0 t.val with h|h
    · exact ⟨1,Sign.one,by rw [one_mul]; exact ⟨h, by linarith [t.property.2]⟩⟩
    exact ⟨-1,Sign.negOne,by rw [neg_one_mul]; exact ⟨by linarith,by linarith [t.property.1]⟩⟩
  obtain ⟨s,hs,ht⟩ := ex
  refine ⟨s,hs,fun u hu => ⟨coord k u s t.val,?_,coord_range hu hk ht⟩⟩
  rw [pt,lift_coord hu hs hk]
  exact AddCircle.coe_equivIoc

theorem potential_mono (hk : 0 < K k) (u : ℝ) {x y : ℝ} (h : x ≤ y)
    (hx : -(π/2) ≤ (x-2*u)/K k) (hy : (y-2*u)/K k ≤ π/2) :
    Cert.potential (K k) (2*u) x ≤ Cert.potential (K k) (2*u) y := by
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left (sin_le_sin_of_le_of_le_pi_div_two hx hy
    (div_le_div_of_nonneg_right (sub_le_sub_right h _) hk.le)) hk.le

theorem nearby (hk : 1550 ≤ K k) (hu : Sign u) (hx : |x| ≤ 100) :
    |(x-2*u)/K k| ≤ π/2 := by
  have hp : 0 < K k := by linarith
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply (abs_sub _ _).trans
  rw [abs_mul,hu.abs]
  norm_num
  nlinarith only [pi_gt_d4,hx,hk]

theorem coordinate_bound (hk : 1550 ≤ K k) (hu : Sign u) (hs : Sign s)
    (hx : |(x-2*u)/K k| ≤ π/2) {l w : ℝ}
    (hv : |torusPotential k (pt k u s x)| ≤ l)
    (hw : 0 ≤ w) (hw' : w ≤ 100) (hd : (w+2)^3 < (w-l)*14415000) : |x| ≤ w := by
  have hp : 0 < K k := by linarith
  rw [potential_at hp hu hs,abs_mul,hu.abs,one_mul] at hv
  have ha (y : ℝ) (hy : |y| ≤ w) : |Cert.potential (K k) (2*u) y-y| < w-l := by
    exact lt_of_mul_lt_mul_right ((potential_diff hk hu hy).trans_lt hd) (by norm_num)
  have h₁ := abs_le.mp hx
  have hw₁ : |-w| ≤ w := by rw [abs_neg,abs_of_nonneg hw]
  have hw₂ : |w| ≤ w := by rw [abs_of_nonneg hw]
  rw [abs_le] at hv ⊢
  constructor
  · by_contra! he
    have hu' := potential_mono hp u he.le h₁.1 (abs_le.mp (nearby hk hu (hw₁.trans hw'))).2
    linarith only [hu',hv.1,(abs_lt.mp (ha (-w) hw₁)).2]
  by_contra! he
  have hu' := potential_mono hp u he.le (abs_le.mp (nearby hk hu (hw₂.trans hw'))).1 h₁.2
  linarith only [hu',hv.2,(abs_lt.mp (ha w hw₂)).1]

theorem local_pair_at {L R : ℝ} (hR : 0 ≤ R) (hR' : R ≤ 100)
    (hc : (R+2)^3 < (R-L)*14415000)
    (hk : 1550 ≤ K k) {z : Torus} (hz : z ∈ R5 k) (hv : |v k z (-1)| ≤ L) :
    ∃ s r : ℝ, Sign s ∧ Sign r ∧ ∀ u, Sign u →
      ∃ x a : ℝ, |x| ≤ 2.00001 ∧ |a| ≤ R ∧ loc k u s r x a = z := by
  obtain ⟨f,hf⟩ := hz
  have h₀ := hf.bound (i := 0) (by decide) (by decide)
  rw [hf.1,abs_one,mul_one,v,q_zero] at h₀
  have h₁ := resid_le hk
  rw [v,prev] at hv
  have hp : 0 < K k := by linarith
  obtain ⟨s,hs,fx⟩ := nearest hp z.1
  obtain ⟨r,hr,fa⟩ := nearest hp z.2
  refine ⟨s,r,hs,hr,fun u hu => ?_⟩
  obtain ⟨x,he,hx⟩ := fx u hu
  obtain ⟨a,hg,ha⟩ := fa u hu
  rw [← he] at h₀
  rw [← hg] at hv
  refine ⟨x,a,coordinate_bound hk hu hs hx h₀ (by norm_num) (by norm_num) ?_,
    coordinate_bound hk hu hr ha hv hR hR' hc,Prod.ext he hg⟩
  norm_num [ε] at h₁
  linarith only [h₁]

theorem local_pair (hk : 1550 ≤ K k) {z : Torus} (hz : z ∈ R5 k) (hv : |v k z (-1)| ≤ 12) :
    ∃ s r : ℝ, Sign s ∧ Sign r ∧ ∀ u, Sign u →
      ∃ x a : ℝ, |x| ≤ 2.00001 ∧ |a| ≤ 12.001 ∧ loc k u s r x a = z := by
  exact local_pair_at (by norm_num) (by norm_num) (by norm_num) hk hz hv

end StandardMapModerateThreshold.Charts
