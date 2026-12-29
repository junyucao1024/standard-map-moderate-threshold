module

public import StandardMapModerateThreshold.Outer.Odd
public import StandardMapModerateThreshold.Outer.Remote
public import StandardMapModerateThreshold.Large.Outer
public import StandardMapModerateThreshold.Low.RadiusFive

/-!
# The radius-five estimate off the closed strips
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Outer

open MeasureTheory Set Real Low Cert OAI.StandardMapEntropy Charts
open scoped ENNReal

variable {k a c b : ℝ} {j : ℕ} {t : Bool} {z : Torus}

open Large

theorem certified (hk : 1550 ≤ K k) (hj : |detuning j k| ≤ 280)
    (he : detuning j k ∉ Icc (-6:ℝ) 9) :
    scaled k (below k) * π^2 ≤ 4.726 := by
  rw [abs_le] at hj
  rcases lt_or_ge (detuning j k) (-6) with h|h
  · rcases parity_sign j with hp|hp
    · apply even_total (t := true) hk hp rfl
      · change _ ∈ Icc (-570:ℝ) (-6)
        constructor <;> linarith only [h,hj.1]
      change _ ∈ Icc (-570:ℝ) (-6)
      constructor <;> linarith only [h,hj.1]
    apply odd_total (t := true) hk hp rfl
    change _ ∈ Icc (-570:ℝ) (-6)
    constructor <;> linarith only [h,hj.1]
  have h' : 9 < detuning j k := lt_of_not_ge fun hv => he ⟨h,hv⟩
  rcases parity_sign j with hp|hp
  · apply even_total (t := false) hk hp rfl
    · change _ ∈ Icc (16:ℝ) 570
      constructor <;> linarith only [h',hj.2]
    change _ ∈ Icc (16:ℝ) 570
    constructor <;> linarith only [h',hj.2]
  apply odd_total (t := false) hk hp rfl
  change _ ∈ Icc (16:ℝ) 570
  constructor <;> linarith only [h',hj.2]

theorem below_bound (hk : 1550 ≤ K k) (hj : ¬ Near k) :
    scaled k (below k) ≤ 0.48 := by
  obtain ⟨j,hj'⟩ := exists_closest hk
  have h : scaled k (below k) * π^2 ≤ 4.726 := by
    rcases le_total |detuning j k| 280 with h|h
    · exact certified hk h (fun ht => hj ⟨j,ht⟩)
    exact (remote_total hk (j := j) ⟨hj',h⟩).trans (by norm_num)
  have hπ : (3.1415:ℝ) ≤ π := by linarith only [pi_gt_d4]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < π^2)
  exact h.trans ((by norm_num : (4.726:ℝ) ≤ 0.48*3.1415^2).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hπ 2) (by norm_num)))

theorem r5_cover (k : ℝ) : R5 k ⊆ bothAbove k 24 ∪ below k := by
  intro z hz
  rcases le_total |v k z (-1)| 24 with h|h
  · exact .inr ⟨hz,.inl h⟩
  rcases le_total |v k z 1| 24 with g|g
  · exact .inr ⟨hz,.inr g⟩
  exact .inl ⟨hz,h,g⟩

theorem split (hk : 1550 ≤ K k) (hj : ¬ Near k) {c a b : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : c ≤ a * (scale k * K k)) (h2 : c ≤ b * (K k)^2) :
    amount c (R5 k) ≤ a * 0.1482 + b * 0.48 :=
  price_split (r5_cover k) (outer_large hk) (below_bound hk hj) hc ha hb h1 h2

end StandardMapModerateThreshold.Outer
