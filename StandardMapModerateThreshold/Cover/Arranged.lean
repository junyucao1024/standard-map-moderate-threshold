module

public import StandardMapModerateThreshold.Cover.Ordered

/-!
# Sequential integration of fractional record weights
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Cover

open Real MeasureTheory Set Filter Flow Decay
open scoped Topology ENNReal

variable {f u v w h : ℝ → ℝ} {b m q s x y δ : ℝ}

def Mask (f u : ℝ → ℝ) (s b w δ q : ℝ) :=
  ∃ J : ℝ → ℝ, Pay J ∧ (∫ t in Ico s (s+w), J t) ≤ (q-δ)*w ∧
    ∀ x ∈ Ico s b, 0 < f x → ∀ t ∈ Ico s (s+w), |t-x| ≤ δ*w → u x ≤ J t

structure Tests (u v : ℝ → ℝ) (m δ q : ℝ) : Prop where
  pay : Pay u
  cap : ∀ x, u x ≤ 1
  width : 0 < m
  price : 0 < q
  gap : 0 < δ
  floor : ∀ z, 0 < u z → m ≤ v z
  test : ∀ z, 0 < u z → ∀ s b, z ∈ Icc s b → b ≤ s+v z →
    ∀ h, (∀ y ∈ Ico s b, 0 < h y → 0 < u y ∧ v y ≤ 1.0001*v z) →
      Mask h u s b (v z) δ q

end StandardMapModerateThreshold.Cover

/-!
## Moments of the weighted flags for separated dates
-/

namespace StandardMapModerateThreshold.Cover

open Real MeasureTheory Set Filter Flow Decay
open scoped Topology ENNReal

variable {h : ℝ → ℝ} {m R q δ : ℝ}
variable {F V : ℕ → ℝ → ℝ} {n i j : ℕ} {T S : Finset ℕ}

def Separated (n : ℕ) (T : Finset ℕ) := ∀ i ∈ T, ∀ j ∈ T, i < j → i+n ≤ j
theorem Separated.mono (h : Separated n T) (hs : S ⊆ T) : Separated n S :=
  fun i hi j hj => h i (hs hi) j (hs hj)

structure Arrangement (F V : ℕ → ℝ → ℝ) (n : ℕ) (δ q R : ℝ) : Prop where
  pos : 0 < q
  test : ∀ i, ∃ m, Tests (F i) (V i) m δ q
  sep : ∀ i j, i < j → i+n ≤ j → ∀ z, 0 < F i z → 0 < F j z → 1.0001*V j z ≤ δ*V i z
  size : 0 < R
  cap : ∀ i z, 0 < F i z → V i z ≤ R

variable (A : Arrangement F V n δ q R)
include A

theorem Arrangement.cap_one (i : ℕ) (z : ℝ) : F i z ≤ 1 := (A.test i).choose_spec.cap z

end StandardMapModerateThreshold.Cover
