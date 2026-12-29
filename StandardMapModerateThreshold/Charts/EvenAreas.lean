module

public import StandardMapModerateThreshold.Charts.Even

/-!
# Physical area for the two even-label tables

The two initial choices of the product of quarter signs give detunings
d and d+8. The signed box in each chart is a genuine sector, so every
numerical payment is used through the real soundness theorem.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Charts

open MeasureTheory Set Real Low Cert OAI.StandardMapEntropy

variable {k s r d : ℝ} {j : ℕ} {t : Bool}

theorem Sign.pair (hs : Sign s) (hr : Sign r) : r = s ∨ r = -s := by
  rcases hs with rfl|rfl <;> rcases hr with rfl|rfl <;> simp

theorem Sign.ne_neg (hs : Sign s) : -s ≠ s := by rcases hs with rfl|rfl <;> norm_num

theorem even_turns (hk : 1550 ≤ K k) (hp : parity j = 1) (hd : d = 2*detuning j k-2)
    (hs : Sign s) (t : Bool) :
    Turn k j (sgn t) s s d (sgn t) ∧ Turn k j 1 s (-s) (d+8) (-1) := by
  have h : 0 < K k := by linarith
  refine ⟨⟨h,Sign.sign t,hs,hs,?_,?_⟩,⟨h,Sign.one,hs,hs.neg,?_,?_⟩⟩
  · rw [hd,hp]; linear_combination 4*hs.sq
  · rw [hp,mul_one,mul_assoc,← sq,hs.sq,mul_one]
  · rw [hd,hp]; linear_combination -4*hs.sq
  rw [hp,one_mul,one_mul,neg_mul,← sq,hs.sq]

end StandardMapModerateThreshold.Charts
