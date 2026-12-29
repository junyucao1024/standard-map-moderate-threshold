module

public import StandardMapModerateThreshold.Charts.Odd
public import StandardMapModerateThreshold.Charts.EvenAreas

/-!
# Physical area on the middle odd strip

The cost for either order is independent of the choice of the two
quarter signs. The change of signs in the reverse order is accounted
for before applying the common area estimate.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Charts

open MeasureTheory Set Real Low Cert OAI.StandardMapEntropy

variable {k u s r d U x a c : ℝ} {j : ℕ}

def oddFamily (k d δ s r : ℝ) := oddSet k (-(s*r)) s r d δ

theorem odd_turn (hk : 1550 ≤ K k) (hp : parity j = -1) (hd : d = 2+2*detuning j k)
    (hs : Sign s) (hr : Sign r) : Turn k j (-(s*r)) s r d 1 := by
  refine ⟨by linarith,(hs.mul hr).neg,hs,hr,by simpa [hp],?_⟩
  rw [hp,neg_mul_neg,mul_one,mul_assoc _ r s,mul_comm r s,← sq,(hs.mul hr).sq]

theorem Point.odd_pair (p : Point k j (-(s*r)) s r d 1 x a c) (hp : parity j = -1)
    (ho : |a| ≤ |c|) :
    loc k (-(s*r)) s r x a ∈ both k (four (oddFamily k d (parity j))) := by
  rcases p.odd_ordered hp ho with h|h
  · exact .inl (four_mem p.turn.center p.turn.previous h)
  apply Or.inr
  apply four_mem p.turn.center p.turn.previous.neg
  rw [oddFamily,mul_neg]
  exact h

theorem Point.odd_cover (p : Point k j (-(s*r)) s r d 1 x a c) (hp : parity j = -1) :
    loc k (-(s*r)) s r x a ∈ both k (four (oddFamily k d (parity j))) := by
  rcases le_total |a| |c| with h|h
  · exact p.odd_pair hp h
  apply rev_both.mp
  have e := p.turn.rev_loc p.link
  rw [hp,neg_one_mul] at e
  have hr : Point k j (-(s*(-r))) s (-r) d 1 (-x) (-c) (-a) := by
    rw [mul_neg]
    exact p.swap_odd hp
  have he := hr.odd_pair hp (by rw [abs_neg,abs_neg]; exact h)
  rw [mul_neg,loc_neg,← e] at he
  exact he

theorem odd_total (hk : 1550 ≤ K k) (hp : parity j = -1) (hd : d = 2+2*detuning j k)
    (hb : d ∈ Icc (-14:ℝ) 24)
    (hU : ∀ u s r, Turn k j u s r d 1 → oddBill k u s r d (parity j) ≤ U) :
    scaled k (small k) * π^2 ≤ U+U := by
  apply small_cost (S := oddFamily k d (parity j)) hk
  · intro s r hs hr z hz h
    obtain ⟨x,a,c,p,rfl⟩ := h.point hk hz (odd_turn hk hp hd hs hr) hb
    exact p.odd_cover hp
  intro s hs
  have h (r : ℝ) (hr : Sign r) := odd_turn hk hp hd hs hr
  exact add_le_add ((h s hs).odd_cost.trans (hU _ _ _ (h s hs)))
    ((h (-s) hs.neg).odd_cost.trans (hU _ _ _ (h (-s) hs.neg)))

end StandardMapModerateThreshold.Charts
