module

public import StandardMapModerateThreshold.Large.Volume

/-!
# Uniform charge for first moduli at least 24
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Large

open Real Set MeasureTheory intervalIntegral OAI.StandardMapEntropy Low Charts

variable {k x a b p t : ℝ}

def above (k a b : ℝ) := Icc a b ∩ {p : ℝ | 24 ≤ A k p}

theorem above_compact (k a b : ℝ) : IsCompact (above k a b) :=
  isCompact_Icc.inter_right (isClosed_le continuous_const (cont_A _))

theorem Arc.outer (e : Arc k a b) (hk : 1550 ≤ K k) (t : ℝ) :
    charge k t (above k a b) ≤ 0.0042*(b-a) + 0.01694 := by
  have h : above k a b ⊆ piece k a b 24 (K k+3) ∪ piece k a b (-(K k+3)) (-24) := by
    rintro x ⟨hx,h⟩
    have hl := abs_le.mp (potential_cap hk x)
    change 24 ≤ |V k x| at h
    rcases le_abs.mp h with h|h
    · exact .inl ⟨hx,h,hl.2⟩
    exact .inr ⟨hx,hl.1,by linarith only [h]⟩
  apply (charge_union hk (piece_compact _ _ _ _ _) (piece_compact _ _ _ _ _) h).trans
  apply (add_le_add (e.pay_outer hk t (.inl le_rfl)) (e.pay_outer hk t (.inr le_rfl))).trans
  linarith only [high_length k e.le (by norm_num : (0:ℝ) < 24)]

theorem charge_outer (hk : 1550 ≤ K k) (t : ℝ) :
    charge k t (support k 24) ≤ 0.03808 := by
  have h : support k 24 ⊆ above k 0 (1/2) ∪ above k (1/2) 1 := by
    rintro x ⟨hx,hy⟩
    rcases le_total x (1/2) with h|h
    · exact .inl ⟨⟨hx.1.le,h⟩,hy⟩
    exact .inr ⟨⟨h,hx.2⟩,hy⟩
  exact (charge_union hk (above_compact _ _ _) (above_compact _ _ _) h).trans
    ((add_le_add ((first_arc_above hk).outer hk t)
      ((second_arc_above hk).outer hk t)).trans (by norm_num))

theorem outer_large (hk : 1550 ≤ K k) :
    amount (scale k * K k) (bothAbove k 24) ≤ 0.1482 :=
  both_price hk (by norm_num) (fun _ _ => charge_outer hk _) (by norm_num) (by norm_num)

end StandardMapModerateThreshold.Large
