module

public import StandardMapModerateThreshold.Certificate.UniformRows
public import StandardMapModerateThreshold.Charts.Payments
public import StandardMapModerateThreshold.Low.Mass

/-!
# A single bound for all closed strips

The three original tables and the strengthened uniform estimate share
the same chart and payment proofs. The uniform estimate leaves 1/8
of the scaled area budget for two large neighboring potentials.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Charts

open MeasureTheory Set Real Low Cert Cert.Uniform OAI.StandardMapEntropy

variable {k s r d : ℝ} {j : ℕ} {D : Iv}

def family (t w t' w' : Bool) (k d δ s r : ℝ) :=
  if r = s then evenSet t w k (sgn t) s s d δ (sgn t)
  else evenSet t' w' k (-(sgn t':ℝ)) s (-s) (d+8) δ (sgn t')

theorem signs_turns (hk : 1550 ≤ K k) (hp : parity j = 1) (hd : d = 2*detuning j k-2)
    (hs : Sign s) (t l : Bool) :
    Turn k j (sgn t) s s d (sgn t) ∧ Turn k j (-(sgn l:ℝ)) s (-s) (d+8) (sgn l) := by
  obtain ⟨e,f⟩ := even_turns hk hp hd hs t
  refine ⟨e,f.K_pos,(Sign.sign l).neg,hs,hs.neg,f.offset,?_⟩
  rw [hp,mul_one,neg_mul_neg,mul_assoc,← sq,hs.sq,mul_one]

theorem uniform_even (hk : 1550 ≤ K k) (hp : parity j = 1) (he : d = 2*detuning j k-2)
    (hd : Fits D d) (h : Uniform.even D) : scaled k (small k) * π^2 ≤ 5.5236 := by
  obtain ⟨_,_,⟨t,w,a,b,ht,ha,hb,rfl⟩,⟨l,v,c,f,hl,hc,hf,rfl⟩,hn⟩ := h
  have hd' := other_fits hd
  have h₁ := range_valid hd ht
  have h₂ := range_valid hd' hl
  apply small_cost (S := family t w l v k d (parity j)) hk
  · intro s r hs hr z hz h
    obtain ⟨e,g⟩ := signs_turns hk hp he hs t l
    apply four_both hs hr
    rcases hs.pair hr with rfl|rfl
    · obtain ⟨x,y,z,p,rfl⟩ := h.point hk hz e h₁.1
      rw [family,ite_eq_left rfl]
      exact p.even_cover hp rfl h₁
    obtain ⟨x,y,z,p,rfl⟩ := h.point hk hz g h₂.1
    rw [family,ite_eq_right hs.ne_neg]
    exact p.even_cover hp rfl h₂
  intro s hs
  obtain ⟨e,g⟩ := signs_turns hk hp he hs t l
  rw [family,ite_eq_left rfl,family,ite_eq_right hs.ne_neg]
  apply (add_le_add (e.twin_cost hk hp rfl hd ht ha hb)
    (g.twin_cost hk hp rfl hd' hl hc hf)).trans
  rw [add_add_add_comm,← add_div,← Nat.cast_add]
  exact (add_le_add_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) B_pos.le) _).trans
    (by norm_num [B])

theorem small_strip (hk : 1550 ≤ K k) (ht : detuning j k ∈ Icc (-6:ℝ) 9) :
    scaled k (small k) * π^2 ≤ 5.5236 := by
  rcases parity_sign j with hp|hp
  · let d := 2*detuning j k-2
    have hd : Fits ⟨-140000,160000⟩ d := by
      norm_num [Fits,Box,B,d]
      constructor <;> linarith only [ht.1,ht.2]
    obtain ⟨D,hD,h⟩ := even_cover d hd
    exact uniform_even hk hp rfl hD h
  let d := 2+2*detuning j k
  have hd : Fits ⟨-100000,200000⟩ d := by
    norm_num [Fits,Box,B,d]
    constructor <;> linarith only [ht.1,ht.2]
  have hb : d ∈ Icc (-14:ℝ) 24 := by
    unfold d
    constructor <;> linarith only [ht.1,ht.2]
  obtain ⟨D,hD,h⟩ := odd_cover d hd
  exact (odd_total (U := 2.7618) hk hp rfl hb
    (fun _ _ _ e => e.odd_paid hk hp hD h)).trans (by norm_num)

theorem small_bound (hk : 1550 ≤ K k) (hs : ∃ j, detuning j k ∈ Icc (-6:ℝ) 9) :
    scaled k (small k) < 0.56 := by
  obtain ⟨j,ht⟩ := hs
  have hh := small_strip hk ht
  have hπ : (3.14159:ℝ) ≤ π := by linarith only [pi_gt_d6]
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hπ 2)
    (show (0:ℝ) ≤ 0.56 by norm_num)
  exact lt_of_mul_lt_mul_right (hh.trans_lt ((by norm_num : (5.5236:ℝ) <
    0.56 * 3.14159^2).trans_le he)) (sq_nonneg π)

end StandardMapModerateThreshold.Charts
