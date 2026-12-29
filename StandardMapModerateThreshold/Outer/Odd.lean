module

public import StandardMapModerateThreshold.Outer.Cover

/-!
# The even labels outside the central strips
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Outer

open MeasureTheory Set Real Low Cert OAI.StandardMapEntropy Charts
open scoped ENNReal

variable {k x y a c s r u d : ℝ} {j : ℕ} {t : Bool} {z : Torus}

def even (t : Bool) (k u s r d δ : ℝ) :=
  panels (.even t true false) (.even t false false) k u s r d δ (sgn t)

theorem even_paid (h : Turn k j u s r d (sgn t)) (hk : 1550 ≤ K k)
    (hp : parity j = 1) (hd : side t d) :
    Charts.cost k (even t k u s r d (parity j)) ≤ 2.363 := by
  cases t
  · have hh : d ∈ Icc (16:ℝ) 570 := hd
    obtain ⟨_,hf,hw⟩ := Cert.Outer.even_right d (by
      norm_num [Fits,Box,B]; constructor <;> linarith only [hh.1,hh.2])
    exact panels_paid h hk ⟨hp,rfl⟩ ⟨hp,rfl⟩ hf hw
  have hh : d ∈ Icc (-570:ℝ) (-6) := hd
  obtain ⟨_,hf,hw⟩ := Cert.Outer.even_left d (by
    norm_num [Fits,Box,B]; constructor <;> linarith only [hh.1,hh.2])
  exact panels_paid h hk ⟨hp,rfl⟩ ⟨hp,rfl⟩ hf hw

theorem even_ordered (p : Sample k j u s r d (sgn t) x a c)
    (hp : parity j = 1) (hd : side t d) (ho : |a| ≤ |c|) :
    loc k u s r x a ∈ even t k u s r d (parity j) := by
  rcases regular p ho with h|he
  · apply Or.inl
    have hl := p.link
    rw [hp,one_mul,add_comm c] at hl
    have h₀ := hd.sign p.lower p.turn.orientation p.center
    have hc : 0.0001 ≤ c := by
      rcases le_abs.mp h.right with hc|hc
      · exact hc
      rw [abs_of_neg (by linarith only [hc] : c < 0)] at ho
      linarith only [h₀,hl,le_abs_self a,ho]
    have ha' := narrow_left p ho
    rcases le_abs.mp h.left with ha|ha
    · apply Or.inl
      have h₁ : a ≤ c := by
        rwa [abs_of_pos (by linarith only [ha] : 0 < a),
          abs_of_pos (by linarith only [hc] : 0 < c)] at ho
      have hg : Geometry (.even t true false) (phase (K k) (2*u)) d x a a c :=
        ⟨⟨by norm_num [B]; linarith only [ha],h₁,(abs_le.mp p.second).2⟩,hl,rfl⟩
      exact mem_sector p ⟨hp,rfl⟩ (first_quadrant p h ha hc)
        ⟨ha,(abs_le.mp ha').2⟩ hg (by simpa [Mode.leftSign,sgn]) (by simpa [Mode.rightSign,sgn])
    apply Or.inr
    have ha₀ : 0.0001 ≤ (sgn false:ℝ)*a := by norm_num [sgn]; linarith only [ha]
    have hc₀ : 0.0001 ≤ (sgn true:ℝ)*c := by simpa [sgn]
    have hg : Geometry (.even t false false) (phase (K k) (2*u)) d x (-a) a c :=
      ⟨(neg_neg _).symm,by linarith only [hl],by simp⟩
    exact mem_sector p ⟨hp,rfl⟩ (p.mixed (i := false) ha₀ hc₀)
      ⟨by linarith only [ha],by linarith only [(abs_le.mp ha').1]⟩ hg ha₀ hc₀
  exact .inr he

theorem even_read (p : Sample k j u s r d (sgn t) x a c)
    (hp : parity j = 1) (hd : side t d) :
    loc k u s r x a ∈ both k (even t k u s r d (parity j)) := by
  rcases le_total |a| |c| with h|h
  · exact .inl (even_ordered p hp hd h)
  apply Or.inr
  have he := p.turn.rev_loc p.link
  rw [hp,one_mul] at he
  rw [mem_preimage,he]
  exact even_ordered (p.swap_even hp) hp hd h

def evenFamily (t : Bool) (k d δ s r : ℝ) :=
  if r = s then even t k (sgn t) s s d δ
  else even t k (-(sgn t:ℝ)) s (-s) (d+8) δ

theorem even_total (hk : 1550 ≤ K k) (hp : parity j = 1)
    (he : d = 2*detuning j k-2) (hd : side t d) (hd' : side t (d+8)) :
    scaled k (below k) * π^2 ≤ 4.726 := by
  apply below_cost (S := evenFamily t k d (parity j)) hk
  · intro s r hs hr z hz h
    obtain ⟨e,g⟩ := signs_turns hk hp he hs t t
    apply four_both hs hr
    rcases hs.pair hr with rfl|rfl
    · obtain ⟨x,y,z,p,rfl⟩ := h.point hk hz e hd
      rw [evenFamily,ite_eq_left rfl]
      exact even_read p hp hd
    obtain ⟨x,y,z,p,rfl⟩ := h.point hk hz g hd'
    rw [evenFamily,ite_eq_right hs.ne_neg]
    exact even_read p hp hd'
  intro s hs
  obtain ⟨e,g⟩ := signs_turns hk hp he hs t t
  rw [evenFamily,ite_eq_left rfl,evenFamily,ite_eq_right hs.ne_neg]
  exact (add_le_add (even_paid e hk hp hd) (even_paid g hk hp hd')).trans (by norm_num)

end StandardMapModerateThreshold.Outer

/-!
## Odd labels and the change of orientation on reversal
-/

namespace StandardMapModerateThreshold.Outer

open MeasureTheory Set Real Low Cert OAI.StandardMapEntropy Charts
open scoped ENNReal

variable {k x y a c s r u d : ℝ} {j : ℕ} {t : Bool} {z : Torus}

def odd (t : Bool) (k u s r d δ : ℝ) :=
  panels .same (.opposite (!t)) k u s r d δ 1

theorem odd_paid (h : Turn k j u s r d 1) (hk : 1550 ≤ K k)
    (hp : parity j = -1) (hd : side t d) :
    Charts.cost k (odd t k u s r d (parity j)) ≤ 2.363 := by
  cases t
  · have hh : d ∈ Icc (16:ℝ) 570 := hd
    obtain ⟨_,hf,hw⟩ := Cert.Outer.odd_right d (by
      norm_num [Fits,Box,B]; constructor <;> linarith only [hh.1,hh.2])
    exact panels_paid h hk ⟨hp,rfl⟩ ⟨hp,rfl⟩ hf hw
  have hh : d ∈ Icc (-570:ℝ) (-6) := hd
  obtain ⟨_,hf,hw⟩ := Cert.Outer.odd_left d (by
    norm_num [Fits,Box,B]; constructor <;> linarith only [hh.1,hh.2])
  exact panels_paid h hk ⟨hp,rfl⟩ ⟨hp,rfl⟩ hf hw

theorem link (p : Sample k j u s r d 1 x a c) (hp : parity j = -1) :
    c-a = phase (K k) (2*u) x-d := by
  simpa only [hp,neg_one_mul,one_mul,← sub_eq_add_neg] using p.link

theorem positive (p : Sample k j u s r d 1 x a c) (hp : parity j = -1)
    (h : Regular x a c) (ha : 0.0001 ≤ a) (hc : 0.0001 ≤ c) :
    loc k u s r x a ∈ odd t k u s r d (parity j) := by
  let y := min a c
  have hy : y ∈ Icc 0.0001 24.01 := by
    refine ⟨le_min ha hc,?_⟩
    rcases p.small with e|e
    · exact (min_le_left _ _).trans ((abs_le.mp e).2.trans (by norm_num))
    exact (min_le_right _ _).trans ((abs_le.mp e).2.trans (by norm_num))
  have hg : Geometry .same (phase (K k) (2*u)) d x y a c := by
    have he := link p hp
    have he' : d-phase (K k) (2*u) x = a-c := by linarith only [he]
    rw [Geometry,he',← he]
    unfold y
    rcases le_total a c with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      simp
    rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    simp
  exact .inl (.inl (mem_sector p ⟨hp,rfl⟩ (first_quadrant p h ha hc) hy hg
    (by simpa [Mode.leftSign,sgn]) (by simpa [Mode.rightSign,sgn])))

theorem mixed (p : Sample k j u s r d 1 x a c) (hp : parity j = -1)
    (h : Regular x a c) (ho : |a| ≤ |c|) (ha : a = sgn (!t)*|a|) (hc : c = sgn t*|c|) :
    loc k u s r x a ∈ odd t k u s r d (parity j) := by
  have ha' : 0.0001 ≤ sgn (!t)*a := by
    rw [ha,(Sign.sign (!t)).cancel]
    exact h.left
  have hc' : 0.0001 ≤ sgn (!(!t))*c := by
    rw [Bool.not_not,hc,(Sign.sign t).cancel]
    exact h.right
  have he : |a|+|c| = sgn (!t)*(d-phase (K k) (2*u) x) := by
    have hl := link p hp
    cases t <;> norm_num [sgn] at ha hc ⊢ <;> linarith only [ha,hc,hl]
  have hg : Geometry (.opposite (!t)) (phase (K k) (2*u)) d x |a| a c :=
    ⟨|c|,⟨by norm_num [B]; linarith only [h.left],ho,p.second⟩,he,ha,by rw [Bool.not_not]; exact hc⟩
  exact .inl (.inr (mem_sector p ⟨hp,rfl⟩ (p.mixed ha' hc') ⟨h.left,narrow_left p ho⟩ hg ha' hc'))

theorem ordered (p : Sample k j u s r d 1 x a c) (hp : parity j = -1)
    (hd : side t d) (ho : |a| ≤ |c|) :
    loc k u s r x a ∈ odd t k u s r d (parity j) ∨
    rev k (loc k u s r x a) ∈ odd t k (-u) s (-r) d (parity j) := by
  rcases regular p ho with h|he
  · have hl := hd.sign p.lower p.turn.orientation p.center
    rw [← link p hp] at hl
    rcases le_abs.mp h.left with ha|ha <;> rcases le_abs.mp h.right with hc|hc
    · exact .inl (positive p hp h ha hc)
    · cases t
      · exact .inl (mixed p hp h ho
          (by simp [sgn,abs_of_pos (by linarith only [ha] : 0 < a)])
          (by simp [sgn,abs_of_neg (by linarith only [hc] : c < 0)]))
      norm_num [sgn] at hl
      linarith only [hl,ha,hc]
    · cases t
      · norm_num [sgn] at hl
        linarith only [hl,ha,hc]
      exact .inl (mixed p hp h ho
        (by simp [sgn,abs_of_neg (by linarith only [ha] : a < 0)])
        (by simp [sgn,abs_of_pos (by linarith only [hc] : 0 < c)]))
    have h' : Regular (-x) (-c) (-a) := by
      constructor <;> rw [abs_neg]
      · exact h.central
      · exact h.away
      · exact h.right
      exact h.left
    rw [p.turn.rev_loc_odd (c := c) hp (by rw [one_mul]; exact link p hp)]
    exact .inr (positive (p.swap_odd hp) hp h' hc ha)
  exact .inl (.inr he)

def oddFamily (t : Bool) (k d δ s r : ℝ) := odd t k (-(s*r)) s r d δ

theorem odd_pair (p : Sample k j (-(s*r)) s r d 1 x a c) (hp : parity j = -1) (hd : side t d)
    (ho : |a| ≤ |c|) :
    loc k (-(s*r)) s r x a ∈ both k (four (oddFamily t k d (parity j))) := by
  rcases ordered p hp hd ho with h|h
  · exact .inl (four_mem p.turn.center p.turn.previous h)
  apply Or.inr
  apply four_mem p.turn.center p.turn.previous.neg
  rw [oddFamily,mul_neg]
  exact h

theorem odd_cover (p : Sample k j (-(s*r)) s r d 1 x a c) (hp : parity j = -1) (hd : side t d) :
    loc k (-(s*r)) s r x a ∈ both k (four (oddFamily t k d (parity j))) := by
  rcases le_total |a| |c| with h|h
  · exact odd_pair p hp hd h
  apply rev_both.mp
  have e := p.turn.rev_loc p.link
  rw [hp,neg_one_mul] at e
  have hr : Sample k j (-(s*(-r))) s (-r) d 1 (-x) (-c) (-a) := by
    rw [mul_neg]
    exact p.swap_odd hp
  have he := odd_pair hr hp hd (by rw [abs_neg,abs_neg]; exact h)
  rw [mul_neg,loc_neg,← e] at he
  exact he

theorem odd_total (hk : 1550 ≤ K k) (hp : parity j = -1) (he : d = 2+2*detuning j k)
    (hd : side t d) : scaled k (below k) * π^2 ≤ 4.726 := by
  apply below_cost (S := oddFamily t k d (parity j)) hk
  · intro s r hs hr z hz h
    obtain ⟨x,a,c,p,rfl⟩ := h.point hk hz (odd_turn hk hp he hs hr) hd
    exact odd_cover p hp hd
  intro s hs
  exact (add_le_add (odd_paid (odd_turn hk hp he hs hs) hk hp hd)
    (odd_paid (odd_turn hk hp he hs hs.neg) hk hp hd)).trans (by norm_num)

end StandardMapModerateThreshold.Outer
