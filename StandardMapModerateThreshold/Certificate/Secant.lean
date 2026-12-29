module

public import StandardMapModerateThreshold.Certificate.Entries

/-!
# Forward and backward caps for the width calculation

There is no division by a possibly small coefficient in the proof. When
the lower bound for its absolute value is zero, the unit bound is used.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Cert

def Capped (x : ℝ) (q : ℤ) : Prop := B*|x| ≤ q

namespace Capped

theorem unit {x : ℝ} (h : |x| ≤ 1) : Capped x B := mul_le_of_le_one_right B_pos.le h

theorem one : Capped 1 B := unit (by norm_num)

theorem solve {x y z w : ℝ} {a b d q : ℤ}
    (h : |w*x-y-z| ≤ ε) (hx : |x| ≤ 1) (hy : Capped y a) (hz : Capped z b)
    (hd : (d:ℝ) ≤ B*|w|) (hq : a+b+1 = q) : Capped x (cap q d) := by
  have hc : |w*x| ≤ |z| + ε + |y| := by
    have h₀ := abs_add_le (w*x-y) y
    rw [sub_add_cancel] at h₀
    linarith only [h₀,abs_err h]
  rw [abs_mul] at hc
  unfold cap
  split
  · next hpos =>
    rw [Capped,Int.cast_min,le_min_iff]
    have h₁ : (d:ℝ)*|x| ≤ q := by
      rw [← hq,Int.cast_add,Int.cast_add,Int.cast_one]
      have he : (B:ℝ)*ε ≤ 1 := by norm_num [B,ε]
      unfold Capped at hy hz
      linarith only [hy,hz,he,mul_le_mul_of_nonneg_right hd (abs_nonneg x),
        mul_le_mul_of_nonneg_left hc B_pos.le]
    refine ⟨unit hx, (le_trans ?_ (le_up_div (B*q) d hpos))⟩
    rw [le_div_iff₀ (by exact_mod_cast hpos : (0:ℝ) < d),Int.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left h₁ B_pos.le]
  · exact unit hx

end Capped

/-- Right-to-left improvements use all preceding forward estimates. -/
structure Envelope where
  p : ℤ
  u : ℤ
  g : ℤ

def env (a : Arm) : Envelope :=
  let p₀ := cap (2*B+1) a.W.gap
  let u₀ := cap (B+1+p₀) a.H.gap
  let g₀ := cap (B+1+u₀) a.R.gap
  let f := cap (B+1+g₀) |a.J|
  let g := cap (f+1+u₀) a.R.gap
  let u := cap (g+1+p₀) a.H.gap
  let p := cap (B+1+u) a.W.gap
  ⟨p,u,g⟩

structure EntryCaps (a : Arm) (e : Entries) : Prop where
  t : Capped e.t (env a).p
  u : Capped e.u (env a).u
  v : Capped e.v (env a).g

theorem Solution.caps {a : Arm} {c : Coeff} {e : Entries} (s : Solution c e)
    (h : Encloses a c) : EntryCaps a e := by
  let p₀ := cap (2*B+1) a.W.gap
  let u₀ := cap (B+1+p₀) a.H.gap
  let g₀ := cap (B+1+u₀) a.R.gap
  let f := cap (B+1+g₀) |a.J|
  let g := cap (f+1+u₀) a.R.gap
  let u := cap (g+1+p₀) a.H.gap
  let p := cap (B+1+u) a.W.gap
  have ht : Capped e.t p₀ := Capped.solve s.first s.t Capped.one (.unit s.u)
    h.w.gap_le_abs (by ring)
  have hu : Capped e.u u₀ := Capped.solve s.second s.u ht (.unit s.v) h.h.gap_le_abs (by ring)
  have hv : Capped e.v g₀ := Capped.solve s.third s.v hu (.unit s.f) h.r.gap_le_abs (by ring)
  have hf : Capped e.f f := Capped.solve s.fourth s.f hv (.unit s.g)
    (by rw [Int.cast_abs]; exact h.j_le) (by ring)
  have hg : Capped e.v g := Capped.solve s.third s.v hu hf h.r.gap_le_abs (by ring)
  have hU : Capped e.u u := Capped.solve s.second s.u ht hg h.h.gap_le_abs (by ring)
  have hP : Capped e.t p := Capped.solve s.first s.t Capped.one hU h.w.gap_le_abs (by ring)
  exact ⟨hP,hU,hg⟩

def divisor3 (a : Arm) := ((a.W.prod a.H).diff (.pt (B^2))).gap

theorem Encloses.divisor3_le {a : Arm} {c : Coeff} (h : Encloses a c) :
    (divisor3 a : ℝ) ≤ (B:ℝ)^2*|c.w*c.h-1| := by
  have hw : Box a.W (B*c.w) := h.w
  have hh : Box a.H (B*c.h) := h.h
  have he := ((hw.prod hh).diff (.pt (B^2))).gap_le_abs
  rw [Int.cast_pow, show B*c.w*(B*c.h)-(B:ℝ)^2 = (B:ℝ)^2*(c.w*c.h-1) by ring, abs_mul,
    abs_of_nonneg (sq_nonneg _)] at he
  exact he

theorem slope2 (a : Arm) (L : ℤ) :
    slope a L false = ⟨(env a).u+1,L*(env a).p,a.W.gap⟩ := rfl

theorem slope3 (a : Arm) (L : ℤ) :
    slope a L true = ⟨((env a).g+1)*B,(B^2+L*a.W.size)*(env a).u+
      L*a.H.size*(env a).p,divisor3 a⟩ := rfl

end StandardMapModerateThreshold.Cert

/-!
## Secants at fixed ordinate

Use the same physical ordinate and detuning for the two samples, but
allow completely different fields. Control of the horizontal diameter
therefore does not require a continuous selection of a field.
-/

namespace StandardMapModerateThreshold.Cert

variable {a : Arm} {c c' : Coeff} {e e' : Entries}

private theorem abs_total {x y z a b : ℝ} (h : |x| ≤ a) (g : |y| ≤ b) :
    |x-y-z| ≤ a+b+|z| :=
  (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add h g)) _)

theorem delta2 (s : Solution c e) (s' : Solution c' e') :
    |c'.w| * |e'.t-e.t| ≤ |e'.u|+|e.u|+2*ε+|c'.w-c.w| * |e.t| := by
  have h₁ := abs_err s.first
  have h₂ := abs_err s'.first
  rw [← abs_mul,← abs_mul,show c'.w*(e'.t-e.t) =
    (c'.w*e'.t-1) - (c.w*e.t-1) - (c'.w-c.w)*e.t by ring]
  exact (abs_total h₂ h₁).trans_eq (by ring)

theorem delta3 (s : Solution c e) (s' : Solution c' e') (hh : |c'.h| ≤ 190000) :
    |c'.w*c'.h-1| * |e'.t-e.t| ≤ |e'.v|+|e.v|+380002*ε+
      |c'.h-c.h| * |e.u| + |c'.h| * |c'.w-c.w| * |e.t| := by
  let r := c.w*e.t-1-e.u
  let r' := c'.w*e'.t-1-e'.u
  let z := c.h*e.u-e.t-e.v
  let z' := c'.h*e'.u-e'.t-e'.v
  have hr : |r'-r| ≤ 2*ε := by
    exact (abs_sub _ _).trans ((add_le_add s'.first s.first).trans_eq (by ring))
  have hz : |z'-z| ≤ 2*ε := by
    exact (abs_sub _ _).trans ((add_le_add s'.second s.second).trans_eq (by ring))
  have he : |c'.h*(r'-r)+(z'-z)| ≤ 380002*ε := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add (mul_le_mul hh hr (abs_nonneg _) (by norm_num)) hz).trans_eq (by ring)
  have heq : (c'.w*c'.h-1)*(e'.t-e.t) =
      (e'.v-e.v + (c'.h*(r'-r)+(z'-z))) - (c'.h-c.h)*e.u - c'.h*(c'.w-c.w)*e.t := by
    unfold r r' z z'
    ring
  rw [← abs_mul,heq,← abs_mul,← abs_mul,← abs_mul]
  apply (abs_sub _ _).trans
  apply add_le_add_left
  apply (abs_sub _ _).trans
  exact add_le_add_left ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) he)) _

structure Motion (a : Arm) (c c' : Coeff) (L : ℤ) (δ : ℝ) : Prop where
  first : B*|c'.w-c.w| ≤ L*δ
  second : (B:ℝ)^2*|c'.h-c.h| ≤ ((B:ℝ)^2 + L*a.W.size)*δ

def Controls (q : Slope) (δ t : ℝ) :=
  (q.d:ℝ)*B*t ≤ 2*B*q.alpha + (q.beta:ℝ)*δ

variable {L : ℤ} {δ : ℝ}

theorem Motion.control2 (h : Motion a c c' L δ) (s : Solution c e) (s' : Solution c' e')
    (hc : Encloses a c) (hc' : Encloses a c') (hw : |c'.w| ≤ 1602) :
    Controls (slope a L false) δ (|e'.t-e.t|+ε) := by
  have h₁ := mul_le_mul h.first (s.caps hc).t
    (mul_nonneg B_pos.le (abs_nonneg _)) ((mul_nonneg B_pos.le (abs_nonneg _)).trans h.first)
  have h₂ := mul_le_mul_of_nonneg_right hc'.w.gap_le_abs (abs_nonneg (e'.t-e.t))
  have h₃ := (s.caps hc).u
  have h₄ := (s'.caps hc').u
  have h₅ := hc'.w.gap_le_abs.trans (mul_le_mul_of_nonneg_left hw B_pos.le)
  have h₆ := delta2 s s'
  rw [slope2, Controls]
  simp only [Int.cast_add, Int.cast_one, Int.cast_mul]
  unfold Capped at h₃ h₄
  norm_num only [B, ε, Int.cast_ofNat] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem Motion.control3 (h : Motion a c c' L δ) (s : Solution c e) (s' : Solution c' e')
    (hc : Encloses a c) (hc' : Encloses a c') (hw : |c'.w| ≤ 1602) (hh : |c'.h| ≤ 190000) :
    Controls (slope a L true) δ (|e'.t-e.t|+ε) := by
  have hw₀ := mul_nonneg B_pos.le (abs_nonneg (c'.w-c.w))
  have hh₀ := mul_nonneg (sq_nonneg (B:ℝ)) (abs_nonneg (c'.h-c.h))
  have h₁ := mul_le_mul h.first (s.caps hc).t (mul_nonneg B_pos.le (abs_nonneg _))
    (hw₀.trans h.first)
  have h₂ := mul_le_mul hc'.h.abs_le_size h₁ (mul_nonneg hw₀
    (mul_nonneg B_pos.le (abs_nonneg _)))
    ((mul_nonneg B_pos.le (abs_nonneg _)).trans hc'.h.abs_le_size)
  have h₃ := mul_le_mul h.second (s.caps hc).u (mul_nonneg B_pos.le (abs_nonneg _))
    (hh₀.trans h.second)
  have h₄ := mul_le_mul_of_nonneg_right hc'.divisor3_le (abs_nonneg (e'.t-e.t))
  have h₅ := (s.caps hc).v
  have h₆ := (s'.caps hc').v
  have hh' : |c'.w*c'.h-1| ≤ 1602*190000+1 :=
    (abs_sub _ _).trans (by rw [abs_mul,abs_one]
                            exact add_le_add_left (mul_le_mul hw hh (abs_nonneg _) (by norm_num)) _)
  have h₇ := hc'.divisor3_le.trans (mul_le_mul_of_nonneg_left hh' (sq_nonneg _))
  have h₈ := delta3 s s' hh
  rw [slope3,Controls]
  simp only [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_pow]
  unfold Capped at h₅ h₆
  norm_num only [B, ε, Int.cast_ofNat] at h₂ h₃ h₄ h₅ h₆ h₇ h₈ ⊢
  linarith only [h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem Motion.controls (h : Motion a c c' L δ) (s : Solution c e) (s' : Solution c' e')
    (hc : Encloses a c) (hc' : Encloses a c') (hw : |c'.w| ≤ 1602) (hh : |c'.h| ≤ 190000)
    (third : Bool) : Controls (slope a L third) δ (|e'.t-e.t|+ε) := by
  cases third
  · exact h.control2 s s' hc hc' hw
  · exact h.control3 s s' hc hc' hw hh

/-- Cross multiplication gives a positive denominator or keeps the input width. -/
theorem width_sound {p q : Slope} {l r : ℝ} {w : ℤ}
    (hp : Controls p δ l) (hq : Controls q δ r)
    (hc : ((B:ℝ)-1)*δ ≤ B*(l+r)) (hw : B*δ ≤ (w:ℝ)) :
    B*δ ≤ (width p q w : ℝ) := by
  unfold width
  dsimp only
  split
  · next h =>
    obtain ⟨ha,hb,hd⟩ := h
    have ha' : (0:ℝ) < p.d := by exact_mod_cast ha
    have hb' : (0:ℝ) < q.d := by exact_mod_cast hb
    apply le_trans _ (le_up_div _ _ hd)
    rw [le_div_iff₀ (by exact_mod_cast hd)]
    push_cast
    unfold Controls at hp hq
    have h₁ := mul_le_mul_of_nonneg_left hp (mul_pos B_pos hb').le
    have h₂ := mul_le_mul_of_nonneg_left hq (mul_pos B_pos ha').le
    have h₃ := mul_le_mul_of_nonneg_left hc (mul_pos (mul_pos B_pos ha') hb').le
    linarith only [h₁,h₂,h₃]
  exact hw

end StandardMapModerateThreshold.Cert
