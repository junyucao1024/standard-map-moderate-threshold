module

public import StandardMapModerateThreshold.Certificate.Taylor

/-!
# The signed endpoint tests

The residual polynomial is affine separately in the third coefficient
and the first field entry. Interpolate in this order after testing the
first two coefficients by a product of integer intervals. A cut which
does not pass its tests is ignored.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Cert

theorem affine_lower {l u x z : ℝ} {f : ℝ → ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (h : ∃ p q, ∀ t, f t = p*t+q) (a : z ≤ f l) (b : z ≤ f u) : z ≤ f x := by
  obtain ⟨p,q,hf⟩ := h
  rw [hf] at a b ⊢
  rcases le_total 0 p with hp|hp
  · linarith [mul_le_mul_of_nonneg_left hl hp]
  linarith [mul_le_mul_of_nonpos_left hu hp]

namespace Rule

def alpha (g : Rule) (j r : ℝ) : ℝ :=
  match g.deg with
  | .c => 1
  | .d => r
  | .e => j*r-(B:ℝ)^2

def gamma (g : Rule) (j : ℝ) : ℝ :=
  match g.deg with
  | .c => 0
  | .d => 1
  | .e => j

def value (g : Rule) (j w h r s : ℝ) : ℝ :=
  sgn g.positive * ((g.alpha j r * h - g.gamma j * B^2)*(w*s-B^2) - g.alpha j r * B^2*s)

theorem coeffs_cast (g : Rule) (j r : ℤ) :
    ((g.coeffs j r).1 : ℝ) = g.alpha j r ∧ ((g.coeffs j r).2 : ℝ) = g.gamma j := by
  rcases g with ⟨_|_|_,p⟩ <;> simp [coeffs,alpha,gamma]

theorem affine_s (g : Rule) (j w h r : ℝ) :
    ∃ p q, ∀ s, g.value j w h r s = p*s+q := by
  let t := g.alpha j r * h - g.gamma j * B^2
  exact ⟨sgn g.positive * (t*w - g.alpha j r * B^2), -sgn g.positive * t * B^2,
    fun s => by unfold t value; ring⟩

theorem affine_r (g : Rule) (j w h s : ℝ) :
    ∃ p q, ∀ r, g.value j w h r s = p*r+q := by
  let f := fun r => g.value j w h r s
  refine ⟨f 1 - f 0, f 0, ?_⟩
  intro r
  unfold f value alpha gamma
  cases g.deg <;> ring

private theorem one_side {g : Rule} {a : Arm} {w h : ℝ} (hw : Box a.W w) (hh : Box a.H h)
    (s r : ℤ)
    (test : g.deg.cap ≤ ((((a.H.scale (g.coeffs a.J r).1).diff
      (.pt ((g.coeffs a.J r).2*B^2))).prod ((a.W.scale s).diff (.pt (B^2)))).diff
      (.pt ((g.coeffs a.J r).1*B^2*s)) |>.scale (sgn g.positive)).lo) :
    (g.deg.cap:ℝ) ≤ g.value a.J w h r s := by
  have hp := (hh.scale (g.coeffs a.J r).1).diff (.pt ((g.coeffs a.J r).2*B^2))
  have hq := (hw.scale s).diff (.pt (B^2))
  have hr := (((hp.prod hq).diff (.pt ((g.coeffs a.J r).1*B^2*s))).scale (sgn g.positive)).1
  simp only [Int.cast_mul, Int.cast_pow, (coeffs_cast g a.J r).1, (coeffs_cast g a.J r).2] at hr
  rw [mul_comm (s:ℝ) w] at hr
  exact (Int.cast_le.mpr test).trans hr

theorem check_sound {g : Rule} {a : Arm} {s : ℤ} {w h r : ℝ} (hw : Box a.W w)
    (hh : Box a.H h) (hr : Box a.R r) (hc : g.check a s = true) :
    (g.deg.cap:ℝ) ≤ g.value a.J w h r s := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact affine_lower (f := fun x => g.value a.J w h x s) hr.1 hr.2 (g.affine_r _ _ _ _)
    (one_side hw hh _ _ hc.1) (one_side hw hh _ _ hc.2)

end Rule

/-- The strict tests at a single feasible field entry, in stored units. -/
structure Feasible (a : Arm) (s : ℝ) : Prop where
  lo : -1 ≤ s
  hi : s ≤ a.top
  witness : ∃ w h r : ℝ, Box a.W w ∧ Box a.H h ∧ Box a.R r ∧
    ∀ g : Rule, g.value a.J w h r s < g.deg.cap

namespace Feasible

variable {a : Arm} {s : ℝ}

theorem exclude (f : Feasible a s) {l u : ℤ} (hl : (l:ℝ) ≤ s) (hu : s ≤ (u:ℝ))
    {g : Rule} (h₁ : g.check a l = true) (h₂ : g.check a u = true) : False := by
  obtain ⟨w,h,r,hw,hh,hr,hv⟩ := f.witness
  exact (hv g).not_ge (affine_lower hl hu (g.affine_s _ _ _ _)
    (Rule.check_sound hw hh hr h₁) (Rule.check_sound hw hh hr h₂))

theorem discard (f : Feasible a s) (g : Rule) :
    (g.check a (-1) && g.check a a.top) = false := by
  by_contra! h
  simp only [Bool.not_eq_false, Bool.and_eq_true] at h
  exact f.exclude (by simpa only [Int.cast_neg, Int.cast_one] using f.lo) f.hi h.1 h.2

theorem lower (f : Feasible a s) (c : Cut) : (bound a true c:ℝ) ≤ s := by
  cases c with
  | keep => simpa [bound,Arm.seed] using f.lo
  | test g x =>
    simp only [bound, Arm.seed, ite_true, Bool.and_eq_true]
    split
    · next h =>
      by_contra! hs
      exact f.exclude (by simpa using f.lo) hs.le h.1 h.2
    · simpa using f.lo

theorem upper (f : Feasible a s) (c : Cut) : s ≤ (bound a false c:ℝ) := by
  cases c with
  | keep => exact f.hi
  | test g x =>
    simp only [bound, Arm.seed, Bool.false_eq_true, ite_false, Bool.and_eq_true]
    split
    · next h =>
      by_contra! hs
      exact f.exclude hs.le f.hi h.2 h.1
    · exact f.hi

theorem not_cross (f : Feasible a s) (l h : Cut) : ¬ bound a false h < bound a true l := by
  exact not_lt.mpr (by exact_mod_cast (f.lower l).trans (f.upper h))

theorem signed_lower (f : Feasible a s) (c : Cut) :
    (signed a true c:ℝ) ≤ sgn a.sign * s := by
  cases h : a.sign
  · simpa [signed,h,sgn] using f.upper c
  · simpa [signed,h,sgn] using f.lower c

theorem signed_upper (f : Feasible a s) (c : Cut) :
    sgn a.sign * s ≤ (signed a false c:ℝ) := by
  cases h : a.sign
  · simpa [signed,h,sgn] using f.lower c
  · simpa [signed,h,sgn] using f.upper c

theorem trim {x t : ℝ} {X : Iv} {b : Arm} (f : Feasible a s) (g : Feasible b t)
    (hx : Fits X x) (hc : |B*x - sgn a.sign*s - sgn b.sign*t| ≤ 1)
    (l u : Option (Cut × Cut)) : Fits (shrink X a b l u) x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  constructor
  · cases l with
    | none => exact hx.1
    | some p =>
      simp only [shrink,Int.cast_max,Int.cast_sub,Int.cast_one,Int.cast_add,max_le_iff]
      exact ⟨hx.1,by linarith only [hl,f.signed_lower p.1,g.signed_lower p.2]⟩
  · cases u with
    | none => exact hx.2
    | some p =>
      simp only [shrink,Int.cast_min,Int.cast_add,Int.cast_one,le_min_iff]
      exact ⟨hx.2,by linarith only [hu,f.signed_upper p.1,g.signed_upper p.2]⟩

end Feasible

end StandardMapModerateThreshold.Cert
