module

public import StandardMapModerateThreshold.Certificate.Path
public import StandardMapModerateThreshold.Certificate.Secant

/-!
# Feasible points in the local phase plane

The set is defined using real coordinates and genuine recurrence
inequalities, before any rounding. Only the projected center and
ordinate are shared by all the witnesses of membership at a point.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Cert

structure Model (m : Mode) (g v : ℝ → ℝ) : Prop extends Taylor m g v where
  lip : ∀ x y, |v x-v y| ≤ |x-y|
  phaseDiff : ∀ {i : Iv} {x y}, Fits i x → Fits i y →
    B*|g x-g y| ≤ (m.V i).size*|x-y|
  central : ∀ {x y}, |x| ≤ 2.0001 → |y| ≤ 2.0001 → ((B:ℝ)-1)*|x-y| ≤ B*|v x-v y|

/-- Path and field data for a point in a sector. -/
structure Sample (m : Mode) (g v : ℝ → ℝ) (d x y : ℝ) where
  l : Path
  r : Path
  e : Entries
  f : Entries
  small : |x| ≤ 2.0001
  geometry : Geometry m g d x y l.a r.a
  pathL : l.Follows m g d x true
  pathR : r.Follows m g d x false
  solutionL : Solution (l.coeff v m.leftSign) e
  solutionR : Solution (r.coeff v m.rightSign) f
  earlyL : |(l.coeff v m.leftSign).w| ≤ 1602 ∧ |(l.coeff v m.leftSign).h| ≤ 190000
  earlyR : |(r.coeff v m.rightSign).w| ≤ 1602 ∧ |(r.coeff v m.rightSign).h| ≤ 190000
  equation : |v x - sgn m.leftSign*e.t - sgn m.rightSign*f.t| ≤ ε
  center : |B*x - sgn m.leftSign*(B*e.t) - sgn m.rightSign*(B*f.t)| ≤ 1

def region (m : Mode) (g v : ℝ → ℝ) (d : ℝ) : Set (ℝ × ℝ) :=
  {q | Nonempty (Sample m g v d q.1 q.2)}

variable {m : Mode} {g v : ℝ → ℝ} {d x y z : ℝ} {D X Y : Iv}

theorem arm_sign (m : Mode) (D X A C : Iv) (i left : Bool) :
    (arm m D X A C i left).sign = i := by cases m <;> rfl

namespace Sample

theorem holds (p : Sample m g v d x y) (t : Taylor m g v) (hd : Fits D d) (hx : Fits X x)
    (hy : Fits Y y) : (pair m D X Y).Holds m y p.l.a p.r.a :=
  p.geometry.holds t hd hx hy

theorem enclosesL (p : Sample m g v d x y) (t : Taylor m g v) (hd : Fits D d) (hx : Fits X x)
    (hy : Fits Y y) :
    Encloses ((pair m D X Y).lhs m D X) (p.l.coeff v m.leftSign) := by
  have h := p.holds t hd hx hy
  rw [Pair.lhs,h.i]
  exact p.l.enclosed t hd hx h.left h.right p.geometry.links.1 p.pathL _

theorem enclosesR (p : Sample m g v d x y) (t : Taylor m g v) (hd : Fits D d) (hx : Fits X x)
    (hy : Fits Y y) :
    Encloses ((pair m D X Y).rhs m D X) (p.r.coeff v m.rightSign) := by
  have h := p.holds t hd hx hy
  rw [Pair.rhs,h.j]
  exact p.r.enclosed t hd hx h.right h.left p.geometry.links.2 p.pathR _

theorem feasibleL (p : Sample m g v d x y) (t : Taylor m g v) (hd : Fits D d) (hx : Fits X x)
    (hy : Fits Y y) : Feasible ((pair m D X Y).lhs m D X) (B*p.e.t) := by
  exact p.solutionL.feasible (p.enclosesL t hd hx hy)

theorem feasibleR (p : Sample m g v d x y) (t : Taylor m g v) (hd : Fits D d) (hx : Fits X x)
    (hy : Fits Y y) : Feasible ((pair m D X Y).rhs m D X) (B*p.f.t) := by
  exact p.solutionR.feasible (p.enclosesR t hd hx hy)

theorem trim (p : Sample m g v d x y) (t : Taylor m g v) (hd : Fits D d) (hx : Fits X x)
    (hy : Fits Y y) (l u : Option (Cut × Cut)) :
    Fits (shrink X ((pair m D X Y).lhs m D X) ((pair m D X Y).rhs m D X) l u) x := by
  have h := p.holds t hd hx hy
  apply (p.feasibleL t hd hx hy).trim (p.feasibleR t hd hx hy) hx _ l u
  simpa only [Pair.lhs,Pair.rhs,arm_sign,h.i,h.j] using p.center

theorem center_bound (p : Sample m g v d x y) (q : Sample m g v d z y)
    (t : Model m g v) :
    ((B:ℝ)-1)*|z-x| ≤ B*((|q.e.t-p.e.t|+ε) + (|q.f.t-p.f.t|+ε)) := by
  apply (t.central q.small p.small).trans
  apply mul_le_mul_of_nonneg_left _ B_pos.le
  let a := (sgn m.leftSign:ℝ)
  let b := (sgn m.rightSign:ℝ)
  have he : v z-v x = (v z-a*q.e.t-b*q.f.t) - (v x-a*p.e.t-b*p.f.t) +
      a*(q.e.t-p.e.t) + b*(q.f.t-p.f.t) := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add_left (abs_add_le _ _) _)
  apply le_trans (add_le_add_left (add_le_add_left
    ((abs_sub _ _).trans (add_le_add q.equation p.equation)) _) _)
  simp only [a,b,abs_mul,abs_sgn,one_mul]
  linarith

end Sample

private theorem step_motion {p q : Path} {left : Bool}
    (hp : p.Follows m g d x left) (hq : q.Follows m g d z left) :
    |q.h-p.h| ≤ |g q.a-g p.a| + |z-x| := by
  cases m with
  | even t _ _ =>
    have he : q.h-p.h = sgn t*(g q.a-g p.a)-(z-x) := by rw [hq.1,hp.1]; ring
    rw [he]
    exact (abs_sub _ _).trans (by rw [abs_mul,abs_sgn,one_mul])
  | same | opposite =>
    have he : q.h-p.h = sgn left*(g q.a-g p.a)+(z-x) := by rw [hq.1,hp.1]; ring
    rw [he]
    exact (abs_add_le _ _).trans (by rw [abs_mul,abs_sgn,one_mul])

private theorem motion {p q : Path} {left : Bool} {A : Iv} {L : ℤ}
    (h : Model m g v) (hp : p.Follows m g d x left)
    (hq : q.Follows m g d z left) (ha : Fits A p.a) (hb : Fits A q.a)
    (hL : B*|q.a-p.a| ≤ L*|z-x|) (j : Bool) {u : Arm} (hu : u.W = (m.V A).scale (sgn j)) :
    Motion u (p.coeff v j) (q.coeff v j) L |z-x| := by
  constructor
  · simp only [Path.coeff,← mul_sub,abs_mul,abs_sgn,one_mul]
    exact (mul_le_mul_of_nonneg_left (h.lip _ _) B_pos.le).trans hL
  simp only [Path.coeff,← mul_sub,abs_mul,abs_sgn,one_mul]
  have h₁ := (h.lip q.h p.h).trans (step_motion hp hq)
  have h₂ := h.phaseDiff hb ha
  have h₃ := (h.field ha).abs_le_size
  have hn := (mul_nonneg B_pos.le (abs_nonneg _)).trans h₃
  have hsize : u.W.size = (m.V A).size := by
    rw [hu]
    have ho := (h.field ha).nonempty
    set J := m.V A
    simp [Iv.empty] at ho
    cases j <;> simp [Iv.size,Iv.scale,sgn,min_eq_left ho,max_eq_right ho,max_comm]
  rw [hsize]
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (B:ℝ)),
    mul_le_mul_of_nonneg_left h₂ B_pos.le,mul_le_mul_of_nonneg_left hL hn]

private theorem geometry_motion {a b c e : ℝ}
    (p : Geometry m g d x y a b) (q : Geometry m g d z y c e)
    (h : Model m g v) (hx : Fits X x) (hz : Fits X z) :
    B*|c-a| ≤ m.leftRate X*|z-x| ∧ B*|e-b| ≤ (m.V X).size*|z-x| := by
  have ht := h.phaseDiff hz hx
  cases m with
  | even t i w =>
    rw [q.even_eq.1,p.even_eq.1,sub_self,q.even_eq.2,p.even_eq.2,sub_sub_sub_cancel_right,
      ← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_sgn,one_mul]
    exact ⟨by simp [Mode.leftRate],ht⟩
  | opposite i =>
    have ha : c = a := by
      obtain ⟨_,_,_,he,_⟩ := p
      obtain ⟨_,_,_,hf,_⟩ := q
      exact hf.trans he.symm
    rw [q.odd_eq (.inr ⟨i,rfl⟩),p.odd_eq (.inr ⟨i,rfl⟩),ha,
      add_sub_add_left_eq_sub,sub_sub_sub_cancel_right]
    exact ⟨by simp [Mode.leftRate],ht⟩
  | same =>
    obtain ⟨rfl,rfl⟩ := p
    obtain ⟨rfl,rfl⟩ := q
    rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
    have hl := abs_max_sub_max_le_abs (d-g z) (d-g x) 0
    have hr := abs_max_sub_max_le_abs (g z-d) (g x-d) 0
    rw [sub_sub_sub_cancel_left,abs_sub_comm (g x)] at hl
    rw [sub_sub_sub_cancel_right] at hr
    exact ⟨(mul_le_mul_of_nonneg_left hl B_pos.le).trans ht,
      (mul_le_mul_of_nonneg_left hr B_pos.le).trans ht⟩

theorem Sample.diameter
    (p : Sample m g v d x y) (q : Sample m g v d z y)
    (h : Model m g v) (hd : Fits D d) (hx : Fits X x) (hz : Fits X z)
    (hy : Fits Y y) (l r : Bool) :
    let a := pair m D X Y
    B*|z-x| ≤ (width (slope (a.lhs m D X) (m.leftRate X) l)
      (slope (a.rhs m D X) (m.V X).size r) X.len : ℝ) := by
  have pl := p.holds h.toTaylor hd hx hy
  have ql := q.holds h.toTaylor hd hz hy
  obtain ⟨hl,hr⟩ := geometry_motion p.geometry q.geometry h hx hz
  have ml := motion h p.pathL q.pathL pl.left ql.left hl m.leftSign
    (u := (pair m D X Y).lhs m D X) (by rw [Pair.lhs,pl.i]; rfl)
  have mr := motion h p.pathR q.pathR pl.right ql.right hr m.rightSign
    (u := (pair m D X Y).rhs m D X) (by rw [Pair.rhs,pl.j]; rfl)
  exact width_sound
    (ml.controls p.solutionL q.solutionL (p.enclosesL h.toTaylor hd hx hy)
      (q.enclosesL h.toTaylor hd hz hy) q.earlyL.1 q.earlyL.2 l)
    (mr.controls p.solutionR q.solutionR (p.enclosesR h.toTaylor hd hx hy)
      (q.enclosesR h.toTaylor hd hz hy) q.earlyR.1 q.earlyR.2 r)
    (p.center_bound q h) (hz.le_of_len hx)

end StandardMapModerateThreshold.Cert
