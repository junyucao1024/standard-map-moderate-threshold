module

public import StandardMapModerateThreshold.Certificate.Pair
public import StandardMapModerateThreshold.Certificate.Entries

/-!
# Four phase coordinates on each arm

The auxiliary enclosure uses the phase equation at the preceding
coordinate, hence it keeps the dependence on the other first coordinate.
All estimates concern the true orbit, with no independent rounding of
a detuning at successive steps.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Cert

structure Path where
  a : ℝ
  h : ℝ
  r : ℝ
  l : ℝ

def Path.coeff (p : Path) (v : ℝ → ℝ) (i : Bool) : Coeff :=
  ⟨sgn i * v p.a, sgn i * v p.h, sgn i * v p.r, sgn i * v p.l⟩

def Path.Follows (p : Path) (m : Mode) (g : ℝ → ℝ) (d x : ℝ) (left : Bool) : Prop :=
  match m with
  | .even b _ _ =>
    p.h = sgn b * (g p.a-d)-x ∧
    p.r = sgn b * (g p.h-d)-p.a ∧
    p.l = sgn b * (g p.r-d)-p.h
  | _ =>
    p.h = x+sgn left*(g p.a-d) ∧
    p.r = p.a-sgn left*(g p.h-d) ∧
    p.l = p.h+sgn left*(g p.r-d)

def Link (m : Mode) (g : ℝ → ℝ) (d x a b : ℝ) (left : Bool) : Prop :=
  match m with
  | .even t _ _ => a+b = sgn t*(g x-d)
  | _ => b = a + sgn left*(g x-d)

variable {m : Mode} {g v : ℝ → ℝ} {d x a b y z : ℝ} {D X A O H R J : Iv}

theorem Geometry.links (h : Geometry m g d x y a b) :
    Link m g d x a b true ∧ Link m g d x b a false := by
  have ho (hm : m = .same ∨ ∃ i, m = .opposite i) := h.odd_eq hm
  cases m with
  | even t i w =>
    obtain ⟨ha,hb⟩ := h.even_eq
    simp only [Link]
    constructor <;> linarith
  | same =>
    have he := ho (.inl rfl)
    simp only [Link,sgn]
    norm_num
    constructor <;> linarith
  | opposite i =>
    have he := ho (.inr ⟨i,rfl⟩)
    simp only [Link,sgn]
    norm_num
    constructor <;> linarith

private theorem even_step (t : Taylor m g v) (hd : Fits D d) (hx : Fits X x)
    (ha : Fits A a) (hb : Fits O b) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hl : a+b = s*(g x-d)) {u : ℝ} (hu : u = s*(g a-d)-x) :
    Fits ((((m.G A).diff D).scale s).diff X |>.inter (m.aux O A X s s)) u := by
  apply Fits.inter
  · rw [hu]
    exact (((t.phase ha).diff hd).scale s).diff hx
  have e : u = b + s*(g a-g x+s*(a-x)) := by
    rcases hs with rfl|rfl <;> push_cast at hl hu ⊢ <;> linarith
  rw [e]
  exact t.aux hb ha hx s s hs

private theorem odd_step (t : Taylor m g v) (hd : Fits D d) (hx : Fits X x)
    (ha : Fits A a) (hb : Fits O b) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hl : b = a+s*(g x-d)) {u : ℝ} (hu : u = x+s*(g a-d)) :
    Fits ((X.plus (((m.G A).diff D).scale s)).inter (m.aux O A X s (-s))) u := by
  apply Fits.inter
  · rw [hu]
    exact hx.plus (((t.phase ha).diff hd).scale s)
  have e : u = b + s*(g a-g x+((-s:ℤ):ℝ)*(a-x)) := by
    rcases hs with rfl|rfl <;> push_cast at hl hu ⊢ <;> linarith
  rw [e]
  exact t.aux hb ha hx s (-s) hs

private theorem odd_step_back (t : Taylor m g v) (hd : Fits D d) (hx : Fits X x)
    (ha : Fits A a) (hb : Fits O b) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hl : b = x+s*(g a-d)) {u : ℝ} (hu : u = a-s*(g b-d)) :
    Fits ((A.diff (((m.G O).diff D).scale s)).inter (m.aux X A O s s)) u := by
  apply Fits.inter
  · rw [hu]
    exact ha.diff (((t.phase hb).diff hd).scale s)
  have e : u = x+s*(g a-g b+s*(a-b)) := by
    rcases hs with rfl|rfl <;> push_cast at hl hu ⊢ <;> linarith
  rw [e]
  exact t.aux hx ha hb s s hs

private theorem finish (t : Taylor m g v) (ha : Fits A a) (hh : Fits H x)
    (hr : Fits R y) (hl : Fits J z) (i : Bool) :
    Encloses ⟨i, (m.V A).scale (sgn i), (m.V H).scale (sgn i), (m.V R).scale (sgn i),
      if R.size < 100*B then ((m.V J).scale (sgn i)).near else 0⟩
      ((Path.mk a x y z).coeff v i) := by
  refine ⟨(t.field ha).scale _, (t.field hh).scale _, (t.field hr).scale _, ?_⟩
  dsimp only [Path.coeff]
  split
  · exact Box.near_between ((t.field hl).scale (sgn i))
  rw [Int.cast_zero]
  rcases le_total 0 (B*(sgn i*v z)) with h|h
  · exact .inl ⟨le_rfl,h⟩
  exact .inr ⟨h,le_rfl⟩

theorem Path.enclosed (p : Path) (t : Taylor m g v) (hd : Fits D d) (hx : Fits X x)
    (ha : Fits A p.a) (hb : Fits O b) {left : Bool} (link : Link m g d x p.a b left)
    (f : p.Follows m g d x left) (i : Bool) :
    Encloses (arm m D X A O i left) (p.coeff v i) := by
  cases m with
  | even j k w =>
    obtain ⟨fh,fr,fl⟩ := f
    have ht := sgn_cases j
    have hh := even_step t hd hx ha hb ht link fh
    have hr := even_step t hd ha hh hx ht (by linarith only [fh]) fr
    have hl := even_step t hd hh hr ha ht (by linarith only [fr]) fl
    exact finish t ha hh hr hl i
  | same | opposite =>
    obtain ⟨fh,fr,fl⟩ := f
    have ht := sgn_cases left
    have hh := odd_step t hd hx ha hb ht link fh
    have hr := odd_step_back t hd hx ha hh ht fh fr
    have hl := odd_step t hd hh hr ha ht (by linarith only [fr]) fl
    exact finish t ha hh hr hl i

end StandardMapModerateThreshold.Cert
