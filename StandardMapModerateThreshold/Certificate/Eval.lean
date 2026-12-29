module

public import Mathlib.Algebra.Order.Ring.Int

/-!
# Integer evaluator for the rectangle certificates

Intervals use signed integers in units of 1/10000. The evaluator does
no search. Invalid cuts fall back to the original endpoint, and a failed
width test pays the entire remaining rectangle. The statements about
the real regions are proved separately from evaluation.
-/

@[expose] public section

namespace StandardMapModerateThreshold.Cert

def B : ℤ := 10000

def up (n d : ℤ) : ℤ := -((-n) / d)

def sgn (a : Bool) : ℤ := if a then 1 else -1

structure Iv where
  lo : ℤ
  hi : ℤ
  deriving Repr

namespace Iv

def pt (a : ℤ) : Iv := ⟨a, a⟩
def inter (i j : Iv) : Iv := ⟨max i.lo j.lo, min i.hi j.hi⟩
def plus (i j : Iv) : Iv := ⟨i.lo + j.lo, i.hi + j.hi⟩
def diff (i j : Iv) : Iv := ⟨i.lo - j.hi, i.hi - j.lo⟩
def wide (i : Iv) (r : ℤ) : Iv := ⟨i.lo - r, i.hi + r⟩
def scale (i : Iv) (s : ℤ) : Iv := ⟨min (s*i.lo) (s*i.hi), max (s*i.lo) (s*i.hi)⟩
def prod (i j : Iv) : Iv :=
  let p := i.scale j.lo
  let q := i.scale j.hi
  ⟨min p.lo q.lo, max p.hi q.hi⟩
def pos (i : Iv) : Iv := ⟨max i.lo 0, max i.hi 0⟩
def size (i : Iv) : ℤ := max i.hi (-i.lo)
def near (i : Iv) : ℤ := max 0 i.lo - max 0 (-i.hi)
def gap (i : Iv) : ℤ := |i.near|
def len (i : Iv) : ℤ := max 0 (i.hi - i.lo)
def sq (i : Iv) : Iv := ⟨i.near^2 / (2*B), up (i.size^2) (2*B)⟩
def empty (i : Iv) : Bool := decide (i.hi < i.lo)

end Iv

/-- Same-sign odd, opposite-sign odd, and the even sectors. On an even
sector the arguments are sign of the recurrence, sign of the smaller
first coordinate, and use of the wider Taylor enclosures. -/
inductive Mode where
  | same
  | opposite (positive : Bool)
  | even (sign smaller wide : Bool)
  deriving Repr

namespace Mode

def den : Mode → ℤ
  | .even _ _ true => 13500000
  | _ => 14415000

def err (m : Mode) (i : Iv) := up ((i.size + 2*B)^4) (4*m.den*B^3)
def smallErr (m : Mode) (i : Iv) := up ((i.size + 2*B)^3) (m.den*B^2)
def G (m : Mode) (i : Iv) : Iv := ⟨i.sq.lo - m.err i, i.sq.hi⟩
def V (m : Mode) (i : Iv) : Iv := i.wide (m.smallErr i)
/-- Only the positive odd sector has a moving left neighbor at fixed ordinate. -/
def leftRate (m : Mode) (x : Iv) : ℤ :=
  match m with
  | .same => (m.V x).size
  | _ => 0

def aux (m : Mode) (a b c : Iv) (t s : ℤ) : Iv :=
  let f := fun v : Iv => (v.plus (.pt (s*B))).sq
  (a.plus (((f b).diff (f c)).scale t)).wide (m.err b + m.err c)

end Mode

structure Pair where
  Y : Iv
  Z : Iv
  left : Iv
  right : Iv
  i : Bool
  j : Bool
  deriving Repr

def splitSum (Y I : Iv) (i j : Bool) : Pair :=
  let y := Y.inter ⟨1, up I.hi 2⟩
  let z := (I.diff y).inter ⟨max y.lo (I.lo/2),600*B⟩
  ⟨y, z, y.scale (sgn i), z.scale (sgn j), i, j⟩

def pair (m : Mode) (D X Y : Iv) : Pair :=
  let d := D.diff (m.G X)
  match m with
  | .same => ⟨Y, Y, Y.plus d.pos, Y.plus ((m.G X).diff D).pos, true, true⟩
  | .opposite a => splitSum Y (d.scale (sgn a)) a (!a)
  | .even b true _ => splitSum Y (d.scale (-sgn b)) true true
  | .even b false w =>
    let z := Y.plus (d.scale (-sgn b))
    let z' := if w then z.inter ⟨1,600*B⟩ else z
    ⟨Y, z', Y.scale (-1), z', false, true⟩

structure Arm where
  sign : Bool
  W : Iv
  H : Iv
  R : Iv
  J : ℤ
  deriving Repr

def arm (m : Mode) (D X v other : Iv) (i left : Bool) : Arm :=
  let f := fun a : Iv => (m.G a).diff D
  let (h,r,l) := match m with
    | .even b _ _ =>
      let t := sgn b
      let step := fun a c u : Iv =>
        (((f c).scale t).diff u).inter (m.aux a c u t t)
      let h := step other v X
      let r := step X h v
      (h, r, step v r h)
    | _ =>
      let t := sgn left
      let h := (X.plus ((f v).scale t)).inter (m.aux other v X t (-t))
      let r := (v.diff ((f h).scale t)).inter (m.aux X v h t t)
      let l := (h.plus ((f r).scale t)).inter (m.aux v r h t (-t))
      (h,r,l)
  let field := fun a : Iv => (m.V a).scale (sgn i)
  ⟨i, field v, field h, field r, if r.size < 100*B then (field l).near else 0⟩

def Pair.lhs (p : Pair) (m : Mode) (D X : Iv) := arm m D X p.left p.right p.i true
def Pair.rhs (p : Pair) (m : Mode) (D X : Iv) := arm m D X p.right p.left p.j false

inductive Degree where
  | c | d | e
  deriving Repr

def Degree.cap : Degree → ℤ
  | .c => (B+1)*B^2
  | .d => (B+1)*B^3
  | .e => (B+10)*B^4

structure Rule where
  deg : Degree
  positive : Bool
  deriving Repr

def Rule.coeffs (g : Rule) (j r : ℤ) : ℤ × ℤ :=
  match g.deg with
  | .c => (1,0)
  | .d => (r,1)
  | .e => (j*r-B^2,j)

/-- Check both endpoints in the third coefficient. The other two
coefficients occur in distinct factors at each endpoint. -/
def Rule.check (g : Rule) (a : Arm) (s : ℤ) : Bool :=
  let q := (a.W.scale s).diff (.pt (B^2))
  let side := fun r =>
    let (u,v) := g.coeffs a.J r
    let p := (a.H.scale u).diff (.pt (v*B^2))
    let z := ((p.prod q).diff (.pt (u*B^2*s))).scale (sgn g.positive)
    decide (g.deg.cap ≤ z.lo)
  side a.R.lo && side a.R.hi

def Arm.top (a : Arm) : ℤ := min B (up (B*(2*B+1)) (max 1 a.W.lo))
def Arm.seed (a : Arm) (lower : Bool) : ℤ := if lower then -1 else a.top

inductive Cut
  | keep
  | test (g : Rule) (v : ℤ)
  deriving Repr

def bound (a : Arm) (lower : Bool) (c : Cut) : ℤ :=
  let u := a.seed lower
  match c with
  | .keep => u
  | .test g x => if g.check a u && g.check a x then x else u

def signed (a : Arm) (lower : Bool) (c : Cut) : ℤ :=
  sgn a.sign * bound a (lower == a.sign) c

def shrink (X : Iv) (a b : Arm) (lo hi : Option (Cut × Cut)) : Iv :=
  let l := match lo with
    | none => X.lo
    | some (u,v) => max X.lo (signed a true u + signed b true v - 1)
  let h := match hi with
    | none => X.hi
    | some (u,v) => min X.hi (signed a false u + signed b false v + 1)
  ⟨l,h⟩

/-- The numerator of the intercept and slope and the common scale.
These represent the pair `(alpha/d, beta/(B*d))`. -/
structure Slope where
  alpha : ℤ
  beta : ℤ
  d : ℤ
  deriving Repr

def cap (q d : ℤ) := if 0 < d then min B (up (B*q) d) else B

def slope (a : Arm) (L : ℤ) (third : Bool) : Slope :=
  let p₀ := cap (2*B+1) a.W.gap
  let u₀ := cap (B+1+p₀) a.H.gap
  let g₀ := cap (B+1+u₀) a.R.gap
  let f := cap (B+1+g₀) |a.J|
  let g := cap (f+1+u₀) a.R.gap
  let u := cap (g+1+p₀) a.H.gap
  let p := cap (B+1+u) a.W.gap
  if third then
    ⟨(g+1)*B, (B^2+L*a.W.size)*u+L*a.H.size*p, ((a.W.prod a.H).diff (.pt (B^2))).gap⟩
  else ⟨u+1, L*p, a.W.gap⟩

def width (a b : Slope) (fallback : ℤ) : ℤ :=
  let d := (B-1)*a.d*b.d - a.beta*b.d - b.beta*a.d
  if a.d > 0 ∧ b.d > 0 ∧ d > 0 then up (2*B^2*(a.alpha*b.d + b.alpha*a.d)) d
  else fallback

inductive Plan
  | stop
  | trim (lower upper : Option (Cut × Cut)) (next : Plan)
  | discard (left : Bool) (g : Rule)
  | cross (left : Bool) (l h : Cut)
  | secant (l r : Bool)
  deriving Repr

def pay (w h : ℤ) : ℕ := (up (max 0 w * max 0 h) B).toNat

def price (m : Mode) (D : Iv) (plan : Plan) (X Y : Iv) : ℕ :=
  match plan with
  | .stop => pay X.len Y.len
  | .trim l h next =>
    let p := pair m D X Y
    if p.Y.empty || p.Z.empty then 0
    else price m D next (shrink X (p.lhs m D X) (p.rhs m D X) l h) p.Y
  | .discard left g =>
    let p := pair m D X Y
    let a := if left then p.lhs m D X else p.rhs m D X
    if g.check a (-1) && g.check a a.top then 0 else pay X.len Y.len
  | .cross left l h =>
    let p := pair m D X Y
    let a := if left then p.lhs m D X else p.rhs m D X
    if bound a false h < bound a true l then 0 else pay X.len Y.len
  | .secant l r =>
    let p := pair m D X Y
    let w := width (slope (p.lhs m D X) (m.leftRate X) l) (slope (p.rhs m D X) (m.V X).size r) X.len
    pay w p.Y.len

inductive Tree
  | leaf (plan : Plan)
  | x (atX : ℤ) (l r : Tree)
  | y (atY : ℤ) (l r : Tree)
  deriving Repr

def total (m : Mode) (D : Iv) (t : Tree) (X Y : Iv) : ℕ :=
  match t with
  | .leaf p => price m D p X Y
  | .x c l r => total m D l ⟨X.lo,c⟩ Y + total m D r ⟨c,X.hi⟩ Y
  | .y c l r => total m D l X ⟨Y.lo,c⟩ + total m D r X ⟨c,Y.hi⟩

end StandardMapModerateThreshold.Cert
