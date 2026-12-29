module

public import StandardMapModerateThreshold.Swing.Cycles

/-!
# Nonnegative rational arithmetic for small numerical certificates
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Gauge

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {x y t : ℝ} {n : ℕ}

/-- We only evaluate positive denominators. Fractions are kept unreduced
so closed checks use kernel reduction on natural numbers. -/
structure Fr where
  num : ℕ
  den : ℕ
  hp : 0 < den := by decide

namespace Fr

def val (x : Fr) : ℝ := x.num / (x.den:ℝ)
def nat (n : ℕ) : Fr := ⟨n,1,by decide⟩
instance (n : ℕ) : OfNat Fr n := ⟨nat n⟩
instance : Add Fr := ⟨fun x y =>
  ⟨x.num*y.den+x.den*y.num,x.den*y.den,Nat.mul_pos x.hp y.hp⟩⟩
instance : Mul Fr := ⟨fun x y => ⟨x.num*y.num,x.den*y.den,Nat.mul_pos x.hp y.hp⟩⟩
instance : Sub Fr := ⟨fun x y =>
  ⟨x.num*y.den-x.den*y.num,x.den*y.den,Nat.mul_pos x.hp y.hp⟩⟩
def inv (x : Fr) : Fr := if h : 0 < x.num then ⟨x.den,x.num,h⟩ else 0
instance : Div Fr := ⟨fun x y => x * inv y⟩
instance : LE Fr := ⟨fun x y => x.num*y.den ≤ y.num*x.den⟩
instance : LT Fr := ⟨fun x y => x.num*y.den < y.num*x.den⟩
instance (x y : Fr) : Decidable (x ≤ y) := inferInstanceAs
  (Decidable (x.num*y.den ≤ y.num*x.den))
instance (x y : Fr) : Decidable (x < y) := inferInstanceAs
  (Decidable (x.num*y.den < y.num*x.den))

variable {X Y : Fr}

theorem denP (x : Fr) : (0:ℝ) < x.den := by exact_mod_cast x.hp
theorem nn (x : Fr) : 0 ≤ x.val := div_nonneg (Nat.cast_nonneg _) x.denP.le

@[simp] theorem val_nat (n : ℕ) : (nat n).val = n := by simp [val,nat]
@[simp] theorem val_zero : val 0 = 0 := (val_nat 0).trans Nat.cast_zero
@[simp] theorem val_one : val 1 = 1 := (val_nat 1).trans Nat.cast_one
@[simp] theorem val_mul (x y : Fr) : (x*y).val = x.val*y.val := by
  change (↑(x.num*y.num:ℕ):ℝ) / ↑(x.den*y.den:ℕ) = _
  rw [val,val,div_mul_div_comm,Nat.cast_mul,Nat.cast_mul]
@[simp] theorem val_add (x y : Fr) : (x+y).val = x.val+y.val := by
  change (↑(x.num*y.den+x.den*y.num:ℕ):ℝ) / ↑(x.den*y.den:ℕ) = _
  rw [val,val,div_add_div _ _ x.denP.ne' y.denP.ne']
  push_cast
  ring

@[simp] theorem val_inv (x : Fr) : (inv x).val = x.val⁻¹ := by
  unfold inv
  split
  · simp only [val,inv_div]
  next h => simp [show x.val = 0 by rw [val,show x.num=0 by omega];simp]
@[simp] theorem val_div (x y : Fr) : (x/y).val = x.val/y.val := by
  change (x*inv y).val = _
  rw [val_mul,val_inv,div_eq_mul_inv]

theorem le : X ≤ Y ↔ X.val ≤ Y.val := by
  rw [val,val,div_le_div_iff₀ X.denP Y.denP]
  change X.num*Y.den ≤ Y.num*X.den ↔ _
  norm_cast
theorem lt : X < Y ↔ X.val < Y.val := by
  rw [val,val,div_lt_div_iff₀ X.denP Y.denP]
  change X.num*Y.den < Y.num*X.den ↔ _
  norm_cast

theorem val_sub (h : Y ≤ X) : (X-Y).val = X.val-Y.val := by
  have hp : X.den*Y.num ≤ X.num*Y.den := (Nat.mul_comm ..).trans_le h
  change (↑(X.num*Y.den-X.den*Y.num:ℕ):ℝ) / ↑(X.den*Y.den:ℕ) = _
  rw [Nat.cast_sub hp,val,val,div_sub_div _ _ X.denP.ne' Y.denP.ne']
  push_cast
  ring

theorem pos (h : 0 < X) : 0 < X.val := by simpa using lt.mp h

end Fr

def unit (n : ℕ) : Fr := ⟨n,1000000,by decide⟩
theorem unit_val (n : ℕ) : (unit n).val = n / (1000000:ℝ) := by simp [Fr.val,unit]

def sqr (x : Fr) := x*x
@[simp] theorem val_sqr (x : Fr) : (sqr x).val = x.val^2 := by rw [sqr,Fr.val_mul,sq]

def atm (x : Fr) := if x ≤ unit 500000 then x else unit 500000
def drift (x : Fr) := unit 500000 * x * (1-x)
def bound (x : Fr) := drift (atm x)

def width (x p : Fr) : Bool :=
  let t := unit 1570700 * p
  decide (p ≤ 1) && (decide (x+t*sqr t/Fr.nat 6 ≤ t) ||
    decide (x + sqr (unit 1571000 * (1-p))/Fr.nat 2 ≤ 1))

theorem width_ok {x p : Fr} (h : width x p) : Ripple.Width x.val p.val := by
  simp only [width,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  have hu : p.val ≤ 1 := by simpa only [Fr.val_one] using Fr.le.mp h.1
  rcases h.2 with ht|ht
  · apply Ripple.Width.cube p.nn hu
    have he := Fr.le.mp ht
    norm_num [unit_val] at he
    linarith only [he]
  apply Ripple.Width.top p.nn hu
  have he := Fr.le.mp ht
  norm_num [unit_val,Fr.val_sub h.1] at he
  linarith only [he]

theorem drift_eq {p : Fr} (hp : p ≤ 1) :
    (drift p).val = 0.5*p.val*(1-p.val) := by
  norm_num [drift,Fr.val_sub hp,unit_val]

theorem bound_ok (p : Fr) (q : ℝ) (hq : q ∈ Icc 0 p.val) :
    0.5*q*(1-q) ≤ (bound p).val := by
  unfold bound atm
  split
  next h =>
    have hu := Fr.le.mp h
    norm_num [unit_val] at hu
    have hm := Fr.le.mpr (show p.val ≤ (1:Fr).val by rw [Fr.val_one]; linarith only [hu])
    rw [drift_eq hm]
    nlinarith only [hq.2,hu]
  rw [drift_eq (by decide)]
  norm_num [unit_val]
  nlinarith only [sq_nonneg (q-1/2)]

end StandardMapModerateThreshold.Gauge

/-!
## Bounds checked once for an entire row of layers
-/

namespace StandardMapModerateThreshold.Gauge

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z a b r L C B : ℝ}

open Beam Ripple Swing
open Oscillation (len)

variable {q : ℝ}
variable {u v : Arm k B}

structure Stage where
  time : Fr
  fast : Fr
  low : Fr
  high : Fr
  slow : Fr

namespace Stage

def variation (L : Stage) := 1/L.low + unit 47000 * sqr L.fast / sqr L.low * L.time / Fr.nat 2

def travel (L : Stage) := Fr.nat 4*L.high*L.time + Fr.nat 2

def edgeCost (L : Stage) (q : Fr) := q*L.time + bound q*L.variation

def nextCost (L : Stage) (C : Fr) :=
  L.travel/(Fr.nat 1550*C) + unit 47200 * sqr L.fast / (Fr.nat 1550 * sqr C) * L.time

structure Applies (L : Stage) (u v : Arm k B) (x a b : ℝ) : Prop where
  span : Span x a b
  time : b-a = L.time.val
  fast : u.ρ ≤ L.fast.val
  lp : 0 < L.low.val
  low : ∀ z ∈ Icc a b, L.low.val ≤ u.rate z
  high : ∀ z ∈ Icc a b, u.rate z ≤ L.high.val
  slow : ∀ z ∈ Icc a b, |v.flux z| ≤ L.slow.val

variable {G : Stage} {Q C' : Fr}

theorem edge_ok (h : G.Applies u v x a b) (hw : Width r Q.val) :
    len (edge u r) a b ≤ (G.edgeCost Q).val := by
  have hi := edge_mass h.span h.lp h.low hw (bound_ok Q)
  apply hi.trans
  rw [h.time]
  simp only [edgeCost,variation,Fr.val_add,Fr.val_mul,Fr.val_div,Fr.val_one,Fr.val_nat,val_sqr]
  norm_num [unit_val]
  have := G.time.nn
  have := (bound Q).nn
  have := u.posρ
  gcongr
  exact h.fast

theorem next_ok (h : G.Applies u v x a b) (hc : 0 < C'.val) :
    (4*(u.phase b-u.phase a)+2)/(K k*C'.val)+fee u C'.val*(b-a) ≤
      (G.nextCost C').val := by
  have hu := (h.span.curve u).upper (a:=G.high.val) fun z hz => h.high z (Ioo_subset_Icc_self hz)
  rw [h.time] at hu ⊢
  simp only [nextCost,travel,Fr.val_add,Fr.val_mul,Fr.val_div,Fr.val_nat,val_sqr]
  rw [fee]
  norm_num [unit_val]
  have := u.posρ
  have := G.fast.nn
  have := G.time.nn
  have := G.high.nn
  have := u.kp
  apply add_le_add
  · apply div_le_div₀ (by positivity) (by linarith only [hu]) (by positivity)
    exact mul_le_mul_of_nonneg_right u.hi hc.le
  gcongr
  · exact h.fast
  exact u.hi

theorem lower_ok (h : G.Applies u v x a b) (hr : 0.012 ≤ r) (hc : C ≤ (r-0.00131)*G.low.val)
    (z : ℝ) (hz : z ∈ Icc a b) (hh : r ≤ |u.wave z|) : C ≤ |u.flux z| :=
  hc.trans ((mul_le_mul (sub_le_sub_right hh _) (h.low z hz) h.lp.le
    (by linarith only [hr,hh])).trans (flux_lo (h.span.bound hz)))

end Stage

end StandardMapModerateThreshold.Gauge

/-!
## Kernel-checked lists of cutoffs and arc widths
-/

namespace StandardMapModerateThreshold.Gauge

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z a b r R B : ℝ}

open Beam Ripple Swing

variable {p E : ℝ}
variable {u v : Arm k B}

inductive Chain where
  | stop
  | step (radius cap width span : ℕ) (rest : Chain)

namespace Chain

def start : Chain → Fr
  | .stop => 1
  | .step r _ _ _ _ => unit r

def term (G : Stage) (p c y z : Fr) :=
  (p-y)*G.edgeCost z + drift y * G.nextCost c

def check (G : Stage) (p r c y z R : Fr) : Bool :=
  decide (unit 12000 ≤ r) && decide (r ≤ R) && decide (0 < c) &&
    decide (c ≤ (r-unit 1310)*G.low) && decide (y ≤ p) && decide (y ≤ unit 500000) &&
    width (unit 1520000*sqr (G.slow/c)+unit 2300) y && width r z

def valid (G : Stage) : Fr → Chain → Bool
  | _, .stop => true
  | p, .step r c y z tail => check G p (unit r) (unit c) (unit y) (unit z) tail.start &&
    valid G (unit y) tail

def total (G : Stage) : Fr → Chain → Fr
  | p, .stop => p*G.time
  | p, .step _ c y z tail => term G p (unit c) (unit y) (unit z) + total G (unit y) tail

variable {G : Stage} {α β γ η ξ ζ : Fr}

theorem start_bound {l : Chain} (h : valid G α l) : 0.012 ≤ l.start.val := by
  cases l with
  | stop => norm_num [start]
  | step r c y z tail =>
    simp only [valid,check,Bool.and_eq_true,decide_eq_true_eq] at h
    have hi := Fr.le.mp h.1.1.1.1.1.1.1.1
    norm_num [unit_val] at hi
    norm_num [start,unit_val]
    exact hi

theorem step_ok (ha : G.Applies u v x a b) (hh : check G α β γ η ξ ζ)
    (he : tab u v ζ.val η.val a b ≤ E) :
    tab u v β.val α.val a b ≤ (term G α γ η ξ).val + E := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩ := hh
  have hr : 0.012 ≤ β.val := by
    have hh := Fr.le.mp h₁
    norm_num [unit_val] at hh ⊢
    exact hh
  have hl : unit 1310 ≤ β := Fr.le.mpr (by norm_num [unit_val]; linarith only [hr])
  have hv : γ.val ≤ (β.val-0.00131)*G.low.val := by
    have ht := Fr.le.mp h₄
    rw [Fr.val_mul,Fr.val_sub hl] at ht
    norm_num [unit_val] at ht ⊢
    exact ht
  have hs : η.val ≤ 0.5 := by
    have hh := Fr.le.mp h₆; norm_num [unit_val] at hh ⊢; exact hh
  have ht : Width (1.52*(G.slow.val/γ.val)^2 + 0.0023) η.val := by
    have hh := width_ok h₇
    norm_num [unit_val] at hh ⊢
    exact hh
  have hu : η ≤ 1 := Fr.le.mpr (by rw [Fr.val_one]; linarith only [hs])
  apply (tab_step ha.span hr (Fr.le.mp h₂) (Fr.le.mp h₅) hs (Fr.pos h₃)
    (Stage.lower_ok ha hr hv) ha.slow ht (Stage.edge_ok ha (width_ok h₈)) he).trans
  have hi := (drift η).nn
  rw [term,Fr.val_add,Fr.val_mul,Fr.val_sub h₅,Fr.val_mul,drift_eq hu]
  rw [drift_eq hu] at hi
  exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (Stage.next_ok ha (Fr.pos h₃)) hi) _) _

theorem total_sound (ha : G.Applies u v x a b) (α : Fr) (l : Chain) (hh : valid G α l) :
    tab u v l.start.val α.val a b ≤ (total G α l).val := by
  induction l generalizing α with
  | stop =>
    rw [total,start,Fr.val_mul,Fr.val_one,← ha.time]
    exact tab_top _ _ ha.span.ab α.nn le_rfl
  | step r c y z tail ih =>
    rw [valid,Bool.and_eq_true] at hh
    rw [total,start,Fr.val_add]
    exact step_ok ha hh.1 (ih _ hh.2)

theorem paid_of_total (ha : G.Applies u v x a b) (l : Chain) (hh : valid G (unit 499450) l) :
    ∃ r, 0.012 ≤ r ∧ price u v r a b ≤ (total G (unit 499450) l).val := by
  refine ⟨l.start.val,start_bound hh,?_⟩
  have ht := total_sound ha _ l hh
  rw [show (unit 499450).val = 0.49945 by norm_num [unit_val]] at ht
  exact ht

end Chain

end StandardMapModerateThreshold.Gauge

/-!
## Velocity rectangles and the four fast-phase intervals
-/

namespace StandardMapModerateThreshold.Gauge

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b r s D B : ℝ}

open Beam Ripple Swing

variable {d p : ℝ}
variable {u v : Arm k B}

structure Box where
  l : Fr
  h : Fr
  r : Fr
  t : Fr

namespace Box

def high (A : Box) (s : Fr) := A.h+(unit 45300+unit 3400*A.h)*s
def low (A : Box) (s : Fr) := A.l-(unit 36420+unit 3330*A.l)*s
def upper (A : Box) (s : Fr) := 1+unit 48700*A.t*s
def lower (A : Box) := 1-unit 48700*A.t*unit 18020000

def stage (A : Box) (s d : Fr) : Stage :=
  ⟨d,A.h,A.low s,A.high s,unit 1001310*(A.upper s*A.t)⟩

structure Fits (A : Box) (u v : Arm k B) : Prop where
  ll : 1 ≤ A.l.val
  left : A.l.val ≤ u.ρ
  right : u.ρ ≤ A.h.val
  floor : A.r.val ≤ v.ρ
  ceil : v.ρ ≤ A.t.val

variable {A : Box}

theorem high_eq (A : Box) (s : Fr) : (A.high s).val =
    A.h.val+(0.0453+0.0034*A.h.val)*s.val := by norm_num [high,unit_val]

theorem upper_eq (A : Box) (s : Fr) :
    (A.upper s).val = 1+0.0487*A.t.val*s.val := by norm_num [upper,unit_val]

theorem low_rate (hu : A.Fits u v) (he : |z| ≤ s) (hs : s ≤ 18.02) :
    A.l.val - (0.03642+0.00333*A.l.val)*s ≤ u.rate z :=
  min_rate u (he.trans hs) he hu.ll hu.left hs

theorem low_ok (hu : A.Fits u v) {S : Fr} (hs : S.val ≤ 18.02) :
    0 < (A.low S).val ∧ (A.low S).val = A.l.val-(0.03642+0.00333*A.l.val)*S.val := by
  have hx : (0.03642+0.00333*A.l.val)*S.val < A.l.val := by
    linarith only [hu.ll,hs,mul_le_mul_of_nonneg_left hs A.l.nn]
  have ht : (unit 36420+unit 3330*A.l)*S ≤ A.l := by
    apply Fr.le.mpr; norm_num [unit_val] at hx ⊢; exact hx.le
  rw [low,Fr.val_sub ht]
  norm_num [unit_val] at hx ⊢
  exact hx

theorem stage_ok (hu : A.Fits u v) (J : Span x a b) {S D : Fr}
    (hh : ∀ z ∈ Icc a b, |z| ≤ S.val) (hs : S.val ≤ 18.02)
    (hl : b-a = D.val) : (A.stage S D).Applies u v x a b := by
  obtain ⟨hp,he⟩ := low_ok hu hs
  refine ⟨J,hl,hu.right,hp,?_,?_,?_⟩
  · intro z hz
    exact he.trans_le (low_rate hu (hh _ hz) hs)
  · intro z hz
    exact (cap_rate u (J.bound hz) (hh _ hz) hu.right).trans_eq (high_eq _ _).symm
  intro z hz
  apply (flux_max v (J.bound hz) (hh _ hz) hu.ceil).trans_eq
  simp only [stage,Fr.val_mul,upper_eq]
  norm_num [unit_val]

def covered (A : Box) (S D : Fr) (p : Chain) : Bool :=
  p.valid (A.stage S D) (unit 499450)

def price (A : Box) (S D : Fr) (p : Chain) := p.total (A.stage S D) (unit 499450)

theorem price_ok (hu : A.Fits u v) (J : Span x a b) {S D : Fr}
    (hh : ∀ z ∈ Icc a b, |z| ≤ S.val) (hs : S.val ≤ 18.02) (hl : b-a = D.val)
    {p : Chain} (hv : A.covered S D p) :
    ∃ r, 0.012 ≤ r ∧ Swing.price u v r a b ≤ (A.price S D p).val :=
  Chain.paid_of_total (stage_ok hu J hh hs hl) p hv

end Box

end StandardMapModerateThreshold.Gauge

/-!
## Using the end of the window closest to the origin first
-/

namespace StandardMapModerateThreshold.Gauge

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z a b r s B : ℝ}

open Beam Ripple Swing

variable {p q E H : ℝ}
variable {u v : Arm k B}

structure Quads where
  first : Chain
  second : Chain
  third : Chain
  fourth : Chain

namespace Quads

def check (A : Box) (p : Quads) : Bool :=
  A.covered (unit 9020000) (Fr.nat 9) p.first &&
  A.covered (unit 12020000) (Fr.nat 3) p.second &&
  A.covered (unit 15020000) (Fr.nat 3) p.third &&
  A.covered (unit 18020000) (Fr.nat 3) p.fourth

def total (A : Box) (p : Quads) :=
  A.price (unit 9020000) (Fr.nat 9) p.first +
  A.price (unit 12020000) (Fr.nat 3) p.second +
  A.price (unit 15020000) (Fr.nat 3) p.third +
  A.price (unit 18020000) (Fr.nat 3) p.fourth

def start (x s : ℝ) := if 0 ≤ x then x-9 else x+9-s
def stop (x s : ℝ) := if 0 ≤ x then x-9+s else x+9

variable {A : Box} {F : ℝ → ℝ → ℝ}

theorem add_block (hx : Centered x) (hF : Tiles F (x-9) (x+9)) {T U : Fr}
    (hs : 9 ≤ s) (hh : s ≤ 18) (hu : U.val ≤ s)
    (he : s+0.02 ≤ T.val)
    (piece : ∀ a b, Span x a b → (∀ z ∈ Icc a b, |z| ≤ T.val) →
      b-a = U.val → F a b ≤ E) :
    F (start x s) (stop x s) ≤ F (start x (s-U.val)) (stop x (s-U.val)) + E := by
  have hc := abs_le.mp (show |x| ≤ 9.02 from hx)
  have hd := U.nn
  have hJ : Span x (x-9) (x+9) := ⟨hx,by linarith,(patch_endpoints x).1,(patch_endpoints x).2⟩
  unfold start stop
  split
  next h =>
    have h₁ : x-9 ≤ x-9+(s-U.val) := by linarith only [hu]
    have h₂ : x-9+(s-U.val) ≤ x-9+s := by linarith only [hd]
    have h₃ : x-9+s ≤ x+9 := by linarith only [hh]
    rw [hF le_rfl h₁ h₂ h₃]
    apply add_le_add_right
    apply piece _ _ (hJ.sub h₁ h₂ h₃) _ (by ring)
    intro z hz
    exact abs_le.mpr ⟨by linarith only [hz.1,h₁,h,he,hs],by linarith only [hz.2,he,hc.2]⟩
  next h =>
    have h₁ : x-9 ≤ x+9-s := by linarith only [hh]
    have h₂ : x+9-s ≤ x+9-(s-U.val) := by linarith only [hd]
    have h₃ : x+9-(s-U.val) ≤ x+9 := by linarith only [hu]
    rw [hF h₁ h₂ h₃ le_rfl,add_comm]
    apply add_le_add_right
    apply piece _ _ (hJ.sub h₁ h₂ h₃) _ (by ring)
    intro z hz
    exact abs_le.mpr ⟨by linarith only [hz.1,he,hc.1],by linarith only [hz.2,h₃,h,hs,he]⟩

theorem total_sound (hx : Centered x) (hF : Tiles F (x-9) (x+9))
    {p : Quads} (ha : A.Fits u v) (hp : p.check A)
    (cost : ∀ a b, Span x a b → ∀ H, (∃ r, 0.012 ≤ r ∧ Swing.price u v r a b ≤ H) → F a b ≤ H+E) :
    F (x-9) (x+9) ≤ (p.total A).val + 4*E := by
  have step {s : ℝ} {T U : Fr} {q : Chain}
      (hv : A.covered T U q) (hs : 9 ≤ s) (hh : s ≤ 18)
      (hu : U.val ≤ s) (he : s+0.02 = T.val) :
      F (start x s) (stop x s) ≤ F (start x (s-U.val)) (stop x (s-U.val)) +
        ((A.price T U q).val+E) := add_block hx hF hs hh hu he.le (fun a b J hz hd =>
          cost _ _ J _ (Box.price_ok ha J hz (by linarith only [he,hh]) hd hv))
  simp only [check,Bool.and_eq_true] at hp
  have h₁ := step (s:=9) hp.1.1.1 le_rfl (by norm_num) (by norm_num) (by norm_num [unit_val])
  have h₂ := step (s:=12) hp.1.1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num [unit_val])
  have h₃ := step (s:=15) hp.1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num [unit_val])
  have h₄ := step (s:=18) hp.2 (by norm_num) le_rfl (by norm_num) (by norm_num [unit_val])
  have hh : F (start x 0) (stop x 0) = 0 := by
    rw [show stop x 0 = start x 0 by unfold start stop; split <;> ring]
    have hu : x-9 ≤ start x 0 := by unfold start; split <;> linarith
    have hv : start x 0 ≤ x+9 := by unfold start; split <;> linarith
    linarith only [hF hu le_rfl le_rfl hv]
  have he : F (start x 18) (stop x 18) = F (x-9) (x+9) := by
    unfold start stop; split <;> congr 1 <;> ring
  norm_num only [Fr.val_nat,Nat.cast_ofNat,show (9:ℝ)-9=0 by norm_num,
    show (12:ℝ)-3=9 by norm_num,show (15:ℝ)-3=12 by norm_num,show (18:ℝ)-3=15 by norm_num] at h₁ h₂ h₃ h₄
  simp only [total,Fr.val_add]
  linarith only [h₁,h₂,h₃,h₄,hh,he]

end Quads

end StandardMapModerateThreshold.Gauge
