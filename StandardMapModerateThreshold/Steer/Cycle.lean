module

public import StandardMapModerateThreshold.Steer.Inverse

/-!
# Overlap and uniqueness of the physical graphs
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (vals level slope)

variable {k t x : ℝ} {b : ℕ → ℝ} {n : ℕ}

open Motion (Plane B C)

variable {z v₁ : Plane}

open Filter
open scoped Topology
variable {u y : ℝ} {α : Type*} [TopologicalSpace α] {D : Set α} {Z : α → Plane} {S : α → ℝ}

def window (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) :=
  (fun a : ℝ => a-z.2) ⁻¹' reach k z t n

def atY (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (y : ℝ) :=
  z.1 + turn k z t n (y-z.2)

def point (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (y : ℝ) : Plane :=
  (atY k z t n y,y)

theorem window_convex (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) : Convex ℝ (window k z t n) := by
  have he : window k z t n = Set.Icc
      (z.2+along k z t n (-radius k z)) (z.2+along k z t n (radius k z)) := by
    ext x; simp only [window,reach,Set.mem_preimage,Set.mem_Icc,le_sub_iff_add_le,
      sub_le_iff_le_add,add_comm _ z.2]
  rw [he]; exact convex_Icc _ _

theorem atY_cont (hk : 0 ≤ k) (hz : Continuous Z) (hy : Continuous S)
    (hh : ∀ a ∈ D, Branch k (Z a) t n) (hr : ∀ a ∈ D, S a ∈ window k (Z a) t n) :
    ContinuousOn (fun a => atY k (Z a) t n (S a)) D :=
  hz.fst.continuousOn.add (turn_cont hk hz (hy.sub hz.snd) hh hr)

theorem Branch.point_eq (h : Branch k z t n) (hy : y ∈ window k z t n) :
    point k z t n y = moved k z t n (undo k z t n (y-z.2)) := by
  rw [point,moved,(h.inverse hy).2,add_sub_cancel]; rfl

theorem Branch.level_eq (h : Branch k z t n) (hy : y ∈ window k z t n) :
    level k t n (point k z t n y) = level k t n z := by
  rw [h.point_eq hy]; exact h.constant ((h.inverse hy).1.trans (radius_le _ _))

theorem Branch.B_ne (h : Branch k z t n) (hy : y ∈ window k z t n) :
    B (vals k (point k z t n y)) t n ≠ 0 := by
  rw [h.point_eq hy]; exact h.regular (h.inverse hy).1

theorem Branch.coincide (h : Branch k z t n) (h' : Branch k v₁ t n)
    (hy : y ∈ window k z t n) (hy' : y ∈ window k v₁ t n) (hw : |v₁.2-z.2| ≤ 0.019)
    (he : atY k z t n y = atY k v₁ t n y) :
    |v₁.1-z.1| ≤ 0.0179*|v₁.2-z.2| := by
  let D := window k z t n ∩ window k v₁ t n
  have hD : IsPreconnected D :=
    ((window_convex k z t n).inter (window_convex k v₁ t n)).isPreconnected
  have hc : level k t n v₁ = level k t n z := by
    rw [← h'.level_eq hy',← h.level_eq hy,point,point,he]
  have hh := regular_graphs_coincide (fun a : Plane => level k t n a.swap)
    (atY k z t n) (atY k v₁ t n) D hD
    (atY_cont h.kick continuous_const continuous_id (fun _ _ => h) (fun _ ha => ha.1))
    (atY_cont h.kick continuous_const continuous_id (fun _ _ => h') (fun _ ha => ha.2))
    (level k t n z) (fun a ha => h.level_eq ha.1)
    (fun a ha => (h'.level_eq ha.2).trans hc)
    (fun a ha => ⟨_,_,h.B_ne ha.1,Motion.level_swap_deriv k t n (a,atY k z t n a)⟩)
    y ⟨hy,hy'⟩ he
  have hb : v₁.2 ∈ D := ⟨(h.central hw).1,(h'.central (by simp; norm_num : |v₁.2-v₁.2| ≤ 0.019)).1⟩
  have ha := hh hb
  unfold atY at ha
  rw [sub_self,h'.reset,add_zero] at ha
  rw [← ha,add_sub_cancel_left]
  exact (h.central hw).2

theorem Branch.atY_deriv (h : Branch k z t n) (hy : y ∈ window k z t n) :
    HasDerivWithinAt (atY k z t n) (slope (vals k (point k z t n y)) t n)
      (window k z t n) y := by
  let J := fun a : Plane => level k t n a.swap
  let b := vals k (point k z t n y)
  let R := C b t n • ContinuousLinearMap.id ℝ ℝ
  have hd : HasStrictFDerivAt J
      (R.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) + B b t n • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (y,atY k z t n y) := by
    refine (Motion.level_swap_deriv k t n (y,atY k z t n y)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun _ => rfl
  have hc : ContinuousOn (atY k z t n) (window k z t n) :=
    atY_cont h.kick continuous_const continuous_id (fun _ _ => h) (fun _ he => he)
  have hl : ∀ᶠ a in 𝓝[window k z t n] y, J (a,atY k z t n a) = J (y,atY k z t n y) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (h.level_eq ha).trans (h.level_eq hy).symm
  have he := (hasFDerivWithinAt_of_regular_level J _ _ _ R _ hd (h.B_ne hy)
    (hc y hy) hl).hasDerivWithinAt
  change HasDerivWithinAt _ (-(B b t n)⁻¹ * (C b t n * 1)) _ _ at he
  change HasDerivWithinAt _ (-C b t n / B b t n) _ _
  rw [mul_one,neg_mul,mul_comm,← neg_mul,← div_eq_mul_inv] at he
  exact he

def dest (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (x : ℝ) : Plane :=
  (z.1+turn k z t n x,z.2+x)

theorem Branch.dest_eq (h : Branch k z t n) (hx : x ∈ reach k z t n) :
    dest k z t n x = moved k z t n (undo k z t n x) := by
  rw [dest,moved,(h.inverse hx).2]; rfl

theorem Branch.turn_deriv (h : Branch k z t n) (hx : x ∈ reach k z t n) :
    HasDerivWithinAt (turn k z t n) (slope (vals k (dest k z t n x)) t n)
      (reach k z t n) x := by
  have hm : Set.MapsTo (fun x => z.2+x) (reach k z t n) (window k z t n) := by
    intro u hu
    change z.2+u-z.2 ∈ reach k z t n
    rwa [add_sub_cancel_left]
  have hd := (h.atY_deriv (hm hx)).comp x
    ((hasDerivWithinAt_id x (reach k z t n)).const_add z.2) hm
  have he := hd.sub_const z.1
  simpa only [Function.comp_def,id,point,atY,add_sub_cancel_left,mul_one,dest] using he

end StandardMapModerateThreshold.Steer

/-!
## Exact cancellation of the zeroth cofactor
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (vals slope)

variable {k s t x : ℝ} {c b : ℕ → ℝ} {i n : ℕ}

open Motion (rem Plane B)

variable {z : Plane}

open Filter
open scoped Topology
variable {u y : ℝ} {α : Type*} [TopologicalSpace α] {D : Set α} {Z : α → Plane} {S : α → ℝ}

def ratio (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (s : ℝ) :=
  B (centerOnly (vals k z) (vals k (moved k z t n s))) t n / B (vals k z) t n

def speed (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (x : ℝ) :=
  B (centerOnly (vals k z) (vals k (dest k z t n x))) t n / B (vals k (dest k z t n x)) t n

def density (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) (x : ℝ) :=
  B (vals k z) t n / B (vals k (dest k z t n x)) t n

theorem restore (hb : B b t n ≠ 0) (hn : 0 < n) (c : ℕ → ℝ) :
    B (centerOnly c b) t n / B b t n = 1 - (b 0 - c 0)*slope b t n := by
  rw [Motion.B_change _ hb,sum_eq_single_of_mem 0 (mem_range.mpr hn)]
  · rw [center_zero,Motion.F_zero,Complex.one_re,mul_one,Motion.line_zero,← neg_sub,
      neg_mul,← sub_eq_add_neg]
  intro i _ hi
  rw [centerOnly,ite_eq_right hi,sub_self,zero_mul,zero_mul]

theorem Branch.dest_ne (h : Branch k z t n) (hx : x ∈ reach k z t n) :
    B (vals k (dest k z t n x)) t n ≠ 0 := by
  rw [h.dest_eq hx]; exact h.regular (h.inverse hx).1

theorem Branch.undo_eq (h : Branch k z t n) (hx : x ∈ reach k z t n) :
    undo k z t n x = x - rem k z.1 (turn k z t n x) := by
  have he := (h.inverse hx).2
  rw [along_eq] at he
  exact eq_sub_of_add_eq he

theorem rem_deriv (k x s : ℝ) :
    HasDerivAt (rem k x) (potential k (x+s) - potential k x) s := by
  have he := (((hasDerivAt_phi k (x+s)).comp s
    ((hasDerivAt_id s).const_add x)).sub_const (phi k x)).sub
    ((hasDerivAt_id s).const_mul (potential k x))
  simpa only [Function.comp_def,id,rem,mul_one] using! he

theorem Branch.undo_deriv (h : Branch k z t n) (hx : x ∈ reach k z t n) :
    HasDerivWithinAt (undo k z t n) (speed k z t n x) (reach k z t n) x := by
  rw [speed,restore (h.dest_ne hx) (by have := h.long; omega)]
  have hd := (rem_deriv k z.1 (turn k z t n x)).comp_hasDerivWithinAt x (h.turn_deriv hx)
  exact ((hasDerivWithinAt_id x (reach k z t n)).sub hd).congr
    (fun u hu => h.undo_eq hu) (h.undo_eq hx)

theorem Branch.ratio_pos (h : Branch k z t n) (hs : |s| ≤ radius k z) :
    0.75 ≤ ratio k z t n s :=
  (h.edited hs).fixed_head.base_pos (center_zero ..) h.toRetained

theorem Branch.density_pos (h : Branch k z t n) (hx : x ∈ reach k z t n) :
    0 < density k z t n x := by
  rw [density,h.dest_eq hx,← inv_div]
  exact inv_pos.mpr (lt_of_lt_of_le (by norm_num) ((h.edited (h.inverse hx).1).total_lower
    h.toRetained))

theorem Branch.cancel (h : Branch k z t n) (hx : x ∈ reach k z t n) :
    speed k z t n x = ratio k z t n (undo k z t n x) * density k z t n x := by
  rw [speed,ratio,density,h.dest_eq hx,div_mul_div_cancel₀ h.toRetained.ne]

theorem Branch.speed_pos (h : Branch k z t n) (hx : x ∈ reach k z t n) :
    0 < speed k z t n x := by
  rw [h.cancel hx]
  exact mul_pos (lt_of_lt_of_le (by norm_num) (h.ratio_pos (h.inverse hx).1)) (h.density_pos hx)

end StandardMapModerateThreshold.Steer

/-!
## Stopped graphs and local constancy of the index
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance

variable {k t r : ℝ} {p n : ℕ} {wide : Bool}
variable {U V : Torus}

open Motion (Plane)

variable {z : Plane}

open Filter
open scoped Topology
variable {u y : ℝ} {α : Type*} [TopologicalSpace α] {D : Set α} {Z : α → Plane} {S : α → ℝ}

open scoped Classical
variable {p : Params}

def index (k : ℝ) (p : Params) (u : Torus) :=
  if h : ∃ n, Stop k p.wide p.a p.r u n then h.choose else 0

theorem index_eq (h : Stop k p.wide p.a p.r U n) : index k p U = n := by
  have he : ∃ l, Stop k p.wide p.a p.r U l := ⟨_,h⟩
  rw [index,dite_eq_left he]
  exact he.choose_spec.unique h

theorem index_piece (h : U ∈ valid k p) : U ∈ piece k p (index k p U) := by
  obtain ⟨n,hn⟩ := in_piece h
  rw [index_eq hn.2]
  exact hn

theorem index_local (hk : 0 ≤ k) (hu : U ∈ valid k p) :
    ∀ᶠ v in 𝓝 U, index k p v = index k p U := by
  let n := index k p U
  have hn : U ∈ piece k p n := index_piece hu
  have hs : Stop k p.wide p.a p.r U n := hn.2
  refine Eventually.mono (p:=fun V => Stop k p.wide p.a p.r V n) ?_ (fun _ => index_eq)
  unfold Stop at hs ⊢
  by_cases ha : p.a = 0
  case neg =>
    exact Eventually.of_forall (fun _ => by rw [ite_eq_right ha] at hs ⊢; exact hs)
  simp only [ite_eq_left ha] at hs ⊢
  have he : checkRow k p.wide p.r U n < 0 := by
    have hd := hu.1.2 n hs.long (piece_spec hn).1
    rw [abs_of_nonpos hs.hit,tol] at hd
    linarith only [hd,tail_pos (cut n)]
  have hp : ∀ᶠ V in 𝓝 U, ∀ l ∈ Ico 304 n, 0 < checkRow k p.wide p.r V l := by
    apply (eventually_all_finset _).mpr
    intro l hl
    exact continuousAt_const.eventually_lt (check_cont hk p.wide p.r l).continuousAt
      (hs.prior l (mem_Ico.mp hl).1 (mem_Ico.mp hl).2)
  filter_upwards [(check_cont hk p.wide p.r n).continuousAt.eventually_lt continuousAt_const he,hp]
    with V hv hv'
  exact ⟨hs.long,hv.le,fun l hl hl' => hv' l (mem_Ico.mpr ⟨hl,hl'⟩)⟩

def mark (k : ℝ) (p : Params) (z : Plane) := index k p (liftProjection z)
def out (k : ℝ) (p : Params) (y : ℝ) (z : Plane) := atY k z p.t (mark k p z) y
def endpt (k : ℝ) (p : Params) (y : ℝ) (z : Plane) : Plane := (out k p y z,y)
def available (k : ℝ) (p : Params) (z : Plane) := window k z p.t (mark k p z)

theorem valid_branch (hk : 1550 ≤ K k) (hu : liftProjection z ∈ valid k p) :
    Branch k z p.t (mark k p z) := branch hk (index_piece hu)

theorem endpt_eq (hk : 1550 ≤ K k) (hu : liftProjection z ∈ valid k p)
    (hy : y ∈ available k p z) :
    endpt k p y z = moved k z p.t (mark k p z) (undo k z p.t (mark k p z) (y-z.2)) :=
  (valid_branch hk hu).point_eq hy

theorem recovers (hk : 1550 ≤ K k) (hu : liftProjection z ∈ valid k p)
    (hy : y ∈ available k p z) :
    mark k p (endpt k p y z) = mark k p z := by
  rw [endpt_eq hk hu hy]
  exact index_eq (move_stop hk (index_piece hu) ((valid_branch hk hu).inverse hy).1)

theorem endpt_target (hk : 1550 ≤ K k) (hu : liftProjection z ∈ valid k p)
    (hy : y ∈ available k p z) :
    liftProjection (endpt k p y z) ∈ goal k p.toRequest := by
  rw [endpt_eq hk hu hy]
  exact move_goal hk (index_piece hu) ((valid_branch hk hu).inverse hy).1

end StandardMapModerateThreshold.Steer

/-!
## Base derivatives and intersections of stopped graphs
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (vals level)

variable {k s t x : ℝ} {w : ℕ → ℝ} {p n : ℕ}

open Motion (Plane B C)

variable {z : Plane}

open Filter
open scoped Topology
variable {p : Params} {D : Set Plane} {y : ℝ}

def factor (k : ℝ) (p : Params) (y : ℝ) (z : Plane) :=
  B (vals k z) p.t (mark k p z) / B (vals k (endpt k p y z)) p.t (mark k p z)

def cross (k : ℝ) (p : Params) (y : ℝ) (z : Plane) :=
  C (vals k z) p.t (mark k p z) / B (vals k (endpt k p y z)) p.t (mark k p z)

theorem out_deriv (hk : 1550 ≤ K k)
    (hu : ∀ w ∈ D, liftProjection w ∈ valid k p) (hy : ∀ w ∈ D, y ∈ available k p w)
    (hz : z ∈ D) :
    HasFDerivWithinAt (out k p y) (planeDual (factor k p y z) (cross k p y z)) D z := by
  let n := mark k p z
  let E := {w ∈ D | mark k p w = n}
  have hz' : z ∈ E := ⟨hz,rfl⟩
  have hn : ∀ᶠ w in 𝓝[D] z, mark k p w = n :=
    (continuous_liftProjection.continuousWithinAt (s := D) (x := z)).eventually
      (index_local (kick_pos hk).le (hu z hz))
  have he : E ∈ 𝓝[D] z := Filter.inter_mem self_mem_nhdsWithin hn
  have hb (w : Plane) (hw : w ∈ E) : Branch k w p.t n := by
    rw [← hw.2]
    exact valid_branch hk (hu w hw.1)
  have hy' (w : Plane) (hw : w ∈ E) : y ∈ window k w p.t n := by
    have hf := hy w hw.1
    rw [available,hw.2] at hf
    exact hf
  have hc : ContinuousOn (fun w => atY k w p.t n y) E :=
    atY_cont (kick_pos hk).le continuous_id continuous_const hb hy'
  have hl := Motion.section_deriv (level k p.t n) (fun w => atY k w p.t n y) E z y _ _ _ _
    (Motion.level_deriv _ _ _ _) (Motion.level_deriv _ _ _ _) ((hb z hz').B_ne (hy z hz)) (hc z hz')
    (by filter_upwards [self_mem_nhdsWithin] with w hw; exact (hb w hw).level_eq (hy' w hw))
    ((hb z hz').level_eq (hy z hz))
  refine (hl.mono_of_mem_nhdsWithin he).congr_of_eventuallyEq ?_ rfl
  filter_upwards [hn] with w hw
  rw [out,hw]

theorem factor_eq (k : ℝ) (p : Params) (y : ℝ) (z : Plane) :
    factor k p y z = density k z p.t (mark k p z) (y-z.2) := by
  rw [factor,density,dest,add_sub_cancel]; rfl

theorem factor_pos (hk : 1550 ≤ K k) (hu : liftProjection z ∈ valid k p)
    (hy : y ∈ available k p z) : 0 ≤ factor k p y z := by
  rw [factor_eq]
  exact ((valid_branch hk hu).density_pos hy).le

theorem cross_bound (hk : 1550 ≤ K k) (hu : liftProjection z ∈ valid k p) (hy : y ∈ available k p z) :
    |cross k p y z| ≤ 0.01736 * factor k p y z := by
  have h := valid_branch hk hu
  have hs := (h.slope_bound h.toRetained).trans h.pivot_small
  change |(-C (vals k z) p.t (mark k p z)) / B (vals k z) p.t (mark k p z)| ≤ _ at hs
  rw [neg_div,abs_neg] at hs
  have he : cross k p y z =
      C (vals k z) p.t (mark k p z) / B (vals k z) p.t (mark k p z) * factor k p y z := by
    rw [factor,cross,← mul_div_assoc,div_mul_cancel₀ _ h.toRetained.ne]
  rw [he,abs_mul,abs_of_nonneg (factor_pos hk hu hy)]
  exact mul_le_mul_of_nonneg_right hs (factor_pos hk hu hy)

theorem out_close (hk : 1550 ≤ K k) (hu : liftProjection z ∈ valid k p) (hy : y ∈ available k p z) :
    |out k p y z - z.1| ≤ 0.00766 := by
    have h := valid_branch hk hu
    have he := h.small (h.inverse (x:=y-z.2) hy).1
    exact he

theorem intersection (hk : 1550 ≤ K k) {w : Plane}
    (hu : liftProjection z ∈ valid k p) (hv : liftProjection w ∈ valid k p)
    (hy : y ∈ available k p z) (hy' : y ∈ available k p w)
    (he : out k p y z = out k p y w) (hw : |w.2-z.2| ≤ 0.019) :
    |w.1-z.1| ≤ 0.0179*|w.2-z.2| := by
  have hn : mark k p w = mark k p z := by
    rw [← recovers hk hu hy,← recovers hk hv hy',endpt,endpt,he]
  have hb := valid_branch hk hv
  unfold out at he
  unfold available at hy'
  rw [hn] at hb he hy'
  exact (valid_branch hk hu).coincide hb hy hy' hw he

end StandardMapModerateThreshold.Steer

/-!
## Sections with variable shift domains
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance

variable {k s t x : ℝ} {c b w : ℕ → ℝ} {p : ℕ}

open Motion (Plane)

variable {z : Plane}

open Filter
open scoped Topology
variable {p q : Params} {D : Set Plane} {e d f : Plane}

def slice (k : ℝ) (p q : Params) (e : Plane) :=
  {d : Plane | liftProjection (e-d) ∈ both k p q ∧ e.2 ∈ available k p (e-d) ∧
    e.1 ∈ available k q (e-d).swap}

def sweep (k : ℝ) (p q : Params) (e d : Plane) : Plane :=
  (out k p e.2 (e-d),out k q e.1 (e-d).swap)

def jac (k : ℝ) (p q : Params) (e d : Plane) :=
  planeMatrix (-factor k p e.2 (e-d)) (-cross k p e.2 (e-d))
    (-cross k q e.1 (e-d).swap) (-factor k q e.1 (e-d).swap)

theorem valid₁ (hd : d ∈ slice k p q e) : liftProjection (e-d) ∈ valid k p := hd.1.1
theorem valid₂ (hd : d ∈ slice k p q e) : liftProjection (e-d).swap ∈ valid k q := hd.1.2
theorem side₁ (hd : d ∈ slice k p q e) : e.2 ∈ available k p (e-d) := hd.2.1
theorem side₂ (hd : d ∈ slice k p q e) : e.1 ∈ available k q (e-d).swap := hd.2.2

private theorem close {a b w : ℝ} (ha : |w-a| ≤ 0.00766) (hb : |w-b| ≤ 0.00766) :
    |b-a| ≤ 0.019 := by
  rw [abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp ha
  obtain ⟨h₃,h₄⟩ := abs_le.mp hb
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem injective (hk : 1550 ≤ K k) (p q : Params) (e : Plane) :
    Set.InjOn (sweep k p q e) (slice k p q e) := by
  intro d hd f hf he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hx := out_close hk (valid₁ hf) (side₁ hf)
  have hy := out_close hk (valid₂ hf) (side₂ hf)
  rw [← h₁] at hx
  rw [← h₂] at hy
  have h₃ := close (out_close hk (valid₁ hd) (side₁ hd)) hx
  have h₄ := close (out_close hk (valid₂ hd) (side₂ hd)) hy
  have ha := intersection hk (valid₁ hd) (valid₁ hf) (side₁ hd) (side₁ hf) h₁ h₄
  have hb := intersection hk (valid₂ hd) (valid₂ hf) (side₂ hd) (side₂ hf) h₂ h₃
  rw [Prod.fst_swap,Prod.fst_swap,Prod.snd_swap,Prod.snd_swap] at hb
  have hu : e-f = e-d := Prod.ext
    (sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [ha,hb])))
    (sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [ha,hb])))
  exact (sub_right_injective hu).symm

theorem jac_deriv (hk : 1550 ≤ K k) (hd : d ∈ slice k p q e) :
    HasFDerivWithinAt (sweep k p q e) (jac k p q e d) (slice k p q e) d := by
  have hd₁ := ((hasFDerivAt_id (𝕜 := ℝ) d).const_sub e)
  have hd₂ := hd₁.snd.prodMk hd₁.fst
  have h₁ := out_deriv (D := {z | liftProjection z ∈ valid k p ∧ e.2 ∈ available k p z})
    hk (fun _ hz => hz.1) (fun _ hz => hz.2) ⟨valid₁ hd,side₁ hd⟩
  have h₂ := out_deriv (D := {z | liftProjection z ∈ valid k q ∧ e.1 ∈ available k q z})
    hk (fun _ hz => hz.1) (fun _ hz => hz.2) ⟨valid₂ hd,side₂ hd⟩
  have ha := h₁.comp d hd₁.hasFDerivWithinAt
    (s := slice k p q e) (fun _ h => ⟨valid₁ h,side₁ h⟩)
  have hb := h₂.comp (t := {z | liftProjection z ∈ valid k q ∧ e.1 ∈ available k q z}) d hd₂.hasFDerivWithinAt
    (s := slice k p q e) (fun _ h => ⟨valid₂ h,side₂ h⟩)
  refine (ha.prodMk hb).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro x
  change (planeDual _ _ (-x),planeDual _ _ (-x).swap) = _
  simp only [planeDual_apply,jac,planeMatrix_apply,Prod.fst_swap,Prod.snd_swap,Prod.fst_neg,
    Prod.snd_neg,mul_neg,neg_mul]
  rw [add_comm (-(factor k q _ _ * x.2))]

private theorem det_bound {a b c d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hb : |b| ≤ 0.01736*a) (hc : |c| ≤ 0.01736*d) :
    0.999698*(a*d) ≤ |(-a)*(-d)-(-b)*(-c)| := by
  have ht := mul_le_mul hb hc (abs_nonneg _) (by positivity)
  rw [← abs_mul] at ht
  apply le_trans _ (le_abs_self _)
  linarith only [le_abs_self (b*c),ht,mul_nonneg ha hd]

theorem jac_lower (hk : 1550 ≤ K k) (hd : d ∈ slice k p q e) :
    0.999698 * (density k (e-d) p.t (mark k p (e-d)) d.2 *
      density k (e-d).swap q.t (mark k q (e-d).swap) d.1) ≤ |(jac k p q e d).det| := by
  rw [jac,planeMatrix_det]
  have he := det_bound (factor_pos hk (valid₁ hd) (side₁ hd))
    (factor_pos hk (valid₂ hd) (side₂ hd)) (cross_bound hk (valid₁ hd) (side₁ hd))
    (cross_bound hk (valid₂ hd) (side₂ hd))
  simpa only [factor_eq,Prod.snd_swap,Prod.snd_sub,Prod.fst_sub,sub_sub_cancel] using he

end StandardMapModerateThreshold.Steer

/-!
## Invariance of the shift and its density under a change of lift
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (base tape_lift phases)

variable {k s t x r : ℝ} {c w : ℕ → ℝ} {i n : ℕ}

open Motion (rem Plane)

variable {z v₁ : Plane}

open Filter
open scoped Topology
variable {q : Params} {y : ℝ} {e f : Plane}

theorem rem_lift (k r : ℝ) (hv : (x : Circle) = (y : Circle)) : rem k x r = rem k y r := by
  have he : ((x+r:ℝ) : Circle) = ((y+r:ℝ) : Circle) := by
    rw [AddCircle.coe_add,AddCircle.coe_add,hv]
  have ht : potential k x = potential k y := congrArg (torusPotential k) hv
  rw [rem,rem,ht,phi,phi,phi,phi,← sine_coe,← sine_coe,← sine_coe,← sine_coe,hv,he]
  ring

theorem phase_proj (k : ℝ) (z : Plane) (i : ℕ) :
    (phases k z i : Circle) = StandardMapModerateThreshold.q k (liftProjection z) i := by
  rw [StandardMapModerateThreshold.q,← liftProjection_iter,liftIter_nat]
  rfl

theorem action_lift (k t s : ℝ) (c w : ℕ → ℝ) (n : ℕ)
    (he : liftProjection z = liftProjection v₁) :
    action k (base k) c w (phases k z) t s n =
      action k (base k) c w (phases k v₁) t s n := by
  funext X i
  have hl : loads k (base k) w (phases k z) X = loads k (base k) w (phases k v₁) X := by
    funext l
    simp only [loads]
    rw [rem_lift k _ (show (phases k z l : Circle) = (phases k v₁ l : Circle) by
      rw [phase_proj,phase_proj,he])]
  rw [action,action,hl]

theorem ξ_lift (k t s : ℝ) (n : ℕ) (he : liftProjection z = liftProjection v₁) :
    ξ k z t n s = ξ k v₁ t n s := by
  unfold ξ displ lengths Glide.fixed
  rw [← tape_lift,← tape_lift k v₁,he,action_lift k t s _ _ n he]

theorem along_lift (k t : ℝ) (n : ℕ) (he : liftProjection z = liftProjection v₁) :
    along k z t n = along k v₁ t n := by
  funext s
  rw [along_eq,along_eq,ξ_lift k t s n he,rem_lift k _ (show (z.1 : Circle) =
    (v₁.1 : Circle) from congrArg Prod.fst he)]

theorem reach_lift (k t : ℝ) (n : ℕ) (he : liftProjection z = liftProjection v₁) :
    reach k z t n = reach k v₁ t n := by
  rw [reach,reach,along_lift k t n he,radius,radius,← tape_lift,← tape_lift k v₁,he]

theorem turn_lift (k t x : ℝ) (n : ℕ) (he : liftProjection z = liftProjection v₁) :
    turn k z t n x = turn k v₁ t n x := by
  rw [turn,turn,undo,undo,along_lift k t n he,ξ_lift k t _ n he,tube,tube,radius,radius,← tape_lift,← tape_lift k v₁,he]

theorem dest_lift (k t x : ℝ) (n : ℕ) (he : liftProjection z = liftProjection v₁) :
    liftProjection (dest k z t n x) = liftProjection (dest k v₁ t n x) := by
  have e : (z.1 : Circle) = (v₁.1 : Circle) := congrArg Prod.fst he
  have f : (z.2 : Circle) = (v₁.2 : Circle) := congrArg Prod.snd he
  simp only [dest,liftProjection,AddCircle.coe_add,e,f,turn_lift k t x n he]

theorem density_lift (k t x : ℝ) (n : ℕ) (he : liftProjection z = liftProjection v₁) :
    density k z t n x = density k v₁ t n x := by
  rw [density,density,← tape_lift,← tape_lift,← tape_lift,← tape_lift,he,dest_lift k t x n he]

end StandardMapModerateThreshold.Steer
