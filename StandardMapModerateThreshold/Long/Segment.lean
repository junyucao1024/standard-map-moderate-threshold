module

public import StandardMapModerateThreshold.Entropy.RowLog
public import StandardMapModerateThreshold.Fields.Cost

/-!
# The sharp four-point inequality for the transfer norms
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Long

open Real Finset OAI.StandardMapEntropy

/-- A dual presentation by pairs of unit disks. All exterior products can
be taken in the same plane, by transporting the disks to time zero. -/
def disk (k : ℝ) (z : Torus) (i : ℤ) (u : ℂ) := torusTransfer k z i 0 u
def edge (k : ℝ) (z : Torus) (i j : ℤ) :=
  ‖(torusTransfer k z i j).toContinuousLinearMap‖

variable {k : ℝ} {z : Torus} {i j : ℤ} {u w : ℂ}

theorem disk_wedge (k : ℝ) (z : Torus) (i j : ℤ) (u w : ℂ) :
    wedge (disk k z i u) (disk k z j w) = wedge (torusTransfer k z i j u) w := by
  have h := torusTransfer_area k z j 0 (torusTransfer k z i j u) w
  change wedge (torusTransfer k z j 0 (torusTransfer k z i j u)) _ = _ at h
  rw [torusTransfer_comp] at h
  exact h

theorem wedge_le_edge (k : ℝ) (z : Torus) (i j : ℤ) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    |wedge (disk k z i u) (disk k z j w)| ≤ edge k z i j := by
  rw [disk_wedge]
  apply (abs_wedge_le_norm_mul _ _).trans
  rw [hw,mul_one]
  have h := (torusTransfer k z i j).toContinuousLinearMap.le_opNorm u
  rwa [hu,mul_one] at h

theorem exists_edge (k : ℝ) (z : Torus) (i j : ℤ) :
    ∃ u w, ‖u‖ = 1 ∧ ‖w‖ = 1 ∧
      |wedge (disk k z i u) (disk k z j w)| = edge k z i j := by
  obtain ⟨u,hu,hn,_⟩ := (torusTransfer_area k z i j).singular_pair
  let v := torusTransfer k z i j u
  have hp : 0 < ‖v‖ := show 0 < ‖(torusTransfer k z i j).toContinuousLinearMap u‖ from
    hn.symm ▸ torusTransfer_norm_pos k z i j
  refine ⟨u,‖v‖⁻¹ • quarterTurn v,hu,?_,?_⟩
  · rw [norm_smul,norm_quarterTurn,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  rw [disk_wedge,wedge_smul_right]
  change |‖v‖⁻¹ * wedge v (quarterTurn v)| = edge k z i j
  rw [wedge_quarterTurn,sq,inv_mul_cancel_left₀ hp.ne',abs_of_pos hp]
  exact hn

theorem plucker (u v w x : ℂ) :
    |wedge u v| * |wedge w x| ≤
      |wedge u w| * |wedge v x| + |wedge u x| * |wedge v w| := by
  have hp : wedge u v * wedge w x = wedge u w * wedge v x - wedge u x * wedge v w := by
    unfold wedge
    ring
  rw [← abs_mul,hp,← abs_mul,← abs_mul]
  exact abs_sub _ _

theorem ptolemy (k : ℝ) (z : Torus) (a b c d : ℤ) :
    edge k z a b * edge k z c d ≤
      edge k z a c * edge k z b d + edge k z a d * edge k z b c := by
  obtain ⟨u,v,hu,hv,hab⟩ := exists_edge k z a b
  obtain ⟨w,x,hw,hx,hcd⟩ := exists_edge k z c d
  rw [← hab,← hcd]
  exact (plucker _ _ _ _).trans (add_le_add
    (mul_le_mul (wedge_le_edge _ _ _ _ hu hw) (wedge_le_edge _ _ _ _ hv hx)
      (abs_nonneg _) (torusTransfer_norm_pos _ _ _ _).le)
    (mul_le_mul (wedge_le_edge _ _ _ _ hu hx) (wedge_le_edge _ _ _ _ hv hw)
      (abs_nonneg _) (torusTransfer_norm_pos _ _ _ _).le))

theorem edge_exp (hk : 0 ≤ k) (z : Torus) (a b : ℤ) :
    exp (log (M k) * productDistance k z a b) = edge k z a b := by
  rw [productDistance, mul_div_cancel₀ _ (log_growthBase_pos _ hk).ne',
    exp_log (torusTransfer_norm_pos k z a b)]
  rfl

/-- A path of transfer distances in either reading. The exponential
four-point inequality retains constant one even on very long intervals. -/
structure Path (L : ℝ) (d : ℤ → ℤ → ℝ) : Prop where
  base : 7 < L
  nonneg : ∀ a b, 0 ≤ d a b
  self : ∀ a, d a a = 0
  symm : ∀ a b, d a b = d b a
  tri : ∀ a b c, d a c ≤ d a b + d b c
  step : ∀ a, d a (a+1) ≤ 1
  four : ∀ a b c e, exp (L * (d a b + d c e)) ≤
    exp (L * (d a c + d b e)) + exp (L * (d a e + d b c))

theorem forward (hk : 1550 ≤ K k) (z : Torus) :
    Path (log (M k)) (productDistance k z) := by
  have h := (kick_pos hk).le
  refine ⟨log_M_gt hk,productDistance_nonneg k h z, productDistance_self k z,
    productDistance_symm k z, productDistance_triangle k h z, fun a => (rowNorm_bounds h z a).2,?_⟩
  intro a b c e
  simp only [mul_add,exp_add,edge_exp h]
  exact ptolemy k z _ _ _ _

variable {L : ℝ} {d : ℤ → ℤ → ℝ}

theorem Path.reverse (p : Path L d) : Path L (fun i j => d (-i) (-j)) := by
  refine ⟨p.base,fun _ _ => p.nonneg _ _,fun _ => p.self _,fun _ _ => p.symm _ _,
    fun _ _ _ => p.tri _ _ _,?_,fun _ _ _ _ => p.four _ _ _ _⟩
  intro a
  rw [p.symm,show -a = -(a+1)+1 by omega]
  exact p.step _

theorem Path.pos (p : Path L d) : 0 < L := lt_trans (by norm_num) p.base

theorem Path.step' (p : Path L d) (t : ℤ) : d (t-1) t ≤ 1 :=
  by simpa only [sub_add_cancel] using p.step (t-1)

theorem exp_gap {x y u : ℝ} (h : exp (L*x) ≤ exp (L*y) + exp (L*u)) :
    L*(x-y) ≤ exp (L*(u-y)) := by
  have hh := (div_le_div_of_nonneg_right h (exp_pos (L*y)).le)
  rw [add_div,div_self (exp_pos _).ne',← exp_sub,← exp_sub,← mul_sub,← mul_sub] at hh
  linarith only [(add_one_le_exp _).trans hh]

end StandardMapModerateThreshold.Long

/-!
## Stability of the incoming loss at a distant arrival
-/

namespace StandardMapModerateThreshold.Long

open Real Finset OAI.StandardMapEntropy

def incoming (d : ℤ → ℤ → ℝ) (a t : ℤ) := d (t-1) t - d a t + d a (t-1)
def recent (d : ℤ → ℤ → ℝ) (t : ℤ) (j : ℕ) := incoming d (t-j) t
def threshold (L : ℝ) (R j : ℕ) : ℝ := 4 + log (j / (R:ℝ)) / L
def err (L : ℝ) (R : ℕ) : ℝ := 2 * (R:ℝ) * exp (-4*L) / L

variable {L : ℝ} {d : ℤ → ℤ → ℝ} {t : ℤ} {R j : ℕ}

theorem Path.incoming_nonneg (p : Path L d) (a t : ℤ) : 0 ≤ incoming d a t := by
  unfold incoming
  linarith only [p.tri a (t-1) t]

theorem Path.incoming_le (p : Path L d) (a t : ℤ) : incoming d a t ≤ 2 := by
  have h := p.tri a t (t-1)
  rw [p.symm t (t-1)] at h
  unfold incoming
  linarith only [p.step' t,h]

theorem Path.inc_diff (p : Path L d) (a t : ℤ) :
    L * |incoming d (a-1) t - incoming d a t| ≤ exp (L * (4 - 2*d a t)) := by
  have h₁ : d a t ≤ d a (t-1) + 1 := (p.tri _ _ _).trans (by gcongr; exact p.step' t)
  have h₂ : d a t ≤ 1 + d (a-1) t := by
    rw [p.symm a t,add_comm,p.symm (a-1) t]
    exact (p.tri _ _ _).trans (by gcongr; exact p.step' a)
  have h₃ : d a t ≤ 1 + d (a-1) (t-1) + 1 := by
    have h := p.tri a (a-1) (t-1)
    rw [p.symm a (a-1)] at h
    linarith only [h₁,h,p.step' a]
  have f := p.four a t (a-1) (t-1)
  have g := p.four a (t-1) (a-1) t
  rw [p.symm a (a-1), p.symm t (t-1),p.symm t (a-1),add_comm (exp _)] at f
  rw [p.symm a (a-1),p.symm (t-1) (a-1),add_comm (exp _)] at g
  have hl := p.pos.le
  rw [show L * |incoming d (a-1) t - incoming d a t| = |L * (incoming d (a-1) t - incoming d a t)| by rw [abs_mul,abs_of_nonneg hl], abs_le]
  unfold incoming
  constructor
  · apply neg_le.mp
    refine le_trans (le_trans ?_ (exp_gap g)) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ?_ hl))
    · rw [← mul_neg]
      exact le_of_eq (congrArg (L * ·) (by ring))
    linarith only [h₃,p.step' a,p.step' t]
  · refine le_trans (le_trans ?_ (exp_gap f)) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ?_ hl))
    · exact le_of_eq (congrArg (L * ·) (by ring))
    linarith only [h₁,h₂,p.step' a,p.step' t]

theorem exp_threshold (h : 0 < L) (hr : 0 < R) (hj : R ≤ j) :
    exp (L * (4 - 2*threshold L R j)) = exp (-4*L) * ((R:ℝ)/j)^2 := by
  have hR : (0:ℝ) < R := by exact_mod_cast hr
  have hJ : (0:ℝ) < j := by exact_mod_cast hr.trans_le hj
  have hs : L * (4 - 2*threshold L R j) = -4*L + (2:ℕ) * log ((R:ℝ)/j) := by
    rw [threshold,log_div hR.ne' hJ.ne',log_div hJ.ne' hR.ne']
    push_cast
    rw [show L*(4-2*(4+(log (j:ℝ) - log R)/L)) =
      -4*L - 2*(L*((log (j:ℝ) - log R)/L)) by ring, mul_div_cancel₀ _ h.ne']
    ring
  rw [hs,exp_add,exp_natCast_mul,exp_log (by positivity)]

theorem Path.recent_diff (p : Path L d) (hr : 0 < R) (hj : R ≤ j)
    (hd : threshold L R j < d (t-j) t) :
    L * |recent d t (j+1) - recent d t j| ≤ exp (-4*L) * ((R:ℝ)/j)^2 := by
  rw [recent,Nat.cast_succ,← sub_sub,← exp_threshold p.pos hr hj]
  exact (p.inc_diff _ _).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by linarith only [hd]) p.pos.le))

def tail (L : ℝ) (R j : ℕ) : ℝ := exp (-4*L) * (2*R*((R:ℝ)/j))

theorem tail_step (L : ℝ) (R : ℕ) (hj : 0 < j) :
    exp (-4*L) * ((R:ℝ)/j)^2 + tail L R (j+1) ≤ tail L R j := by
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  rw [tail,tail,← mul_add,Nat.cast_succ]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hj' : (0:ℝ) < j := by positivity
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (R:ℝ))]

theorem tail_start (L : ℝ) (hr : 0 < R) (hj : R ≤ j) :
    tail L R j ≤ 2*(R:ℝ)*exp (-4*L) := by
  rw [mul_comm _ (exp _),tail]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hj' : (0:ℝ) < j := by exact_mod_cast hr.trans_le hj
  exact mul_le_of_le_one_right (by positivity) ((div_le_one hj').mpr (by exact_mod_cast hj))

def Clear (d : ℤ → ℤ → ℝ) (L : ℝ) (t : ℤ) (R n : ℕ) :=
  ∀ i : ℕ, R ≤ i → i ≤ n → threshold L R i < d (t-i) t

variable {i n h : ℕ}

theorem Path.recent_tail (p : Path L d) (hr : 0 < R) (hi : R ≤ i)
    (hij : i ≤ j) (hjn : j ≤ n) (hd : Clear d L t R n) :
    L * |recent d t j - recent d t i| + tail L R j ≤ tail L R i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hu := hi.trans hj
    have ht := p.recent_diff hr hu (hd j hu (by omega))
    have hv := mul_le_mul_of_nonneg_left
      (abs_sub_le (recent d t (j+1)) (recent d t j) (recent d t i)) p.pos.le
    rw [mul_add] at hv
    linarith only [ih (by omega),tail_step L R (hr.trans_le hu),ht,hv]

theorem Path.recent_close (p : Path L d) (hr : 0 < R) (hi : R ≤ i)
    (hj : R ≤ j) (hin : i ≤ n) (hjn : j ≤ n) (hd : Clear d L t R n) :
    |recent d t j - recent d t i| ≤ err L R := by
  wlog he : i ≤ j generalizing i j
  · rw [abs_sub_comm]
    exact this hj hi hjn hin (le_of_not_ge he)
  rw [err, le_div_iff₀ p.pos, mul_comm]
  have h0 : 0 ≤ tail L R j := by unfold tail; positivity
  exact (le_add_of_nonneg_right h0).trans
    ((p.recent_tail hr hi he hjn hd).trans (tail_start L hr hi))

/-- The interval of lengths is [R,R+w). -/
def localMean (d : ℤ → ℤ → ℝ) (t : ℤ) (R w : ℕ) : ℝ :=
  (∑ i ∈ range w, recent d t (R+i)) / w

theorem Path.localMean_nonneg (p : Path L d) (t : ℤ) (R w : ℕ) :
    0 ≤ localMean d t R w :=
  div_nonneg (sum_nonneg fun _ _ => p.incoming_nonneg _ _) (Nat.cast_nonneg _)

theorem Path.average (p : Path L d) (hr : 0 < R) {w : ℕ} (hw : 0 < w)
    (hh : R ≤ h) (hd : Clear d L t R (max (R+w-1) h)) :
    recent d t h ≤ localMean d t R w + err L R := by
  rw [localMean,← sub_le_iff_le_add, le_div_iff₀ (by positivity : (0:ℝ) < w), mul_comm]
  rw [← nsmul_eq_mul,← card_range w,← sum_const,card_range]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  have hc := p.recent_close hr (Nat.le_add_right R i) hh
    (le_trans (by omega) (le_max_left _ _)) (le_max_right _ _) hd
  exact sub_le_comm.mp (le_trans (le_abs_self _) hc)

end StandardMapModerateThreshold.Long

/-!
## A bounded primitive for summing the four-point errors
-/

namespace StandardMapModerateThreshold.Long

open Real Finset OAI.StandardMapEntropy

/-- Total range two. The step condition is imposed in natural log units. -/
def primitive (x : ℝ) := min (exp x) 1 - min (exp (-x)) 1

theorem primitive_le (x : ℝ) : primitive x ≤ 1 :=
  (sub_le_self _ (le_min (exp_pos _).le zero_le_one)).trans (min_le_right _ _)

theorem primitive_neg (x : ℝ) : primitive (-x) = -primitive x := by
  rw [primitive,neg_neg,primitive,neg_sub]

theorem le_primitive (x : ℝ) : -1 ≤ primitive x := by
  rw [neg_le,← primitive_neg]
  exact primitive_le _

variable {x y L : ℝ}

theorem primitive_mono : Monotone primitive := by
  intro x y h
  exact sub_le_sub (min_le_min_right _ (exp_le_exp.mpr h))
    (min_le_min_right _ (exp_le_exp.mpr (neg_le_neg h)))

theorem primitive_of_pos (hx : 0 ≤ x) : primitive x = 1 - exp (-x) := by
  rw [primitive, min_eq_right (one_le_exp_iff.mpr hx),
    min_eq_left (exp_le_one_iff.mpr (neg_nonpos.mpr hx))]

theorem primitive_lower (hx : 0.0025 ≤ x) : 0.002 ≤ primitive x := by
  apply le_trans _ (primitive_mono hx)
  rw [primitive_of_pos (by norm_num), exp_neg]
  have h : (exp 0.0025)⁻¹ ≤ (1.0025:ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith only [add_one_le_exp (0.0025:ℝ)])
  linarith only [h]

theorem exp_small_step (h : y + 0.005 ≤ x) :
    0.002 * exp x ≤ exp x - exp y := by
  have h₁ := exp_le_exp.mpr h
  rw [exp_add] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left (add_one_le_exp 0.005) (exp_pos y).le,
    exp_pos y]

theorem primitive_step (h : y + 0.005 ≤ x) :
    exp (-|x|) ≤ 500 * (primitive x - primitive y) := by
  rcases le_total x 0 with hx|hx
  · have hy : y ≤ 0 := by linarith only [h,hx]
    rw [abs_of_nonpos hx, neg_neg, ← neg_neg (primitive x), ← primitive_neg,
      ← neg_neg (primitive y),← primitive_neg y,primitive_of_pos (neg_nonneg.mpr hx),
      primitive_of_pos (neg_nonneg.mpr hy),neg_neg,neg_neg]
    linarith only [exp_small_step h]
  rw [abs_of_nonneg hx]
  rcases le_total 0 y with hy|hy
  · rw [primitive_of_pos hx, primitive_of_pos hy]
    have hs := exp_small_step (show -x+0.005 ≤ -y by linarith only [h])
    linarith only [hs,exp_le_exp.mpr (neg_le_neg (by linarith only [h] : y ≤ x))]
  have h0 : primitive 0 = 0 := by simp [primitive]
  have hc := exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  rcases le_total 0.0025 x with hx'|hx'
  · linarith only [hc,primitive_lower hx',primitive_mono hy,h0]
  have hy' := primitive_lower (show 0.0025 ≤ -y by linarith only [h,hx'])
  rw [primitive_neg] at hy'
  linarith only [hc,hy',primitive_mono hx,h0]

theorem big_exp (hL : 7 < L) : 1001 ≤ exp L := by
  have h : 2.7 < exp 1 := by linarith only [exp_one_gt_d9]
  have hh := pow_lt_pow_left₀ h (by norm_num) (by decide : 7 ≠ 0)
  rw [← exp_natCast_mul, mul_one] at hh
  norm_num at hh
  linarith only [hh,exp_lt_exp.mpr hL]

end StandardMapModerateThreshold.Long

/-!
## Drift toward an arrival with no failure
-/

namespace StandardMapModerateThreshold.Long

open Real Finset OAI.StandardMapEntropy

theorem advance {a b : ℤ} (hab : a ≤ b) (P : ℤ → Prop) (ha : P a)
    (step : ∀ i : ℤ, a ≤ i → i < b → P i → P (i+1)) : P b := by
  suffices ∀ i : ℕ, a + i ≤ b → P (a + i) by
    simpa only [show a+((b-a).toNat:ℤ)=b by omega] using this (b-a).toNat (by omega)
  intro i
  induction i with
  | zero => simp [ha]
  | succ i ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact fun h => step _ (by omega) (by omega) (ih (by omega))

variable {L V r κ : ℝ} {d : ℤ → ℤ → ℝ} {a s t : ℤ}

def ratio (L : ℝ) (d : ℤ → ℤ → ℝ) (a t u : ℤ) :=
  exp (L * (d a u - d u t - d a t))

theorem Path.ratio_step (p : Path L d) (a t u : ℤ) :
    ratio L d a t (u+1) ≤ ratio L d a t u + exp (L*(2-2*d u t)) := by
  have hf := p.four a (u+1) u t
  rw [p.symm (u+1) u] at hf
  have ht := p.tri u (u+1) t
  have he : d a t + d u (u+1) - (d u t + d (u+1) t + d a t) ≤ 2-2*d u t := by
    linarith only [ht,p.step u]
  let C := d u t + d (u+1) t + d a t
  have hs := div_le_div_of_nonneg_right hf (exp_pos (L*C)).le
  rw [add_div,← exp_sub,← exp_sub,← exp_sub,← mul_sub,← mul_sub,← mul_sub] at hs
  have hc : d a (u+1) + d u t - C = d a (u+1) - d (u+1) t - d a t := by unfold C; ring
  have hc' : d a u + d (u+1) t - C = d a u - d u t - d a t := by unfold C; ring
  rw [hc,hc'] at hs
  exact hs.trans (add_le_add le_rfl (exp_le_exp.mpr (mul_le_mul_of_nonneg_left he p.pos.le)))

theorem Path.ratio_bound (p : Path L d) (has : a ≤ s) (t : ℤ) (x : ℤ → ℝ)
    (h : ∀ u, a ≤ u → u ≤ s → 2*V + |x u| ≤ 2*d u t)
    (hx : ∀ u, a ≤ u → u < s → x (u+1) + 0.00075 ≤ x u) :
    ratio L d a t s ≤ exp (L*(3-2*V)) := by
  let C := exp (L*(2-2*V))
  have hc : 0 < C := exp_pos _
  have hl := p.pos
  have hb : ratio L d a t a ≤ C := by
    rw [ratio,p.self]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by linarith only [h a le_rfl has,abs_nonneg (x a)]) hl.le)
  let P (u : ℤ) := ratio L d a t u + C * (500 * primitive (L*x u)) ≤ C * 501
  have h0 : P a := by
    unfold P
    linarith only [hb,mul_le_mul_of_nonneg_left (primitive_le (L*x a)) hc.le]
  have hs : P s := by
    refine advance has P h0 ?_
    intro u hu hu' ih
    have ht : L*x (u+1) + 0.005 ≤ L*x u := by
      linarith only [p.base,mul_le_mul_of_nonneg_left (hx u hu hu') hl.le]
    have he : exp (L*(2-2*d u t)) ≤ C * exp (-|L*x u|) := by
      rw [abs_mul,abs_of_pos hl,← mul_neg,show C = _ from rfl,← exp_add,← mul_add]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith only [h u hu hu'.le]) hl.le)
    have hm := he.trans (mul_le_mul_of_nonneg_left (primitive_step ht) hc.le)
    unfold P at ih ⊢
    linarith only [p.ratio_step a t u,hm,ih]
  unfold P at hs
  rw [show 3-2*V = 2-2*V+1 by ring,mul_add,mul_one,exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (big_exp p.base) hc.le)
  linarith only [hs,mul_le_mul_of_nonneg_left (le_primitive (L*x s)) hc.le]

/-- The weight on [s,t) is b. The weight on [u,s) is X u.
As the left endpoint moves, X decreases by at least the minimum step. -/
theorem Path.drift (p : Path L d) (has : a ≤ s) {b : ℝ} (X : ℤ → ℝ)
    (hX : ∀ u, a ≤ u → u < s → X (u+1) + 0.00075 ≤ X u)
    (hb : d s t ≤ b)
    (hu : ∀ u, a ≤ u → u ≤ s → d u s ≤ X u)
    (hr : 0.5 ≤ r) (hr' : r ≤ 1) (hκ : κ*(1+r) ≤ 3*r-1)
    (hd : ∀ u, a ≤ u → u ≤ s → r*(b+X u) ≤ d u t) :
    κ*b - 3 ≤ d a t - d a s := by
  let x := (d s t - r*b) / (1+r)
  let V := d s t - x
  have hr0 : 0 < 1+r := by linarith only [hr]
  have hv : V = r*(b+x) := by
    have he : x*(1+r) = d s t - r*b := div_mul_cancel₀ _ hr0.ne'
    unfold V
    linarith only [he]
  have he : 2*V - d s t ≥ κ*b := by
    apply le_of_mul_le_mul_right _ hr0
    have hb' := (p.nonneg s t).trans hb
    unfold V
    have hq : x*(1+r) = d s t - r*b := div_mul_cancel₀ _ hr0.ne'
    linarith only [hq,mul_le_mul_of_nonneg_right hκ hb',
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr')]
  have hgap (u : ℤ) (h1 : a ≤ u) (h2 : u ≤ s) :
      2*V + |X u - x| ≤ 2*d u t := by
    rw [← le_sub_iff_add_le', abs_le]
    have hh := p.tri s u t
    rw [p.symm s u] at hh
    rcases le_total x (X u) with hx|hx
    · have hmul := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hx)
      constructor <;> linarith only [hv,hd u h1 h2,hmul,hx]
    unfold V
    constructor <;> linarith only [hx,hh,hu u h1 h2]
  have ht := p.ratio_bound has t (fun u => X u-x) hgap
    (fun u h1 h2 => by linarith only [hX u h1 h2])
  rw [ratio,exp_le_exp,mul_le_mul_iff_right₀ p.pos] at ht
  linarith only [he,ht]

end StandardMapModerateThreshold.Long

/-!
## Sums on integer intervals in either reading
-/

namespace StandardMapModerateThreshold.Long

open Real Finset OAI.StandardMapEntropy

def seg (f : ℤ → ℝ) (a b : ℤ) := ∑ i ∈ Ico a b, f i
def backwards (f : ℤ → ℝ) (t : ℤ) := f (-t-1)
def flipPath (d : ℤ → ℤ → ℝ) (s t : ℤ) := d (-s) (-t)

variable {a b c l r : ℤ} {f g : ℤ → ℝ}

@[simp] theorem seg_empty (f : ℤ → ℝ) (a : ℤ) : seg f a a = 0 := by simp [seg]

theorem seg_zero (f : ℤ → ℝ) (h : b ≤ a) : seg f a b = 0 := by
  simp only [seg,Ico_eq_empty_of_le h,sum_empty]

theorem seg_join (f : ℤ → ℝ) (h : a ≤ b) (h' : b ≤ c) :
    seg f a b + seg f b c = seg f a c := by
  have he : Ico a b ∪ Ico b c = Ico a c := by
    ext i
    simp only [mem_union,mem_Ico]
    omega
  have hd : Disjoint (Ico a b) (Ico b c) :=
    disjoint_left.mpr fun i hi hi' => (mem_Ico.mp hi).2.not_ge (mem_Ico.mp hi').1
  rw [seg,seg,seg,← he,sum_union hd]

@[simp] theorem seg_one (f : ℤ → ℝ) (a : ℤ) : seg f a (a+1) = f a := by
  rw [seg,Ico_add_one_right_eq_Icc,Icc_self,sum_singleton]

theorem seg_succ (f : ℤ → ℝ) (h : a ≤ b) :
    seg f a (b+1) = seg f a b + f b := by
  rw [← seg_join f h (show b ≤ b+1 by omega),seg_one]

theorem seg_cons (f : ℤ → ℝ) (h : a < b) :
    seg f a b = f a + seg f (a+1) b := by
  rw [← seg_join f (show a ≤ a+1 by omega) (by omega : a+1 ≤ b),seg_one]

theorem seg_range (f : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    seg f a (a+n) = ∑ i ∈ range n, f (a+i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,← add_assoc,seg_succ f (by omega),ih,sum_range_succ]

theorem seg_rev (f : ℤ → ℝ) (a b : ℤ) : seg (backwards f) a b = seg f (-b) (-a) := by
  refine sum_bij' (fun i _ => -i-1) (fun i _ => -i-1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_Ico] at hi ⊢
    omega
  · intro i hi
    rw [mem_Ico] at hi ⊢
    omega
  · intro i _; omega
  · intro i _; omega
  exact fun i _ => rfl

theorem seg_translate (f : ℤ → ℝ) (a b t : ℤ) :
    seg (fun i => f (i+t)) a b = seg f (a+t) (b+t) := by
  apply sum_bij' (fun i _ => i+t) (fun i _ => i-t)
  · intro i hi
    rw [mem_Ico] at hi ⊢
    omega
  · intro i hi
    rw [mem_Ico] at hi ⊢
    omega
  · intro i _; omega
  · intro i _; omega
  exact fun i _ => rfl

theorem seg_add (f g : ℤ → ℝ) (a b : ℤ) :
    seg (fun i => f i + g i) a b = seg f a b + seg g a b := sum_add_distrib

theorem seg_sub (f g : ℤ → ℝ) (a b : ℤ) :
    seg (fun i => f i - g i) a b = seg f a b - seg g a b := sum_sub_distrib _ _

theorem seg_mul (w : ℝ) (f : ℤ → ℝ) (a b : ℤ) :
    seg (fun i => w*f i) a b = w*seg f a b := (Finset.mul_sum _ _ _).symm

theorem seg_const (x : ℝ) (h : a ≤ b) :
    seg (fun _ => x) a b = ((b:ℝ)-a)*x := by
  rw [seg,sum_const,nsmul_eq_mul,Int.card_Ico,← Int.cast_natCast,Int.toNat_of_nonneg
    (sub_nonneg.mpr h),Int.cast_sub]

theorem seg_le (h : ∀ i, a ≤ i → i < b → f i ≤ g i) :
    seg f a b ≤ seg g a b :=
  sum_le_sum fun i hi => h i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2

theorem seg_nn (h : ∀ i, 0 ≤ f i) (a b : ℤ) : 0 ≤ seg f a b :=
  sum_nonneg fun i _ => h i

theorem seg_lower (h : a ≤ b) {x : ℝ} (hl : ∀ i, a ≤ i → i < b → x ≤ f i) :
    x*((b:ℝ)-a) ≤ seg f a b := by
  rw [mul_comm,← seg_const _ h]
  exact seg_le hl

theorem seg_upper (h : a ≤ b) {x : ℝ} (hu : ∀ i, a ≤ i → i < b → f i ≤ x) :
    seg f a b ≤ x*((b:ℝ)-a) := by
  rw [mul_comm,← seg_const _ h]
  exact seg_le hu

theorem seg_mono (hf : ∀ i, 0 ≤ f i) (hl : a ≤ l) (hr : r ≤ b) :
    seg f l r ≤ seg f a b :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hl hr) (fun i _ _ => hf i)

theorem seg_point (hf : ∀ i, 0 ≤ f i) (hl : a ≤ l) (hr : l < b) : f l ≤ seg f a b := by
  simpa only [seg_one] using seg_mono hf hl (show l+1 ≤ b by omega)

theorem seg_diff (f : ℤ → ℝ) (h : a ≤ b) :
    seg (fun i => f (i+1)-f i) a b = f b - f a := by
  refine advance h (fun c => seg (fun i => f (i+1)-f i) a c = f c - f a) (by simp) ?_
  intro c hc _ ih
  rw [seg_succ _ hc,ih]
  abel

theorem seg_indicator {P : ℤ → Prop} [DecidablePred P] (h : a ≤ b)
    (hp : ∀ i, a ≤ i → i < b → P i) :
    seg (fun i => if P i then 1 else 0) a b = (b:ℝ)-a := by
  have he : seg (fun i => if P i then 1 else 0) a b = seg (fun _ => 1) a b := by
    refine sum_congr rfl ?_
    intro i hi
    exact ite_eq_left (hp i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
  rw [he,seg_const _ h,mul_one]

end StandardMapModerateThreshold.Long
