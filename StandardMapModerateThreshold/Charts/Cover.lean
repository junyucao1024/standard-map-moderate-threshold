module

public import StandardMapModerateThreshold.Charts.Area
public import StandardMapModerateThreshold.Certificate.Sectors

/-!
# Measurable sets for the three kinds of sectors

Along each vertical line the coordinate on the first arm changes only
by a sign and a translation. The other arm is determined by the link.
The existential quantifier in the peak event remains untouched.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Charts

open MeasureTheory Set Cert OAI.StandardMapEntropy
open scoped ENNReal

variable {k u s r d b x y a c δ : ℝ} {j : ℕ} {m : Mode} {g : ℝ → ℝ}

def shift : Mode → (ℝ → ℝ) → ℝ → ℝ → ℝ
  | .same,g,d,x => max (d-g x) 0
  | _,_,_,_ => 0

def left (m : Mode) (g : ℝ → ℝ) (d x y : ℝ) := sgn m.leftSign*y + shift m g d x

def ordinate (m : Mode) (g : ℝ → ℝ) (d : ℝ) (p : Plane) : Plane :=
  (p.1,sgn m.leftSign * (p.2-shift m g d p.1))

theorem shift_cont (m : Mode) (hg : Continuous g) (d : ℝ) :
    Continuous (shift m g d) := by
  change Continuous (fun x => shift m g d x)
  cases m <;> simp only [shift] <;> fun_prop

theorem ordinate_preserving (m : Mode) (hg : Continuous g) (d : ℝ) :
    MeasurePreserving (ordinate m g d) volume volume := by
  have h := shift_cont m hg d
  apply (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun x a => (sgn m.leftSign:ℝ)*(a-shift m g d x))
  · unfold Function.uncurry
    fun_prop
  apply Filter.Eventually.of_forall
  intro x
  exact ((sign_preserving (Sign.sign m.leftSign)).comp
    (measurePreserving_sub_right volume (shift m g d x))).map_eq

theorem left_eq (hg : Geometry m g d x y a c) : left m g d x y = a := by
  cases m with
  | same => simpa [left,shift,Mode.leftSign,sgn] using hg.1.symm
  | opposite i =>
    obtain ⟨_,_,_,ha,_⟩ := hg
    simpa [left,shift,Mode.leftSign] using ha.symm
  | even t i w =>
    cases i
    · simpa [left,shift,Mode.leftSign,sgn] using hg.1.symm
    simpa [left,shift,Mode.leftSign,sgn] using hg.2.2.symm

theorem ordinate_eq (hg : Geometry m g d x y a c) :
    ordinate m g d (x,a) = (x,y) := by
  rw [← left_eq hg]
  simp only [ordinate,left,add_sub_cancel_right,(Sign.sign m.leftSign).cancel]

private theorem opposite_eq (i : Bool) :
    Geometry (.opposite i) g d x y a c ↔
    Ordered y |c| ∧ y+|c| = sgn i*(d-g x) ∧ a = sgn i*y ∧ c = sgn (!i)*|c| := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨z,ho,he,ha,hc⟩
  have hn : 0 ≤ z := by
    have hl := ho.1
    norm_num [B] at hl
    linarith only [hl,ho.2.1]
  rw [show |c| = z by rw [hc,abs_mul,abs_sgn,one_mul,abs_of_nonneg hn]]
  exact ⟨ho,he,ha,hc⟩

private theorem geom_meas (m : Mode) (hg : Continuous g) (d : ℝ) {l t : Plane → ℝ}
    (hl : Measurable l) (ht : Measurable t) :
    MeasurableSet {p : Plane | Geometry m g d p.1 p.2 (l p) (t p)} := by
  have h := hg.measurable
  cases m with
  | same =>
    exact (measurableSet_eq_fun hl (by fun_prop)).inter (measurableSet_eq_fun ht (by fun_prop))
  | opposite i =>
    simp only [opposite_eq,Ordered,Set.ofPred_and]
    repeat' first | apply MeasurableSet.inter | apply measurableSet_le | apply measurableSet_eq_fun
    all_goals fun_prop
  | even t i w =>
    cases i <;> cases w <;> simp [Geometry,Ordered,Set.ofPred_and]
    all_goals
      repeat' first | apply MeasurableSet.inter | apply measurableSet_le | apply measurableSet_eq_fun
      all_goals fun_prop

def eligible (m : Mode) (k u s r d δ b : ℝ) (p : Plane) : Prop :=
  let g := phase (K k) (2*u)
  let a := left m g d p.1 p.2
  let c := b*(g p.1-d)-δ*a
  Geometry m g d p.1 p.2 a c ∧ |a| ≤ 600 ∧ |c| ≤ 600 ∧
    0.0001 ≤ sgn m.leftSign*a ∧ 0.0001 ≤ sgn m.rightSign*c ∧ loc k u s r p.1 a ∈ R5 k

def slice (m : Mode) (k u s r d δ b : ℝ) : Set Plane :=
  {p | m.horizontal p.1 ∧ p.2 ∈ Icc 0.0001 600 ∧ m.vertical d p.2 ∧ eligible m k u s r d δ b p}

theorem continuous_pt (k u s : ℝ) : Continuous (pt k u s) := by
  apply (AddCircle.continuous_mk' _).comp (f := lift k u s)
  unfold lift
  fun_prop

theorem eligible_meas (hk : 0 < K k) (m : Mode) (u s r d δ b : ℝ) :
    MeasurableSet {p | eligible m k u s r d δ b p} := by
  let g := phase (K k) (2*u)
  let a (p : Plane) := left m g d p.1 p.2
  let c (p : Plane) := b*(g p.1-d)-δ*a p
  have hg := phase_continuous hk (2*u)
  have ha : Continuous a := (continuous_const.mul continuous_snd).add
    ((shift_cont m hg d).comp continuous_fst)
  have hc : Continuous c := continuous_const.mul
    (((hg.comp continuous_fst).sub continuous_const)) |>.sub (continuous_const.mul ha)
  have hz : Continuous (fun p : Plane => loc k u s r p.1 (a p)) :=
    ((continuous_pt _ _ _).comp continuous_fst).prodMk ((continuous_pt _ _ _).comp ha)
  simp only [eligible,Set.ofPred_and]
  refine (geom_meas m hg d ha.measurable hc.measurable).inter ?_
  exact (measurableSet_le ha.abs.measurable measurable_const).inter
    ((measurableSet_le hc.abs.measurable measurable_const).inter
    ((measurableSet_le measurable_const (measurable_const.mul ha.measurable)).inter
    ((measurableSet_le measurable_const (measurable_const.mul hc.measurable)).inter
    ((peak_measurable _ _ _ _).preimage hz.measurable))))

theorem slice_meas (hk : 0 < K k) (m : Mode) (u s r d δ b : ℝ) :
    MeasurableSet (slice m k u s r d δ b) := by
  have hh : MeasurableSet {p : Plane | m.horizontal p.1} := by
    cases m with
    | same => exact measurable_fst measurableSet_Icc
    | opposite => exact measurableSet_le measurable_fst.abs measurable_const
    | even _ i _ =>
      cases i
      · exact measurableSet_le measurable_fst.abs measurable_const
      exact measurable_fst measurableSet_Icc
  have hv : MeasurableSet {p : Plane | m.vertical d p.2} := by
    cases m with
    | same => exact measurableSet_le measurable_snd measurable_const
    | opposite => exact MeasurableSet.const True
    | even _ i w =>
      cases i
      · cases w
        · exact measurableSet_le measurable_snd measurable_const
        by_cases hd : 0.501 ≤ d
        · simp only [Mode.vertical,hd,true_implies,Set.ofPred_and]
          exact (measurableSet_le measurable_snd measurable_const).inter
            (measurableSet_le measurable_snd measurable_const)
        simp only [Mode.vertical,hd,false_implies,and_true]
        exact measurableSet_le measurable_snd measurable_const
      exact MeasurableSet.const True
  exact hh.inter ((measurable_snd measurableSet_Icc).inter
    (hv.inter (eligible_meas hk m u s r d δ b)))

theorem slice_finite : volume (slice m k u s r d δ b) ≠ ∞ := by
  apply ne_top_of_le_ne_top (b := volume ((Icc (-2) 2) ×ˢ (Icc 0.0001 600) : Set Plane))
  · change (volume.prod volume) _ ≠ ∞
    rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
    finiteness
  apply measure_mono
  intro p hp
  exact ⟨abs_le.mp (Mode.small (m := m) hp.1),hp.2.1⟩

theorem Turn.sector (t : Turn k j u s r d b) (hk : 1550 ≤ K k) (hm : Matches m (parity j) b) :
    Sector m (K k) (2*u) d (slice m k u s r d (parity j) b) := by
  refine ⟨by rw [abs_mul,t.orientation.abs]; norm_num,slice_meas t.K_pos _ _ _ _ _ _ _,
    ?_,fun _ hp => hp.1,?_,fun _ hp => hp.2.2.1⟩
  · rintro ⟨x,y⟩ hp
    obtain ⟨hg,ha,hc,hl,hr,hz⟩ := hp.2.2.2
    exact t.in_region hk hm ((Mode.small (m := m) hp.1).trans (by norm_num)) hg ha hc hl hr hz
  intro p hp
  have h := hp.2.1.1
  norm_num [B]
  linarith only [h]

theorem mem_slice (hm : Matches m δ b) (hh : m.horizontal x) (hy : y ∈ Icc 0.0001 600)
    (hv : m.vertical d y) (hg : Geometry m (phase (K k) (2*u)) d x y a c)
    (ha : |a| ≤ 600) (hc : |c| ≤ 600)
    (hl : 0.0001 ≤ sgn m.leftSign*a) (hr : 0.0001 ≤ sgn m.rightSign*c)
    (hz : loc k u s r x a ∈ R5 k) :
    (x,y) ∈ slice m k u s r d δ b := by
  refine ⟨hh,hy,hv,?_⟩
  have he := hm.link hg
  simp only [eligible,left_eq hg,← he,add_sub_cancel_right]
  exact ⟨hg,ha,hc,hl,hr,hz⟩

end StandardMapModerateThreshold.Charts

/-!
## Uniform area estimates on the torus

Work in units of Γ² until the very last summation. This also keeps the
small boundary rectangles independent of the parameter.
-/

namespace StandardMapModerateThreshold.Charts

open MeasureTheory Set Cert Real OAI.StandardMapEntropy
open scoped ENNReal

variable {k u s r d b x y a c δ : ℝ} {j : ℕ} {m : Mode}
  {S T : Set Torus} {U : Set Plane} {z : Torus}

def cost (k : ℝ) (T : Set Torus) := Γ k^2 * OAI.StandardMapEntropy.area.real T

def both (k : ℝ) (T : Set Torus) := T ∪ rev k ⁻¹' T

theorem rev_both : rev k z ∈ both k T ↔ z ∈ both k T := by
  simp only [both,mem_union,mem_preimage,rev_involutive k z,or_comm]

theorem cost_union (k : ℝ) (S T : Set Torus) : cost k (S ∪ T) ≤ cost k S + cost k T := by
  unfold cost
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (measureReal_union_le S T) (sq_nonneg _)

theorem cost_both (k : ℝ) (T : Set Torus) : cost k (both k T) ≤ 2*cost k T := by
  rw [two_mul]
  apply (cost_union _ _ _).trans (add_le_add_right _ _)
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
    ((rev_preserving k).measure_preimage_le T)) (sq_nonneg _)

theorem cost_mono (k : ℝ) (h : S ⊆ T) : cost k S ≤ cost k T :=
  mul_le_mul_of_nonneg_left (measureReal_mono h) (sq_nonneg _)

def draw (m : Mode) (k u s r d : ℝ) (S : Set Plane) :=
  patch k u s r (ordinate m (phase (K k) (2*u)) d ⁻¹' S)

theorem draw_cost (hk : 0 < K k) (hu : Sign u) (hs : Sign s) (hr : Sign r)
    (m : Mode) (d : ℝ) (hm : MeasurableSet U) (hf : volume U ≠ ∞) :
    cost k (draw m k u s r d U) ≤ volume.real U := by
  have hp := ordinate_preserving m (phase_continuous hk (2*u)) d
  rw [← hp.measureReal_preimage hm.nullMeasurableSet]
  exact patch_measure hk hu hs hr (hm.preimage hp.measurable)
    (by rw [hp.measure_preimage hm.nullMeasurableSet]; exact hf)

def zone (m : Mode) (k u s r d δ b : ℝ) :=
  draw m k u s r d (slice m k u s r d δ b)

theorem Turn.zone_cost (t : Turn k j u s r d b) (m : Mode) :
    cost k (zone m k u s r d (parity j) b) ≤
      volume.real (slice m k u s r d (parity j) b) :=
  draw_cost t.K_pos t.orientation t.center t.previous m d
    (slice_meas t.K_pos _ _ _ _ _ _ _) slice_finite

theorem Turn.mem_zone (t : Turn k j u s r d b) (hk : 1550 ≤ K k)
    (hm : Matches m (parity j) b) (hh : m.horizontal x) (hy : y ∈ Icc 0.0001 600)
    (hv : m.vertical d y) (hg : Geometry m (phase (K k) (2*u)) d x y a c)
    (ha : |a| ≤ 600) (hc : |c| ≤ 600)
    (hl : 0.0001 ≤ sgn m.leftSign*a) (hr : 0.0001 ≤ sgn m.rightSign*c)
    (hz : loc k u s r x a ∈ R5 k) :
    loc k u s r x a ∈ zone m k u s r d (parity j) b := by
  apply mem_patch hk t.orientation t.center t.previous
    ((Mode.small hh).trans (by norm_num)) (ha.trans (by norm_num))
  rw [mem_preimage,ordinate_eq hg]
  exact mem_slice hm hh hy hv hg ha hc hl hr hz

def rect (l r a b : ℝ) := Icc l r ×ˢ Icc a b

theorem rect_meas (l r a b : ℝ) : MeasurableSet (rect l r a b) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem rect_finite (l r a b : ℝ) : volume (rect l r a b) ≠ ∞ := by
  change (volume.prod volume) _ ≠ ∞
  unfold rect
  rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
  finiteness

theorem rect_cost (hk : 0 < K k) (hu : Sign u) (hs : Sign s) (hr : Sign r)
    (i j a b : ℝ) :
    cost k (patch k u s r (rect i j a b)) ≤ max (j-i) 0 * max (b-a) 0 := by
  apply (patch_measure hk hu hs hr (rect_meas i j a b) (rect_finite _ _ _ _)).trans
  change (volume.prod volume).real _ ≤ _
  rw [rect,measureReal_prod_prod,Real.volume_real_Icc,Real.volume_real_Icc]

def margins (k u s r L : ℝ) : Set Torus :=
  patch k u s r (rect (-2.00001) 2.00001 (-0.0001) 0.0001) ∪
  patch k u s r (rect (-2.00001) (-2) (-L) L) ∪
  patch k u s r (rect 2 2.00001 (-L) L) ∪
  patch k u s r (rect (-0.00001) 0.00001 (-L) L)

theorem margin_cost {L : ℝ} (hL : 0 ≤ L) (hk : 0 < K k) (hu : Sign u) (hs : Sign s) (hr : Sign r) :
    cost k (margins k u s r L) ≤ 0.000800004 + 0.00008*L := by
  have h := rect_cost hk hu hs hr
  apply (cost_union _ _ _).trans
  apply (add_le_add (cost_union _ _ _) (h _ _ _ _)).trans
  apply (add_le_add_left (add_le_add (cost_union _ _ _) (h _ _ _ _)) _).trans
  apply (add_le_add_left (add_le_add_left (add_le_add (h _ _ _ _) (h _ _ _ _)) _) _).trans
  rw [sub_neg_eq_add L, max_eq_left (add_nonneg hL hL)]
  norm_num
  linarith only

theorem mem_margins {L : ℝ} (hL : L ≤ 600) (hk : 1550 ≤ K k) (hu : Sign u) (hs : Sign s) (hr : Sign r)
    (hx : |x| ≤ 2.00001) (ha : |a| ≤ L)
    (h : |a| ≤ 0.0001 ∨ 2 ≤ |x| ∨ |x| ≤ 0.00001) :
    loc k u s r x a ∈ margins k u s r L := by
  have hq : ∀ {i j l v : ℝ}, x ∈ Icc i j → a ∈ Icc l v →
      loc k u s r x a ∈ patch k u s r (rect i j l v) :=
    fun {_ _ _ _} h₁ h₂ => mem_patch hk hu hs hr (hx.trans (by norm_num)) (ha.trans hL)
      ⟨h₁,h₂⟩
  rcases h with h|h|h
  · exact .inl (.inl (.inl (hq (abs_le.mp hx) (abs_le.mp h))))
  · rcases le_abs.mp h with h|h
    · exact .inl (.inr (hq ⟨h,(abs_le.mp hx).2⟩ (abs_le.mp ha)))
    exact .inl (.inl (.inr (hq ⟨(abs_le.mp hx).1,by linarith only [h]⟩ (abs_le.mp ha))))
  exact .inr (hq (abs_le.mp h) (abs_le.mp ha))

def edges (k u s r : ℝ) := margins k u s r 12.01

theorem edge_cost (hk : 0 < K k) (hu : Sign u) (hs : Sign s) (hr : Sign r) :
    cost k (edges k u s r) ≤ 0.0018 :=
  (margin_cost (by norm_num : (0:ℝ) ≤ 12.01) hk hu hs hr).trans (by norm_num)

theorem mem_edges (hk : 1550 ≤ K k) (hu : Sign u) (hs : Sign s) (hr : Sign r)
    (hx : |x| ≤ 2.00001) (ha : |a| ≤ 12.01)
    (h : |a| ≤ 0.0001 ∨ 2 ≤ |x| ∨ |x| ≤ 0.00001) :
    loc k u s r x a ∈ edges k u s r :=
  mem_margins (by norm_num) hk hu hs hr hx ha h

end StandardMapModerateThreshold.Charts

/-!
## Ordering the two neighboring coordinates

The central field equation controls the sign of the center for two
equal signs, and puts the mixed signs in a shorter interval. In
particular no measurable selection of the field is used.
-/

namespace StandardMapModerateThreshold.Charts

open Cert Set OAI.StandardMapEntropy

structure Point (k : ℝ) (j : ℕ) (u s r d b x a c : ℝ) (h : ℝ := 12.001) : Prop where
  turn : Turn k j u s r d b
  lower : 1550 ≤ K k
  center : |x| ≤ 2.00001
  first : |a| ≤ 600
  second : |c| ≤ 600
  small : |a| ≤ h ∨ |c| ≤ h
  link : c+parity j*a = b*(phase (K k) (2*u) x-d)
  peak : loc k u s r x a ∈ R5 k

variable {k u s r d b x a c : ℝ} {j : ℕ} {z : Torus} {f : Field}

theorem phase_small (hk : 1550 ≤ K k) (hu : Sign u) (hx : |x| ≤ 2.00001) :
    phase (K k) (2*u) x ∈ Icc (-0.000005) 2.00003 := by
  have hp : 0 < K k := by linarith
  have h₁ := phase_upper hp (2*u) x
  have h₂ := phase_lower hp (2*u) x
  have hu' : |2*u| = 2 := by rw [abs_mul,hu.abs]; norm_num
  have h₃ : (x-2*u)^4 ≤ (4.01:ℝ)^4 := by
    rw [← Even.pow_abs (by decide : Even 4)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) _
  have h₄ : 1550^2 ≤ K k^2 := pow_le_pow_left₀ (by norm_num) hk _
  have h₅ := mul_le_mul_of_nonneg_right h₄ (sub_nonneg.mpr h₁)
  have h₆ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at h₆
  exact ⟨by linarith only [h₂,h₃,h₅,sq_nonneg x],by linarith only [h₁,h₆]⟩

theorem Turn.point (t : Turn k j u s r d b) (hk : 1550 ≤ K k)
    (hd : d ∈ Icc (-14:ℝ) 24) (hx : |x| ≤ 2.00001) (ha : |a| ≤ 12.001)
    (hz : loc k u s r x a ∈ R5 k) : ∃ c, Point k j u s r d b x a c := by
  have hb : Sign b := t.multiplier.symm ▸
    ((t.orientation.mul (parity_sign j)).mul t.previous).mul t.center
  let w := phase (K k) (2*u) x
  refine ⟨b*(w-d)-parity j*a,t,hk,hx,ha.trans (by norm_num),?_,.inl ha,
    sub_add_cancel _ _,hz⟩
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,hb.abs,(parity_sign _).abs,one_mul,one_mul]
  have hg := phase_small hk t.orientation hx
  have he : |w-d| ≤ 24.1 := by
    unfold w
    rw [abs_le]
    constructor <;> linarith only [hd.1,hd.2,hg.1,hg.2]
  linarith only [he,ha]

theorem PeakField.first_sign (h : PeakField k z f) (hk : 1550 ≤ K k)
    {i : ℤ} (hi : Direction i) (hu : Sign u)
    (hv : v k z i = u*Cert.potential (K k) (2*u) a)
    (ha : |a| ≤ 600) {t : Bool} (hs : 0.0001 ≤ sgn t*a) :
    -0.000000003 ≤ sgn t*(u*f i) := by
  have h₁ := h.error hk hi (n := 1) (by decide) (by decide)
  rw [mul_one,hv,sub_self,mul_zero,h.1] at h₁
  have h₂ := (abs_le.mp (h.bound hi (n := 1+1) (by decide) (by decide))).1
  have hp := potential_pos hk hu ha hs
  have he : sgn t*Cert.potential (K k) (2*u) a*(sgn t*(u*f i)) =
      u*Cert.potential (K k) (2*u) a*f i := by
    generalize Cert.potential _ _ _ = v
    linear_combination v*u*f i*sgn_sq t
  have h₃ := (abs_le.mp h₁).1
  norm_num only [ε] at h₃ h₂
  by_contra! hc
  have hn := mul_le_mul_of_nonneg_left hc.le (le_trans (by norm_num) hp)
  linarith only [hn,hp,he,h₃,h₂]

namespace Point

variable {limit : ℝ} (p : Point k j u s r d b x a c limit)

include p

theorem swap_even (hp : parity j = 1) : Point k j u s r d b x c a limit := by
  have h := p.link
  rw [hp,one_mul] at h
  refine ⟨p.turn,p.lower,p.center,p.second,p.first,p.small.symm,by rw [hp,one_mul,add_comm,h],?_⟩
  have he := p.turn.rev_loc p.link
  rw [hp,one_mul] at he
  rw [← he]
  exact rev_peak p.peak

theorem swap_odd (hp : parity j = -1) :
    Point k j (-u) s (-r) d b (-x) (-c) (-a) limit := by
  have t := p.turn
  have ht : Turn k j (-u) s (-r) d b := by
    refine ⟨t.K_pos,t.orientation.neg,t.center,t.previous.neg,?_,?_⟩
    · simpa [hp] using t.offset
    rw [t.multiplier]
    ring
  have h := p.link
  rw [hp,neg_one_mul,← sub_eq_add_neg] at h
  refine ⟨ht,p.lower,by rw [abs_neg]; exact p.center,by rw [abs_neg]; exact p.second,
    by rw [abs_neg]; exact p.first,by rw [abs_neg,abs_neg]; exact p.small.symm,?_,?_⟩
  · have he : phase (K k) (2*(-u)) (-x) = phase (K k) (2*u) x := by
      rw [phase,phase,show -x-2*(-u) = -(x-2*u) by ring,neg_div,Real.cos_neg,neg_sq,neg_sq]
    rw [hp,he,neg_one_mul,neg_neg,add_comm,← sub_eq_add_neg,h]
  rw [← t.rev_loc_odd hp h]
  exact rev_peak p.peak

theorem signed_center {l t : Bool} (hl : 0.0001 ≤ sgn l*a) (ht : 0.0001 ≤ sgn t*c) :
    ∃ z w : ℝ, |x-z-w| ≤ 0.000006 ∧ |z| ≤ 1 ∧ |w| ≤ 1 ∧
      -0.000000003 ≤ sgn l*z ∧ -0.000000003 ≤ sgn t*w := by
  obtain ⟨f,hf⟩ := p.peak
  change PeakField k _ f at hf
  have t₀ := p.turn
  have h₀ : q k (loc k u s r x a) 0 = pt k u s x := q_zero _ _
  have h₁ : q k (loc k u s r x a) (-1) = pt k u r a := prev _ _
  have h₂ := t₀.forward p.link
  have hv₁ : v k (loc k u s r x a) (-1) = u*Cert.potential (K k) (2*u) a := by
    rw [v,h₁,potential_at t₀.K_pos t₀.orientation t₀.previous]
  have hv₂ : v k (loc k u s r x a) 1 = u*Cert.potential (K k) (2*u) c := by
    rw [v,h₂,potential_at t₀.K_pos t₀.orientation t₀.next.center]
  refine ⟨u*f (-1),u*f 1,center_close p.lower t₀.orientation (p.center.trans (by norm_num))
    (hf.center p.lower t₀.orientation t₀.center h₀),?_,?_,
    hf.first_sign p.lower (.inr rfl) t₀.orientation hv₁ p.first hl,
    hf.first_sign p.lower (.inl rfl) t₀.orientation hv₂ p.second ht⟩ <;>
    rw [abs_mul,t₀.orientation.abs,one_mul] <;> exact hf.2.1 _ (by decide) (by decide)

theorem positive (ha : 0.0001 ≤ a) (hc : 0.0001 ≤ c) : -0.00001 ≤ x := by
  obtain ⟨z,w,h,_,_,hz,hw⟩ := p.signed_center (l := true) (t := true)
    (by simp [sgn]; exact ha) (by simp [sgn]; exact hc)
  norm_num [sgn] at hz hw
  linarith only [hz,hw,(abs_le.mp h).1]

theorem negative (ha : a ≤ -0.0001) (hc : c ≤ -0.0001) : x ≤ 0.00001 := by
  obtain ⟨z,w,h,_,_,hz,hw⟩ := p.signed_center (l := false) (t := false)
    (by norm_num [sgn]; linarith) (by norm_num [sgn]; linarith)
  norm_num [sgn] at hz hw
  linarith only [hz,hw,(abs_le.mp h).2]

theorem mixed {i : Bool} (ha : 0.0001 ≤ sgn i*a) (hc : 0.0001 ≤ sgn (!i)*c) :
    |x| ≤ 1.0001 := by
  obtain ⟨z,w,h,hz,hw,hl,hr⟩ := p.signed_center ha hc
  rw [abs_le] at hz hw h ⊢
  cases i <;> norm_num [sgn] at hl hr <;>
    constructor <;> linarith only [hz,hw,h,hl,hr]

end Point

end StandardMapModerateThreshold.Charts

/-!
## Counting signs and orders

Each pair of reference quarters is counted once per reading. The
union over the two readings is formed at the end, allowing ties.
-/

namespace StandardMapModerateThreshold.Charts

open MeasureTheory Set Real OAI.StandardMapEntropy

def small (k : ℝ) := {z ∈ R5 k | |v k z (-1)| ≤ 12 ∨ |v k z 1| ≤ 12}

def large (k : ℝ) := {z ∈ R5 k | 12 ≤ |v k z (-1)| ∧ 12 ≤ |v k z 1|}

def scaled (k : ℝ) (S : Set Torus) := K k^2 * OAI.StandardMapEntropy.area.real S

def four (S : ℝ → ℝ → Set Torus) :=
  (S 1 1 ∪ S 1 (-1)) ∪ (S (-1) (-1) ∪ S (-1) 1)

variable {k s r U : ℝ} {z : Torus} {S : ℝ → ℝ → Set Torus}

theorem r5_cover (k : ℝ) : R5 k ⊆ large k ∪ small k := by
  intro z hz
  rcases le_total |v k z (-1)| 12 with h|h
  · exact .inr ⟨hz,.inl h⟩
  rcases le_total |v k z 1| 12 with g|g
  · exact .inr ⟨hz,.inr g⟩
  exact .inl ⟨hz,h,g⟩

theorem four_mem (hs : Sign s) (hr : Sign r) (h : z ∈ S s r) : z ∈ four S := by
  rcases hs with rfl|rfl <;> rcases hr with rfl|rfl
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem four_both (hs : Sign s) (hr : Sign r) (h : z ∈ both k (S s r)) :
    z ∈ both k (four S) := by
  rcases h with h|h
  · exact .inl (four_mem hs hr h)
  exact .inr (four_mem hs hr h)

def InPair (k s r : ℝ) (z : Torus) :=
  ∀ u, Sign u → ∃ x a, |x| ≤ 2.00001 ∧ |a| ≤ 12.001 ∧ loc k u s r x a = z

theorem cover_small (hk : 1550 ≤ K k)
    (h : ∀ s r, Sign s → Sign r → ∀ z, z ∈ R5 k → InPair k s r z → z ∈ both k (four S)) :
    small k ⊆ both k (four S) := by
  have single (z : Torus) (hz : z ∈ R5 k) (hv : |v k z (-1)| ≤ 12) :
      z ∈ both k (four S) := by
    obtain ⟨s,r,hs,hr,hp⟩ := local_pair hk hz hv
    exact h s r hs hr z hz hp
  rintro z ⟨hz,hv|hv⟩
  · exact single z hz hv
  apply rev_both.mp
  exact single _ (rev_peak hz) (by rw [rev_v,neg_neg]; exact hv)

theorem cost_four {T : Set Torus} (hc : T ⊆ both k (four S))
    (hU : ∀ s, Sign s → cost k (S s s) + cost k (S s (-s)) ≤ U) :
    scaled k T * π^2 ≤ U := by
  have h₁ := (cost_mono k hc).trans (cost_both k (four S))
  have h₂ := cost_union k (S 1 1 ∪ S 1 (-1)) (S (-1) (-1) ∪ S (-1) 1)
  have h₃ := hU (-1) Sign.negOne
  rw [neg_neg] at h₃
  have h₄ : cost k (four S) ≤ U+U := h₂.trans (add_le_add
    ((cost_union _ _ _).trans (hU _ Sign.one)) ((cost_union _ _ _).trans h₃))
  have he : cost k (T) = 4 * (scaled k (T) * π^2) := by
    unfold cost scaled Γ
    ring
  linarith only [h₁,h₄,he]

theorem small_cost (hk : 1550 ≤ K k)
    (h : ∀ s r, Sign s → Sign r → ∀ z, z ∈ R5 k → InPair k s r z → z ∈ both k (four S))
    (hU : ∀ s, Sign s → cost k (S s s) + cost k (S s (-s)) ≤ U) :
    scaled k (small k) * π^2 ≤ U := by
  exact cost_four (cover_small hk h) hU

theorem InPair.point {j : ℕ} {u d b : ℝ} (h : InPair k s r z) (hk : 1550 ≤ K k)
    (hz : z ∈ R5 k) (t : Turn k j u s r d b) (hd : d ∈ Icc (-14:ℝ) 24) :
    ∃ x a c, Point k j u s r d b x a c ∧ loc k u s r x a = z := by
  obtain ⟨x,a,hx,ha,he⟩ := h _ t.orientation
  obtain ⟨c,hc⟩ := t.point hk hd hx ha (he.symm ▸ hz)
  exact ⟨x,a,c,hc,he⟩

end StandardMapModerateThreshold.Charts
