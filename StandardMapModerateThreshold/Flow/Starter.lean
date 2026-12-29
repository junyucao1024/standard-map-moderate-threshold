module

public import StandardMapModerateThreshold.Flow.Credit

/-!
# A common induction for weighted words, with optional stopping
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal

namespace Row

variable {p : Row} {k r s b U : ℝ} {g G : ℝ → ℝ} {S : Set ℝ} {F : Point → ℝ}
variable {h : Bool} {Y Z T : Point → ℝ}

theorem Weights.pointwise (hw : p.Weights G) (hb : p.Budget) (u : ℝ) :
    p.q * p.H.indicator G u +
      p.deposit * p.D.indicator (fun _ => 1) u +
      p.deposit * p.Wd.indicator (fun _ => 1) u ≤ p.q * p.point G u := by
  by_cases hx : p.l < u
  · have hj := hb.jl.trans_lt hx
    simp [H,D,Wd,point,max_eq_right hx.le,hx,hx.not_ge,hj.not_ge]
  have hl := le_of_not_gt hx
  have hH : u ∉ p.H := hx
  rw [point,max_eq_left hl,indicator_of_notMem hH,mul_zero,zero_add]
  have hd : p.deposit ≤ p.q * G p.l := mul_le_mul_of_nonneg_left hw.left hb.qpos
  by_cases hu : p.j < u
  · simpa [D,Wd,hu,hu.not_ge,hl] using hd
  by_cases hw' : p.w < u
  · simpa [D,Wd,hu,hw',le_of_not_gt hu] using hd
  simpa [D,Wd,hu,hw'] using hb.deposit_nn.trans hd

theorem Weights.combine (hw : p.Weights G) (hb : p.Budget) (hs : Window S) (k r : ℝ) :
    p.q * (∫ x in S, baseCost k r p.H G x) +
      p.deposit * (∫ x in S, gate k r p.D x) +
      p.deposit * (∫ x in S, gate k r p.Wd x) ≤ p.q * (∫ x in S, p.frozen k r G x) := by
  have hi := (hw.high.base_pay k r).int_on hs.vol
  have hj := (gate_pay k r hw.mid.span.measurableSet).int_on hs.vol
  have ht := (gate_pay k r hw.low.span.measurableSet).int_on hs.vol
  have he := (hw.pay hb k r).int_on hs.vol
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (Integrable.const_mul hi _) (Integrable.const_mul hj _)]
  have ha : IntegrableOn (fun x => p.q*baseCost k r p.H G x + p.deposit*gate k r p.D x) S :=
    Integrable.add (Integrable.const_mul hi _) (Integrable.const_mul hj _)
  rw [← integral_add ha (Integrable.const_mul ht _)]
  exact setIntegral_mono_on (Integrable.add ha (Integrable.const_mul ht _)) (Integrable.const_mul he _)
    hs.op.measurableSet (fun x _ => hw.pointwise hb (rad k r x))

theorem Weights.balance (hw : p.Weights G) (hb : p.Budget) (hs : Window S) (k r : ℝ)
    (h : Bool) :
    p.q * (∫ x in S, p.frozen k r G x) + p.spend h * span S δ₀ ≤
      (∫ x in S, p.frozen k r G x) + p.residual h := by
  have hl : volume.real S * p.b ≤ (∫ x in S, p.frozen k r G x) := by
    rw [← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const hs.vol) ((hw.pay hb k r).int_on hs.vol)
      hs.op.measurableSet (fun x _ => (hw.frozen _).1)
  have hh := mul_le_mul_of_nonneg_right (hb.volume h) (measureReal_nonneg (μ := volume) (s := S))
  unfold gap at hh
  unfold span
  linarith only [hh,hb.height h,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hb.q1)]

def optionW (p : Row) (k r : ℝ) (G : ℝ → ℝ) (h : Bool) (F : Point → ℝ) :=
  if h then p.liftW k r G F else fun _ => 0

def update (p : Row) (k r : ℝ) (G : ℝ → ℝ) (h : Bool) (T F Y Z : Point → ℝ) (x : Point) :=
  T x + p.liftH k r G F x + p.liftD k r G Y x + p.optionW k r G h Z x

def Stop (p : Row) (U : ℝ) (T : Point → ℝ) :=
  ∀ S, Window S → ∀ g, ContinuousOn g S →
    (∫ x in S, T (x,g x)) ≤ U * (p.entry * span S δ₀)

theorem Market.optional (hm : p.Market k r G) (hb : p.Budget)
    (hw : Window S) (hg : Graph (p.width h) S g) (hf : Pay F)
    (hc : Bound p.sw F (U*p.cw) (U*p.rw)) (hu : 0 ≤ U) :
    (∫ x in S, p.optionW k r G h F (x,g x)) ≤ U *
      (p.deposit * (∫ x in S, gate k r p.Wd x) + (if h then p.wcost else 0) * span S δ₀) := by
  cases h
  · have hi := setIntegral_nonneg (μ := volume) hw.op.measurableSet
      (f := gate k r p.Wd) (fun x _ => (gate_pay k r hm.low.span.measurableSet).nn x)
    simpa [optionW] using mul_nonneg hu (mul_nonneg hb.deposit_nn hi)
  exact hm.weak_step hb hw hg hf hc hu

theorem Weights.option_pay (hm : p.Weights G) (hf : Pay F) (h : Bool) (k r : ℝ) :
    Pay (p.optionW k r G h F) := by
  cases h
  · exact pay_const le_rfl
  exact hm.low.pay hf k r

theorem Weights.update_pay (hm : p.Weights G) (ht : Pay T) (hf : Pay F) (hy : Pay Y)
    (hz : Pay Z) (h : Bool) (k r : ℝ) : Pay (p.update k r G h T F Y Z) :=
  ((ht.add (hm.high.pay hf k r)).add (hm.mid.pay hy k r)).add (hm.option_pay hz h k r)

theorem update_int (hm : p.Weights G) (hw : Window S) (hg : Graph s S g)
    (ht : Pay T) (hf : Pay F) (hy : Pay Y) (hz : Pay Z) (h : Bool) (k r : ℝ) :
    (∫ x in S, p.update k r G h T F Y Z (x,g x)) = (∫ x in S, T (x,g x)) +
      (∫ x in S, p.liftH k r G F (x,g x)) + (∫ x in S, p.liftD k r G Y (x,g x)) +
        (∫ x in S, p.optionW k r G h Z (x,g x)) := by
  have hh : Pay (p.liftH k r G F) := hm.high.pay hf k r
  have hd : Pay (p.liftD k r G Y) := hm.mid.pay hy k r
  unfold update
  rw [integral_add (graph_int hw hg ((ht.add hh).add hd))
      (graph_int hw hg (hm.option_pay hz h k r)),
    integral_add (graph_int hw hg (ht.add hh)) (graph_int hw hg hd),
    integral_add (graph_int hw hg ht) (graph_int hw hg hh)]

private theorem rearrange {U v e c d f m n o : ℝ} :
    U*(e*v) + U*(c+m*v) + U*(d+n*v) + U*(f+o*v) =
    U*(c+d+f+(e+m+n+o)*v) := by ring

theorem Market.advance_credit (hm : p.Market k r G) (hb : p.Budget) (hu : 0 ≤ U)
    (ht : Pay T) (hf : Pay F) (hy : Pay Y) (hz : Pay Z)
    (hst : p.Stop U T) (hc : p.Credit k r G U true F)
    (hd : p.Credit k r G U false Y) (hz' : Bound p.sw Z (U*p.cw) (U*p.rw)) (h : Bool) :
    p.Credit k r G U h (p.update k r G h T F Y Z) := by
  intro S hw g hg
  rw [update_int hm.toWeights hw hg ht hf hy hz]
  have he := add_le_add (add_le_add (add_le_add (hst _ hw _ hg.cont)
    (hm.high_step hb hw hg hf hc hu)) (hm.mid_step hb hw hg hy hd hu))
    (hm.optional hb hw hg hz hz' hu)
  rw [rearrange] at he
  apply he.trans
  exact mul_le_mul_of_nonneg_left ((add_le_add (hm.combine hb hw k r) le_rfl).trans
    (hm.balance hb hw k r h)) hu

/-- Sum over all paths with fewer than n complete blocks. The argument T
is the payment at the stopping date. -/
def series (p : Row) (k r : ℝ) (G : ℝ → ℝ) (T : Point → ℝ) : ℕ → Bool → Point → ℝ
  | 0, _ => fun _ => 0
  | n+1, h => p.update k r G h T (series p k r G T n true)
      (series p k r G T n false) (p.liftH k r G (series p k r G T n true))

theorem Weights.series_pay (hw : p.Weights G) (ht : Pay T)
    (k r : ℝ) (n : ℕ) (h : Bool) : Pay (p.series k r G T n h) := by
  induction n generalizing h with
  | zero => exact pay_const le_rfl
  | succ n ih =>
    exact hw.update_pay ht (ih true) (ih false) (hw.high.pay (ih true) k r) h k r

theorem zero_credit (hw : p.Weights G) (hb : p.Budget) (hu : 0 ≤ U)
    (k r : ℝ) (h : Bool) : p.Credit k r G U h (fun _ => 0) := by
  intro S _ _ _
  rw [integral_zero]
  exact mul_nonneg hu (add_nonneg (integral_nonneg (hw.pay hb k r).nn) (hb.res_nn h))

theorem Market.sum (hm : p.Market k r G) (hb : p.Budget) (hu : 0 ≤ U)
    (ht : Pay T) (hst : p.Stop U T) (n : ℕ) (h : Bool) :
    p.Credit k r G U h (p.series k r G T n h) := by
  induction n generalizing h with
  | zero => exact zero_credit hm.toWeights hb hu k r h
  | succ n ih =>
    have hf := hm.series_pay ht k r n true
    exact hm.advance_credit hb hu ht hf (hm.series_pay ht k r n false)
      (hm.high.pay hf k r) hst (ih true) (ih false) (hm.after_weak hb hf (ih true) hu) h

theorem Market.sum_period (hm : p.Market k r G) (hb : p.Budget) (hu : 0 ≤ U)
    (ht : Pay T) (hst : p.Stop U T) (n : ℕ) (x : ℝ) :
    (∫ y in Ioo 0 1, p.series k r G T n true (y,x)) ≤ U * (p.q+p.ω+p.rh) := by
  have hh := (hm.sum hb hu ht hst n true).avg hm hu (Ioo 0 1) (window_Ioo _ _)
    _ (graph_const hb.sh0 x _)
  simpa [residual, mul_add, add_assoc] using hh

end Row

end StandardMapModerateThreshold.Flow

/-!
## Reflected restrictions of the next phase at a mark
-/

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal

variable {k r a b c L C R : ℝ} {f : ℝ → ℝ} {F : Point → ℝ}

theorem rad_period (k r x : ℝ) (n : ℤ) : rad k r (x+n) = rad k r x := by
  rw [rad,A,period_V]; rfl

theorem phi_period (k x : ℝ) (n : ℤ) : phi k (x+n) = phi k x + 2*n := by
  unfold phi
  rw [show 2*π*(x+n) = 2*π*x+n*(2*π) by ring,sin_add_int_mul_two_pi]
  ring

def Cyclic (F : Point → ℝ) : Prop :=
  ∀ x y (m n : ℤ), F (x+m,y+n) = F (x,y)

theorem Cyclic.step (hf : Cyclic F) (k r : ℝ) (P : Set ℝ) (G : ℝ → ℝ) :
    Cyclic (send k r P G F) := by
  intro x y m n
  change P.indicator G (rad k r (x+m)) * F (phi k (x+m)-(y+n),x+m) =
    P.indicator G (rad k r x) * F (phi k x-y,x)
  rw [rad_period,phi_period,show phi k x + 2*m - (y+n) = phi k x - y + ↑(2*m-n) by
    push_cast; ring,hf _ _ (2*m-n) m]

theorem Cyclic.period (hf : Cyclic F) (x : ℝ) : Function.Periodic (fun y => F (y,x)) 1 :=
  fun y => by simpa using hf y x 1 0

theorem oo_eq (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in Ioo a b, f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab,setIntegral_congr_set Ioo_ae_eq_Ioc]

theorem reflect_period (hp : Function.Periodic f 1) (c : ℝ) :
    (∫ y in Ioo 0 1, f y) = ∫ x in Ioo 0 1, f (c-x) := by
  rw [oo_eq zero_le_one,oo_eq zero_le_one,intervalIntegral.integral_comp_sub_left,sub_zero]
  simpa using hp.intervalIntegral_add_eq 0 (c-1)

theorem Pay.interval (h : Pay f) (u v : ℝ) : IntervalIntegrable f volume u v :=
  intervalIntegrable_iff.mpr (h.int_on measure_uIoc_lt_top.ne)

theorem half_sum (h : Pay f) :
    (∫ x in Ioo 0 1, f x) = (∫ x in Ioo 0 (1/2), f x) + (∫ x in Ioo (1/2) 1, f x) := by
  have h₀ : (0:ℝ) ≤ 1/2 := by norm_num
  have h₁ : (1:ℝ)/2 ≤ 1 := by norm_num
  rw [oo_eq zero_le_one,oo_eq h₀,oo_eq h₁,
    intervalIntegral.integral_add_adjacent_intervals (h.interval _ _) (h.interval _ _)]

theorem fold_window (c : ℝ)
    (hb : ∀ S, Window S → (∫ y in S, f y) ≤ C * volume.real S + R)
    {S : Set ℝ} (h : Window S) : (∫ x in S, f (c-x)) ≤ C * volume.real S + R := by
  obtain ⟨u,v,huv,rfl⟩ := h.as_interval
  have h₁ := sub_le_sub_left huv c
  rw [oo_eq huv,intervalIntegral.integral_comp_sub_left,← oo_eq h₁,volume_real_Ioo,
    ← show volume.real (Ioo (c-v) (c-u)) = max (v-u) 0 by
      rw [volume_real_Ioo,show c-u-(c-v)=v-u by ring]]
  exact hb _ (window_Ioo _ _)

def strip (k r L : ℝ) := rad k r ⁻¹' Iic L

theorem strip_meas (k r L : ℝ) : MeasurableSet (strip k r L) :=
  (rad_cont k r).measurable measurableSet_Iic

theorem strip_fold (hr : 0 < r) (e : Arc k a b)
    (hb : ∀ S, Window S → (∫ y in S, f y) ≤ C * volume.real S + R) (c L : ℝ) :
    (∫ x in Ioo a b, (strip k r L).indicator (fun u => f (c-u)) x) ≤
      C * (∫ x in Ioo a b, gate k r (Iic L) x) + R := by
  have ht : strip k r L = V k ⁻¹' Icc (-(L*r)) (L*r) := by
    ext x
    change |V k x| / r ≤ L ↔ _ ≤ V k x ∧ V k x ≤ _
    rw [div_le_iff₀ hr,abs_le]
  have hq : (Ioo a b ∩ strip k r L).OrdConnected := by
    rw [ht]
    exact (window_Ioo _ _).lift ordConnected_Icc
      (e.mono.imp (·.mono Ioo_subset_Icc_self) (·.mono Ioo_subset_Icc_self))
  obtain ⟨T,_,hw,he⟩ := core hq ((window_Ioo a b).bdd.subset inter_subset_left)
  have hg : gate k r (Iic L) = (strip k r L).indicator (fun _ => 1) := by
    ext x; simp [gate,strip,indicator]
  rw [hg,setIntegral_indicator (strip_meas _ _ _),setIntegral_indicator (strip_meas _ _ _),
    setIntegral_congr_set he,setIntegral_congr_set he,setIntegral_const,smul_eq_mul,mul_one]
  exact fold_window c hb hw

theorem strip_size {D : ℝ} (hk : 1550 ≤ K k) (hd : Density k r D L) (hl : 0 ≤ L) :
    (∫ x in Ioo 0 1, gate k r (Iic L) x) ≤ D * L := by
  have hh := hd.on_range hk (window_Ioo 0 1) (cost_period hk) (le_refl 0) le_rfl
    ((gate_pay k r (measurableSet_Iic (a := L))).int_on measure_Ioo_lt_top.ne)
    (integrableOn_const (C := (1:ℝ)) measure_Ioc_lt_top.ne) (fun _ _ => zero_le_one)
    (by intro x _ hx; simp [gate,hx.2])
    (by intro x _ ht hx; simp [gate,show ¬rad k r x ≤ L from fun hu => hx ⟨ht,hu⟩])
  rwa [setIntegral_const,smul_eq_mul,volume_real_Ioc,sub_zero,max_eq_left hl,
    mul_one,span_period,mul_one] at hh

theorem restrict_reflected {D : ℝ} (hk : 1550 ≤ K k) (hd : Density k r D L) (hl : 0 ≤ L)
    (hf : Pay f) (hp : Function.Periodic f 1) (hc : 0 ≤ C)
    (hb : ∀ S, Window S → (∫ y in S, f y) ≤ C * volume.real S + R) (c : ℝ) :
    (∫ y in Ioo 0 1, {u | rad k r (c-u) ≤ L}.indicator f y) ≤ C * (D * L) + 2*R := by
  have hper : Function.Periodic ({u | rad k r (c-u) ≤ L}.indicator f) 1 := by
    intro y
    have he : rad k r (c-(y+1)) = rad k r (c-y) := by
      simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using rad_period k r (c-y) (-1)
    simp only [indicator,mem_ofPred_eq,he,hp y]
  have he : (fun x => {u | rad k r (c-u) ≤ L}.indicator f (c-x)) =
      (strip k r L).indicator (fun x => f (c-x)) := by
    ext x; simp [indicator,strip]
  have hi : Pay ((strip k r L).indicator (fun x => f (c-x))) := (hf.comp (measurable_const.sub measurable_id)).ind (strip_meas k r L)
  have h₁ := strip_size hk hd hl
  rw [half_sum (gate_pay k r measurableSet_Iic)] at h₁
  rw [reflect_period hper c,he,half_sum hi]
  apply (add_le_add (strip_fold hd.scale (first_arc_above hk) hb c L)
    (strip_fold hd.scale (second_arc_above hk) hb c L)).trans
  linarith only [mul_le_mul_of_nonneg_left h₁ hc]

end StandardMapModerateThreshold.Flow

/-!
## First-step prices at the two kinds of marks
-/

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal

namespace Row

variable {p : Row} {k r t a B C R U : ℝ} {G : ℝ → ℝ} {S P : Set ℝ} {F : Point → ℝ}
variable {T Y : Point → ℝ}

theorem series_cyclic (ht : Cyclic T) (p : Row) (k r : ℝ) (G : ℝ → ℝ)
    (n : ℕ) (h : Bool) : Cyclic (p.series k r G T n h) := by
  induction n generalizing h with
  | zero => intro x y m i; rfl
  | succ n ih =>
    intro x y m i
    have hh : Cyclic (p.liftH k r G (p.series k r G T n true)) := (ih true).step _ _ _ _
    have hd : Cyclic (p.liftD k r G (p.series k r G T n false)) := (ih false).step _ _ _ _
    have hw : Cyclic (p.optionW k r G h (p.liftH k r G (p.series k r G T n true))) := by
      cases h
      · intro x y m i; rfl
      exact hh.step _ _ _ _
    rw [series,update,update,ht x y m i,hh x y m i,hd x y m i,hw x y m i]

theorem toll_zero (k r : ℝ) (P : Set ℝ) (G : ℝ → ℝ) :
    toll k r P G 0 = baseCost k r P G := by
  ext x
  simp [toll,baseCost,indicator,rate,extra]

theorem flat_send (htk : Ticket P a B G) (ha : 0 < a) (hr : 1 ≤ r) (hw : Window S)
    {δ : ℝ} (hco : Cost k S δ) (ht : 1/a ≤ t)
    (hf : Pay F) (hb : Bound t F (U*C) (U*R)) (hu : 0 ≤ U)
    (hc : 0 ≤ C) (hR : 0 ≤ R) (x : ℝ) :
    (∫ y in S, send k r P G F (y,x)) ≤ U *
      (C * (∫ y in S, baseCost k r P G y) + edgeCost a B 0 R * span S δ) := by
  have he := scaled_send htk le_rfl ha hr hw (graph_const le_rfl x _) hco
    (by rwa [sub_zero] : 1/(a-0) ≤ t) hf hb hu hc hR
  rwa [toll_zero] at he

def direct (p : Row) := p.B * (p.d*p.id) + edgeCost p.j p.V 0 p.rd
def shifted (p : Row) := (p.B*p.B + edgeCost p.l p.B 0 p.rh)*(p.d*p.l)
  + 2*(edgeCost p.l p.B 0 p.rh*δ₀)

theorem Market.first_D (hm : p.Market k r G) (hb : p.Budget) (hu : 0 ≤ U)
    (hf : Pay F) (hc : p.Credit k r G U false F) (x : ℝ) :
    (∫ y in Ioo 0 1, p.liftD k r G F (y,x)) ≤ U*p.direct := by
  have hj := hb.sdj
  have ht : 1/p.j ≤ p.sd :=
    (one_div_le_one_div_of_le (sub_pos.mpr hj) (sub_le_self _ hb.sd0)).trans hb.dD
  have hw := window_Ioo 0 1
  have hco := cost_period hm.large
  have he := flat_send hm.mid hb.jpos hm.scale hw hco ht hf
    (hc.cap hb hm.toWeights hu) hu hm.high.cap hb.rd0 x
  have hd := hm.mid.low_mass hm.density hm.large hb.jpos.le le_rfl hw hco
  rw [span_period,mul_one] at he hd
  apply he.trans
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (hd.trans (mul_le_mul_of_nonneg_left hm.mid_price hm.density.pos.le))
      hm.high.cap) le_rfl) hu

theorem Market.first_H (hm : p.Market k r G) (hb : p.Budget) (hu : 0 ≤ U)
    (hf : Pay F) (hc : p.Credit k r G U true F) (x : ℝ) :
    let E := edgeCost p.l p.B 0 p.rh
    ∀ S, Window S → (∫ y in S, p.liftH k r G F (y,x)) ≤
      U * (p.B*p.B+E) * volume.real S + U*(E*δ₀) := by
  intro E S hw
  have ht : 1/p.l ≤ p.sh :=
    (one_div_le_one_div_of_le (sub_pos.mpr hb.swl) (sub_le_self _ hb.sw0)).trans hb.wH
  have he := flat_send hm.high hb.lpos hm.scale hw (cost hm.large hw (le_refl δ₀))
    ht hf (hc.cap hb hm.toWeights hu) hu hm.high.cap hb.rh0 x
  have hh : (∫ y in S, baseCost k r p.H G y) ≤ volume.real S * p.B := by
    rw [← smul_eq_mul,← setIntegral_const]
    apply setIntegral_mono_on ((hm.high.base_pay k r).int_on hw.vol) (integrableOn_const hw.vol)
      hw.op.measurableSet
    intro y _
    by_cases hy : rad k r y ∈ p.H
    · rw [baseCost,indicator_of_mem hy]; exact (hm.high.price _ hy).2
    rw [baseCost,indicator_of_notMem hy]; exact hm.high.cap
  apply (he.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hh hm.high.cap) le_rfl) hu)).trans
  unfold span E
  simp only [residual,ite_true]
  exact le_of_eq (by ring)

def past (p : Row) (k r : ℝ) := {z : Point | rad k r (phi k z.2 - z.1) ≤ p.l}

theorem past_meas (p : Row) (k r : ℝ) : MeasurableSet (p.past k r) :=
  (isClosed_le ((rad_cont k r).comp (((cont_phi k).comp continuous_snd).sub continuous_fst))
    continuous_const).measurableSet

def start2 (p : Row) (k r : ℝ) (G : ℝ → ℝ) (T F Y : Point → ℝ) (z : Point) :=
  T z + p.liftD k r G Y z + (p.past k r).indicator (p.liftH k r G F) z

theorem Weights.start_pay (hw : p.Weights G) (ht : Pay T)
    (hf : Pay F) (hy : Pay Y) (k r : ℝ) : Pay (p.start2 k r G T F Y) :=
  (ht.add (hw.mid.pay hy k r)).add ((hw.high.pay hf k r).ind (p.past_meas k r))

theorem Market.first_shifted (hm : p.Market k r G) (hb : p.Budget) (hu : 0 ≤ U)
    (hf : Pay F) (hp : Cyclic F) (hc : p.Credit k r G U true F) (x : ℝ) :
    (∫ y in Ioo 0 1, (p.past k r).indicator (p.liftH k r G F) (y,x)) ≤ U*p.shifted := by
  have hi : Pay (fun y => p.liftH k r G F (y,x)) :=
    (hm.high.pay hf k r).comp (measurable_id.prodMk measurable_const)
  have hh : 0 ≤ edgeCost p.l p.B 0 p.rh :=
    mul_nonneg (by norm_num) (mul_nonneg (div_nonneg hm.high.cap
      (by rw [sub_zero]; exact hb.lpos.le)) hb.rh0)
  have hq : Cyclic (p.liftH k r G F) := hp.step _ _ _ _
  have hs := restrict_reflected hm.large hm.density hb.lpos.le hi (hq.period x)
    (mul_nonneg hu (add_nonneg (mul_self_nonneg _) hh))
    (hm.first_H hb hu hf hc x) (phi k x)
  have he : (fun y => (p.past k r).indicator (p.liftH k r G F) (y,x)) =
      {y | rad k r (phi k x - y) ≤ p.l}.indicator (fun y => p.liftH k r G F (y,x)) := by
    ext y; by_cases hx : rad k r (phi k x - y) ≤ p.l <;> simp [indicator,past,hx]
  rw [he]
  apply hs.trans
  unfold shifted
  exact le_of_eq (by ring)

def secondary (p : Row) := p.entry+p.direct+p.shifted

theorem Market.first_two (hm : p.Market k r G) (hb : p.Budget) (hu : 0 ≤ U)
    (ht : Pay T) (hf : Pay F) (hy : Pay Y) (hp : Cyclic F)
    (hc : p.Credit k r G U true F) (hd : p.Credit k r G U false Y) (x : ℝ)
    (ht' : (∫ y in Ioo 0 1, T (y,x)) ≤ U*p.entry) :
    (∫ y in Ioo 0 1, p.start2 k r G T F Y (y,x)) ≤ U*p.secondary := by
  have h₁ : Pay (p.liftD k r G Y) := hm.mid.pay hy k r
  have h₂ : Pay ((p.past k r).indicator (p.liftH k r G F)) :=
    (hm.high.pay hf k r).ind (p.past_meas k r)
  have hi {F : Point → ℝ} (hh : Pay F) :=
    graph_int (window_Ioo 0 1) (graph_const le_rfl x _) hh
  unfold start2 secondary
  rw [integral_add (hi (ht.add h₁)) (hi h₂),integral_add (hi ht) (hi h₁),mul_add,mul_add]
  exact add_le_add (add_le_add ht' (hm.first_D hb hu hy hd x))
    (hm.first_shifted hb hu hf hp hc x)

end Row

end StandardMapModerateThreshold.Flow
