module

public import StandardMapModerateThreshold.Gate.Slice

/-!
# Charging the high branch only above its cutoff
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Gate

open Flow hiding level
open Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z s t a b r L B d u : ℝ} {f h : ℝ → ℝ} {F : Point → ℝ}
variable {p : Policy} {W : ℝ → ℝ} {m : ℝ}

theorem narrow_density (hk : 1550 ≤ K k) : Density k (unit k) 0.000465 720 := by
  apply density_test (c := 0.466) (t := 0.884) (by linarith only [hk])
    (unit_pos hk) (by norm_num) (by norm_num)
  · linarith only [(unit_compare hk).1,unit_large hk]
  · norm_num
  linarith only [(unit_compare hk).1,unit_large hk]

theorem radial_shell (l : Law p k W) (h : Test k 0.02 F m r)
    (hd : Density k (unit k) d b) (hb : 54 ≤ b) (hc : 0 ≤ d)
    (x : ℝ) :
    (∫ y in Ioo 0 1, {z | level k (0-z) ≤ b}.indicator
      (fun z => p.liftH k W F (z,x)) y) ≤ toll m r * (d*(b-54)) + 0.085*r := by
  have hs : Ioc (54:ℝ) b ⊆ p.H := by rw [Policy.H,l.shared.l]; exact Ioc_subset_Ioi_self
  have ht : Ticket (Ioc 54 b) 54 p.B W :=
    ⟨ordConnected_Ioc,fun _ hv => hv.1.le,l.top.cap,l.top.meas,
      l.top.anti.mono hs,fun _ hv => l.top.price _ (hs hv)⟩
  have hw := window_Ioo (0:ℝ) 1
  have hm := h.pos
  have hr := h.fee
  have hg := constant (k := k) (by linarith only [l.large]) le_rfl x (Ioo 0 1)
  have hi := (ht.low_mass hd l.large (by norm_num) le_rfl hw (cost_period l.large))
  have hu : (∫ u in Ioc 54 b, W u) ≤ (b-54)*1.129 := by
    have he := setIntegral_mono_on ht.int
      (integrableOn_const (measure_Ioc_lt_top (μ:=volume) (a:=(54:ℝ)) (b:=b)).ne)
      measurableSet_Ioc (fun u h => (ht.price u h).2.trans l.shared.B)
    rwa [setIntegral_const,smul_eq_mul,volume_real_Ioc,max_eq_left (sub_nonneg.mpr hb)] at he
  have he := h.cost l.large ht (by norm_num) le_rfl (by norm_num) (by norm_num) hw
    (cost_period l.large) hg
  have hf := h.live.send l.top k
  have hh : Pay (fun y => p.liftH k W F (y,x)) :=
    hf.toPay.comp (measurable_id.prodMk measurable_const)
  have hh' := hh.ind (isClosed_le ((level_cont k).comp
    (continuous_const.sub continuous_id)) (continuous_const (y := b))
      (f := fun y => level k (0-y))).measurableSet
  apply le_trans _ (he.trans ?_)
  · refine integral_mono (hh'.int_on measure_Ioo_lt_top.ne)
      (graph_int hw hg.toGraph (ht.pay h.pay k (unit k))) ?_
    intro y
    dsimp only
    by_cases hz : level k (0-y) ≤ b
    · rw [indicator_of_mem (show y ∈ {z | level k (0-z) ≤ b} from hz)]
      rw [phase_even] at hz
      have hz' : level k y ∈ p.H ↔ level k y ∈ Ioc 54 b := by
        rw [Policy.H,l.shared.l,mem_Ioi,mem_Ioc]
        exact (and_iff_left hz).symm
      simp only [liftH,send,indicator,show rad k (unit k) y = level k y from rfl,hz',le_refl]
    rw [indicator_of_notMem (show y ∉ {z | level k (0-z) ≤ b} from hz)]
    exact (ht.pay h.pay k (unit k)).nn _
  rw [span_period,mul_one] at hi
  rw [span_period,mul_one,ArcStep.price]
  have h₁ := mul_le_mul_of_nonneg_right (hi.trans (mul_le_mul_of_nonneg_left hu hc)) hm
  have h₂ := mul_le_mul_of_nonneg_right l.shared.B hr
  unfold toll
  have hx := mul_nonneg hc (sub_nonneg.mpr hb)
  linarith only [h₁,h₂,mul_nonneg hm hx,mul_nonneg hr hx,hr]

theorem shell_inner (l : Law p k W) (h : Test k 0.02 F m r)
    (hx : level k x ∈ Ioc 0.05 (2/3)) :
    slice k (p.liftH k W F) x ≤
      toll m r * (0.000465*(36/level k x)) + 0.086*r +
    (toll m r * (0.000465*(36/level k x-54)) + 0.085*r) := by
  let a := 36 / level k x
  let f (y : ℝ) := p.liftH k W F (y,x)
  let L (c : ℝ) := {y | level k (c-y) ≤ a}
  have hp : 0 < level k x := lt_trans (by norm_num) hx.1
  have ha : 54 ≤ a := (le_div_iff₀ hp).mpr (by linarith only [hx.2])
  have hb : a ≤ 720 := (div_le_iff₀ hp).mpr (by linarith only [hx.1])
  have hn := le_trans (by norm_num : (0:ℝ) ≤ 54) ha
  have hd := Row.density_mono (narrow_density l.large) hb
  have hf : Live (p.liftH k W F) := h.live.send l.top k
  have hi : Pay f := hf.toPay.comp (measurable_id.prodMk measurable_const)
  have hj (c : ℝ) : IntegrableOn ((L c).indicator f) (Ioo 0 1) :=
    (hi.ind (isClosed_le ((level_cont k).comp
      (continuous_const.sub continuous_id)) continuous_const).measurableSet).int_on
      measure_Ioo_lt_top.ne
  refine le_trans ?_ (add_le_add (reflected l h x (phi k x) hd hn)
    (radial_shell l h hd ha (by norm_num) x))
  rw [← integral_add (hj (phi k x)) (hj 0)]
  have hg := constant (k := k) (by linarith only [l.large]) le_rfl x (Ioo 0 1)
  refine integral_mono (graph_int (window_Ioo _ _) hg.toGraph
    (hf.toPay.ind (zone_meas k))) (Integrable.add (hj (phi k x)) (hj 0)) ?_
  intro y
  change (zone k).indicator (p.liftH k W F) (y,x) ≤
    (L (phi k x)).indicator f y + (L 0).indicator f y
  have hnn (c : ℝ) := indicator_nonneg (s := L c) (fun u _ => hi.nn u) y
  by_cases hz : (y,x) ∈ zone k
  · have hs : y ∈ L (phi k x) ∨ y ∈ L 0 := by
      change level k (phi k x-y) ≤ a ∨ level k (0-y) ≤ a
      rw [phase_even]
      rcases hz with he|he|he|he|he
      · exact False.elim (hx.1.not_ge he)
      · exact .inl (le_trans he ha)
      · exact .inr (le_trans he ha)
      · exact .inl ((le_div_iff₀ hp).mpr (by rw [mul_comm]; exact le_of_lt he))
      exact .inr ((le_div_iff₀ hp).mpr (by rw [mul_comm]; exact le_of_lt he))
    rw [indicator_of_mem hz]
    rcases hs with h'|h'
    · rw [indicator_of_mem h']
      exact le_add_of_nonneg_right (hnn _)
    rw [indicator_of_mem h']
    exact le_add_of_nonneg_left (hnn _)
  rw [indicator_of_notMem hz]
  exact add_nonneg (hnn _) (hnn _)

end StandardMapModerateThreshold.Gate

/-!
## An integrated bound at the first high, in both directions
-/

namespace StandardMapModerateThreshold.Gate

open Flow hiding level
open Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z t a b r u v : ℝ} {g h : ℝ → ℝ} {F : Point → ℝ}
variable {p : Policy} {W : ℝ → ℝ} {m : ℝ}

def segment (a : ℝ) := (Ioc (0.05:ℝ) a).indicator (fun _ => (1:ℝ))

theorem segment_int (a : ℝ) : IntegrableOn (segment a) (Ioc 0 5.65) :=
  (integrableOn_const measure_Ioc_lt_top.ne).indicator measurableSet_Ioc

theorem segment_sum (ha : 0.05 ≤ a) (hh : a ≤ 5.65) :
    (∫ v in Ioc (0:ℝ) 5.65, segment a v) = a - 0.05 := by
  have hs : Ioc (0.05:ℝ) a ⊆ Ioc 0 5.65 := Ioc_subset_Ioc (by norm_num) hh
  rw [segment,setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right hs,
    setIntegral_const,volume_real_Ioc,max_eq_left (sub_nonneg.mpr ha),smul_eq_mul,mul_one]

def tax (a b c m r : ℝ) (u : ℝ) :=
  if u ≤ 0.05 then (1.001*m+0.128*r) * (1550*tip u)
  else if u ≤ 2/3 then
    (a)*under u + (b)*(1550*tip u)
  else (c)*(1550*tip u)

variable {c : ℝ}

theorem tax_nn (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hm : 0 ≤ m) (hr : 0 ≤ r) (u : ℝ) (hu : 0 < u) : 0 ≤ tax a b c m r u := by
  have hp := tip_nn u
  unfold tax under
  split_ifs <;> positivity

theorem tax_cap (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hm : 0 ≤ m) (hr : 0 ≤ r) :
    IntegrableOn (tax a b c m r) (Ioc 0 5.65) ∧
    0.000413 * (∫ u in Ioc 0 5.65, tax a b c m r u) ≤ (1.001*m+0.128*r)*0.049 + b*0.531 + c*3.88 + a*2.28 := by
  have hi {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 5.65) :
      IntegrableOn (fun x => 1550*tip x) (Ioc a b) := Integrable.const_mul (tip_int ha hb) _
  have hi₀ := hi le_rfl (by norm_num : (0.05:ℝ) ≤ 5.65)
  have hi₁ := hi (by norm_num : (0:ℝ) ≤ 0.05) (by norm_num : (2/3:ℝ) ≤ 5.65)
  have hi₂ := hi (by norm_num : (0:ℝ) ≤ 2/3) le_rfl
  have hr' := (reciprocal (by norm_num : (0:ℝ) < 0.05)
    (by norm_num : (0.05:ℝ) ≤ 2/3) (by norm_num)).1
  have he₀ : EqOn (tax a b c m r) (fun u => (1.001*m+0.128*r)*(1550*tip u)) (Ioc 0 0.05) :=
    fun _ hu => ite_eq_left hu.2
  have he₁ : EqOn (tax a b c m r) (fun u => (a)*under u +
      (b)*(1550*tip u)) (Ioc 0.05 (2/3)) := by
    intro u hu; simp only [tax,ite_eq_right hu.1.not_ge,ite_eq_left hu.2]
  have he₂ : EqOn (tax a b c m r) (fun u => (c)*(1550*tip u))
      (Ioc (2/3) 5.65) := by
    intro u hu
    simp only [tax,ite_eq_right hu.1.not_ge,ite_eq_right ((by norm_num : (0.05:ℝ) < 2/3).trans hu.1).not_ge]
  have hj₀ : IntegrableOn (tax a b c m r) (Ioc 0 0.05) :=
    IntegrableOn.congr_fun (Integrable.const_mul hi₀ _) he₀.symm measurableSet_Ioc
  have hj₁ : IntegrableOn (tax a b c m r) (Ioc 0.05 (2/3)) :=
    IntegrableOn.congr_fun (Integrable.add (Integrable.const_mul hr' _)
      (Integrable.const_mul hi₁ _)) he₁.symm measurableSet_Ioc
  have hj₂ : IntegrableOn (tax a b c m r) (Ioc (2/3) 5.65) :=
    IntegrableOn.congr_fun (Integrable.const_mul hi₂ _) he₂.symm measurableSet_Ioc
  rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (0:ℝ) ≤ 0.05) (by norm_num : (0.05:ℝ) ≤ 5.65),
    ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0.05:ℝ) ≤ 2/3) (by norm_num : (2/3:ℝ) ≤ 5.65)]
  refine ⟨hj₀.union (hj₁.union hj₂),?_⟩
  rw [setIntegral_union (Disjoint.mono_right (by
    rw [Ioc_union_Ioc_eq_Ioc (by norm_num : (0.05:ℝ) ≤ 2/3) (by norm_num : (2/3:ℝ) ≤ 5.65)]) (Ioc_disjoint_Ioc_of_le le_rfl))
    (measurableSet_Ioc.union measurableSet_Ioc) hj₀ (hj₁.union hj₂),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hj₁ hj₂,
    setIntegral_congr_fun measurableSet_Ioc he₀,setIntegral_congr_fun measurableSet_Ioc he₁,
    setIntegral_congr_fun measurableSet_Ioc he₂,integral_add (Integrable.const_mul hr' _)
      (Integrable.const_mul hi₁ _)]
  simp only [integral_const_mul]
  have h₀ := mul_le_mul_of_nonneg_left tiny
    (by positivity : 0 ≤ 1.001*m+0.128*r)
  have h₁ := mul_le_mul_of_nonneg_left inner (by positivity : 0 ≤ b)
  have h₂ := mul_le_mul_of_nonneg_left broad_tip
    (by positivity : 0 ≤ c)
  have h₃ := mul_le_mul_of_nonneg_left weight (by positivity : 0 ≤ a)
  simp only [integral_const_mul] at h₀ h₁ h₂ h₃ ⊢
  linarith only [h₀,h₁,h₂,h₃,hm,hr]

/-- Pointwise reduction of the one-dimensional envelope, supported above
the small cutoff, for the entrance estimate. -/
structure Reduction (g : ℝ → ℝ) (a c δ : ℝ) : Prop where
  int : IntegrableOn g (Ioc 0 5.65)
  min : δ ≤ 0.000413 * (1550*1.176 * (∫ z in Ioc (0:ℝ) 5.65, g z))
  low : ∀ v, v ≤ 0.05 → g v = 0
  nn : ∀ v, 0.05 < v → 0 ≤ g v
  inner : ∀ v, 0.05 < v → v ≤ 2/3 → g v*v ≤ a
  outer : ∀ v, 2/3 < v → g v ≤ c

variable {δ : ℝ}

def refund (g : ℝ → ℝ) (v : ℝ) := (1550 * 1.176) * g v

theorem refund_le (hg : Reduction g a c δ) (hx : 0.05 < v) :
    refund g v ≤ 1550 * tip v * g v := by
  have h0 : 1.176 ≤ tip v := boost_min (by norm_num) (by norm_num) _ _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0 (by norm_num)) (hg.nn v hx)

theorem net_nn (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hg : Reduction g a c δ) (v : ℝ) (hv : 0 < v) :
    0 ≤ tax a b c m r v - refund g v := by
  rcases le_or_gt v 0.05 with h|h
  · rw [refund,hg.low v h,mul_zero,sub_zero]
    exact tax_nn ha hb hc hm hr _ hv
  have hn := mul_nonneg (by norm_num : (0:ℝ) ≤ 1550) (tip_nn v)
  apply sub_nonneg.mpr
  apply (refund_le hg h).trans
  rw [tax,ite_eq_right h.not_ge]
  split
  next ht =>
    have hu : g v ≤ a / v := (le_div_iff₀ hv).mpr (hg.inner v h ht)
    apply le_add_of_le_of_nonneg _ (mul_nonneg hb hn)
    exact (mul_le_mul_of_nonneg_left hu hn).trans_eq (by unfold under; ring)
  next ht =>
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hg.outer v (lt_of_not_ge ht)) hn

theorem tax_bound (l : Law p k W) (h : Test k 0.02 F m r) (i : ℕ)
    (he : Reduction g a c δ) (hx : level k x ∈ Ioc (0:ℝ) 5.65)
    (hin : level k x ∈ Ioc 0.05 (2/3) →
      slice k (p.liftH k W F) x + g (level k x) ≤ a/level k x+b)
    (hout : level k x ∈ Ioc (2/3) 5.65 →
      slice k (p.liftH k W F) x + g (level k x) ≤ c) :
    ink k i x * slice k (p.liftH k W F) x ≤ tax a b c m r (level k x) - refund g (level k x) := by
  have hu := ink_le k x i
  have hp : 0 ≤ slice k (p.liftH k W F) x := integral_nonneg
    (fun y => indicator_nonneg (fun _ _ => (h.live.send l.top k).nn _) _)
  have ht := mul_nonneg (by norm_num : (0:ℝ) ≤ 1550) (tip_nn (level k x))
  rw [tax]
  split
  next h₀ =>
    rw [refund,he.low _ h₀,mul_zero,sub_zero,mul_comm]
    exact mul_le_mul (slice_all l h x) hu (ink_pay k i |>.nn _) (by
      have := h.pos; have := h.fee; positivity)
  next h₀ =>
    apply le_sub_iff_add_le.mpr
    apply (add_le_add (mul_le_mul_of_nonneg_right hu hp) (refund_le he (lt_of_not_ge h₀))).trans
    rw [← mul_add]
    split
    next h₁ =>
      refine (mul_le_mul_of_nonneg_left (hin ⟨lt_of_not_ge h₀,h₁⟩) ht).trans_eq ?_
      unfold under
      ring
    next h₁ =>
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (hout ⟨lt_of_not_ge h₁,hx.2⟩) ht

theorem slice_eq (k x : ℝ) (i : ℕ) (F : Point → ℝ) :
    (∫ y in Ioo 0 1, start k i (y,x) * F (y,x)) = ink k i x * slice k F x := by
  unfold slice
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases he : (y,x) ∈ zone k <;> simp [start,he,rev,stamp]

structure Rates (p : Policy) (k : ℝ) (W : ℝ → ℝ) (u v : ℝ) : Prop where
  nonneg : 0 ≤ u
  fee : 0 ≤ v
  bound : ∀ {F m r}, Test k 0.02 F m r →
    ∃ a b c g δ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ Reduction g a c δ ∧
      (1.001*m+0.128*r)*0.049 + b*0.531 + c*3.88 + a*2.28 - δ ≤ u*m+v*r ∧
      (∀ x, level k x ∈ Ioc 0.05 (2/3) → slice k (p.liftH k W F) x + g (level k x) ≤ a/level k x+b) ∧
      (∀ x, level k x ∈ Ioc (2/3) 5.65 → slice k (p.liftH k W F) x + g (level k x) ≤ c)

theorem Rates.high (l : Law p k W) (τ : Rates p k W u v) (i : ℕ) :
    Dual k 0.02 (outH p k W (start k i)) u v := by
  have hi := start_live k i
  refine ⟨hi.high l,τ.nonneg,τ.fee,?_⟩
  intro F m r h
  have hh : Live (p.liftH k W F) := h.live.send l.top k
  have hf := hi.mul hh
  have ht : Integrable (start k i*p.liftH k W F)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (0:ℝ) 1))) :=
    hf.toPay.int aemeasurable_id
  rw [high_adj l hi h.live]
  change (∫ z, (start k i * p.liftH k W F) (lift z) ∂OAI.StandardMapEntropy.area) ≤ _
  rw [transfer_integral hf.toPay hf.period]
  obtain ⟨a,b,c,g,δ,ha,hb,hc,hg,hr,hin,hout⟩ := τ.bound h
  have hv := tax_cap ha hb hc h.pos h.fee
  have hd : IntegrableOn (refund g) (Ioc 0 5.65) := hg.int.const_mul _
  have hi' : IntegrableOn (fun z => tax a b c m r z - refund g z) (Ioc 0 5.65) :=
    hv.1.sub hd
  have hu : 0.000413 * (∫ z in Ioc (0:ℝ) 5.65, tax a b c m r z - refund g z) ≤ u*m+v*r := by
    rw [integral_sub hv.1 hd]
    unfold refund
    rw [integral_const_mul]
    linarith only [hv.2,hr,hg.min]
  have he := (density l.large).on_range l.large (window_Ioo _ _) (cost_period l.large)
    le_rfl (by norm_num : (5.65:ℝ) ≤ 62) ht.integral_prod_right hi'
    (fun u hu => net_nn ha hb hc h.pos h.fee hg u hu.1)
  rw [← mul_one (0.000413 * _),← span_period] at hu
  refine le_trans (he ?_ ?_) hu
  · intro x _ hx
    simp only [Pi.mul_apply,slice_eq]
    exact tax_bound l h i hg hx (hin x) (hout x)
  intro x _ _ hx
  change level k x ∉ Ioc 0 5.65 at hx
  simp only [Pi.mul_apply,slice_eq,ink,indicator_of_notMem hx,zero_mul,le_refl]

theorem normal_rates (l : Law p k W) : Rates p k W 0.22 0.444 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro F m r h
  have hm := h.pos
  have hr := h.fee
  have ht : 0 ≤ toll m r := by unfold toll; positivity
  let t := toll m r
  let g := fun u => (0.02511*t)*segment (2/3) u
  have hg : Reduction g (0.000465*72*t) (t*(0.000413*54)+0.086*r) (0.01165*t) := by
    refine ⟨(segment_int _).const_mul _,?_,?_,?_,?_,?_⟩
    · unfold g
      rw [integral_const_mul,segment_sum (by norm_num) (by norm_num)]
      linarith only [ht]
    · intro v hv
      simp [g,segment,hv.not_gt]
    · intro v _
      exact mul_nonneg (mul_nonneg (by norm_num) ht)
        (indicator_nonneg (fun _ _ => zero_le_one) _)
    · intro v hv h
      rw [show g v = 0.02511*t by unfold g segment; rw [indicator_of_mem (show v ∈ Ioc (0.05:ℝ) (2/3) from ⟨hv,h⟩),mul_one]]
      linarith only [ht,mul_le_mul_of_nonneg_right h ht]
    intro v hv
    have he : g v = 0 := by simp [g,segment,hv.not_ge]
    rw [he]
    positivity
  refine ⟨_,0.171*r,_,g,_,by positivity,by positivity,by positivity,hg,?_,?_,?_⟩
  · unfold t toll; linarith only [hm,hr]
  · intro x hx
    dsimp [g]
    rw [segment,indicator_of_mem hx,mul_one]
    unfold t
    have hh := shell_inner l h hx
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  intro x hx
  have he : g (level k x) = 0 := by simp [g,segment,hx.1.not_ge]
  rw [he,add_zero]
  exact slice_outer l h hx.1.le

theorem start_high (l : Law p k W) (i : ℕ) :
    Dual k 0.02 (outH p k W (start k i)) 0.22 0.444 := (normal_rates l).high l i

end StandardMapModerateThreshold.Gate
