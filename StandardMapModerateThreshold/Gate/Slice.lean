module

public import StandardMapModerateThreshold.Signal.Dual

/-!
# Half-mark mass and the reciprocal moment between cutoffs
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Gate

open Flow hiding level
open Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x a b r u : ℝ}

def tip := boost 1.176 5.65 0.045

theorem tip_box : tip 0.05 ∈ Icc 1.454775 1.454776 :=
  box 1176000 113 1 1454775 1454776 9 200 (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem turn_box : tip (2/3) ∈ Icc 1.294713 1.294714 :=
  box 1176000 339 40 1294713 1294714 9 200 (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tip_nn (u : ℝ) : 0 ≤ tip u := (boost_pos (by norm_num) _ _ _).le

theorem tip_int (ha : 0 ≤ a) (hb : b ≤ 5.65) : IntegrableOn tip (Ioc a b) :=
  boost_integrable ha hb (by norm_num) _

theorem tall : 0.000413 * (∫ u in Ioc 0 5.65, 1550 * tip u) ≤ 4.46 := by
  rw [integral_const_mul,tip,boost_integral le_rfl (by norm_num) le_rfl (by norm_num),
    boost_high (by norm_num) le_rfl,zero_mul]
  norm_num

theorem tiny : 0.000413 * (∫ u in Ioc 0 0.05, 1550 * tip u) ≤ 0.049 := by
  have hh := tip_box.2
  unfold tip at *
  rw [integral_const_mul,boost_integral le_rfl (by norm_num) (by norm_num) (by norm_num),
    zero_mul]
  norm_num at hh ⊢
  linarith only [hh]

theorem inner : 0.000413 * (∫ u in Ioc 0.05 (2/3), 1550 * tip u) ≤ 0.531 := by
  have hh := tip_box.1
  have hl := turn_box.2
  unfold tip at *
  rw [integral_const_mul,boost_integral (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num at hh hl ⊢
  linarith only [hh,hl]

theorem broad_tip : 0.000413 * (∫ u in Ioc (2/3) 5.65, 1550 * tip u) ≤ 3.88 := by
  have hh := turn_box.1
  unfold tip at *
  rw [integral_const_mul,boost_integral (by norm_num) (by norm_num) le_rfl (by norm_num),
    boost_high (by norm_num) le_rfl]
  norm_num at hh ⊢
  linarith only [hh]

def under (u : ℝ) := 1550 * tip u / u

theorem reciprocal (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 5.65) :
    IntegrableOn under (Ioc a b) ∧
      (∫ u in Ioc a b, under u) = 1550 * (tip a-tip b) / 0.045 := by
  let c := 1.176*(5.65:ℝ)^(0.045:ℝ)
  let r := (-0.045:ℝ)-1
  have he : EqOn under (fun u => (1550*c)*u^r) (Ioc a b) := by
    intro u hu
    have hp := ha.trans hu.1
    unfold under tip
    dsimp only [r,c]
    rw [boost_split hp (hu.2.trans hb),rpow_sub_one hp.ne']
    ring
  have hi : ContinuousOn (fun x => x^r) (Icc a b) :=
    continuousOn_id.rpow_const fun x hx => .inl (ha.trans_le hx.1).ne'
  have hj := hi.intervalIntegrable_of_Icc (μ := volume) hab
  refine ⟨IntegrableOn.congr_fun (Integrable.const_mul hj.1 _) he.symm measurableSet_Ioc,?_⟩
  have hz : (0:ℝ) ∉ uIcc a b := by rw [uIcc_of_le hab]; exact fun hx => ha.not_ge hx.1
  rw [setIntegral_congr_fun measurableSet_Ioc he,integral_const_mul,
    ← intervalIntegral.integral_of_le hab,integral_rpow (.inr ⟨by norm_num [r],hz⟩),
    show r+1 = -0.045 by unfold r; ring,tip,boost_split ha (hab.trans hb),
    boost_split (ha.trans_le hab) hb]
  unfold c
  ring

theorem weight : 0.000413 * (∫ u in Ioc 0.05 (2/3), under u) ≤ 2.28 := by
  rw [(reciprocal (by norm_num) (by norm_num) (by norm_num)).2]
  norm_num
  linarith only [tip_box.2,turn_box.1]

end StandardMapModerateThreshold.Gate

/-!
## The same half-mark at either end of a gap
-/

namespace StandardMapModerateThreshold.Gate

open Flow hiding level
open Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z s r u : ℝ} {S : Set ℝ} {g h : ℝ → ℝ} {F Y : Point → ℝ}
variable {p : Policy} {W : ℝ → ℝ} {m n : ℝ}
variable {i j : ℕ}

def seam (x y z : ℝ) : Prop :=
  y ≤ 0.05 ∨ x ≤ 54 ∨ z ≤ 54 ∨ y*x < 36 ∨ y*z < 36

theorem seam_swap : seam x y z ↔ seam z y x := by unfold seam; tauto

def zone (k : ℝ) := {z : Point |
  seam (level k (phi k z.2-z.1)) (level k z.2) (level k z.1)}

theorem zone_meas (k : ℝ) : MeasurableSet (zone k) := by
  have hl := (level_cont k).comp (continuous_fst (Y := ℝ))
  have hr := (level_cont k).comp (continuous_snd (X := ℝ))
  have hp := (level_cont k).comp (((cont_phi k).comp continuous_snd).sub continuous_fst)
  exact (isClosed_le hr continuous_const).measurableSet.union
    ((isClosed_le hp continuous_const).measurableSet.union
      ((isClosed_le hl continuous_const).measurableSet.union
        ((isOpen_lt (hr.mul hp) continuous_const).measurableSet.union
          (isOpen_lt (hr.mul hl) continuous_const).measurableSet)))

theorem zone_cycle (k x y : ℝ) (i j : ℤ) : (x+i,y+j) ∈ zone k ↔ (x,y) ∈ zone k := by
  simp only [zone,mem_ofPred_eq,level,phi_period,
    show phi k y+2*j-(x+i) = phi k y-x+↑(2*j-i) by push_cast; ring,rad_period]

def ink (k : ℝ) (i : ℕ) (x : ℝ) :=
  (Ioc (0:ℝ) 5.65).indicator (fun u => min (i:ℝ) (1550 * tip u)) (level k x)

def stamp (k : ℝ) (i : ℕ) (z : Point) := ink k i z.1
def start (k : ℝ) (i : ℕ) := (zone k).indicator (rev (stamp k i))

theorem ink_pay (k : ℝ) (i : ℕ) : Pay (ink k i) := by
  have hh : Pay (fun u => min (i:ℝ) (1550 * tip u)) :=
    ⟨measurable_const.min (measurable_const.mul (boost_meas _ _ _)),
      fun u => le_min (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (tip_nn _)),
      i,Nat.cast_nonneg _,fun _ => min_le_left _ _⟩
  exact (hh.ind measurableSet_Ioc).comp (level_cont k).measurable

theorem ink_period (k : ℝ) (i : ℕ) (x : ℝ) (n : ℤ) :
    ink k i (x+n) = ink k i x := by rw [ink,level,rad_period]; rfl

theorem ink_le (k x : ℝ) (i : ℕ) : ink k i x ≤ 1550 * tip (level k x) := by
  by_cases hx : level k x ∈ Ioc 0 5.65
  · rw [ink,indicator_of_mem hx]
    exact min_le_right _ _
  rw [ink,indicator_of_notMem hx]
  exact mul_nonneg (by norm_num) (tip_nn _)

theorem stamp_live (k : ℝ) (i : ℕ) : Live (stamp k i) :=
  ⟨(ink_pay k i).comp measurable_fst,fun x _ m _ => ink_period k i x m⟩

theorem start_live (k : ℝ) (i : ℕ) : Live (start k i) := by
  have h := (stamp_live k i).flip
  refine ⟨h.toPay.ind (zone_meas k),?_⟩
  intro x y m n
  simp only [start,indicator,h.period x y m n]
  classical
  exact if_congr (zone_cycle k x y m n) rfl rfl

theorem start_le (k : ℝ) (i : ℕ) (z : Point) : start k i z ≤ ink k i z.2 := by
  by_cases hz : z ∈ zone k
  · rw [start,indicator_of_mem hz]; exact le_rfl
  rw [start,indicator_of_notMem hz]
  exact (ink_pay k i).nn _

theorem ink_price (hk : 1550 ≤ K k) (i : ℕ) (ws : Window S)
    {δ : ℝ} (hd : 0 ≤ δ) (hc : Cost k S δ) :
    (∫ x in S, ink k i x) ≤ 4.46 * span S δ := by
  have hi : IntegrableOn (fun u => 1550 * tip u) (Ioc 0 5.65) :=
    Integrable.const_mul (tip_int le_rfl (by norm_num)) _
  refine ((density hk).on_range hk ws hc le_rfl (by norm_num)
    ((ink_pay k i).int_on ws.vol) hi (fun _ _ => mul_nonneg (by norm_num) (tip_nn _))
    (fun x _ _ => ink_le k x i) ?_).trans (mul_le_mul_of_nonneg_right tall (span_nn S hd))
  intro x _ _ hx
  change level k x ∉ Ioc 0 5.65 at hx
  rw [ink,indicator_of_notMem hx]

theorem stamp_test (hk : 1550 ≤ K k) (s : ℝ) (i : ℕ) :
    Test k s (stamp k i) 4.46 (0.502*4.46) := by
  refine ⟨(stamp_live k i).toPay,(stamp_live k i).period,by norm_num,by norm_num,?_⟩
  intro S ws g _
  exact (ink_price hk i ws (by norm_num) (cost hk ws le_rfl)).trans_eq (by unfold span; ring)

theorem start_price (hk : 1550 ≤ K k) (i : ℕ) (hf : Live F) (hm : 0 ≤ m)
    (hh : ∀ x, (∫ y in Ioo 0 1, F (y,x)) ≤ m) :
    pair (start k i) F ≤ 4.46*m := by
  have hs := start_live k i
  have ht := (stamp_live k i).flip
  refine (integral_mono (hs.int hf) (ht.int hf) (fun z =>
    mul_le_mul_of_nonneg_right (start_le k i _) (hf.nn _))).trans ?_
  refine pair_price (ink_pay k i) (ink_period k i) hf.toPay hf.period hm ?_ hh
  have he := ink_price hk i (window_Ioo _ _) le_rfl (cost_period hk)
  rwa [span_period,mul_one] at he

theorem start_middle (l : Law p k W) (i : ℕ) :
    Dual k 0.2 (outD p k W (start k i)) 0.108 4.54 := by
  have hi := start_live k i
  refine ⟨hi.mid l,by norm_num,by norm_num,?_⟩
  intro F m r h
  have hm := h.pos
  have hr := h.fee
  rw [mid_adj l hi h.live]
  refine (start_price l.large i (h.live.send l.mid k)
    (show 0 ≤ 0.0242*m+1.016*r by positivity) ?_).trans (by linarith only [hm,hr])
  intro x
  have he := middle_cost h l (s := 0) le_rfl (by norm_num) (window_Ioo _ _)
    (cost_period l.large) le_rfl (constant (by linarith only [l.large]) le_rfl x _)
  rwa [span_period,mul_one] at he

end StandardMapModerateThreshold.Gate

/-!
## Fiber estimates for a first high after a mark
-/

namespace StandardMapModerateThreshold.Gate

open Flow hiding level
open Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y s b r B d u v : ℝ} {S : Set ℝ} {f h : ℝ → ℝ} {F : Point → ℝ}
variable {p : Policy} {W : ℝ → ℝ} {m : ℝ}

def slice (k : ℝ) (F : Point → ℝ) (x : ℝ) :=
  ∫ y in Ioo 0 1, (zone k).indicator F (y,x)

def toll (m r : ℝ) := 1.13*m+0.085*r

theorem reflected (l : Law p k W) (h : Test k 0.02 F m r) (x c : ℝ)
    (hd : Density k (unit k) d b) (hb : 0 ≤ b) :
    (∫ y in Ioo 0 1, {u | level k (c-u) ≤ b}.indicator
      (fun y => p.liftH k W F (y,x)) y) ≤ toll m r * (d*b) + 0.086*r := by
  have hf : Live (p.liftH k W F) := h.live.send l.top k
  have hh : Pay (fun y => p.liftH k W F (y,x)) := hf.toPay.comp
    (measurable_id.prodMk measurable_const)
  have hm := h.pos
  have hr := h.fee
  rw [show 0.086*r = 2*(0.043*r) by ring]
  apply restrict_reflected l.large hd hb hh (hf.period.period x) (by unfold toll; positivity)
  intro S ws
  have hc : (∫ u in S, baseCost k (unit k) p.H W u) ≤ volume.real S*1.129 := by
    rw [← smul_eq_mul,← setIntegral_const]
    refine setIntegral_mono_on ((l.top.base_pay k (unit k)).int_on ws.vol)
      (integrableOn_const ws.vol) ws.op.measurableSet ?_
    intro u _
    by_cases hu : rad k (unit k) u ∈ p.H
    · rw [baseCost,indicator_of_mem hu]
      exact (l.top.price _ hu).2.trans l.shared.B
    rw [baseCost,indicator_of_notMem hu]; norm_num
  have hg := constant (k := k) (by linarith only [l.large]) le_rfl x S
  have he := high_cost h l le_rfl (by norm_num) ws (cost l.large ws le_rfl)
    (by norm_num) hg hc
  refine he.trans ?_
  unfold span toll
  linarith only [hr,mul_nonneg hm (measureReal_nonneg (μ := volume) (s := S))]

theorem slice_all (l : Law p k W) (h : Test k 0.02 F m r) (x : ℝ) :
    slice k (p.liftH k W F) x ≤ 1.001*m+0.128*r := by
  have hf : Live (p.liftH k W F) := h.live.send l.top k
  have hg := constant (k := k) (by linarith only [l.large]) le_rfl x (Ioo 0 1)
  have he := (h.high l le_rfl (by norm_num)).cap _ (window_Ioo _ _) _ hg
  rw [volume_real_Ioo,sub_zero,max_eq_left zero_le_one] at he
  unfold slice
  refine (integral_mono (graph_int (window_Ioo _ _) hg.toGraph
    (hf.toPay.ind (zone_meas k))) (graph_int (window_Ioo _ _) hg.toGraph hf.toPay)
    (fun y => indicator_le_self' (fun _ _ => hf.nn _) _)).trans ?_
  exact he.trans (by linarith only [h.pos])

theorem slice_outer (l : Law p k W) (h : Test k 0.02 F m r) (hx : 2/3 ≤ level k x) :
    slice k (p.liftH k W F) x ≤ toll m r * (0.000413*54) + 0.086*r := by
  have hf : Live (p.liftH k W F) := h.live.send l.top k
  have hv : Pay (fun y => p.liftH k W F (y,x)) := hf.toPay.comp
    (measurable_id.prodMk measurable_const)
  have hd := isClosed_le ((level_cont k).comp
    (continuous_const.sub continuous_id)) (continuous_const (y := (54:ℝ))) (f := fun y => level k (phi k x-y))
  have hh := hv.ind hd.measurableSet
  have hg := constant (k := k) (by linarith only [l.large]) le_rfl x (Ioo 0 1)
  refine (integral_mono (graph_int (window_Ioo _ _) hg.toGraph
    (hf.toPay.ind (zone_meas k))) (hh.int_on measure_Ioo_lt_top.ne) ?_).trans
      (reflected l h x (phi k x) (Row.density_mono (density l.large) (by norm_num)) (by norm_num))
  intro y
  dsimp only
  by_cases hy : level k (phi k x-y) ≤ 54
  · rw [indicator_of_mem (show y ∈ {v | level k (phi k x-v) ≤ 54} from hy)]
    exact indicator_le_self' (fun _ _ => hf.nn _) _
  by_cases hz : (y,x) ∈ zone k
  · have hs : level k y ≤ 54 := by
      by_contra! ht
      have ha : 36 ≤ level k x*level k y :=
        le_trans (by norm_num) (mul_le_mul hx ht.le (by linarith only [ht]) (by linarith only [hx]))
      have hb : 36 ≤ level k x*level k (phi k x-y) := le_trans (by norm_num)
        (mul_le_mul hx (lt_of_not_ge hy).le (by linarith only [hy]) (by linarith only [hx]))
      rcases hz with he|he|he|he|he
      · exact (by linarith only [hx] : ¬level k x ≤ 0.05) he
      · exact hy he
      · exact ht.not_ge he
      · exact hb.not_gt he
      exact ha.not_gt he
    have hn : rad k (unit k) y ∉ p.H := not_lt.mpr (hs.trans_eq l.shared.l.symm)
    rw [indicator_of_mem hz,liftH,send,indicator_of_notMem hn,zero_mul]
    exact hh.nn _
  rw [indicator_of_notMem hz]
  exact hh.nn _

theorem phase_even (k y : ℝ) : level k (0-y) = level k y := by
  simp only [zero_sub,level,rad,Large.A,Large.V,potential,mul_neg,cos_neg]

end StandardMapModerateThreshold.Gate
