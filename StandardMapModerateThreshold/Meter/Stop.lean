module

public import StandardMapModerateThreshold.Ledger.Iteration

/-!
# Allowing a settlement on the weak branch
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Meter

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y s r B w q u : ℝ} {S T : Set ℝ} {f g : ℝ → ℝ} {F G : Point → ℝ}

open Ledger Ledger.Policy
variable {p : Policy} {W : ℝ → ℝ} {m n j : ℕ} {P Y : Point → ℝ}

def stop (k r j : ℝ) (u : Point) := r * gate k (unit k) (Iic j) u.1

theorem stop_pay (k j : ℝ) (hr : 0 ≤ r) : Pay (stop k r j) :=
  (pay_const hr).mul ((gate_pay k (unit k) measurableSet_Iic).comp measurable_fst)

theorem stop_eval (k r j : ℝ) (u : Point) :
    stop k r j u = if level k u.1 ≤ j then r else 0 := by
  change r*(Iic j).indicator (fun _ => (1:ℝ)) (level k u.1) = _
  split
  next h => rw [indicator_of_mem (mem_Iic.mpr h),mul_one]
  next h => rw [indicator_of_notMem (fun hc => h hc),mul_zero]

def slow (p : Policy) (k r : ℝ) (W : ℝ → ℝ) (F G : Point → ℝ) :=
  stop k r p.j + p.move k W F G

def settlement (p : Policy) (k r : ℝ) : Point → ℝ :=
  {u : Point | level k u.1 ∈ Ioc (2/3) p.j ∧ level k (advancePoint k u).1 ≤ p.l}.indicator
    (fun _ => r)

theorem settlement_pay (p : Policy) (k : ℝ) (hr : 0 ≤ r) : Pay (settlement p k r) := by
  have h : Continuous (fun u : Point => level k (advancePoint k u).1) :=
    (level_cont _).comp (((cont_phi _).comp continuous_fst).sub continuous_snd)
  exact (pay_const hr).ind ((measurableSet_Ioc.preimage ((level_cont k).measurable.comp
    measurable_fst)).inter (measurableSet_le h.measurable measurable_const))

theorem stop_cycle (k r j : ℝ) : Cyclic (stop k r j) := by
  intro x y m n
  simp only [stop,gate,rad_period]

private theorem cycle_const {Y : Set Point} {x y : Point} (h : x ∈ Y ↔ y ∈ Y) (r : ℝ) :
    Y.indicator (fun _ => r) x = Y.indicator (fun _ => r) y := by
  by_cases he : x ∈ Y
  · rw [indicator_of_mem he,indicator_of_mem (h.mp he)]
  rw [indicator_of_notMem he,indicator_of_notMem (mt h.mpr he)]

theorem settlement_cycle (p : Policy) (k r : ℝ) : Cyclic (settlement p k r) := by
  intro x y m n
  unfold settlement
  apply cycle_const
  simp only [mem_ofPred_eq,advancePoint,level,phi_period,
    show phi k x+2*m-(y+n) = phi k x-y+↑(2*m-n) by push_cast; ring,rad_period]

def quick (p : Policy) (k r : ℝ) (W : ℝ → ℝ) (F G P : Point → ℝ) :=
  stop k r (2/3) + (p.move k W F G + (p.liftW k W P + settlement p k r))

structure Reserve (p : Policy) (r : ℝ) : Prop where
  pos : 0 ≤ r
  head : r ≤ p.head 0.2
  enough : 2*p.direct 0.2 - 2*(p.j/9800)*(p.head 0.2-r) ≤ p.rd
  floor : p.w ≤ 2/3
  funds : r ≤ p.f*(1.078*p.B*p.B)
  gap : r*(0.000413*(2/3)) ≤ p.gap
  spare : r*(0.000413*(2/3))*0.502 ≤ p.spare

variable (h : p.Rule k W) (e : Reserve p r) (d : Loans p k W F G)
include h e in
theorem settlement_ok : Supplement p k W (settlement p k r) := by
  refine ⟨settlement_pay p k e.pos,?_,?_,fun u => ?_⟩
  · intro u hu
    unfold settlement
    apply indicator_of_notMem
    exact fun hv => hu ⟨e.floor.trans_lt hv.1.1,hv.1.2⟩
  · intro u hu
    unfold settlement
    apply indicator_of_notMem
    exact fun hv => hu.not_ge hv.2
  have he := e.funds.trans (mul_le_mul_of_nonneg_right (h.bot (level k u.1))
    (mul_nonneg (mul_nonneg (by norm_num) h.top.cap) h.top.cap))
  unfold settlement
  exact le_trans (indicator_le_self' (fun _ _ => e.pos) _) he

include h e d

theorem slow_pay : Pay (slow p k r W F G) :=
  (stop_pay k _ e.pos).add (h.move_pay d.first d.second)

theorem quick_pay (hp : Pay P) : Pay (quick p k r W F G P) :=
  (stop_pay k _ e.pos).add ((h.move_pay d.first d.second).add
    ((weak_pay h.low h.top hp k).add (settlement_pay p k e.pos)))

theorem slow_owes : Owes k 0.2 (slow p k r W F G) (p.flex k W) p.rd := by
  intro S ws g hg
  let f (x : ℝ) := slow p k r W F G (x,g x) - p.main 0.2*p.Q k W x
  have hf := graph_int ws hg.toGraph (slow_pay h e d)
  have hi : IntegrableOn f S :=
    Integrable.sub hf (Integrable.const_mul (h.qpay.int_on ws.vol) _)
  have hj : 0 ≤ p.j := le_trans (by norm_num) h.jpos
  have hn := h.main_nn (s := 0.2) (by norm_num)
  have hs (x : ℝ) (hx : level k x ≤ p.j) : f x ≤ -(p.head 0.2-r) := by
    have hl := hx.trans h.jl
    have he := mul_le_mul_of_nonneg_left h.central hn
    unfold f slow
    rw [Pi.add_apply,stop_eval,ite_eq_left hx]
    simp only [move,liftH,liftD,send,Q,
      indicator_of_notMem (show rad k (unit k) x ∉ p.H from hl.not_gt),
      indicator_of_notMem (show rad k (unit k) x ∉ p.D from fun q => hx.not_gt q.1),
      zero_mul,add_zero,max_eq_left hl]
    unfold head
    linarith only [he]
  have he (x : ℝ) (hx : p.j < level k x) : f x = p.error k W F G g x := by
    unfold f slow
    rw [Pi.add_apply,stop_eval,ite_eq_right hx.not_ge,zero_add]
    rfl
  have hc : LocalCost k S f (p.direct 0.2) p.rd (p.head 0.2-r) p.j := by
    refine ⟨?_,?_,fun x _ => hs x,sub_nonneg.mpr e.head,hj,h.one,e.enough⟩
    · intro T ht wt hm
      refine (h.direct_quote d wt (hg.sub ht) (by norm_num) le_rfl hm).mono wt (hi.mono_set ht) ?_
      intro x _
      rcases le_or_gt (level k x) p.j with hl|hl
      · apply (hs x hl).trans
        have hu := hl.trans h.jl
        simp only [Policy.delta,move,liftH,liftD,send,Policy.base,baseCost,gate,
          indicator_of_notMem (show rad k (unit k) x ∉ p.H from hu.not_gt),
          indicator_of_notMem (show rad k (unit k) x ∉ p.D from fun q => hl.not_gt q.1),
          zero_mul,mul_zero,zero_add,sub_zero,neg_nonpos]
        exact sub_nonneg.mpr e.head
      rw [he x hl]
      have hz := mul_nonneg (mul_nonneg hn h.m0) ((gate_pay k (unit k) h.low.span.measurableSet).nn x)
      exact sub_le_sub_left ((le_add_of_nonneg_right hz).trans (h.baseline (by norm_num) x)) _
    intro T ht wt hm hu
    have ht' : EqOn f (p.error k W F G g) T := fun x hx =>
      he _ ((h.j₂.trans_lt (by norm_num)).trans_le (hu _ hx))
    rw [setIntegral_congr_fun wt.op.measurableSet ht']
    exact h.far_price d wt (hg.sub ht) hm hu ((hi.mono_set ht).congr_fun ht' wt.op.measurableSet)
  have hw := hc.total h.large ws hi h.rd
  unfold f at hw
  have hq := h.qpay.int_on (μ := volume) ws.vol
  rw [integral_sub hf (Integrable.const_mul hq _),integral_const_mul] at hw
  unfold flex
  rw [integral_add hq (integrableOn_const ws.vol),setIntegral_const,smul_eq_mul]
  have hp : 0 ≤ ∫ x in S, p.Q k W x := integral_nonneg h.qpay.nn
  linarith only [hw,mul_le_of_le_one_left hp h.price]

omit h e d in
theorem gate_mass (hd : Density k (unit k) r B) (hk : 1550 ≤ K k)
    (hq : 0 ≤ q) (hq' : q ≤ B) (hw : Window S) :
    (∫ x in S, gate k (unit k) (Iic q) x) ≤ r*q * span S 0.502 := by
  have ht : Ticket (Ioc 0 q) 0 1 (fun _ => 1) :=
    ⟨inferInstance,fun _ hx => hx.1.le,zero_le_one,measurable_const,
      fun _ _ _ _ _ => le_rfl,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩
  have he := ht.low_mass hd hk le_rfl hq' hw (cost hk hw le_rfl)
  rw [setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hq,smul_eq_mul,mul_one] at he
  apply le_trans (le_of_eq _) he
  apply setIntegral_congr_ae hw.op.measurableSet
  filter_upwards [rad_pos hk (unit_pos hk)] with x hx _
  simp [gate,baseCost,indicator,hx]

theorem quick_owes (d' : Loans p k W P Y) :
    Owes k 0.02 (quick p k r W F G P) (p.frozen k W) p.rh := by
  intro S ws g hg
  let H := p.move k W F G + (p.liftW k W P + settlement p k r)
  have hp : Pay H := (h.move_pay d.first d.second).add
    ((weak_pay h.low h.top d'.first k).add (settlement_pay p k e.pos))
  have hi := graph_int ws hg.toGraph hp
  have hq := h.qpay.int_on (μ := volume) ws.vol
  have hh : (∫ x in S, H (x,g x) - p.main 0.02*p.Q k W x) ≤ p.tariff * span S 0.502 := by
    have hv : IntegrableOn (fun x => H (x,g x) - p.main 0.02*p.Q k W x) S :=
      Integrable.sub hi (Integrable.const_mul hq _)
    apply Quarters.interval _ h.large ws hv h.fee le_rfl
    intro T ht wt hm
    have ha := h.direct_quote d wt (hg.sub ht) (by norm_num) (by norm_num) hm
    refine (ha.add (h.supplement_quote d' wt (hg.sub ht) hm (settlement_ok h e))).mono wt (hv.mono_set ht) ?_
    intro x _
    simp only [Policy.delta,H,Pi.add_apply]
    linarith only [h.baseline (s := 0.02) (by norm_num) x]
  have hs (x : ℝ) : quick p k r W F G P (x,g x) =
      r*gate k (unit k) (Iic (2/3)) x + H (x,g x) := rfl
  have he := gate_mass (density h.large) h.large
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) ws
  have ht := mul_le_mul_of_nonneg_left he e.pos
  have he' := mul_le_mul_of_nonneg_right e.gap (measureReal_nonneg (s:=S) (μ:=volume))
  have hz := e.spare
  rw [integral_sub hi (Integrable.const_mul hq _),integral_const_mul] at hh
  simp only [hs,frozen]
  rw [integral_add (Integrable.const_mul
    ((gate_pay k (unit k) measurableSet_Iic).int_on ws.vol) _) hi,integral_const_mul]
  unfold Policy.gap at he'
  unfold spare at hz
  unfold span at ht hh
  linarith only [ht,hh,he',hz,mul_le_mul_of_nonneg_left (h.f_lower ws)
    (sub_nonneg.mpr h.main_le)]

end StandardMapModerateThreshold.Meter
