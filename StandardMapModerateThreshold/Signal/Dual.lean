module

public import StandardMapModerateThreshold.Budget.Common

/-!
# Length and boundary costs tested against the transported graphs
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Signal

open Flow hiding level
open Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z s t a r B q C : ℝ} {S T : Set ℝ} {g h : ℝ → ℝ} {F G : Point → ℝ}
variable {p : Policy} {W : ℝ → ℝ} {m n R : ℝ}

structure Test (k s : ℝ) (F : Point → ℝ) (m r : ℝ) : Prop where
  pay : Pay F
  cyc : Cyclic F
  pos : 0 ≤ m
  fee : 0 ≤ r
  cap : Funds k s F m r

theorem Test.owes (h : Test k s F m r) : Owes k s F (fun _ => m) r := constant_bound h.cap

theorem Test.weaken (h : Test k s F m r) (hn : m ≤ n) (hR : r ≤ R) :
    Test k s F n R :=
  ⟨h.pay,h.cyc,h.pos.trans hn,h.fee.trans hR,fun S ws g hg =>
    (h.cap S ws g hg).trans (add_le_add (mul_le_mul_of_nonneg_right hn measureReal_nonneg) hR)⟩

theorem Test.add (h : Test k s F m r) (h' : Test k s G n R) :
    Test k s (F+G) (m+n) (r+R) := by
  refine ⟨h.pay.add h'.pay,fun x y i j => congrArg₂ (· + ·) (h.cyc x y i j) (h'.cyc x y i j),
    add_nonneg h.pos h'.pos,add_nonneg h.fee h'.fee,?_⟩
  intro S ws g hg
  simp only [Pi.add_apply,integral_add (graph_int ws hg.toGraph h.pay)
    (graph_int ws hg.toGraph h'.pay)]
  rw [add_mul,add_add_add_comm]
  exact add_le_add (h.cap S ws g hg) (h'.cap S ws g hg)

theorem Test.mul (h : Test k s F m r) (hc : 0 ≤ C) :
    Test k s (fun z => C*F z) (C*m) (C*r) := by
  refine ⟨(pay_const hc).mul h.pay,fun x y i j => congrArg (C*·) (h.cyc x y i j),
    mul_nonneg hc h.pos,mul_nonneg hc h.fee,?_⟩
  intro S ws g hg
  rw [integral_const_mul,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (h.cap S ws g hg) hc

theorem test_zero (k s : ℝ) : Test k s 0 0 0 :=
  ⟨pay_const le_rfl,fun _ _ _ _ => rfl,le_rfl,le_rfl,by intro S _ g _; simp⟩

theorem Test.cost {P : Set ℝ} (h : Test k t F m r) (hk : 1550 ≤ K k)
    (ht : Ticket P a B W) (ha : 5 ≤ a) (_hs : 0 ≤ s) (hu : s ≤ 0.2) (hv : 1/(a-s) ≤ t)
    (ws : Window S) {δ : ℝ} (hc : Cost k S δ) (hg : State k s S g) :
    (∫ x in S, send k (unit k) P W F (x,g x)) ≤
      ArcStep.price s * ((∫ x in S, baseCost k (unit k) P W x) * m) +
        4*(B/(a-s)*r)*span S δ := by
  have hi := graph_int ws hg.toGraph (ht.pay h.pay k (unit k))
  have hj := graph_int ws hg.toGraph (ht.pay (pay_const h.pos) k (unit k))
  have hp := div_nonneg ht.cap (by linarith only [hu,ha] : 0 ≤ a-s)
  have he : Quarters k S (Ledger.Residue k s P W F (fun _ => m) g) (B/(a-s)*r) := by
    intro T hT wt hm
    exact (Ledger.residual hk wt (hg.sub hT) (hu.trans (by norm_num)) hm ht ha hv h.pay
      (pay_const h.pos) h.owes).le
  have hx := hc _ (mul_nonneg hp h.fee)
    (Residue.int ws hg.toGraph ht h.pay (pay_const h.pos) k) he
  unfold Ledger.Residue at hx
  rw [integral_sub hi (Integrable.const_mul hj _),integral_const_mul] at hx
  have hv' : (∫ x in S, send k (unit k) P W (fun _ => m) (x,g x)) =
      (∫ x in S, baseCost k (unit k) P W x) * m := integral_mul_const _ _
  rw [hv'] at hx
  exact sub_le_iff_le_add'.mp hx

theorem high_cost (h : Test k 0.02 F m r) (l : Law p k W) (hs : 0 ≤ s) (hu : s ≤ 0.2)
    (ws : Window S) {δ : ℝ} (hc : Cost k S δ) (hd : 0 ≤ δ) (hg : State k s S g)
    (hq : (∫ x in S, baseCost k (unit k) p.H W x) ≤ q) :
    (∫ x in S, p.liftH k W F (x,g x)) ≤
      1.00034 * (q * m) + 0.085*r*span S δ := by
  have hl := l.shared.l
  have he := h.cost l.large l.top (by linarith only [hl]) hs hu (by
    rw [div_le_iff₀ (by linarith only [hl,hu] : 0 < p.l-s)]
    linarith only [hl,hu]) ws hc hg
  have hi := setIntegral_nonneg (μ := volume) ws.op.measurableSet
    (fun x _ => (l.top.base_pay k (unit k)).nn x)
  have hh : p.B/(p.l-s) ≤ 0.02125 := by
    rw [div_le_iff₀ (by linarith only [hl,hu] : 0 < p.l-s)]
    linarith only [hl,hu,l.shared.B]
  apply he.trans
  refine add_le_add (mul_le_mul (by unfold ArcStep.price; linarith only [hu])
    (mul_le_mul_of_nonneg_right hq h.pos) (mul_nonneg hi h.pos) (by norm_num)) ?_
  exact mul_le_mul_of_nonneg_right (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hh]) h.fee) (span_nn S hd)

theorem Test.high (h : Test k 0.02 F m r) (l : Law p k W) (hs : 0 ≤ s) (hu : s ≤ 0.2) :
    Test k s (p.liftH k W F) (0.989*m+0.085*r) (0.0113*m+0.043*r) := by
  have hm := h.pos
  have hr := h.fee
  refine ⟨l.top.pay h.pay _ _,h.cyc.step _ _ _ _,by positivity,by positivity,?_⟩
  intro S ws g hg
  have hq : (∫ x in S, baseCost k (unit k) p.H W x) ≤
      volume.real S*0.98814+0.0112 := by
    refine le_trans (setIntegral_mono_on ((l.top.base_pay _ _).int_on ws.vol)
      (l.qpay.int_on ws.vol) ws.op.measurableSet ?_)
      ((l.avg S ws).trans (add_le_add (mul_le_mul_of_nonneg_left l.shared.q
        measureReal_nonneg) l.shared.ω))
    intro x _
    by_cases hx : rad k (unit k) x ∈ p.H
    · rw [baseCost,indicator_of_mem hx,Q,max_eq_right (show p.l ≤ level k x from le_of_lt hx)]
      exact le_rfl
    rw [baseCost,indicator_of_notMem hx]
    exact l.qpay.nn _
  refine (high_cost h l hs hu ws (Flow.cost l.large ws le_rfl) (by norm_num) hg hq).trans ?_
  unfold span
  linarith only [mul_nonneg hm (measureReal_nonneg (μ := volume) (s := S)),hm,hr]

theorem middle_cost (h : Test k 0.2 F m r) (l : Law p k W) (hs : 0 ≤ s) (hu : s ≤ 0.2)
    (ws : Window S) {δ : ℝ} (hc : Cost k S δ) (hd : 0 ≤ δ) (hg : State k s S g) :
    (∫ x in S, p.liftD k W F (x,g x)) ≤ (0.0242*m+1.016*r)*span S δ := by
  have hj := l.shared.j
  have he := h.cost l.large l.mid l.toValid.jpos hs hu (by
    rw [div_le_iff₀ (by linarith only [hj,hu] : 0 < p.j-s)]
    linarith only [hj,hu]) ws hc hg
  have hh : p.V/(p.j-s) ≤ 0.254 := by
    rw [div_le_iff₀ (by linarith only [hj,hu] : 0 < p.j-s)]
    linarith only [hj,hu,l.shared.V]
  have hi := setIntegral_nonneg (μ := volume) ws.op.measurableSet
    (fun x _ => (l.mid.base_pay k (unit k)).nn x)
  have hq := (l.mid.low_mass (density l.large) l.large (by linarith only [hj]) l.l₂ ws hc).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l.id (by norm_num)) (span_nn S hd))
  apply he.trans
  rw [add_mul]
  apply add_le_add
  · refine (mul_le_mul (show ArcStep.price s ≤ 1.00034 by
      unfold ArcStep.price; linarith only [hu]) (mul_le_mul_of_nonneg_right hq h.pos)
      (mul_nonneg hi h.pos) (by norm_num)).trans ?_
    have hv := mul_nonneg (span_nn S hd) h.pos
    linarith only [hv,mul_le_mul_of_nonneg_right l.shared.ID hv]
  exact mul_le_mul_of_nonneg_right (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hh]) h.fee) (span_nn S hd)

theorem Test.middle (h : Test k 0.2 F m r) (l : Law p k W) (hs : 0 ≤ s) (hu : s ≤ 0.2) :
    Test k s (p.liftD k W F) (0.0242*m+1.016*r) (0.502*(0.0242*m+1.016*r)) := by
  have hm := h.pos
  have hr := h.fee
  refine ⟨l.mid.pay h.pay _ _,h.cyc.step _ _ _ _,by positivity,by positivity,?_⟩
  intro S ws g hg
  apply (middle_cost h l hs hu ws (Flow.cost l.large ws le_rfl) (by norm_num) hg).trans_eq
  rw [span,mul_add,mul_comm _ (0.502:ℝ)]

theorem Test.weak (h : Test k 0.02 F m r) (l : Law p k W) :
    Test k 0.02 (p.liftW k W F) (0.00427*m+0.312*r) (0.502*(0.00427*m+0.312*r)) := by
  have hh := weak_pay l.low l.top h.pay k
  have hm := h.pos
  have hr := h.fee
  have hb := l.top.cap
  refine ⟨hh,weak_cycle h.cyc,by positivity,by positivity,?_⟩
  intro S ws g hg
  have hi := graph_int ws hg.toGraph hh
  have hj := (l.low.base_pay k (unit k)).int_on ws.vol
  let U (x : ℝ) := ArcStep.weak k p.l p.Wd W F (x,g x) -
    ArcStep.amount p.B m * baseCost k (unit k) p.Wd W x
  have hU : IntegrableOn U S := Integrable.sub hi (Integrable.const_mul hj _)
  have hc : Quarters k S U (p.weakA*p.B/25.7*r) := by
    intro T ht wt ho
    refine restrict_piece l.large wt ho l.low.span (hU.mono_set ht) ?_ ?_
    · intro x _ hx
      change rad k (unit k) x ∉ p.Wd at hx
      simp [U,ArcStep.weak,indicator,baseCost,send,hx]
    intro T' ht' wt' he
    have hh' : Thin k T' g := ⟨wt',hg.sub (ht'.trans ht),Fine.Mono.sub ho ht',fun x hx =>
      ⟨l.w₁.trans_lt (he x hx).1,(he x hx).2.trans l.j₂⟩⟩
    refine hh'.weak_send l.large l.upper l.l₁ l.low l.discount
      (lt_of_lt_of_le (by norm_num) l.w₁) he l.top h.pay hm hr h.owes
      (hU.mono_set (ht'.trans ht)) ?_
    intro x hx
    unfold U baseCost
    rw [show rad k (unit k) x = level k x from rfl,indicator_of_mem (he x hx)]
  have ha := l.discount.nn
  have he := hc.interval l.large ws hU (by positivity) le_rfl
  unfold U at he
  rw [integral_sub hi (Integrable.const_mul hj _),integral_const_mul] at he
  have hd := (l.low.low_mass (density l.large) l.large (le_trans (by norm_num) l.w₁)
    (le_trans l.j₂ (by norm_num)) ws (Flow.cost l.large ws le_rfl)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (l.iw.trans l.shared.IW)
      (by norm_num)) (span_nn S (by norm_num)))
  have hc' : ArcStep.amount p.B m ≤ 1.218*m := by
    unfold ArcStep.amount ArcStep.price
    linarith only [hm,mul_le_mul_of_nonneg_right l.shared.B hm]
  have hf : 4*(p.weakA*p.B/25.7*r) ≤ 0.312*r := by
    have hx := mul_le_mul l.shared.ratio l.shared.B hb (by norm_num)
    rw [show (25.7:ℝ) = 257 / 10 by norm_num,div_div_eq_mul_div]
    linarith only [mul_le_mul_of_nonneg_right hx hr,hr]
  have hv := mul_le_mul hc' hd (setIntegral_nonneg ws.op.measurableSet
    (fun x _ => (l.low.base_pay _ _).nn x)) (by positivity)
  refine (sub_le_iff_le_add'.mp he).trans ((add_le_add hv
    (mul_le_mul_of_nonneg_right hf (span_nn S (by norm_num)))).trans ?_)
  rw [span]
  linarith only [hm,mul_nonneg hm (measureReal_nonneg (μ := volume) (s := S))]

end StandardMapModerateThreshold.Signal

/-!
## The inverse step in the two-coordinate model
-/

namespace StandardMapModerateThreshold.Signal

open Flow hiding level
open Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z s a r B C : ℝ} {h : ℝ → ℝ} {F G Y : Point → ℝ}
variable {p : Policy} {W : ℝ → ℝ} {m : ℝ}

local notation "μ₀" => OAI.StandardMapEntropy.area

structure Live (F : Point → ℝ) : Prop extends Pay F where
  period : Cyclic F

theorem Test.live (h : Test k s F m r) : Live F := ⟨h.pay,h.cyc⟩

theorem live_zero : Live 0 := (test_zero 0 0).live

theorem Live.add (hf : Live F) (hg : Live G) : Live (F+G) :=
  ⟨hf.toPay.add hg.toPay,fun x y i j => congrArg₂ (· + ·) (hf.period x y i j) (hg.period x y i j)⟩

theorem Live.mul (hf : Live F) (hg : Live G) : Live (F*G) :=
  ⟨hf.toPay.mul hg.toPay,fun x y i j => congrArg₂ (· * ·) (hf.period x y i j) (hg.period x y i j)⟩

theorem Live.const (hc : 0 ≤ C) : Live (fun _ => C) := ⟨pay_const hc,fun _ _ _ _ => rfl⟩

theorem Live.flip (hf : Live F) : Live (rev F) := ⟨rev_pay hf.toPay,rev_cyclic hf.period⟩

theorem Live.int (hf : Live F) (hg : Live G) :
    Integrable (fun z => F (lift z)*G (lift z)) μ₀ := (hf.mul hg).toPay.int lift_meas.aemeasurable

theorem pair_add (hf : Live F) (hg : Live G) (hy : Live Y) :
    pair (F+G) Y = pair F Y + pair G Y := by
  simp only [pair,Pi.add_apply,add_mul,integral_add (hf.int hy) (hg.int hy)]

theorem pair_sum (hf : Live F) (hg : Live G) (hy : Live Y) :
    pair F (G+Y) = pair F G + pair F Y := by
  simp only [pair,Pi.add_apply,mul_add,integral_add (hf.int hg) (hf.int hy)]

theorem pair_scale (F G : Point → ℝ) (c : ℝ) :
    pair F (fun z => c * G z) = c * pair F G := by
  unfold pair
  simp_rw [mul_left_comm _ c]
  exact integral_const_mul _ _

theorem Live.send {P : Set ℝ} (hf : Live F) (ht : Ticket P a B W) (k : ℝ) :
    Live (Flow.send k (unit k) P W F) := ⟨ht.pay hf.toPay _ _,hf.period.step _ _ _ _⟩

theorem Live.weak (hf : Live F) (l : Law p k W) : Live (p.liftW k W F) :=
  ⟨weak_pay l.low l.top hf.toPay k,weak_cycle hf.period⟩

def prior (k : ℝ) (z : Point) : Point := (z.2,phi k z.2-z.1)

theorem prior_left (k : ℝ) (z : Point) : prior k (advancePoint k z) = z := by
  simp [prior,advancePoint]

theorem prior_period (hf : Cyclic F) (k : ℝ) : Cyclic (F ∘ prior k) := by
  intro x y i j
  change F (y+j,phi k (y+j)-(x+i)) = F (y,phi k y-x)
  rw [phi_period,show phi k y+2*j-(x+i) = phi k y-x+↑(2*j-i) by push_cast; ring,hf]

theorem Live.prior (hf : Live F) (k : ℝ) : Live (F ∘ Signal.prior k) :=
  ⟨hf.toPay.comp (measurable_snd.prodMk
    (((cont_phi k).measurable.comp measurable_snd).sub measurable_fst)),prior_period hf.period _⟩

theorem next_value (hf : Cyclic F) (k : ℝ) (z : Torus) :
    F (lift (torusIter k 1 z)) = F (advancePoint k (lift z)) := by
  have hh := hf.lift_eq (advancePoint k (lift z))
  rwa [advance_proj,lift_proj] at hh

def push (k : ℝ) (Y F : Point → ℝ) := (F*Y) ∘ prior k

theorem Live.push (hf : Live F) (hy : Live Y) (k : ℝ) : Live (Signal.push k Y F) :=
  (hf.mul hy).prior k

theorem adjoint (hy : Live Y) (hf : Live F) (hg : Live G) (k : ℝ) :
    pair (push k Y F) G = pair F (fun z => Y z * G (advancePoint k z)) := by
  unfold pair
  rw [← integral_torusIter k 1 (fun z => push k Y F (lift z) * G (lift z))]
  apply integral_congr_ae
  filter_upwards with z
  rw [next_value (hf.push hy k).period,next_value hg.period,push,Function.comp_apply,
    prior_left,Pi.mul_apply,mul_assoc]

def pref (k : ℝ) (P : Set ℝ) (W : ℝ → ℝ) (z : Point) := P.indicator W (level k z.1)

theorem pref_live {P : Set ℝ} (ht : Ticket P a B W) (k : ℝ) : Live (pref k P W) := by
  refine ⟨(ht.base_pay k (unit k)).comp measurable_fst,?_⟩
  intro x y i j
  simp only [pref,level,rad_period]

def outH (p : Policy) (k : ℝ) (W : ℝ → ℝ) := push k (pref k p.H W)
def outD (p : Policy) (k : ℝ) (W : ℝ → ℝ) := push k (pref k p.D W)
def wick (p : Policy) (k : ℝ) (W : ℝ → ℝ) := (pass k p.l).indicator (pref k p.Wd W)
def outW (p : Policy) (k : ℝ) (W : ℝ → ℝ) (F : Point → ℝ) :=
  outH p k W (push k (wick p k W) F)

theorem wick_live (l : Law p k W) : Live (wick p k W) := by
  have hh := pref_live l.low k
  refine ⟨hh.toPay.ind (pass_meas k p.l),?_⟩
  intro x y i j
  simp only [wick,indicator,hh.period x y i j]
  classical
  exact if_congr (pass_cycle k p.l x y i j) rfl rfl

theorem Live.high (hf : Live F) (l : Law p k W) : Live (outH p k W F) :=
  hf.push (pref_live l.top k) k

theorem Live.mid (hf : Live F) (l : Law p k W) : Live (outD p k W F) :=
  hf.push (pref_live l.mid k) k

theorem Live.low (hf : Live F) (l : Law p k W) : Live (outW p k W F) :=
  (hf.push (wick_live l) k).high l

theorem high_adj (l : Law p k W) (hf : Live F) (hg : Live G) :
    pair (outH p k W F) G = pair F (p.liftH k W G) := adjoint (pref_live l.top _) hf hg k

theorem mid_adj (l : Law p k W) (hf : Live F) (hg : Live G) :
    pair (outD p k W F) G = pair F (p.liftD k W G) := adjoint (pref_live l.mid _) hf hg k

theorem low_adj (l : Law p k W) (hf : Live F) (hg : Live G) :
    pair (outW p k W F) G = pair F (p.liftW k W G) := by
  have hh : Live (p.liftH k W G) := hg.send l.top k
  rw [outW,high_adj l (hf.push (wick_live l) k) hg,adjoint (wick_live l) hf hh]
  congr 1
  ext z
  by_cases hz : z ∈ pass k p.l
  · rw [wick,indicator_of_mem hz,liftW,ArcStep.weak,indicator_of_mem hz]
    rfl
  rw [wick,indicator_of_notMem hz,zero_mul,liftW,ArcStep.weak,indicator_of_notMem hz]

end StandardMapModerateThreshold.Signal

/-!
## Passing a whole moderate string with a single final high step
-/

namespace StandardMapModerateThreshold.Signal

open Flow hiding level
open Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x a b r B C : ℝ} {S T : Set ℝ} {g h : ℝ → ℝ} {F G : Point → ℝ}
variable {p : Policy} {W : ℝ → ℝ} {m : ℝ}

def pool (m r : ℝ) := 1.149*m+0.19*r
def bank (m r : ℝ) := 0.00262*m+0.093*r

theorem cycle_move (l : Law p k W) (h : Test k 0.02 F m r)
    (j : Test k 0.2 G (pool m r) (bank m r))
    (ws : Window S) (hg : State k 0.2 S g) (hmono : Fine.Mono k S) :
    (∫ x in S, p.move k W F G (x,g x) - 1.13*m) ≤
      0.00196*m+0.0462*r := by
  have hm := h.pos
  have hr := h.fee
  have hh := Ledger.residual l.large ws hg (by norm_num) hmono l.top (by linarith only [l.l₁])
    (by rw [l.shared.l]; norm_num) h.pay (pay_const hm) h.owes
  have hd := Ledger.residual l.large ws hg (by norm_num) hmono l.mid l.toValid.jpos
    (by rw [l.shared.j]; norm_num) j.pay (pay_const j.pos) j.owes
  have ha : 0 ≤ ArcStep.price 0.2 * pool m r := mul_nonneg (price_pos (by norm_num)).le j.pos
  have hj : 1.13*m ≤ (ArcStep.price 0.2 * pool m r) * p.m := by
    have hl : 1.12 ≤ p.m := by exact l.shared.floor
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl ha)
    unfold pool ArcStep.price
    linarith only [hm,hr]
  have hv := date_quote l.large ws hmono l.mid (by linarith only [l.j₁]) l.toValid.jl
    l.l₂ (fun x hx => hj.trans (mul_le_mul_of_nonneg_left
      (l.trough _ ⟨l.w₂.trans_lt hx.1,hx.2⟩) ha)) ha (l.id.trans l.shared.ID)
  have hq := (hh.add hd).add hv
  have hi : IntegrableOn (fun x => p.move k W F G (x,g x) - 1.13*m) S :=
    Integrable.sub (graph_int ws hg.toGraph (l.move_pay h.pay j.pay)) (integrableOn_const ws.vol)
  refine (hq.mono ws hi ?_).trans ?_
  rotate_left
  · have hb : p.B/(p.l-0.2) ≤ 0.021 := by
      rw [div_le_iff₀ (by linarith only [l.l₁] : 0 < p.l-0.2)]
      linarith only [l.l₁,l.shared.B]
    have hv' : p.V/(p.j-0.2) ≤ 0.254 := by
      rw [div_le_iff₀ (by linarith only [l.j₁] : 0 < p.j-0.2)]
      linarith only [l.shared.j,l.shared.V]
    refine (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_right hb hr)
      (mul_le_mul_of_nonneg_right hv' j.fee)) _).trans ?_
    rw [l.shared.j,l.shared.l]
    unfold bank pool ArcStep.price
    linarith only [hm,hr]
  intro x _
  change p.move k W F G (x,g x) - 1.13*m ≤
    (p.liftH k W F (x,g x) - ArcStep.price 0.2 * (baseCost k (unit k) p.H W x * m)) +
    (p.liftD k W G (x,g x) - ArcStep.price 0.2 * (baseCost k (unit k) p.D W x * pool m r)) +
    ((ArcStep.price 0.2 * pool m r) * baseCost k (unit k) p.D W x -
      1.13*m*gate k (unit k) p.D x)
  have hf : ArcStep.price 0.2 * (baseCost k (unit k) p.H W x * m) +
      1.13*m*gate k (unit k) p.D x ≤ 1.13*m := by
    by_cases hx : level k x ∈ p.H
    · have hz : level k x ∉ p.D := fun hz => (not_le.mpr hx) hz.2
      change rad k (unit k) x ∈ p.H at hx
      change rad k (unit k) x ∉ p.D at hz
      rw [gate,baseCost,indicator_of_mem hx,indicator_of_notMem hz,mul_zero,add_zero]
      unfold ArcStep.price
      linarith only [hm,mul_le_mul_of_nonneg_right ((l.top.price _ hx).2.trans l.shared.B) hm]
    change rad k (unit k) x ∉ p.H at hx
    rw [baseCost,indicator_of_notMem hx,zero_mul,mul_zero,zero_add]
    exact mul_le_of_le_one_right (by positivity) (by unfold gate; simp [indicator]; split <;> norm_num)
  unfold Policy.move
  linarith only [hf]

/-- Short windows meeting the zero of the modulus recover the entire
central interval. A window near the opposite extremum has a much
smaller inverse slope. -/
theorem cycle_local (l : Law p k W) (h : Test k 0.02 F m r)
    (j : Test k 0.2 G (pool m r) (bank m r))
    (_ws : Window S) (hg : State k 0.2 S g) :
    LocalCost k S (fun x => p.move k W F G (x,g x)-1.13*m)
      (0.00196*m+0.0462*r) (bank m r) (1.13*m) 5.65 := by
  have hm := h.pos
  have hr := h.fee
  refine ⟨fun _ ht wt ho => cycle_move l h j wt (hg.sub ht) ho,?_,?_,
    by positivity,by norm_num,by unfold bank; linarith only [hm,hr],
    by unfold bank; linarith only [hm,hr]⟩
  · intro T ht wt ho he
    have hi := (graph_int wt (hg.sub ht).toGraph (l.move_pay h.pay j.pay)).sub
      (integrableOn_const (C := 1.13*m) wt.vol)
    have hq := Ledger.residual l.large wt (hg.sub ht) (by norm_num) ho l.toRule.far_ticket
      (by norm_num) (by norm_num : 1/((320:ℝ)-0.2) ≤ 0.02) h.pay (pay_const hm) h.owes
    refine le_trans (hq.mono wt hi ?_) ?_
    · intro x hx
      have hx' : level k x ∈ Ici 320 := he x hx
      have hl : level k x ∈ p.H :=
        (lt_of_le_of_lt l.l₂ (by norm_num : (62:ℝ) < 320)).trans_le (he x hx)
      rw [Residue.value hx']
      have hv := mul_le_mul_of_nonneg_right
        ((l.toRule.far_ticket.price _ hx').2.trans l.shared.B) hm
      change p.liftH k W F (x,g x) + p.liftD k W G (x,g x) - 1.13*m ≤ _
      simp only [liftH,liftD,send,show rad k (unit k) x = level k x from rfl,
        indicator_of_mem hl,indicator_of_notMem (show level k x ∉ p.D from fun a =>
        (not_le.mpr hl) a.2),zero_mul,add_zero,ArcStep.price]
      unfold Flow.advance
      linarith only [hv,hm]
    unfold bank
    have hb : p.B / (320-0.2) ≤ 0.004 := (div_le_iff₀ (by norm_num)).mpr
      (by linarith only [l.shared.B])
    linarith only [mul_le_mul_of_nonneg_right hb hr,hr,hm]
  intro x _ hx
  have hj : level k x ≤ p.j := le_trans hx l.shared.j.ge
  simp only [Policy.move,liftH,liftD,send,show rad k (unit k) x = level k x from rfl,
    indicator_of_notMem (show level k x ∉ p.H from (hj.trans l.toValid.jl).not_gt),
    indicator_of_notMem (show level k x ∉ p.D from fun h => hj.not_gt h.1),
    zero_mul,zero_add,zero_sub,le_refl]

theorem cycle_test (l : Law p k W) (h : Test k 0.02 F m r)
    (j : Test k 0.2 G (pool m r) (bank m r)) :
    Test k 0.2 (p.move k W F G) (pool m r) (bank m r) := by
  have hm := h.pos
  have hr := h.fee
  have hf := l.move_pay h.pay j.pay
  refine ⟨hf,move_cycle h.cyc j.cyc,j.pos,j.fee,?_⟩
  intro S ws g hg
  have hc := cycle_local l h j ws hg
  have hi := graph_int ws hg.toGraph hf
  have hi' := Integrable.sub hi (integrableOn_const (C := 1.13*m) ws.vol)
  rcases le_or_gt 0.125 (volume.real S) with hv|hv
  · have he := hc.single.interval l.large ws hi' (by positivity) le_rfl
    rw [integral_sub hi (integrableOn_const ws.vol),setIntegral_const,smul_eq_mul,span] at he
    unfold pool bank
    linarith only [he,hm,hr,mul_le_mul_of_nonneg_left hv hm,mul_le_mul_of_nonneg_left hv hr]
  have he : (∫ x in S, p.move k W F G (x,g x)-1.13*m) ≤ bank m r := by
    obtain ⟨a,b,hab,rfl⟩ := ws.as_interval
    rw [volume_real_Ioo,max_eq_left (sub_nonneg.mpr hab)] at hv
    exact hc.short l.large hi' hv.le
  rw [integral_sub hi (integrableOn_const ws.vol),setIntegral_const,smul_eq_mul] at he
  have hv' : 0 ≤ volume.real S := measureReal_nonneg
  unfold pool
  linarith only [he,mul_nonneg hm hv',mul_nonneg hr hv']

def payExit (p : Policy) (k : ℝ) (W : ℝ → ℝ) (F : Point → ℝ) : ℕ → Point → ℝ
  | 0 => 0
  | i+1 => p.move k W F (payExit p k W F i)

def getHigh (p : Policy) (k : ℝ) (W : ℝ → ℝ) (F : Point → ℝ) : ℕ → Point → ℝ
  | 0 => 0
  | i+1 => outH p k W F + getHigh p k W (outD p k W F) i

theorem Test.exit (h : Test k 0.02 F m r) (l : Law p k W) (i : ℕ) :
    Test k 0.2 (payExit p k W F i) (pool m r) (bank m r) := by
  induction i with
  | zero =>
    have hm := h.pos
    have hr := h.fee
    exact (test_zero _ _).weaken (by unfold pool; positivity) (by unfold bank; positivity)
  | succ i ih => exact cycle_test l h ih

theorem Live.arrive (hf : Live F) (l : Law p k W) (i : ℕ) : Live (getHigh p k W F i) := by
  induction i generalizing F with
  | zero => exact live_zero
  | succ i ih => exact (hf.high l).add (ih (hf.mid l))

theorem arrive_pair (l : Law p k W) (hf : Live F) (h : Test k 0.02 G m r) (i : ℕ) :
    pair (getHigh p k W F i) G = pair F (payExit p k W G i) := by
  induction i generalizing F with
  | zero => simp [getHigh,pair,payExit]
  | succ i ih =>
    have he := (h.exit l i).live
    rw [getHigh,pair_add (hf.high l) ((hf.mid l).arrive l i) h.live,
      high_adj l hf h.live,ih (hf.mid l),mid_adj l hf he]
    exact (pair_sum hf (h.live.send l.top k) (he.send l.mid k)).symm

end StandardMapModerateThreshold.Signal

/-!
## Two real coefficients suffice for a family of lifted intervals
-/

namespace StandardMapModerateThreshold.Signal

open Flow hiding level
open Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y s t a b r C : ℝ} {S : Set ℝ} {g h : ℝ → ℝ} {F G Y : Point → ℝ}
variable {p : Policy} {W : ℝ → ℝ} {m : ℝ}

structure Dual (k s : ℝ) (F : Point → ℝ) (x y : ℝ) : Prop extends Live F where
  area : 0 ≤ x
  edge : 0 ≤ y
  cap : ∀ {G : Point → ℝ} {m r : ℝ}, Test k s G m r → pair F G ≤ x*m+y*r

theorem Dual.enlarge (h : Dual k s F x y) (ha : x ≤ a) (hb : y ≤ b) : Dual k s F a b :=
  ⟨h.toLive,h.area.trans ha,h.edge.trans hb,fun g => (h.cap g).trans
    (add_le_add (mul_le_mul_of_nonneg_right ha g.pos) (mul_le_mul_of_nonneg_right hb g.fee))⟩

theorem dual_zero (k s : ℝ) : Dual k s 0 0 0 :=
  ⟨live_zero,le_rfl,le_rfl,by intros; simp [pair]⟩

theorem Dual.bundle (h : Dual k s F x y) : Bundle s (x+y) F := by
  refine ⟨h.toPay,h.period,add_nonneg h.area h.edge,?_⟩
  intro G C hg hc hp hb
  rw [add_mul]
  exact h.cap ⟨hg,hc,hp,hp,fun S ws g ht => hb _ ws _ ht.toGraph⟩

theorem Dual.plus (h : Dual k s F x y) (j : Dual k s G a b) : Dual k s (F+G) (x+a) (y+b) := by
  refine ⟨h.toLive.add j.toLive,add_nonneg h.area j.area,add_nonneg h.edge j.edge,?_⟩
  intro Y m r t
  rw [pair_add h.toLive j.toLive t.live,add_mul,add_mul,add_add_add_comm]
  exact add_le_add (h.cap t) (j.cap t)

theorem Dual.H (h : Dual k s F x y) (l : Law p k W) (hs : 0 ≤ s) (hu : s ≤ 0.2) :
    Dual k 0.02 (outH p k W F) (0.989*x+0.0113*y) (0.085*x+0.043*y) := by
  have ha := h.area
  have hb := h.edge
  refine ⟨h.toLive.high l,by positivity,by positivity,?_⟩
  intro Y m r t
  rw [high_adj l h.toLive t.live]
  exact (h.cap (t.high l hs hu)).trans_eq (by ring)

def size (x y : ℝ) := x+0.502*y

theorem Dual.positive (h : Dual k s F x y) : 0 ≤ size x y :=
  add_nonneg h.area (mul_nonneg (by norm_num) h.edge)

theorem Dual.D (h : Dual k s F x y) (l : Law p k W) (hs : 0 ≤ s) (hu : s ≤ 0.2) :
    Dual k 0.2 (outD p k W F) (0.0242*size x y) (1.016*size x y) := by
  have hi := h.positive
  refine ⟨h.toLive.mid l,by positivity,by positivity,?_⟩
  intro Y m r t
  rw [mid_adj l h.toLive t.live]
  exact (h.cap (t.middle l hs hu)).trans_eq (by unfold size; ring)

theorem Dual.exit (h : Dual k 0.2 F x y) (l : Law p k W) (i : ℕ) :
    Dual k 0.02 (getHigh p k W F i) (1.149*x+0.00262*y) (0.19*x+0.093*y) := by
  have ha := h.area
  have hb := h.edge
  refine ⟨h.toLive.arrive l i,by positivity,by positivity,?_⟩
  intro Y m r t
  rw [arrive_pair l h.toLive t]
  exact (h.cap (t.exit l i)).trans_eq (by unfold pool bank; ring)

def link (p : Policy) (k : ℝ) (W : ℝ → ℝ) (i : ℕ) (F : Point → ℝ) :=
  getHigh p k W (outD p k W F) i + outW p k W F

theorem Dual.linked (h : Dual k 0.02 F x y) (l : Law p k W) (i : ℕ) :
    Dual k 0.02 (link p k W i F) (0.03475*size x y) (0.41109*size x y) := by
  have hi := h.positive
  have he := ((h.D l (by norm_num) (by norm_num)).exit l i)
  have hw : Dual k 0.02 (outW p k W F) (0.00427*size x y) (0.312*size x y) := by
    refine ⟨h.toLive.low l,by positivity,by positivity,?_⟩
    intro Y m r t
    rw [low_adj l h.toLive t.live]
    exact (h.cap (t.weak l)).trans_eq (by unfold size; ring)
  exact (he.plus hw).enlarge (by linarith only [hi]) (by linarith only [hi])

end StandardMapModerateThreshold.Signal
