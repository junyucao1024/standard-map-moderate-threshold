module

public import StandardMapModerateThreshold.Ledger.Policy

/-!
# Accounting for both direct letters with a single cap
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Ledger

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x z s t a b r B q d u v : ℝ} {S : Set ℝ} {g h : ℝ → ℝ} {F G : Point → ℝ}

namespace Policy

variable {p : Policy} {W : ℝ → ℝ}

def base (p : Policy) (k : ℝ) (W : ℝ → ℝ) (s : ℝ) (x : ℝ) :=
  p.main s * baseCost k (unit k) p.H W x + p.head s * gate k (unit k) p.D x

def move (p : Policy) (k : ℝ) (W : ℝ → ℝ) (F G : Point → ℝ) (u : Point) :=
  p.liftH k W F u + p.liftD k W G u

def delta (p : Policy) (k s : ℝ) (W : ℝ → ℝ) (F G : Point → ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  p.move k W F G (x,g x) - p.base k W s x

theorem Rule.move_pay (h : p.Rule k W) (hf : Pay F) (hg : Pay G) : Pay (p.move k W F G) :=
  (h.top.pay hf _ _).add (h.mid.pay hg _ _)

private theorem identity (s x a b c d z r t j u v : ℝ) (hh : z = a+b) :
    u+v-(s*(s*x)*a+j) =
      (u-s*(a*t)+(v-s*(b*(t+8*r))) + s*(z*t-s*(z*x)-c*d) +
        (s*c)*d + ((s*(s*x)+s*(8*r))*b-j)) := by
  subst z
  ring

theorem direct_identity (hp : p.Valid) (k s : ℝ) (W : ℝ → ℝ) (F G : Point → ℝ)
    (g : ℝ → ℝ) (x : ℝ) :
    p.delta k s W F G g x =
      Residue k s p.H W F (p.frozen k W) g x +
      Residue k s p.D W G (p.flex k W) g x +
      price s * (Residue k s (Ioi p.j) W (p.frozen k W) (fun _ => p.q) g x -
        (p.B-p.q)*excess p.j p.hi s W (level k x)) +
      (price s*(p.B-p.q))*excess p.j p.hi s W (level k x) +
      date k p.D W (p.shift s) (p.head s) x := by
  have he : (Ioi p.j).indicator W (level k x) =
      p.H.indicator W (level k x) + p.D.indicator W (level k x) := by
    by_cases hj : p.j < level k x
    · rcases lt_or_ge p.l (level k x) with hl|hl
      · simp [H,D,hj,hl,hl.not_ge]
      simp [H,D,hj,hl,hl.not_gt]
    have h' : ¬p.l < level k x := fun he => hj (lt_of_le_of_lt hp.jl he)
    simp [H,D,hj,h']
  unfold delta move base liftH liftD Residue date shift main flex frozen send baseCost
  apply identity
  exact he

theorem Rule.mid_quote (h : p.Rule k W) (ws : Window S) (hm : Fine.Mono k S)
    (hs : 0 ≤ s) : Quote S (date k p.D W (p.shift s) (p.head s))
      (0.000413/4*(p.shift s*p.ID-p.head s*(p.l-p.j))) := by
  refine date_quote h.large ws hm h.mid (le_trans (by norm_num) h.jpos) h.jl h.l₂
    ?_ (h.shift_nn hs) h.id
  intro x hx
  have hh : p.main s ≤ p.shift s := le_add_of_nonneg_right
    (mul_nonneg (price_pos hs).le (mul_nonneg (by norm_num) h.rd))
  exact mul_le_mul hh (h.trough _ ⟨h.w₂.trans_lt hx.1,hx.2⟩) h.m0 (h.shift_nn hs)

structure Loans (p : Policy) (k : ℝ) (W : ℝ → ℝ) (F G : Point → ℝ) : Prop where
  first : Pay F
  second : Pay G
  high : Owes k 0.02 F (p.frozen k W) p.rh
  mid : Owes k 0.2 G (p.flex k W) p.rd

theorem Rule.direct_quote (h : p.Rule k W) (d : Loans p k W F G)
    (ws : Window S) (hg : State k s S g) (hs : 0 ≤ s) (hu : s ≤ 0.2) (hm : Fine.Mono k S) :
    Quote S (p.delta k s W F G g) (p.direct s) := by
  have hs' : s ≤ 0.21 := le_trans hu (by norm_num)
  have hj : 1/(p.j-s) ≤ 0.2 := by
    rw [div_le_iff₀ (by linarith only [h.j₁,hu] : 0 < p.j-s)]
    linarith only [h.j₁,hu]
  have hl : 1/(p.l-s) ≤ 0.02 := by
    rw [div_le_iff₀ (by linarith only [h.l₁,hu] : 0 < p.l-s)]
    linarith only [h.l₁,hu]
  have hp := (price_pos hs).le
  have hb := sub_nonneg.mpr h.qB
  have qh := residual h.large ws hg hs' hm h.top
    (le_trans (by norm_num) h.l₁) hl d.first h.pay d.high
  have qd := residual h.large ws hg hs' hm h.mid h.jpos hj d.second h.payD d.mid
  have qc := capped_residual h.large ws hg hs' hm h.all h.jpos hj h.pay (pay_const h.qpos)
    (h.mean _) h.hi hb (fun x => sub_le_sub_right (h.qrange x.1).2 _)
  have qe := cap_quote h.large ws hm h.all h.jpos h.jc (h.cl.trans h.l₂) hs'
    h.lo h.left h.hi h.right h.ic
  have eq := funext (direct_identity h.toValid k s W F G g)
  rw [eq]
  exact (((qh.add qd).add (qc.mul hp)).add (qe.mul (mul_nonneg hp hb))).add (h.mid_quote ws hm hs)

end Policy

end StandardMapModerateThreshold.Ledger

/-!
## Cancellation across a weak letter and its compulsory successor
-/

namespace StandardMapModerateThreshold.Ledger

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x z s t B w d u : ℝ} {S T : Set ℝ} {g h : ℝ → ℝ} {F G : Point → ℝ}

namespace Policy

variable {p : Policy} {W : ℝ → ℝ}

theorem Loans.upper (h : p.Rule k W) (d : Loans p k W F G) :
    Owes k 0.02 F (fun _ => p.B) p.rh := by
  intro S ws g hg
  refine (d.high S ws g hg).trans (add_le_add_left ?_ _)
  exact setIntegral_mono_on (graph_int ws hg.toGraph h.pay)
    (integrableOn_const ws.vol) ws.op.measurableSet (fun x _ => (h.qrange x).2)

/-- When the successor is low the unused part of the two-step estimate can
pay for an immediate return. -/
structure Supplement (p : Policy) (k : ℝ) (W : ℝ → ℝ) (R : Point → ℝ) : Prop where
  pay : Pay R
  off : ∀ z, level k z.1 ∉ p.Wd → R z = 0
  high : ∀ z, p.l < level k (advancePoint k z).1 → R z = 0
  low : ∀ z, R z ≤ W (level k z.1) * (1.078*p.B*p.B)

variable {R : Point → ℝ}

theorem Rule.bill_quote (h : p.Rule k W) (d : Loans p k W F G) (ws : Window S)
    (hg : State k 0.02 S g) (hm : Fine.Mono k S) (hr : Supplement p k W R) :
    Quote S (fun x => (p.liftW k W F (x,g x) + R (x,g x)) -
      amount p.B p.B * baseCost k (unit k) p.Wd W x) (p.weakA*p.B/25.7*p.rh) := by
  have hi : IntegrableOn (fun x => (p.liftW k W F (x,g x) + R (x,g x)) -
      amount p.B p.B * baseCost k (unit k) p.Wd W x) S := Integrable.sub
    (graph_int ws hg.toGraph ((weak_pay h.low h.top d.first k).add hr.pay))
    (Integrable.const_mul ((h.low.base_pay _ _).int_on ws.vol) _)
  refine ⟨hi,restrict_piece h.large ws hm h.low.span hi ?_ ?_⟩
  · intro x _ hx
    change rad k (unit k) x ∉ p.Wd at hx
    rw [hr.off (x,g x) hx]
    simp [liftW,weak,indicator,baseCost,send,hx]
  intro T ht wt he
  have hh : Thin k T g := ⟨wt,hg.sub ht,hm.imp (fun h => h.mono ht) (fun h => h.mono ht),fun x hx =>
    ⟨h.w₁.trans_lt (he x hx).1,(he x hx).2.trans h.j₂⟩⟩
  refine hh.weak_settle h.large h.upper h.l₁ h.low h.discount (lt_of_lt_of_le (by norm_num) h.w₁)
    he h.top d.first h.top.cap h.rh (d.upper h) (hi.mono_set ht) ?_
  intro x hx
  unfold baseCost
  rw [show rad k (unit k) x = level k x from rfl,indicator_of_mem (he x hx)]
  refine sub_le_sub ?_ le_rfl
  split
  next hL => rw [hr.high (x,g x) hL,add_zero]; exact le_rfl
  next hL =>
    have hu : (x,g x) ∉ pass k p.l := fun hm => hL hm.1
    rw [liftW,weak,indicator_of_notMem hu,zero_add]
    exact hr.low _

theorem Rule.supplement_quote (h : p.Rule k W) (d : Loans p k W F G) (ws : Window S)
    (hg : State k 0.02 S g) (hm : Fine.Mono k S) (hr : Supplement p k W R) :
    Quote S (fun x => (p.liftW k W F (x,g x) + R (x,g x)) - p.head 0.02*gate k (unit k) p.Wd x)
      p.extraW := by
  have ha : 0 ≤ amount p.B p.B := (h.main_nn (by norm_num)).trans h.weak
  have hh := date_quote h.large ws hm h.low (le_trans (by norm_num) h.w₁) h.w₂
    (le_trans h.j₂ (by norm_num)) (t := p.head 0.02)
    (fun x hx => mul_le_mul h.weak (h.trough x ⟨hx.1,hx.2.trans h.jl⟩) h.m0 ha) ha h.iw
  have he := (h.bill_quote d ws hg hm hr).add hh
  unfold date at he
  simpa only [Wd,extraW,sub_add_sub_cancel] using he

theorem Rule.extra_quote (h : p.Rule k W) (d : Loans p k W F G) (ws : Window S)
    (hg : State k 0.02 S g) (hm : Fine.Mono k S) :
    Quote S (fun x => p.liftW k W F (x,g x) - p.head 0.02*gate k (unit k) p.Wd x)
      p.extraW := by
  have hr : Supplement p k W (fun _ => 0) :=
    ⟨pay_const le_rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ =>
      mul_nonneg (h.pos.trans (h.bot _)) (mul_nonneg (mul_nonneg (by norm_num) h.top.cap) h.top.cap)⟩
  simpa only [add_zero] using h.supplement_quote d ws hg hm hr

def spend (p : Policy) (k : ℝ) (W : ℝ → ℝ) (F G : Point → ℝ) (u : Point) :=
  p.move k W F G u + p.liftW k W F u

theorem Rule.spend_pay (h : p.Rule k W) (hf : Pay F) (hg : Pay G) :
    Pay (p.spend k W F G) :=
  (h.move_pay hf hg).add (weak_pay h.low h.top hf k)

theorem Rule.baseline (h : p.Rule k W) (hs : 0 ≤ s) (x : ℝ) :
    p.base k W s x + p.head s*gate k (unit k) p.Wd x ≤ p.main s*p.Q k W x := by
  have hn := h.main_nn hs
  have hh := mul_le_mul_of_nonneg_left h.central hn
  unfold base gate baseCost Q head
  change p.main s*p.H.indicator W (level k x) +
    p.main s*p.m*p.D.indicator (fun _ => 1) (level k x) +
    p.main s*p.m*p.Wd.indicator (fun _ => 1) (level k x) ≤ _
  by_cases hl : p.l < level k x
  · have hj := h.jl.trans_lt hl
    simp [H,D,Wd,hl,hl.not_ge,hj.not_ge,max_eq_right hl.le]
  rw [max_eq_left (not_lt.mp hl)]
  by_cases hj : p.j < level k x
  · simpa [H,D,Wd,hl,not_lt.mp hl,hj,hj.not_ge] using hh
  have hv := h.pos.trans (h.bot p.l)
  by_cases hw : p.w < level k x
  · simpa [H,D,Wd,hl,hj,not_lt.mp hj,hw] using hh
  simpa [H,D,Wd,hl,hj,hw] using mul_nonneg hn hv

theorem Rule.high_bound (h : p.Rule k W) (d : Loans p k W F G) (ws : Window S)
    (hg : State k 0.02 S g) :
    (∫ x in S, p.spend k W F G (x,g x) - p.main 0.02*p.Q k W x) ≤
      p.tariff * span S 0.502 := by
  have hi : IntegrableOn (fun x => p.spend k W F G (x,g x) - p.main 0.02*p.Q k W x) S :=
    Integrable.sub (graph_int ws hg.toGraph (h.spend_pay d.first d.second))
      (Integrable.const_mul (h.qpay.int_on ws.vol) _)
  apply Quarters.interval _ h.large ws hi h.fee le_rfl
  intro T ht wt hm
  have hh := h.direct_quote d wt (hg.sub ht) (by norm_num) (by norm_num) hm
  refine (hh.add (h.extra_quote d wt (hg.sub ht) hm)).mono wt (hi.mono_set ht) ?_
  intro x _
  unfold delta spend
  linarith only [h.baseline (s := 0.02) (by norm_num) x]

end Policy

end StandardMapModerateThreshold.Ledger

/-!
## Boundary credits on a transition from the middle band
-/

namespace StandardMapModerateThreshold.Ledger

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x s B q d C u : ℝ} {S T : Set ℝ} {g h : ℝ → ℝ} {F G : Point → ℝ}

namespace Policy

variable {p : Policy} {W : ℝ → ℝ}

theorem Loans.full (d : Loans p k W F G) (h : p.Rule k W) :
    Owes k 0.02 F (fun _ => p.q) (p.rh+p.ω) := by
  intro S ws g hg
  refine (d.high _ ws _ hg).trans ?_
  rw [add_comm p.rh,← add_assoc]
  exact add_le_add_left (h.mean _ _ ws _ hg) _

theorem Rule.far_ticket (h : p.Rule k W) : Ticket (Ici 320) 320 p.B W := by
  have he : Ici (320 : ℝ) ⊆ p.H := fun u hu =>
    lt_of_lt_of_le (lt_of_le_of_lt h.l₂ (by norm_num)) hu
  exact ⟨ordConnected_Ici,fun _ hu => hu,h.top.cap,h.top.meas,
    h.top.anti.mono he,fun u hu => h.top.price u (he hu)⟩

def error (p : Policy) (k : ℝ) (W : ℝ → ℝ) (F G : Point → ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  p.move k W F G (x,g x) - p.main 0.2*p.Q k W x

theorem Rule.far_price (h : p.Rule k W) (d : Loans p k W F G)
    (ws : Window S) (hg : State k 0.2 S g) (hm : Fine.Mono k S)
    (he : ∀ x ∈ S, 320 ≤ level k x) (hi : IntegrableOn (p.error k W F G g) S) :
    (∫ x in S, p.error k W F G g x) ≤ p.rd/2 := by
  have hq := residual h.large ws hg (by norm_num) hm h.far_ticket (by norm_num)
    (by norm_num : 1/((320:ℝ)-0.2) ≤ 0.02) d.first (pay_const h.qpos) (d.full h)
  apply le_trans _ h.far
  refine hq.mono ws hi ?_
  intro x hx
  have hh : p.l < level k x := (lt_of_le_of_lt h.l₂ (by norm_num)).trans_le (he x hx)
  have ha := (h.far_ticket.price _ (he x hx)).1
  have hv : price 0.2*p.q ≤ p.main 0.2 :=
    le_mul_of_one_le_left (mul_nonneg (price_pos (by norm_num)).le h.qpos)
      (by norm_num [ArcStep.price])
  rw [Residue.value (show level k x ∈ Ici 320 from he x hx)]
  unfold error move liftH liftD send Q
  simp only [show rad k (unit k) x = level k x from rfl,indicator_of_mem (show level k x ∈ p.H from hh),
    indicator_of_notMem (show level k x ∉ p.D from fun h => hh.not_ge h.2),
    zero_mul,add_zero,max_eq_right hh.le,mul_sub]
  rw [mul_comm (p.main _)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hv ha) _

theorem Rule.middle_bound (h : p.Rule k W) (d : Loans p k W F G) (ws : Window S)
    (hg : State k 0.2 S g) :
    (∫ x in S, p.error k W F G g x) ≤ volume.real S * (8*p.rd) + p.rd := by
  have hi : IntegrableOn (p.error k W F G g) S :=
    Integrable.sub (graph_int ws hg.toGraph (h.move_pay d.first d.second))
      (Integrable.const_mul (h.qpay.int_on ws.vol) _)
  have hj : 0 ≤ p.j := le_trans (by norm_num) h.jpos
  have hn := h.main_nn (s := 0.2) (by norm_num)
  refine LocalCost.total (D := p.direct 0.2) (C := p.head 0.2) (J := p.j)
    ⟨?_,fun T ht wt hm he => h.far_price d wt (hg.sub ht) hm he (hi.mono_set ht),
    ?_,mul_nonneg hn h.m0,hj,h.one,h.two⟩ h.large ws hi h.rd
  · intro T ht wt hm
    have he := h.direct_quote d wt (hg.sub ht) (by norm_num) le_rfl hm
    refine he.mono wt (hi.mono_set ht) ?_
    intro x _
    have hz := mul_nonneg (mul_nonneg hn h.m0) ((gate_pay k (unit k) h.low.span.measurableSet).nn x)
    exact sub_le_sub_left ((le_add_of_nonneg_right hz).trans (h.baseline (by norm_num) x)) _
  intro x _ hx
  have hl := hx.trans h.jl
  have he := mul_le_mul_of_nonneg_left h.central hn
  simp only [error,move,liftH,liftD,send,Q,head,level,
    indicator_of_notMem (show rad k (unit k) x ∉ p.H from hl.not_gt),
    indicator_of_notMem (show rad k (unit k) x ∉ p.D from fun q => hx.not_gt q.1),
    zero_mul,zero_add,zero_sub,max_eq_left hl,neg_le_neg_iff]
  exact he

end Policy

end StandardMapModerateThreshold.Ledger

/-!
## A finite-horizon recursion with two boundary allowances
-/

namespace StandardMapModerateThreshold.Ledger

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z s t a b r L d u v : ℝ} {S : Set ℝ} {f g h : ℝ → ℝ} {F G : Point → ℝ}

namespace Policy

variable {p : Policy} {W : ℝ → ℝ}
variable {P R : Point → ℝ}

theorem Valid.main_le (h : p.Valid) : p.main 0.02 ≤ 1 := by
  apply le_trans _ h.price
  have hv : ArcStep.price 0.02 ≤ ArcStep.price 0.2 := by norm_num [ArcStep.price]
  exact mul_le_mul hv (mul_le_mul_of_nonneg_right hv h.qpos)
    (mul_nonneg (price_pos (by norm_num)).le h.qpos) (price_pos (by norm_num)).le

theorem Rule.f_lower (h : p.Rule k W) (ws : Window S) :
    p.f*volume.real S ≤ ∫ x in S, p.Q k W x := by
  rw [mul_comm,← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on (integrableOn_const ws.vol) (h.qpay.int_on ws.vol)
    ws.op.measurableSet (fun x _ => (h.qrange x).1)

def Funds (k s : ℝ) (P : Point → ℝ) (t b : ℝ) :=
  ∀ S, Window S → ∀ g, State k s S g → (∫ x in S, P (x,g x)) ≤ t*volume.real S + b

structure Deposit (p : Policy) (k : ℝ) (P R : Point → ℝ) : Prop where
  first : Pay P
  second : Pay R
  high : Funds k 0.02 P p.gap p.spare
  mid : Funds k 0.2 R p.space 0

private theorem arithmetic (z f a m x y r d v : ℝ)
    (he : f*v ≤ a) (hm : m ≤ 1) (hx : x-m*a ≤ d*(v+0.502))
    (hy : y ≤ ((1-m)*f-d)*v+(r-d*0.502)) (hz : z = y+x) : z ≤ a+r := by
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hm),hx,hy,hz]

theorem Deposit.step (a : p.Deposit k P R) (h : p.Rule k W) (d : Loans p k W F G) :
    Loans p k W (P + p.spend k W F G) (R + p.move k W F G) := by
  have hs := h.spend_pay d.first d.second
  have hm := h.move_pay d.first d.second
  refine ⟨a.first.add hs,a.second.add hm,?_,?_⟩
  · intro S ws g hg
    have he := h.high_bound d ws hg
    rw [integral_sub (graph_int ws hg.toGraph hs)
      (Integrable.const_mul (h.qpay.int_on ws.vol) _), integral_const_mul] at he
    exact arithmetic _ _ _ _ _ _ _ _ _ (h.f_lower ws) h.main_le he (a.high S ws g hg)
      (integral_add (graph_int ws hg.toGraph a.first) (graph_int ws hg.toGraph hs))
  intro S ws g hg
  have he := h.middle_bound d ws hg
  unfold error at he
  rw [integral_sub (graph_int ws hg.toGraph hm)
    (Integrable.const_mul (h.qpay.int_on ws.vol) _), integral_const_mul] at he
  have hy := a.mid S ws g hg
  unfold space at hy
  simp only [Pi.add_apply,flex]
  rw [integral_add (graph_int ws hg.toGraph a.second) (graph_int ws hg.toGraph hm),
    integral_add (h.qpay.int_on ws.vol) (integrableOn_const ws.vol),setIntegral_const,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (h.f_lower ws) (sub_nonneg.mpr h.price),he,hy]

theorem Rule.empty (h : p.Rule k W) : p.Loans k W 0 0 := by
  have hz : Pay (0 : Point → ℝ) := pay_const le_rfl
  refine ⟨hz,hz,?_,?_⟩
  · intro S _ g _
    simp only [Pi.zero_apply,integral_zero]
    exact add_nonneg (integral_nonneg (fun x => h.pay.nn _)) h.rh
  intro S _ g _
  simp only [Pi.zero_apply,integral_zero]
  exact add_nonneg (integral_nonneg (fun x => h.payD.nn _)) h.rd

abbrev Duo := (Point → ℝ) × (Point → ℝ)

def roll (p : Policy) (k : ℝ) (W : ℝ → ℝ) (P R : Point → ℝ) : ℕ → Duo
| 0 => (0,0)
| n+1 =>
  let u := roll p k W P R n
  (P + p.spend k W u.1 u.2,R + p.move k W u.1 u.2)

theorem Deposit.roll (a : p.Deposit k P R) (h : p.Rule k W) (n : ℕ) :
    p.Loans k W (p.roll k W P R n).1 (p.roll k W P R n).2 := by
  induction n with
  | zero => exact h.empty
  | succ n ih => exact a.step h ih

theorem pass_cycle (k L x y : ℝ) (m n : ℤ) :
    (x+m,y+n) ∈ pass k L ↔ (x,y) ∈ pass k L := by
  simp only [pass,mem_ofPred_eq,level,phi_period,
    show phi k x+2*m-(y+n) = phi k x-y+↑(2*m-n) by push_cast; ring,rad_period]

theorem weak_cycle (h : Cyclic F) : Cyclic (p.liftW k W F) := by
  intro x y m n
  simp only [liftW,weak,indicator,
    ((h.step k (unit k) (Ioi p.l) W).step k (unit k) p.Wd W) x y m n]
  classical
  exact if_congr (pass_cycle k p.l x y m n) rfl rfl

theorem move_cycle (hf : Cyclic F) (hg : Cyclic G) : Cyclic (p.move k W F G) :=
  fun x y m n => congrArg₂ (· + ·) (hf.step k (unit k) p.H W x y m n)
    (hg.step k (unit k) p.D W x y m n)

theorem roll_cycle (hp : Cyclic P) (hr : Cyclic R) (n : ℕ) :
    Cyclic (p.roll k W P R n).1 ∧ Cyclic (p.roll k W P R n).2 := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    have hm := move_cycle (p := p) (k := k) (W := W) ih.1 ih.2
    have hw := weak_cycle (p := p) (k := k) (W := W) ih.1
    exact ⟨fun x y m i => congrArg₂ (· + ·) (hp x y m i)
      (congrArg₂ (· + ·) (hm x y m i) (hw x y m i)),
      fun x y m i => congrArg₂ (· + ·) (hr x y m i) (hm x y m i)⟩

end Policy

end StandardMapModerateThreshold.Ledger
