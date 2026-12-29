module

public import StandardMapModerateThreshold.ArcStep.Weak

/-!
# Additive bounds for signed costs on a single branch
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Ledger

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x s t a b r B w C E u : ℝ} {S T : Set ℝ} {f g : ℝ → ℝ} {F G : Point → ℝ}

structure Quote (S : Set ℝ) (f : ℝ → ℝ) (r : ℝ) : Prop where
  int : IntegrableOn f S
  le : (∫ x in S, f x) ≤ r

theorem Quote.add (hf : Quote S f r) (hg : Quote S g s) :
    Quote S (fun x => f x + g x) (r+s) := by
  refine ⟨Integrable.add hf.int hg.int,?_⟩
  rw [integral_add hf.int hg.int]
  exact add_le_add hf.le hg.le

theorem Quote.mul (hf : Quote S f r) (hc : 0 ≤ C) :
    Quote S (fun x => C*f x) (C*r) := by
  refine ⟨Integrable.const_mul hf.int _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.le hc

theorem Quote.mono (hf : Quote S f r) (hm : Window S)
    (hg : IntegrableOn g S) (hc : ∀ x ∈ S, g x ≤ f x) :
    (∫ x in S, g x) ≤ r :=
  (setIntegral_mono_on hg hf.int hm.op.measurableSet hc).trans hf.le

theorem Quote.enlarge (hf : Quote S f r) (he : r ≤ s) : Quote S f s :=
  ⟨hf.int,hf.le.trans he⟩

variable {P : Set ℝ} {W : ℝ → ℝ}

def Residue (k s : ℝ) (P : Set ℝ) (W : ℝ → ℝ) (F G : Point → ℝ)
    (g : ℝ → ℝ) (x : ℝ) :=
  send k (unit k) P W F (x,g x) - price s * send k (unit k) P W G (x,g x)

theorem price_pos (hs : 0 ≤ s) : 0 < price s := by unfold price; positivity

theorem Residue.int (w : Window S) (hg : Graph s S g) (ht : Ticket P a B W)
    (hF : Pay F) (hG : Pay G) (k : ℝ) : IntegrableOn (Residue k s P W F G g) S :=
  Integrable.sub (graph_int w hg (ht.pay hF _ _))
    (Integrable.const_mul (graph_int w hg (ht.pay hG _ _)) (price s))

theorem Residue.zero (hx : level k x ∉ P) :
    Residue k s P W F G g x = 0 := by
  change rad k (unit k) x ∉ P at hx
  simp [Residue,send,hx]

theorem Residue.value (hx : level k x ∈ P) :
    Residue k s P W F G g x =
      W (level k x) * (F (advance k g x,x)-price s*G (advance k g x,x)) := by
  dsimp only [Residue,send]
  change rad k (unit k) x ∈ P at hx
  rw [indicator_of_mem hx,mul_sub,mul_left_comm (price s)]
  rfl

theorem residual (hk : 1550 ≤ K k) (ws : Window S) (hg : State k s S g)
    (hs : s ≤ 0.21) (hm : Fine.Mono k S) (ht : Ticket P a B W) (ha : 5 ≤ a)
    (hv : 1/(a-s) ≤ t) (hF : Pay F) (hG : Pay G) (ho : Owes k t F G r) :
    Quote S (Residue k s P W F G g) (B/(a-s)*r) := by
  have hi := Residue.int ws hg.toGraph ht hF hG k
  refine ⟨hi,restrict_piece hk ws hm ht.span hi
    (fun _ _ hx => (Residue.zero hx).le) ?_⟩
  exact fun T ht' wt hp =>
    send_price hk wt (hg.sub ht') hs (hm.sub ht') ht ha hp hv hF hG ho (hi.mono_set ht')
      (fun _ hx => (Residue.value (hp _ hx)).le)

def excess (a E s : ℝ) (W : ℝ → ℝ) (u : ℝ) :=
  (Ioi a).indicator (fun u => max 0 (W u-E*(u-s))) u

theorem excess_pay (ht : Ticket (Ioi a) a B W) (hs : s ≤ a) (he : 0 ≤ E) :
    Pay (excess a E s W) := by
  refine ⟨Measurable.indicator (by have := ht.meas; fun_prop) measurableSet_Ioi,
    fun _ => indicator_nonneg (fun _ _ => le_max_left _ _) _,B,ht.cap,fun u => ?_⟩
  by_cases hu : u ∈ Ioi a
  · rw [excess,indicator_of_mem hu]
    exact max_le ht.cap ((sub_le_self _ (mul_nonneg he
      (sub_nonneg.mpr (hs.trans (ht.low _ hu))))).trans (ht.price _ hu).2)
  rw [excess,indicator_of_notMem hu]; exact ht.cap

theorem capped_residual (hk : 1550 ≤ K k) (ws : Window S) (hg : State k s S g)
    (hs : s ≤ 0.21) (hm : Fine.Mono k S) (ht : Ticket (Ioi a) a B W) (ha : 5 ≤ a)
    (hv : 1/(a-s) ≤ t) (hF : Pay F) (hG : Pay G) (ho : Owes k t F G r)
    (hE : 0 ≤ E) (hC : 0 ≤ C) (hd : ∀ u, F u-G u ≤ C) :
    Quote S (fun x => Residue k s (Ioi a) W F G g x - C*excess a E s W (level k x))
      (E*r) := by
  have hp := (excess_pay (s := s) ht (by linarith only [ha,hs]) hE).comp (level_cont k).measurable
  have hi : IntegrableOn (fun x => Residue k s (Ioi a) W F G g x -
      C*excess a E s W (level k x)) S :=
    Integrable.sub (Residue.int ws hg.toGraph ht hF hG k)
      (Integrable.const_mul (hp.int_on ws.vol) C)
  refine ⟨hi,restrict_piece hk ws hm ht.span hi ?_ ?_⟩
  · intro x _ hx
    rw [Residue.zero hx,excess,indicator_of_notMem hx,mul_zero,sub_zero]
  intro T ht' wt hp'
  apply send_cap hk wt (hg.sub ht') hs (hm.sub ht') ht ha hp' hv hF hG ho hE hC hd
    (hi.mono_set ht')
  intro x hx
  rw [Residue.value (hp' x hx),excess,indicator_of_mem (hp' x hx)]
  exact le_rfl

theorem density_price (hk : 1550 ≤ K k) (ws : Window S) (hm : Fine.Mono k S)
    (hp : P.OrdConnected) (hr : P ⊆ Ioc (0:ℝ) 62) (hi : IntegrableOn f S)
    (hj : IntegrableOn W P) (hn : ∀ x ∈ P, 0 ≤ W x)
    (he : ∀ x ∈ S, level k x ∈ P → f x ≤ W (level k x))
    (hz : ∀ x ∈ S, level k x ∉ P → f x ≤ 0) :
    Quote S f (0.000413/4 * ∫ u in P, W u) := by
  refine ⟨hi,restrict_piece hk ws hm hp hi hz ?_⟩
  exact fun T ht wt hh => (density hk).branch wt hp.measurableSet hr (hi.mono_set ht)
    hj hn hh fun x hx => he x (ht hx) (hh _ hx)

def date (k : ℝ) (P : Set ℝ) (W : ℝ → ℝ) (s t : ℝ) (x : ℝ) :=
  s*baseCost k (unit k) P W x - t*gate k (unit k) P x

theorem date_int (ws : Window S) (ht : Ticket P a B W) (s t k : ℝ) :
    IntegrableOn (date k P W s t) S :=
  Integrable.sub (Integrable.const_mul ((ht.base_pay _ _).int_on ws.vol) _)
    (Integrable.const_mul ((gate_pay _ _ ht.span.measurableSet).int_on ws.vol) _)

theorem date_quote (hk : 1550 ≤ K k) (ws : Window S) (hm : Fine.Mono k S)
    (ht : Ticket (Ioc a b) a B W) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 62)
    (hl : ∀ x ∈ Ioc a b, t ≤ s*W x) (hs : 0 ≤ s)
    (hi : (∫ u in Ioc a b, W u) ≤ r) :
    Quote S (date k (Ioc a b) W s t) (0.000413/4 * (s*r - t*(b-a))) := by
  have hj := ht.int
  have hv := integrableOn_const (C := t) (measure_Ioc_lt_top (a := a) (b := b) (μ := volume)).ne
  have hu : IntegrableOn (fun u => s*W u-t) (Ioc a b) :=
    Integrable.sub (Integrable.const_mul hj s) hv
  apply Quote.enlarge (density_price hk ws hm ht.span (Ioc_subset_Ioc ha hb) (date_int ws ht _ _ _)
    hu (fun u hx => sub_nonneg.mpr (hl _ hx)) ?_ ?_)
  · rw [integral_sub (Integrable.const_mul hj _) hv,integral_const_mul,setIntegral_const,
      volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul,mul_comm (b-a)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_left hi hs) _)
      (by norm_num)
  · intro x _ hx
    change rad k (unit k) x ∈ _ at hx
    simp [date,baseCost,gate,hx,level]
  intro x _ hx
  change rad k (unit k) x ∉ _ at hx
  simp [date,baseCost,gate,hx]

theorem cap_quote (hk : 1550 ≤ K k) (ws : Window S) (hm : Fine.Mono k S)
    (ht : Ticket (Ioi a) a B W) (ha : 5 ≤ a) (hab : a < b) (hb : b ≤ 62)
    (hs : s ≤ 0.21) (hl : 0 ≤ t) (ht' : t*(b-0.21) ≤ W b)
    (he : 0 ≤ E) (he' : W b ≤ E*(b-0.21)) (hi : (∫ u in Ioc a b, W u) ≤ r) :
    Quote S (fun x => excess a E s W (level k x))
      (0.000413/4*(r-t*(b-a)*((b+a)/2-0.21))) := by
  have hb' : b ∈ Ioi a := hab
  have hk' : s ≤ a := by linarith only [hs,ha]
  have hm' := (excess_pay ht hk' he).comp (level_cont k).measurable
  have hW : IntegrableOn W (Ioc a b) :=
    ((ht.raw.int_on measure_Ioc_lt_top.ne).congr_fun
      (fun x hx => indicator_of_mem (show x ∈ Ioi a from hx.1) _) measurableSet_Ioc)
  have hc : IntegrableOn (fun u => u-0.21) (Ioc a b) :=
    (continuous_id.sub continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hj : IntegrableOn (fun x => W x-t*(x-0.21)) (Ioc a b) :=
    Integrable.sub hW (Integrable.const_mul hc t)
  have hn (x : ℝ) (hx : x ∈ Ioc a b) : 0 ≤ W x-t*(x-0.21) :=
    sub_nonneg.mpr (((mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 _) hl).trans ht').trans
      (ht.anti (show x ∈ Ioi a from hx.1) hb' hx.2))
  apply Quote.enlarge (density_price hk ws hm ordConnected_Ioc
    (Ioc_subset_Ioc (by linarith only [ha] : 0 ≤ a) hb) (hm'.int_on ws.vol) hj hn ?_ ?_)
  · have hq : IntegrableOn (fun x => x) (Ioc a b) :=
      continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [integral_sub hW (Integrable.const_mul hc _),integral_const_mul,
      integral_sub hq (integrableOn_const measure_Ioc_lt_top.ne),
      ← intervalIntegral.integral_of_le (f := fun x => x) hab.le,integral_id,setIntegral_const,
      volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab.le),smul_eq_mul]
    linarith only [hi]
  · intro x _ hx
    change excess a E s W (level k x) ≤ _
    rw [excess,indicator_of_mem (show level k x ∈ Ioi a from hx.1)]
    apply max_le (hn _ hx)
    have hte : t ≤ E :=
      le_of_mul_le_mul_right (ht'.trans he') (by linarith only [ha,hab])
    exact sub_le_sub_left (mul_le_mul hte (sub_le_sub_left hs _)
      (by linarith only [ha,hx.1]) he) _
  intro x _ hx
  change excess a E s W (level k x) ≤ _
  by_cases hv : level k x ∈ Ioi a
  · have hv' : b ≤ level k x := le_of_not_ge fun hy => hx ⟨hv,hy⟩
    rw [excess,indicator_of_mem hv]
    exact max_le le_rfl (sub_nonpos.mpr (((ht.anti hb' hv hv').trans he').trans
      (mul_le_mul_of_nonneg_left (sub_le_sub hv' hs) he)))
  rw [excess,indicator_of_notMem hv]

end StandardMapModerateThreshold.Ledger

/-!
## Common parameters for the logarithmic and clipped logarithmic tests
-/

namespace StandardMapModerateThreshold.Ledger

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x s t B w q u : ℝ} {S : Set ℝ} {f g h : ℝ → ℝ} {F : Point → ℝ}

structure Policy where
  w : ℝ
  j : ℝ
  l : ℝ
  c : ℝ
  f : ℝ
  m : ℝ
  A : ℝ
  weakA : ℝ
  V : ℝ
  B : ℝ
  q : ℝ
  ω : ℝ
  IW : ℝ
  ID : ℝ
  IC : ℝ
  lo : ℝ
  hi : ℝ
  rh : ℝ
  rd : ℝ

variable {p : Policy} {W : ℝ → ℝ}

namespace Policy

def H (p : Policy) := Ioi p.l
def D (p : Policy) := Ioc p.j p.l
def Wd (p : Policy) := Ioc p.w p.j
def Q (p : Policy) (k : ℝ) (W : ℝ → ℝ) (x : ℝ) := W (max p.l (level k x))
def main (p : Policy) (s : ℝ) := price s * (price s * p.q)
def frozen (p : Policy) (k : ℝ) (W : ℝ → ℝ) (x : Point) := p.Q k W x.1
def flex (p : Policy) (k : ℝ) (W : ℝ → ℝ) (x : Point) := p.Q k W x.1 + 8*p.rd

def shift (p : Policy) (s : ℝ) := p.main s + price s*(8*p.rd)
def head (p : Policy) (s : ℝ) := p.main s * p.m
def rise (p : Policy) := p.IC-p.lo*(p.c-p.j)*((p.c+p.j)/2-0.21)

def hcharge (p : Policy) (s : ℝ) := p.B/(p.l-s)*p.rh

def direct (p : Policy) (s : ℝ) := p.hcharge s + p.V/(p.j-s)*p.rd +
    price s * (p.hi*p.ω) + (price s*(p.B-p.q))*(0.000413/4*p.rise) +
    0.000413/4*(p.shift s*p.ID - p.head s*(p.l-p.j))

def extraW (p : Policy) := p.weakA*p.B/25.7*p.rh +
  0.000413/4*(amount p.B p.B*p.IW - p.head 0.02*(p.j-p.w))

def tariff (p : Policy) := 4 * (p.direct 0.02 + p.extraW)
def gap (p : Policy) := (1 - p.main 0.02)*p.f - p.tariff
def spare (p : Policy) := p.rh - p.tariff*0.502
def space (p : Policy) := (1 - p.main 0.2)*p.f

def liftH (p : Policy) (k : ℝ) (W : ℝ → ℝ) (F : Point → ℝ) :=
  send k (unit k) p.H W F
def liftD (p : Policy) (k : ℝ) (W : ℝ → ℝ) (F : Point → ℝ) :=
  send k (unit k) p.D W F
def liftW (p : Policy) (k : ℝ) (W : ℝ → ℝ) (F : Point → ℝ) :=
  weak k p.l p.Wd W F

structure Valid (p : Policy) : Prop where
  w₁ : 0.05 ≤ p.w
  w₂ : p.w ≤ p.j
  j₁ : 5.2 ≤ p.j
  j₂ : p.j ≤ 5.65
  jc : p.j < p.c
  cl : p.c ≤ p.l
  l₁ : 54 ≤ p.l
  l₂ : p.l ≤ 62
  pos : 0 ≤ p.f
  balance : p.f ≤ p.q
  qB : p.q ≤ p.B
  m0 : 0 ≤ p.m
  om : 0 ≤ p.ω
  lo : 0 ≤ p.lo
  hi : 0 ≤ p.hi
  rh : 0 ≤ p.rh
  rd : 0 ≤ p.rd
  price : p.main 0.2 ≤ 1
  weak : p.main 0.02 ≤ amount p.B p.B
  one : p.direct 0.2 ≤ p.rd
  two : 2*p.direct 0.2 - 2*(p.j/9800)*p.head 0.2 ≤ p.rd
  far : p.B/(320-0.2)*(p.rh+p.ω) ≤ p.rd/2
  fee : 0 ≤ p.direct 0.02+p.extraW

structure Rule (p : Policy) (k : ℝ) (W : ℝ → ℝ) : Prop extends p.Valid where
  large : 1550 ≤ K k
  upper : K k ≤ 10000
  top : Ticket p.H p.l p.B W
  all : Ticket (Ioi p.j) p.j p.V W
  low : Ticket p.Wd p.w p.A W
  bot : ∀ u, p.f ≤ W u
  cap : W p.l ≤ p.B
  central : p.m ≤ W p.l
  trough : ∀ u ∈ Ioc p.w p.l, p.m ≤ W u
  left : p.lo*(p.c-0.21) ≤ W p.c
  right : W p.c ≤ p.hi*(p.c-0.21)
  iw : (∫ u in p.Wd, W u) ≤ p.IW
  id : (∫ u in p.D, W u) ≤ p.ID
  ic : (∫ u in Ioc p.j p.c, W u) ≤ p.IC
  avg : ∀ S, Window S → (∫ x in S, p.Q k W x) ≤ volume.real S*p.q + p.ω
  discount : WeakCap p.Wd W p.weakA

theorem Rule.mid (h : p.Rule k W) : Ticket p.D p.j p.V W :=
  ⟨ordConnected_Ioc,fun _ hu => hu.1.le,h.all.cap,h.all.meas,
    h.all.anti.mono Ioc_subset_Ioi_self,fun u hu => h.all.price u hu.1⟩

theorem Valid.jl (h : p.Valid) : p.j ≤ p.l := h.jc.le.trans h.cl
theorem Valid.qpos (h : p.Valid) : 0 ≤ p.q := h.pos.trans h.balance
theorem Valid.jpos (h : p.Valid) : 5 ≤ p.j := le_trans (by norm_num) h.j₁

theorem Valid.main_nn (h : p.Valid) (hs : 0 ≤ s) : 0 ≤ p.main s :=
  mul_nonneg (price_pos hs).le (mul_nonneg (price_pos hs).le h.qpos)

theorem Valid.shift_nn (h : p.Valid) (hs : 0 ≤ s) : 0 ≤ p.shift s :=
  add_nonneg (h.main_nn hs) (mul_nonneg (price_pos hs).le (mul_nonneg (by norm_num) h.rd))

theorem Rule.qrange (h : p.Rule k W) (x : ℝ) : p.Q k W x ∈ Icc p.f p.B := by
  refine ⟨h.bot _,?_⟩
  rcases le_or_gt (level k x) p.l with hx|hx
  · rw [Q,max_eq_left hx]
    exact h.cap
  rw [Q,max_eq_right hx.le]
  exact (h.top.price _ hx).2

theorem Rule.qpay (h : p.Rule k W) : Pay (p.Q k W) :=
  ⟨h.top.meas.comp (measurable_const.max (level_cont k).measurable),
    fun x => h.pos.trans (h.qrange x).1,p.B,h.top.cap,fun x => (h.qrange x).2⟩

theorem Rule.pay (h : p.Rule k W) : Pay (p.frozen k W) :=
  h.qpay.comp measurable_fst

theorem Rule.payD (h : p.Rule k W) : Pay (p.flex k W) :=
  h.pay.add (pay_const (mul_nonneg (by norm_num) h.rd))

theorem Rule.mean (h : p.Rule k W) (t : ℝ) : Owes k t (p.frozen k W) (fun _ => p.q) p.ω := by
  apply constant_bound
  intro S hs g _
  rw [mul_comm]
  exact h.avg S hs

end Policy

end StandardMapModerateThreshold.Ledger
