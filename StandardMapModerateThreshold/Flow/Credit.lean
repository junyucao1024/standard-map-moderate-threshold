module

public import StandardMapModerateThreshold.Flow.Price

/-!
# Shared parameters for the two graph states and the intermediate step
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal

/-- The three letters in decreasing order of the potential are H, D and W.
The slope following a letter has the matching subscript. -/
structure Row where
  w : ℝ
  j : ℝ
  l : ℝ
  sh : ℝ
  sd : ℝ
  sw : ℝ
  b : ℝ
  B : ℝ
  V : ℝ
  W : ℝ
  floor : ℝ
  q : ℝ
  ω : ℝ
  d : ℝ
  ε : ℝ
  id : ℝ
  iw : ℝ
  rh : ℝ
  rd : ℝ
  cw : ℝ
  rw : ℝ
  entry : ℝ

def δ₀ : ℝ := 0.502

theorem delta_nn : 0 ≤ δ₀ := by unfold δ₀; norm_num

namespace Row

variable (p : Row)

def H := Ioi p.l
def D := Ioc p.j p.l
def Wd := Ioc p.w p.j
def width (h : Bool) := if h then p.sh else p.sd
def residual (h : Bool) := if h then p.rh else p.rd
def deposit := p.q * p.floor
def gap := (1-p.q)*p.b

def point (G : ℝ → ℝ) (u : ℝ) := G (max p.l u)
def frozen (k r : ℝ) (G : ℝ → ℝ) (x : ℝ) := p.point G (rad k r x)

def edgeCost (a B s R : ℝ) := 4*(B/(a-s)*R)
def pieceCost (d a u B C s R I m : ℝ) :=
  d*(C*(I+B*(2*s)*3)-m*(u-a)) + edgeCost a B s R

def hcost (s : ℝ) :=
  p.q * (p.B * (2*s) * p.ε) + edgeCost p.l p.B s (p.ω+p.rh)

def dcost (s : ℝ) :=
  pieceCost p.d p.j p.l p.V p.B s p.rd p.id p.deposit

def wcost :=
  pieceCost p.d p.w p.j p.W p.cw p.sh p.rw p.iw p.deposit

def spend (h : Bool) :=
  p.entry + p.hcost (p.width h) + p.dcost (p.width h) + if h then p.wcost else 0

structure Shape : Prop where
  sh0 : 0 ≤ p.sh
  sd0 : 0 ≤ p.sd
  sw0 : 0 ≤ p.sw
  shw : p.sh < p.w
  wj : p.w ≤ p.j
  jl : p.j ≤ p.l
  sdj : p.sd < p.j
  swl : p.sw < p.l
  hH : 1/(p.l-p.sh) ≤ p.sh
  dH : 1/(p.l-p.sd) ≤ p.sh
  wH : 1/(p.l-p.sw) ≤ p.sh
  hD : 1/(p.j-p.sh) ≤ p.sd
  dD : 1/(p.j-p.sd) ≤ p.sd
  hW : 1/(p.w-p.sh) ≤ p.sw
  priceHD : p.l-p.sh ≤ 20*(p.j-p.sh)
  priceDD : p.l-p.sd ≤ 20*(p.j-p.sd)
  priceHW : p.j-p.sh ≤ 20*(p.w-p.sh)

structure Budget extends p.Shape where
  b0 : 0 ≤ p.b
  bq : p.b ≤ p.q
  q1 : p.q ≤ 1
  Bq : p.q ≤ p.B
  f0 : 0 ≤ p.floor
  om0 : 0 ≤ p.ω
  rh0 : 0 ≤ p.rh
  rd0 : 0 ≤ p.rd
  cwq : p.q ≤ p.cw
  rw0 : 0 ≤ p.rw
  entry0 : 0 ≤ p.entry
  middle : p.B * (p.B * extra p.sw p.l) + edgeCost p.l p.B p.sw p.rh ≤ p.cw
  corner : edgeCost p.l p.B p.sw p.rh * δ₀ ≤ p.rw
  volume : ∀ h, p.spend h ≤ p.gap
  height : ∀ h, p.spend h * δ₀ ≤ p.residual h

structure Weights (G : ℝ → ℝ) : Prop where
  high : Ticket p.H p.l p.B G
  mid : Ticket p.D p.j p.V G
  low : Ticket p.Wd p.w p.W G
  frozen : ∀ u, p.point G u ∈ Icc p.b p.B
  floor : ∀ u, p.w < u → u ≤ p.l → p.floor ≤ G u
  left : p.floor ≤ G p.l
  mid_price : (∫ u in p.D, G u) ≤ p.id
  low_price : (∫ u in p.Wd, G u) ≤ p.iw

structure Market (k r : ℝ) (G : ℝ → ℝ) extends p.Weights G where
  large : 1550 ≤ K k
  scale : 1 ≤ r
  density : Density k r p.d p.l
  avg : ∀ S, Window S → (∫ x in S, p.frozen k r G x) ≤ p.q * volume.real S + p.ω
  margin : ∀ (h : Bool) S, Window S →
    (∫ x in S, toll k r p.H G (p.width h) x) ≤
      (∫ x in S, baseCost k r p.H G x) + p.B*(2*p.width h)*p.ε * span S δ₀

variable {p : Row} {k r : ℝ} {G : ℝ → ℝ} {h : Bool}

theorem Shape.width_nn (hs : p.Shape) (h : Bool) : 0 ≤ p.width h := by
  cases h
  · exact hs.sd0
  exact hs.sh0

theorem Shape.width_lt (hs : p.Shape) (h : Bool) : p.width h < p.j := by
  cases h
  · exact hs.sdj
  exact hs.shw.trans_le hs.wj

theorem Shape.width_L (hs : p.Shape) (h : Bool) : p.width h < p.l :=
  (hs.width_lt h).trans_le hs.jl

theorem Shape.wpos (hs : p.Shape) : 0 < p.w := hs.sh0.trans_lt hs.shw

theorem Shape.jpos (hs : p.Shape) : 0 < p.j := hs.sd0.trans_lt hs.sdj

theorem Shape.lpos (hs : p.Shape) : 0 < p.l := hs.sw0.trans_lt hs.swl

theorem Shape.admit_H (hs : p.Shape) (h : Bool) :
    1/(p.l - p.width h) ≤ p.sh := by
  cases h
  · exact hs.dH
  exact hs.hH

theorem Shape.admit_D (hs : p.Shape) (h : Bool) :
    1/(p.j - p.width h) ≤ p.sd := by
  cases h
  · exact hs.dD
  exact hs.hD

theorem Shape.cost_D (hs : p.Shape) (h : Bool) :
    p.l-p.width h ≤ 20*(p.j-p.width h) := by
  cases h
  · exact hs.priceDD
  exact hs.priceHD

theorem Budget.qpos (hb : p.Budget) : 0 ≤ p.q := hb.b0.trans hb.bq

theorem Budget.deposit_nn (hb : p.Budget) : 0 ≤ p.deposit := mul_nonneg hb.qpos hb.f0

theorem Budget.res_nn (hb : p.Budget) (h : Bool) : 0 ≤ p.residual h := by
  cases h
  · exact hb.rd0
  exact hb.rh0

theorem Weights.pay (hw : p.Weights G) (hb : p.Budget) (k r : ℝ) :
    Pay (p.frozen k r G) := by
  exact ⟨hw.high.meas.comp (measurable_const.max (rad_cont k r).measurable),
    fun x => hb.b0.trans (hw.frozen _).1,p.B,hw.high.cap,fun x => (hw.frozen _).2⟩

theorem density_mono {d e a k r : ℝ} (hd : Density k r d a) (he : e ≤ a) :
    Density k r d e := ⟨hd.pos,hd.scale,fun x hx => hd.slope x (hx.trans he)⟩

theorem high_market (hk : 10000 ≤ K k) (hs : p.Shape) (hw : p.Weights G)
    (hd : p.d = 0.000064) (he : p.ε = 0.0008)
    (hl : p.l ∈ Icc 40 400) (hu : ∀ h, p.width h ≤ 1)
    (hm : ∀ S, Window S → (∫ x in S, p.frozen k (highScale k) G x) ≤ p.q * volume.real S + p.ω) :
    p.Market k (highScale k) G := by
  have hk' : 1550 ≤ K k := by linarith only [hk]
  refine ⟨hw,hk',scale_high hk,?_,hm,?_⟩
  · rw [hd]; exact density_mono (fine_density hk) hl.2
  intro i S hS
  rw [he]
  exact hw.high.price_high (hs.width_nn i) (hu _) hl.1 (by linarith only [hl.2])
    (wide_density hk) hk' hS (cost hk' hS le_rfl) delta_nn

end Row

end StandardMapModerateThreshold.Flow

/-!
## Uniform and averaged bounds propagated by a single step
-/

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal

namespace Row

variable {p : Row} {k r s t a b B C R U I : ℝ} {g G : ℝ → ℝ} {S P : Set ℝ} {F : Point → ℝ}

def Credit (p : Row) (k r : ℝ) (G : ℝ → ℝ) (U : ℝ) (h : Bool) (F : Point → ℝ) :=
  ∀ S, Window S → ∀ g, Graph (p.width h) S g →
    (∫ x in S, F (x,g x)) ≤ U * ((∫ x in S, p.frozen k r G x) + p.residual h)

variable {h : Bool}

theorem Credit.cap (hc : p.Credit k r G U h F) (hb : p.Budget) (hw : p.Weights G) (hu : 0 ≤ U) :
    Bound (p.width h) F (U*p.B) (U*p.residual h) := by
  intro T ht f hf
  have h₁ : (∫ x in T, p.frozen k r G x) ≤ volume.real T * p.B := by
    rw [← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on ((hw.pay hb k r).int_on ht.vol) (integrableOn_const ht.vol)
      ht.op.measurableSet (fun x _ => (hw.frozen _).2)
  apply (hc _ ht _ hf).trans
  rw [mul_add,mul_assoc U,mul_comm p.B]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ hu) le_rfl

theorem Credit.avg (hc : p.Credit k r G U h F) (hm : p.Market k r G) (hu : 0 ≤ U) :
    Bound (p.width h) F (U*p.q) (U*(p.ω+p.residual h)) := by
  intro T ht f hf
  apply (hc _ ht _ hf).trans
  rw [mul_assoc U,← mul_add,← add_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add (hm.avg _ ht) le_rfl) hu

theorem scaled_send (htk : Ticket P a B G) (hs : 0 ≤ s) (hsa : s < a) (hr : 1 ≤ r)
    (hw : Window S) (hg : Graph s S g) {δ : ℝ} (hco : Cost k S δ)
    (ht : 1/(a-s) ≤ t) (hf : Pay F) (hb : Bound t F (U*C) (U*R)) (hu : 0 ≤ U)
    (hc : 0 ≤ C) (hR : 0 ≤ R) :
    (∫ x in S, send k r P G F (x,g x)) ≤ U *
      (C * (∫ x in S, toll k r P G s x) + edgeCost a B s R * span S δ) := by
  apply (send_le htk hs hsa hr hw hg hco ht hf hb (mul_nonneg hu hc) (mul_nonneg hu hR)).trans
  unfold edgeCost
  exact le_of_eq (by ring)

theorem Market.small_step (hm : p.Market k r G)
    (htk : Ticket (Ioc a b) a B G) (ha : s < a) (hs : 0 ≤ s)
    (hab : a ≤ b) (hbl : b ≤ p.l) (hp : b-s ≤ 20*(a-s))
    (hi : (∫ u in Ioc a b, G u) ≤ I) (hn : ∀ u ∈ Ioc a b, p.deposit ≤ C * G u)
    (hw : Window S) (hg : Graph s S g)
    (ht : 1/(a-s) ≤ t) (hf : Pay F) (hv : Bound t F (U*C) (U*R)) (hu : 0 ≤ U)
    (hc : 0 ≤ C) (hR : 0 ≤ R) :
    (∫ x in S, send k r (Ioc a b) G F (x,g x)) ≤ U *
      (p.deposit * (∫ x in S, gate k r (Ioc a b) x) +
        pieceCost p.d a b B C s R I p.deposit * span S δ₀) := by
  have hco := cost hm.large hw (le_refl δ₀)
  apply (scaled_send htk hs ha hm.scale hw hg hco ht hf hv hu hc hR).trans
  unfold pieceCost
  rw [add_mul,← add_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add (htk.price_low hs ha hab hp hi
    hm.density hm.large hbl hw hco delta_nn hc hn) le_rfl) hu

def liftH (p : Row) (k r : ℝ) (G : ℝ → ℝ) (F : Point → ℝ) := send k r p.H G F
def liftD (p : Row) (k r : ℝ) (G : ℝ → ℝ) (F : Point → ℝ) := send k r p.D G F
def liftW (p : Row) (k r : ℝ) (G : ℝ → ℝ) (F : Point → ℝ) := send k r p.Wd G F

theorem Market.high_step (hm : p.Market k r G) (hb : p.Budget)
    (hw : Window S) (hg : Graph (p.width h) S g) (hf : Pay F)
    (hc : p.Credit k r G U true F) (hu : 0 ≤ U) :
    (∫ x in S, p.liftH k r G F (x,g x)) ≤ U *
      (p.q * (∫ x in S, baseCost k r p.H G x) + p.hcost (p.width h) * span S δ₀) := by
  have he := scaled_send hm.high (hb.width_nn h) (hb.width_L h) hm.scale hw hg
    (cost hm.large hw (le_refl δ₀)) (hb.admit_H h) hf (hc.avg hm hu) hu hb.qpos
    (add_nonneg hb.om0 hb.rh0)
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ hu
  unfold hcost
  rw [add_mul,← add_assoc, mul_assoc p.q _ (span S δ₀),← mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (hm.margin h _ hw) hb.qpos) le_rfl

theorem Market.mid_step (hm : p.Market k r G) (hb : p.Budget)
    (hw : Window S) (hg : Graph (p.width h) S g) (hf : Pay F)
    (hc : p.Credit k r G U false F) (hu : 0 ≤ U) :
    (∫ x in S, p.liftD k r G F (x,g x)) ≤ U *
      (p.deposit * (∫ x in S, gate k r p.D x) + p.dcost (p.width h) * span S δ₀) :=
  hm.small_step hm.mid (hb.width_lt h) (hb.width_nn h) hb.jl le_rfl (hb.cost_D h)
    hm.mid_price (fun _ hu => mul_le_mul hb.Bq
      (hm.floor _ (hb.wj.trans_lt hu.1) hu.2) hb.f0 hm.high.cap)
    hw hg (hb.admit_D h) hf (hc.cap hb hm.toWeights hu) hu hm.high.cap hb.rd0

theorem Market.weak_step (hm : p.Market k r G) (hb : p.Budget)
    (hw : Window S) (hg : Graph p.sh S g) (hf : Pay F)
    (hc : Bound p.sw F (U*p.cw) (U*p.rw)) (hu : 0 ≤ U) :
    (∫ x in S, p.liftW k r G F (x,g x)) ≤ U *
      (p.deposit * (∫ x in S, gate k r p.Wd x) + p.wcost * span S δ₀) :=
  hm.small_step hm.low hb.shw hb.sh0 hb.wj hb.jl hb.priceHW
    hm.low_price (fun _ hu => mul_le_mul hb.cwq
      (hm.floor _ hu.1 (hu.2.trans hb.jl)) hb.f0 (hb.qpos.trans hb.cwq))
    hw hg hb.hW hf hc hu (hb.qpos.trans hb.cwq) hb.rw0

theorem Market.after_weak (hm : p.Market k r G) (hb : p.Budget)
    (hf : Pay F) (hc : p.Credit k r G U true F) (hu : 0 ≤ U) :
    Bound p.sw (p.liftH k r G F) (U*p.cw) (U*p.rw) := by
  intro S hw g hg
  have he := scaled_send hm.high hb.sw0 hb.swl hm.scale hw hg (cost hm.large hw (le_refl δ₀))
    hb.wH hf (hc.cap hb hm.toWeights hu) hu hm.high.cap hb.rh0
  have hl : (∫ x in S, toll k r p.H G p.sw x) ≤ p.B*extra p.sw p.l * volume.real S := by
    rw [mul_comm,← smul_eq_mul,← setIntegral_const]
    apply setIntegral_mono_on ((hm.high.fee hb.sw0 hb.swl k r).int_on hw.vol)
      (integrableOn_const hw.vol) hw.op.measurableSet
    intro x _
    unfold toll
    by_cases hx : rad k r x ∈ p.H
    · rw [indicator_of_mem hx]
      exact mul_le_mul (hm.high.price _ hx).2 (extra_anti hb.sw0 hb.swl (hm.high.low _ hx))
        (extra_nn hb.sw0 (hb.swl.trans_le (hm.high.low _ hx))) hm.high.cap
    rw [indicator_of_notMem hx]
    exact mul_nonneg hm.high.cap (extra_nn hb.sw0 hb.swl)
  apply he.trans
  rw [mul_assoc U,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hu
  have hh := mul_le_mul_of_nonneg_left hl hm.high.cap
  rw [← mul_assoc p.B] at hh
  apply (add_le_add hh le_rfl).trans
  unfold span
  rw [mul_add,← add_assoc,← add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hb.middle measureReal_nonneg) hb.corner

end Row

end StandardMapModerateThreshold.Flow
