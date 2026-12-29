module

public import StandardMapModerateThreshold.Zoom.Chart
public import StandardMapModerateThreshold.Flow.Price

/-!
# A first-failure scan with a terminal payment
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Zoom

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Decay
open scoped Topology ENNReal

variable {k x t : ℝ} {hk : 10000 ≤ K k}

open Flow

variable {F : Point → ℝ} {C R s q : ℝ}

def U (k : ℝ) (p : Point) := rad k (highScale k) p.1

def advance (k : ℝ) (p : Point) : Point := (phi k p.1-p.2,p.1)

def hit (k q : ℝ) (F : Point → ℝ) (p : Point) :=
  if U k p ≤ q then (1:ℝ) else F (advance k p)

def pass (k q : ℝ) (F : Point → ℝ) :=
  send k (highScale k) (Ioi q) (fun _ => 1) F

theorem pass_eq (k q : ℝ) (F : Point → ℝ) (p : Point) :
    pass k q F p = if q < U k p then F (advance k p) else 0 := by
  by_cases hh : q < U k p
  · have ht : rad k (highScale k) p.1 ∈ Ioi q := hh
    rw [pass,send,indicator_of_mem ht,ite_eq_left hh,one_mul]; rfl
  have ht : rad k (highScale k) p.1 ∉ Ioi q := hh
  rw [pass,send,indicator_of_notMem ht,ite_eq_right hh,zero_mul]

theorem ticket_one (q : ℝ) : Ticket (Ioi q) q 1 (fun _ => 1) :=
  ⟨inferInstance,fun _ hx => le_of_lt hx,zero_le_one,measurable_const,
    fun _ _ _ _ _ => le_rfl,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩

theorem pass_pay (h : Pay F) (k q : ℝ) : Pay (pass k q F) := (ticket_one q).pay h k _

theorem hit_eq (k q : ℝ) (F : Point → ℝ) (p : Point) :
    hit k q F p = Flow.gate k (highScale k) (Iic q) p.1 + pass k q F p := by
  rw [hit,pass_eq]
  by_cases hh : U k p ≤ q
  · have ht : rad k (highScale k) p.1 ∈ Iic q := hh
    rw [Flow.gate,indicator_of_mem ht,ite_eq_left hh,ite_eq_right hh.not_gt,add_zero]
  have ht : rad k (highScale k) p.1 ∉ Iic q := hh
  rw [Flow.gate,indicator_of_notMem ht,ite_eq_right hh,ite_eq_left (lt_of_not_ge hh),zero_add]

theorem hit_pay (h : Pay F) (k q : ℝ) : Pay (hit k q F) := by
  rw [show hit k q F = _ from funext (hit_eq k q F)]
  exact ((gate_pay _ _ measurableSet_Iic).comp measurable_fst).add (pass_pay h k q)

theorem gate_bound (hk : 10000 ≤ K k) (hq : 0 ≤ q) (hq' : q ≤ 400)
    {S : Set ℝ} (hw : Window S) :
    (∫ x in S, Flow.gate k (highScale k) (Iic q) x) ≤ 0.000064*q * Flow.span S 0.502 := by
  have hl : 1550 ≤ K k := by linarith only [hk]
  have hr := zero_lt_one.trans_le (scale_high hk)
  have ht : Ticket (Ioc 0 q) 0 1 (fun _ => 1) :=
    ⟨inferInstance,fun _ hx => hx.1.le,zero_le_one,measurable_const,
      fun _ _ _ _ _ => le_rfl,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩
  have he := ht.low_mass (fine_density hk) hl le_rfl hq' hw (cost hl hw le_rfl)
  rw [setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hq,smul_eq_mul,mul_one] at he
  apply le_trans (le_of_eq _) he
  apply setIntegral_congr_ae hw.op.measurableSet
  filter_upwards [rad_pos hl hr] with x hx _
  simp [Flow.gate,baseCost,indicator,hx]

theorem pass_price (hk : 10000 ≤ K k) (hs : 0 ≤ s) (hs' : s ≤ 0.25)
    (hq : 5.5 ≤ q) (hq' : q ≤ 400)
    {S : Set ℝ} {g : ℝ → ℝ} (hw : Window S) (hg : Graph s S g)
    (ht : 1/(q-s) ≤ t) (hf : Pay F) (hb : Bound t F C R) (hc : 0 ≤ C) (hr : 0 ≤ R) :
    (∫ x in S, pass k q F (x,g x)) ≤ C*volume.real S +
    (C*(0.002*s) + 4 * (1/(q-s)*R)) * Flow.span S 0.502 := by
  have hl : 1550 ≤ K k := by linarith only [hk]
  have hh : s < q := by linarith only [hs',hq]
  have he : 2000-s ≤ exp 6*(q-s) := by
    have he : 400 ≤ exp 6 := by
      rw [show (6:ℝ) = 3+3 by norm_num,exp_add]
      exact (show (400:ℝ) = 20*20 by norm_num).le.trans
        (mul_self_le_mul_self (by norm_num) exp_three)
    linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hh.le),hq,hs']
  have hδ : (0:ℝ) ≤ 0.502 := by norm_num
  have hco := cost hl hw (le_refl 0.502)
  have ht₁ := send_le (ticket_one q) hs hh (scale_high hk) hw hg hco ht hf hb hc hr
  have ht₂ := (ticket_one q).price_main hs (by linarith only [hs']) hh he
    (by linarith only [hq']) (wide_density hk) hl hw hco hδ
  have ht₃ : (∫ x in S, baseCost k (highScale k) (Ioi q) (fun _ => 1) x) ≤ volume.real S := by
    have hh := setIntegral_mono_on (((ticket_one q).base_pay k (highScale k)).int_on hw.vol)
      (integrableOn_const (C := (1:ℝ)) hw.vol) hw.op.measurableSet fun x _ =>
        show baseCost k (highScale k) (Ioi q) (fun _ => 1) x ≤ 1 by
          simp only [baseCost,indicator]; split <;> norm_num
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using hh
  apply ht₁.trans
  have hu := mul_le_mul_of_nonneg_left (ht₂.trans (add_le_add_left ht₃ _)) hc
  linarith only [hu,mul_nonneg (mul_nonneg hc hs) (span_nn S hδ)]

structure Trace (s : ℝ) (F : Point → ℝ) (C R : ℝ) : Prop where
  pay : Pay F
  bound : Bound s F C R
  mass : 0 ≤ C
  rest : 0 ≤ R

theorem Trace.mono {s' C' R' : ℝ} (h : Trace s F C R) (hs : s' ≤ s)
    (hc : C ≤ C') (hr : R ≤ R') : Trace s' F C' R' :=
  ⟨h.pay,fun _ hw _ hg => (h.bound _ hw _ (hg.mono hs)).trans
    (add_le_add (mul_le_mul_of_nonneg_right hc measureReal_nonneg) hr),
    h.mass.trans hc,h.rest.trans hr⟩

theorem trace_zero (s : ℝ) : Trace s (fun _ => 0) 0 0 :=
  ⟨pay_const le_rfl,fun _ _ _ _ => by simp,le_rfl,le_rfl⟩

theorem Trace.hit (h : Trace t F C R) (hk : 10000 ≤ K k)
    (hs : 0 ≤ s) (hs' : s ≤ 0.25) (hq : 5.5 ≤ q) (hq' : q ≤ 400) (ht : 1/(q-s) ≤ t)
    {d : ℝ} (hd : 0.000064*q + C*(0.002*s) + 4 * (1/(q-s)*R) ≤ d) :
    Trace s (Zoom.hit k q F) (C+d) (0.502*d) := by
  have hh : 0 < q-s := by linarith only [hq,hs']
  have hp : 0 ≤ q := by linarith only [hq]
  have hc := h.mass
  have hr := h.rest
  have hn : 0 ≤ d := le_trans (by positivity) hd
  refine ⟨hit_pay h.pay _ _,?_,add_nonneg hc hn,by positivity⟩
  intro S hw g hg
  simp only [hit_eq]
  rw [integral_add ((gate_pay _ _ measurableSet_Iic).int_on hw.vol)
    (graph_int hw hg (pass_pay h.pay _ _))]
  have hu := pass_price hk hs hs' hq hq' hw hg ht h.pay h.bound hc hr
  have hb := gate_bound hk hp hq' hw
  have he := mul_le_mul_of_nonneg_right hd (span_nn S (by norm_num : (0:ℝ) ≤ 0.502))
  unfold Flow.span at hu hb he
  linarith only [hu,hb,he]

end StandardMapModerateThreshold.Zoom
