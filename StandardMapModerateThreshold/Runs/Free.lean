module

public import StandardMapModerateThreshold.Runs.Few

/-!
# Adjoint finite sums of unrestricted block prefixes
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Runs

open Flow hiding level
open Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k z u : ℝ} {h : ℝ → ℝ} {F G : Point → ℝ}
variable {p : Policy} {W : ℝ → ℝ}
variable {i e : ℕ}
variable {P Q : Point → ℝ}

def walks (p : Policy) (k : ℝ) (W : ℝ → ℝ) (i : ℕ) : ℕ → Duo
  | 0 => (0,0)
  | e+1 =>
    let u := walks p k W i e
    (outH p k W (u.1+u.2)+outW p k W u.1,start k i+outD p k W (u.1+u.2))

theorem walks_live (l : Law p k W) (i e : ℕ) :
    Live (walks p k W i e).1 ∧ Live (walks p k W i e).2 := by
  induction e with
  | zero => exact ⟨live_zero,live_zero⟩
  | succ e ih =>
    have h := ih.1.add ih.2
    exact ⟨(h.high l).add (ih.1.low l),(start_live k i).add (h.mid l)⟩

theorem live_move (l : Law p k W) (hp : Live P) (hq : Live Q) :
    Live (p.move k W P Q) := (hp.send l.top k).add (hq.send l.mid k)

theorem live_spend (l : Law p k W) (hp : Live P) (hq : Live Q) :
    Live (p.spend k W P Q) := (live_move l hp hq).add (hp.weak l)

theorem live_roll (l : Law p k W) (hp : Live P) (hq : Live Q) (e : ℕ) :
    Live (p.roll k W P Q e).1 ∧ Live (p.roll k W P Q e).2 := by
  induction e with
  | zero => exact ⟨live_zero,live_zero⟩
  | succ e ih =>
    exact ⟨hp.add (live_spend l ih.1 ih.2),hq.add (live_move l ih.1 ih.2)⟩

theorem move_add (p : Policy) (k : ℝ) (W : ℝ → ℝ) (F G P Q : Point → ℝ) :
    p.move k W (F+P) (G+Q) = p.move k W F G+p.move k W P Q := by
  funext z
  simp only [Policy.move,liftH,liftD,send,Pi.add_apply,mul_add]
  rw [add_add_add_comm]

theorem spend_add (p : Policy) (k : ℝ) (W : ℝ → ℝ) (F G P Q : Point → ℝ) :
    p.spend k W (F+P) (G+Q) = p.spend k W F G+p.spend k W P Q := by
  funext z
  simp only [spend,move_add,liftW,weak,indicator,send,Pi.add_apply,mul_add]
  split_ifs <;> abel

theorem rebase (p : Policy) (k : ℝ) (W : ℝ → ℝ) (P Q : Point → ℝ) (e : ℕ) :
    p.roll k W P Q (e+1) =
      (P,Q) + p.roll k W (p.spend k W P Q) (p.move k W P Q) e := by
  induction e with
  | zero =>
    ext z <;> simp [roll,spend,Policy.move,liftH,liftD,liftW,weak,send]
  | succ e ih =>
    rw [roll,ih,roll]
    simp only [Prod.fst_add,Prod.snd_add,spend_add,move_add]
    rfl

theorem walk_pair (l : Law p k W) (hp : Live P) (hq : Live Q) (i e : ℕ) :
    pair (walks p k W i e).1 P + pair (walks p k W i e).2 Q =
      pair (start k i) (p.roll k W P Q e).2 := by
  induction e generalizing P Q with
  | zero => simp [walks,roll,pair]
  | succ e ih =>
    obtain ⟨hf,hg⟩ := walks_live l i e
    have ha := hf.add hg
    have hM := live_move l hp hq
    have hS := live_spend l hp hq
    have hh : Live (p.liftH k W P) := hp.send l.top k
    have hd : Live (p.liftD k W Q) := hq.send l.mid k
    have hx := start_live k i
    rw [rebase,Prod.snd_add,pair_sum hx hq (live_roll l hS hM e).2,← ih hS hM]
    simp only [walks]
    rw [pair_add (ha.high l) (hf.low l) hp,pair_add hx (ha.mid l) hq,
      high_adj l ha hp,low_adj l hf hp,mid_adj l ha hq]
    have hs : pair _ (p.spend k W P Q) = _ := pair_sum hf hM (hp.weak l)
    have he : pair _ (p.move k W P Q) = _ := pair_sum ha hh hd
    rw [hs]
    linarith only [he,pair_add hf hg hM]

end StandardMapModerateThreshold.Runs

/-!
## An unrestricted prefix sum tested at a final pair
-/

namespace StandardMapModerateThreshold.Runs

open Flow hiding level
open Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x z s b B w q C : ℝ} {S : Set ℝ} {g h : ℝ → ℝ} {F G : Point → ℝ}
variable {p : Policy} {W : ℝ → ℝ} {m n : ℝ}
variable {i e : ℕ}
variable {P Q : Point → ℝ}

theorem first_test (l : Law p k W) (h : Loans p k W F G)
    (hf : Cyclic F) : Test k 0.02 F 0.98814 0.01595 := by
  refine ⟨h.first,hf,by norm_num,by norm_num,?_⟩
  intro S ws g hg
  refine (h.high S ws g hg).trans ?_
  have hv := mul_le_mul_of_nonneg_left l.shared.q (measureReal_nonneg (s := S) (μ := volume))
  change (∫ x in S, p.Q k W x) + p.rh ≤ _
  linarith only [hv,l.shared.ω,l.shared.rh,l.avg S ws]

theorem second_test (l : Law p k W) (h : Loans p k W F G)
    (hg : Cyclic G) : Test k 0.2 G 1.139 0.00124 := by
  refine ⟨h.second,hg,by norm_num,by norm_num,?_⟩
  intro S ws g hv
  refine (h.mid S ws g hv).trans (add_le_add ?_ l.shared.rd)
  rw [mul_comm,← smul_eq_mul,← setIntegral_const]
  refine setIntegral_mono_on (graph_int ws hv.toGraph l.payD) (integrableOn_const ws.vol)
    ws.op.measurableSet ?_
  intro x _
  change p.Q k W x + 8*p.rd ≤ _
  linarith only [(l.qrange x).2,l.shared.B,l.shared.rd]

theorem start_walk (l : Law p k W) (h : Loans p k W F G) (hf : Cyclic F) (hg : Cyclic G)
    (i : ℕ) :
    pair (start k i) (p.move k W F G) ≤ 0.3532 := by
  have hs := start_live k i
  have hh := first_test l h hf
  have hd := second_test l h hg
  change pair _ (p.liftH k W F+p.liftD k W G) ≤ _
  rw [pair_sum hs (show Live (p.liftH k W F) from hh.live.send l.top k)
      (show Live (p.liftD k W G) from hd.live.send l.mid k),
    ← high_adj l hs hh.live,← mid_adj l hs hd.live]
  exact (add_le_add ((start_high l i).cap hh) ((start_middle l i).cap hd)).trans (by norm_num)

structure Financed (p : Policy) (k : ℝ) (W : ℝ → ℝ) (P Q : Point → ℝ) : Prop where
  first : Pay P
  second : Pay Q
  roll : ∀ n, Loans p k W (p.roll k W P Q n).1 (p.roll k W P Q n).2

theorem financed_walk (l : Law p k W) (h : Financed p k W P Q) (hp : Cyclic P) (hq : Cyclic Q)
    (i e : ℕ) :
    pair (walks p k W i e).1 P + pair (walks p k W i e).2 Q ≤
      pair (start k i) Q + 0.3532 := by
  rw [walk_pair l ⟨h.first,hp⟩ ⟨h.second,hq⟩]
  cases e with
  | zero =>
    simp only [roll,pair,Pi.zero_apply,mul_zero,integral_zero]
    exact add_nonneg (integral_nonneg fun z => mul_nonneg ((start_live _ _).nn _) (h.second.nn _))
      (by norm_num)
  | succ e =>
    have hh := h.roll e
    have hc := roll_cycle (k := k) (p := p) (W := W) hp hq e
    have hm := live_move l ⟨hh.first,hc.1⟩ ⟨hh.second,hc.2⟩
    simp only [roll]
    rw [pair_sum (start_live k i) ⟨h.second,hq⟩ hm]
    exact add_le_add_right (start_walk l hh hc.1 hc.2 i) _

theorem walk_cost (l : Law p k W) (h : Deposit p k P Q) (hp : Cyclic P) (hq : Cyclic Q)
    (i e : ℕ) :
    pair (walks p k W i e).1 P + pair (walks p k W i e).2 Q ≤
      pair (start k i) Q + 0.3532 :=
  financed_walk l ⟨h.first,h.second,h.roll l.toRule⟩ hp hq i e

def lastPair (p : Policy) (k : ℝ) (W : ℝ → ℝ) (i e : ℕ) :=
  outH p k W (walks p k W i e).1

structure Funded (p : Policy) (k : ℝ) (W : ℝ → ℝ) (J : ℝ) : Prop where
  pos : 0 < J
  budget : ∃ m : ℝ, 0 ≤ m ∧ 0.3532 ≤ m*J ∧
    ∀ P, Test k 0.02 P (m*(0.989*1+0.085*1)) (m*(0.0113*1+0.043*1)) →
      Financed p k W P 0

theorem deposit_rate (l : Law p k W) :
    Funded p k W 102 := by
  refine ⟨by norm_num,?_⟩
  have hq := test_zero k 0.2
  have hq' := (hq.weaken ((by norm_num : _ ≤ (0.0106:ℝ)).trans l.shared.space) le_rfl).cap
  refine ⟨0.003463,by norm_num,by norm_num,?_⟩
  intro P hp
  have hd : Deposit p k P 0 :=
    ⟨hp.pay,hq.pay,(hp.weaken ((by norm_num : _ ≤ (0.00372:ℝ)).trans l.shared.gap)
      ((by norm_num : _ ≤ (0.00027:ℝ)).trans l.shared.spare)).cap,hq'⟩
  exact ⟨hp.pay,hq.pay,hd.roll l.toRule⟩

variable {J : ℝ}

theorem closed_cost (l : Law p k W) (hJ : Funded p k W J) (i e : ℕ) (h : Test k 0.02 F 1 1) :
    pair (lastPair p k W i e) F ≤ J := by
  obtain ⟨m,hm,hm₃,hfree⟩ := hJ.budget
  let P := fun z => m*p.liftH k W F z
  have hp : Test k 0.02 P (m*(0.989*1+0.085*1)) (m*(0.0113*1+0.043*1)) :=
    (h.high l (by norm_num) (by norm_num)).mul hm
  have hq := test_zero k 0.2
  have he := financed_walk l (hfree P hp) hp.cyc hq.cyc i e
  have hz (U : Point → ℝ) : pair U 0 = 0 := by simp [pair]
  unfold P at he
  rw [hz,hz,pair_scale] at he
  rw [lastPair,high_adj l (walks_live l i e).1 h.live]
  apply le_of_mul_le_mul_left _ (show 0 < m by
    by_contra! h
    linarith only [hm₃,mul_nonpos_of_nonpos_of_nonneg h hJ.pos.le])
  linarith only [he,hm₃]

theorem pair_bundle (l : Law p k W) (hJ : Funded p k W J) (i e : ℕ) :
    Bundle 0.02 J (lastPair p k W i e) := by
  have he := (walks_live l i e).1.high l
  refine ⟨he.toPay,he.period,hJ.pos.le,?_⟩
  intro F C hf hc hp hb
  by_contra! ht
  obtain ⟨b,hb',hh⟩ := exists_between ((lt_div_iff₀' hJ.pos).mpr ht)
  have hv : 0 < b := hp.trans_lt hb'
  have hd : Test k 0.02 F C C := ⟨hf,hc,hp,hp,fun _ w _ g => hb _ w _ g.toGraph⟩
  have hj := ((hd.weaken hb'.le hb'.le).mul (inv_nonneg.mpr hv.le))
  rw [inv_mul_cancel₀ hv.ne'] at hj
  have hx := closed_cost l hJ i e hj
  rw [pair_scale,inv_mul_le_iff₀ hv] at hx
  exact hh.not_ge ((div_le_iff₀ hJ.pos).mpr hx)

theorem many_cost (l : Law p k W) (hJ : Funded p k W J) (i e : ℕ) :
    pair (lastPair p k W i e) (rev (three p k W (single p k W i false e))) ≤ J * 0.5368 :=
  (meeting (pair_bundle l hJ i e) (three_cost l (single_cost l i false e)).bundle
    (by norm_num) (by norm_num)).trans (mul_le_mul_of_nonneg_left (by norm_num [Seam.angle,Seam.overlap]) hJ.pos.le)

end StandardMapModerateThreshold.Runs
