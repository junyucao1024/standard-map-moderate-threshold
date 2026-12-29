module

public import StandardMapModerateThreshold.Meter.Rule
public import StandardMapModerateThreshold.Meter.Walk

/-!
# A conditional integral estimate after a weak stop
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Meter

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y s a L B ε u : ℝ} {S : Set ℝ} {f : ℝ → ℝ} {F G : Point → ℝ}

open Ledger Ledger.Policy
variable {p : Policy} {W : ℝ → ℝ} {n : ℕ}
open Gate (zone zone_meas phase_even slice)
open Signal (Live)
variable {hk : 1550 ≤ K k} {hu : K k ≤ 10000}
local notation "μ₀" => OAI.StandardMapEntropy.area

def book (k : ℝ) := walk plan k 0.53 rate

def entry (k : ℝ) (n : ℕ) := (book k n).top + stop k 0.53 5.65
def resume (k : ℝ) (n : ℕ) := (book k n).mid

theorem paid (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (n : ℕ) :
    Loans plan k rate (book k n).top (resume k n) := loans (rule hk hu) reserve n

theorem entry_live (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (n : ℕ) :
    Live (entry k n) := Signal.Live.add
      ⟨(paid hk hu n).first,(cycles _ _ _ _ _).1⟩ ⟨stop_pay _ _ reserve.pos,stop_cycle _ _ _⟩

structure Limit (k : ℝ) (F : Point → ℝ) : Prop extends Live F where
  cap : ∀ x : ℝ, ∀ S, Window S →
    (∫ y in S, F (y,x)) ≤ 1.14 * volume.real S + 0.00093

theorem credit (h : p.Rule k W) (he : Loans p k W F G) (x : ℝ)
    (ws : Window S) :
    (∫ y in S, G (y,x)) ≤ (p.B+8*p.rd)*volume.real S+p.rd := by
  have hv := constant (k:=k) (by linarith only [h.large]) (by norm_num : (0:ℝ) ≤ 0.2) x S
  apply (he.mid _ ws _ hv).trans
  rw [mul_comm,← smul_eq_mul,← setIntegral_const]
  refine add_le_add (setIntegral_mono_on (graph_int ws hv.toGraph h.payD)
    (integrableOn_const ws.vol) ws.op.measurableSet ?_) le_rfl
  intro y _
  exact add_le_add_left (h.qrange y).2 _

theorem limit (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (n : ℕ) :
    Limit k (resume k n) := by
  have he := paid hk hu n
  refine ⟨⟨he.second,(cycles _ _ _ _ _).2⟩,?_⟩
  intro x S ws
  exact (credit (rule hk hu) he x ws).trans (add_le_add
    (mul_le_mul_of_nonneg_right (by norm_num [plan]) measureReal_nonneg) (by norm_num [plan]))

theorem reflected (hk : 1550 ≤ K k) (h : Limit k F) (x c : ℝ)
    (hd : Density k (unit k) ε a) (hn : 0 ≤ a) :
    (∫ y in Ioo 0 1, {u | level k (c-u) ≤ a}.indicator (fun y => F (y,x)) y) ≤
      1.14 * (ε * a) + 2*0.00093 := by
  have hh : Pay (fun y => F (y,x)) := h.toPay.comp (measurable_id.prodMk measurable_const)
  exact restrict_reflected hk hd hn hh
    (h.period.period x) (by norm_num) (h.cap x) c

theorem restrict (hk : 1550 ≤ K k) (h : Limit k F) (hx : 0.05 < level k x)
    (hd : Density k (unit k) ε a) (ha : 54 ≤ a) (hb : 36 / level k x ≤ a) :
    slice k F x ≤ 2 * (1.14 * (ε*a) + 2*0.00093) := by
  have hp : 0 < level k x := lt_trans (by norm_num) hx
  have hf := h.toLive
  let f (y : ℝ) := F (y,x)
  let L (c : ℝ) := {y | level k (c-y) ≤ a}
  have hi : Pay f := hf.toPay.comp (measurable_id.prodMk measurable_const)
  have hj (c : ℝ) : IntegrableOn ((L c).indicator f) (Ioo 0 1) :=
    (hi.ind (isClosed_le ((level_cont k).comp
      (continuous_const.sub continuous_id)) continuous_const).measurableSet).int_on
      measure_Ioo_lt_top.ne
  rw [two_mul]
  refine le_trans ?_ (add_le_add (reflected hk h x (phi k x) hd (le_trans (by norm_num) ha))
    (reflected hk h x 0 hd (le_trans (by norm_num) ha)))
  rw [← integral_add (hj (phi k x)) (hj 0)]
  have hg := constant (k := k) (by linarith only [hk]) le_rfl x (Ioo 0 1)
  refine integral_mono (graph_int (window_Ioo _ _) hg.toGraph
    (hf.toPay.ind (zone_meas k))) (Integrable.add (hj (phi k x)) (hj 0)) ?_
  intro y
  change (zone k).indicator (F) (y,x) ≤
    (L (phi k x)).indicator f y + (L 0).indicator f y
  have hnn (c : ℝ) := indicator_nonneg (s := L c) (fun u _ => hi.nn u) y
  by_cases hz : (y,x) ∈ zone k
  · have hs : y ∈ L (phi k x) ∨ y ∈ L 0 := by
      change level k (phi k x-y) ≤ a ∨ level k (0-y) ≤ a
      rw [phase_even]
      rcases hz with he|he|he|he|he
      · exact False.elim (hx.not_ge he)
      · exact .inl (le_trans he ha)
      · exact .inr (le_trans he ha)
      · exact .inl (le_trans (by rw [le_div_iff₀ hp,mul_comm]; exact he.le) hb)
      exact .inr (le_trans (by rw [le_div_iff₀ hp,mul_comm]; exact he.le) hb)
    rw [indicator_of_mem hz]
    rcases hs with h'|h'
    · rw [indicator_of_mem h']
      exact le_add_of_nonneg_right (hnn _)
    rw [indicator_of_mem h']
    exact le_add_of_nonneg_left (hnn _)
  rw [indicator_of_notMem hz]
  exact add_nonneg (hnn _) (hnn _)

end StandardMapModerateThreshold.Meter

/-!
## The price of a restart on the two-dimensional torus
-/

namespace StandardMapModerateThreshold.Meter

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z a b u : ℝ} {S : Set ℝ} {F : Point → ℝ}

open Ledger Ledger.Policy
variable {p : Policy} {i j : ℕ}
open Gate (zone zone_meas zone_cycle slice)
open Signal (Live)
variable {hk : 1550 ≤ K k} {hu : K k ≤ 10000}
local notation "μ₀" => OAI.StandardMapEntropy.area

def alert (k : ℝ) (F : Point → ℝ) (p : Point) :=
  (Iic (5.65:ℝ)).indicator (fun _ => (zone k).indicator F p) (level k p.2)

theorem alert_live (h : Live F) (k : ℝ) : Live (alert k F) := by
  refine ⟨?_,?_⟩
  · let S := {p : Point | level k p.2 ∈ Iic (5.65:ℝ)}
    have hs : MeasurableSet S :=
      ((level_cont k).comp continuous_snd).measurable measurableSet_Iic
    have he : alert k F = S.indicator ((zone k).indicator F) := by
      ext p; simp only [alert,indicator,S,mem_ofPred_eq]
    rw [he]; exact (h.toPay.ind (zone_meas k)).ind hs
  intro x y i j
  unfold alert level
  simp only [rad_period]
  congr 2
  funext u
  by_cases hz : (x,y) ∈ zone k
  · rw [indicator_of_mem ((zone_cycle k x y i j).mpr hz),indicator_of_mem hz,h.period]
  rw [indicator_of_notMem ((zone_cycle k x y i j).not.mpr hz),indicator_of_notMem hz]

/-- Above 1.38, the bound on the exponential of the score drops from
1.524096 to 1.219326. Charge only four fifths on this part of a restart. -/
def share (x : ℝ) : ℝ := if x ≤ 1.38 then 1 else 0.8

theorem share_nn (x : ℝ) : 0 ≤ share x := by unfold share; split <;> norm_num

def alarm (k : ℝ) (F : Point → ℝ) (p : Point) :=
  share (level k p.2) * alert k F p

theorem alarm_live (h : Live F) (k : ℝ) : Live (alarm k F) := by
  have ha := alert_live h k
  have hs : Pay share := by
    refine ⟨Measurable.ite measurableSet_Iic measurable_const measurable_const,
      share_nn,1,zero_le_one,fun x => ?_⟩
    unfold share; split <;> norm_num
  refine ⟨(hs.comp ((level_cont k).comp continuous_snd).measurable).mul ha.toPay,?_⟩
  intro x y i j
  rw [alarm,alarm,ha.period]
  unfold level
  rw [rad_period]

def price (a b c u : ℝ) :=
  if u ≤ 0.05 then 1.141 else if u ≤ 2/3 then a*recip 0 u+b else c

variable {c D : ℝ}

structure BudgetAt (a b c D : ℝ) : Prop where
  an : 0 ≤ a
  bn : 0 ≤ b
  cn : 0 ≤ c
  cap : 0.000413*(1.141*0.05 + (a*2.75+b*(2/3-0.05)+c*(5.65-2/3-0.2*(5.65-1.38)))) ≤ D

theorem price_nn (h : BudgetAt a b c D) (hx : 0 < x) : 0 ≤ price a b c x := by
  obtain ⟨ha,hb,hc,_⟩ := h
  unfold price recip; rw [sub_zero]; split_ifs <;> positivity

def discounted (a b c x : ℝ) := share x * price a b c x

theorem price_sum (h : BudgetAt a b c D) :
    IntegrableOn (discounted a b c) (Ioc 0 5.65) ∧ 0.000413*(∫ u in Ioc 0 5.65, discounted a b c u) ≤ D := by
  have h₁ : EqOn (discounted a b c) (fun _ => 1.141) (Ioc 0 0.05) := by
    intro u hu
    rw [discounted,share,ite_eq_left (hu.2.trans (by norm_num)),one_mul,price,ite_eq_left hu.2]
  have h₂ : EqOn (discounted a b c) (fun u => a*recip 0 u+b) (Ioc 0.05 (2/3)) := by
    intro u hu; rw [discounted,share,ite_eq_left (hu.2.trans (by norm_num)),one_mul,price,ite_eq_right hu.1.not_ge,ite_eq_left hu.2]
  have h₃ : EqOn (discounted a b c) (fun _ => c) (Ioc (2/3) 1.38) := by
    intro u hu
    rw [discounted,share,ite_eq_left hu.2,one_mul,price,ite_eq_right ((show (0.05:ℝ) < 2/3 by norm_num).trans hu.1).not_ge,
      ite_eq_right hu.1.not_ge]
  have h₄ : EqOn (discounted a b c) (fun _ => 0.8*c) (Ioc 1.38 5.65) := by
    intro u hu
    rw [discounted,share,ite_eq_right hu.1.not_ge,price,
      ite_eq_right ((show (0.05:ℝ) < 1.38 by norm_num).trans hu.1).not_ge,
      ite_eq_right ((show (2/3:ℝ) < 1.38 by norm_num).trans hu.1).not_ge]
  have hh := recip_int (by norm_num : (0:ℝ) < 0.05) (2/3)
  have hi₁ : IntegrableOn (discounted a b c) (Ioc 0 0.05) :=
    IntegrableOn.congr_fun (integrableOn_const measure_Ioc_lt_top.ne) h₁.symm measurableSet_Ioc
  have hi₂ : IntegrableOn (discounted a b c) (Ioc 0.05 (2/3)) := IntegrableOn.congr_fun
    (Integrable.add (Integrable.const_mul hh _) (integrableOn_const measure_Ioc_lt_top.ne))
      h₂.symm measurableSet_Ioc
  have hi₃ : IntegrableOn (discounted a b c) (Ioc (2/3) 1.38) :=
    IntegrableOn.congr_fun (integrableOn_const measure_Ioc_lt_top.ne) h₃.symm measurableSet_Ioc
  have hi₄ : IntegrableOn (discounted a b c) (Ioc 1.38 5.65) :=
    IntegrableOn.congr_fun (integrableOn_const measure_Ioc_lt_top.ne) h₄.symm measurableSet_Ioc
  have hl := Ioc_union_Ioc_eq_Ioc (by norm_num : (2/3:ℝ) ≤ 1.38) (by norm_num : (1.38:ℝ) ≤ 5.65)
  have h₅ : IntegrableOn (discounted a b c) (Ioc (2/3) 5.65) := hl ▸ hi₃.union hi₄
  rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (0:ℝ) ≤ 0.05) (by norm_num : (0.05:ℝ) ≤ 5.65),
    ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0.05:ℝ) ≤ 2/3) (by norm_num : (2/3:ℝ) ≤ 5.65)]
  refine ⟨hi₁.union (hi₂.union h₅),?_⟩
  rw [setIntegral_union (Disjoint.mono_right (by
    rw [Ioc_union_Ioc_eq_Ioc (by norm_num : (0.05:ℝ) ≤ 2/3) (by norm_num : (2/3:ℝ) ≤ 5.65)])
    (Ioc_disjoint_Ioc_of_le le_rfl)) (measurableSet_Ioc.union measurableSet_Ioc) hi₁ (hi₂.union h₅),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi₂ h₅,← hl,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi₃ hi₄,
    setIntegral_congr_fun measurableSet_Ioc h₁,setIntegral_congr_fun measurableSet_Ioc h₂,
    setIntegral_congr_fun measurableSet_Ioc h₃,setIntegral_congr_fun measurableSet_Ioc h₄,integral_add (Integrable.const_mul hh _)
      (integrableOn_const measure_Ioc_lt_top.ne),integral_const_mul]
  have hr := recip_price (by norm_num : (0:ℝ) < 0.05) (by norm_num : (0.05:ℝ) ≤ 2/3)
    (p:=2.75) (by
      rw [show (2.75:ℝ) = 1+1+0.75 by norm_num,exp_add,exp_add]
      linarith only [mul_le_mul
        (mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2.7) (by linarith only [exp_one_gt_d9] :
          2.7 ≤ exp 1)) (quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.75))
        (by norm_num) (by positivity)])
  norm_num [setIntegral_const,volume_real_Ioc]
  linarith only [h.cap,mul_le_mul_of_nonneg_left hr h.an]

theorem slice_price (hk : 1550 ≤ K k) (h : Limit k F) :
    slice k F x ≤ price 0.04022 0.00372 0.0546 (level k x) := by
  rw [price]
  split
  · have hi : Pay (fun y => F (y,x)) := h.toPay.comp (measurable_id.prodMk measurable_const)
    have hj : Pay (fun y => (zone k).indicator F (y,x)) :=
      (h.toPay.ind (zone_meas k)).comp (measurable_id.prodMk measurable_const)
    have he := h.cap x _ (window_Ioo 0 1)
    rw [volume_real_Ioo,sub_zero,max_eq_left zero_le_one] at he
    exact (integral_mono (hj.int_on measure_Ioo_lt_top.ne) (hi.int_on measure_Ioo_lt_top.ne)
      (fun y => indicator_le_self' (fun _ _ => h.nn _) _)).trans (he.trans (by norm_num))
  rename_i hx
  have hx := lt_of_not_ge hx
  have hp := lt_trans (by norm_num : (0:ℝ) < 0.05) hx
  split
  next hu =>
    have ha : 54 ≤ 36 / level k x := (le_div_iff₀ hp).mpr (by linarith only [hu])
    have hb : 36 / level k x ≤ 826 := (div_le_iff₀ hp).mpr (by linarith only [hx])
    refine (restrict hk h hx (Row.density_mono (Budget.broad hk) hb) ha le_rfl).trans ?_
    rw [recip,sub_zero,show 36/level k x = 36*(1/level k x) by ring]
    linarith only [one_div_pos.mpr hp]
  next hu =>
    have hb : 36 / level k x ≤ 54 := (div_le_iff₀ hp).mpr (by linarith only [lt_of_not_ge hu])
    exact (restrict hk h hx (Row.density_mono (density hk) (by norm_num)) le_rfl hb).trans
      (by norm_num)

theorem restart_at (hk : 1550 ≤ K k) (h : Limit k F) (hb : BudgetAt a b c D)
    (hs : ∀ x, level k x ∈ Ioc 0 5.65 → slice k F x ≤ price a b c (level k x)) :
    (∫ z, alarm k F (lift z) ∂μ₀) ≤ D := by
  have hf := alarm_live h.toLive k
  have ht : Integrable (alarm k F)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (0:ℝ) 1))) :=
    hf.toPay.int aemeasurable_id
  rw [transfer_integral hf.toPay hf.period]
  have hv := price_sum hb
  have he := (density hk).on_range hk (window_Ioo _ _) (cost_period hk)
    le_rfl (by norm_num : (5.65:ℝ) ≤ 62) ht.integral_prod_right hv.1
    (fun x hu => mul_nonneg (share_nn x) (price_nn hb hu.1))
  rw [span_period,mul_one] at he
  refine le_trans (he ?_ ?_) hv.2
  · intro x _ hx
    simp only [alarm,alert,indicator_of_mem (show level k x ∈ Iic 5.65 from hx.2)]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hs x hx) (share_nn _)
  intro x _ hx₀ hx
  simp only [alarm,alert,indicator_of_notMem (show level k x ∉ Iic 5.65 from fun hu => hx ⟨hx₀,hu⟩),mul_zero,integral_zero,le_refl]

def Charge (k D : ℝ) : Prop :=
  ∀ ⦃F⦄, Limit k F → (∫ z, alarm k F (lift z) ∂μ₀) ≤ D

theorem restart (hk : 1550 ≤ K k) : Charge k 0.0001634 :=
  fun _ h => restart_at hk h (a:=0.04022) (b:=0.00372) (c:=0.0546) (by constructor <;> norm_num)
    (fun _ _ => slice_price hk h)

end StandardMapModerateThreshold.Meter

/-!
## Integrating the initial and subsequent segments
-/

namespace StandardMapModerateThreshold.Meter

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z r q : ℝ} {F G : Point → ℝ}

open Ledger Ledger.Policy
variable {p : Policy} {W : ℝ → ℝ} {n i j : ℕ}

open Signal (Live)
variable {hk : 1550 ≤ K k} {hu : K k ≤ 10000}
local notation "μ₀" => OAI.StandardMapEntropy.area

open Signal (next_value)

def later (k : ℝ) (F : Point → ℝ) := F ∘ advancePoint k

theorem later_live (k : ℝ) (h : Live F) : Live (later k F) := by
  refine ⟨h.toPay.comp ((((cont_phi k).measurable.comp measurable_fst).sub
    measurable_snd).prodMk measurable_fst),?_⟩
  intro x y i j
  change F (phi k (x+i)-(y+j),x+i) = F (phi k x-y,x)
  rw [phi_period,show phi k x+2*i-(y+j) = phi k x-y+↑(2*i-j) by push_cast;ring,h.period]

def avg₀ (F : Point → ℝ) := ∫ z, F (lift z) ∂μ₀

theorem avg_later (k : ℝ) (h : Cyclic F) : avg₀ (later k F) = avg₀ F := by
  unfold avg₀
  rw [← integral_torusIter k 1 (fun z => F (lift z))]
  exact integral_congr_ae (Eventually.of_forall fun z => (next_value h k z).symm)

theorem avg_plus (hf : Live F) (hg : Live G) : avg₀ (F+G) = avg₀ F + avg₀ G :=
  integral_add (hf.toPay.int lift_meas.aemeasurable)
    (hg.toPay.int lift_meas.aemeasurable)

def restarts (k : ℝ) : ℕ → Point → ℝ
  | 0 => 0
  | n+1 => later k (alarm k (resume k n) + restarts k n)

theorem rest_fee_at {D : ℝ} (hD : Charge k D) (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (n : ℕ) :
    Live (restarts k n) ∧ avg₀ (restarts k n) ≤ D * n := by
  induction n with
  | zero => exact ⟨Signal.live_zero,by simp [restarts,avg₀]⟩
  | succ n ih =>
    have he := limit hk hu n
    have hp := alarm_live he.toLive k
    rw [restarts]
    refine ⟨later_live k (hp.add ih.1),?_⟩
    rw [avg_later k (hp.add ih.1).period,avg_plus hp ih.1,Nat.cast_succ,mul_add,mul_one,add_comm]
    exact add_le_add ih.2 (hD he)

theorem rest_fee (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (n : ℕ) :
    Live (restarts k n) ∧ avg₀ (restarts k n) ≤ 0.0001634 * n :=
  rest_fee_at (restart hk) hk hu n

theorem entry_fee (h : p.Rule k W) (e : Loans p k W F G)
    (hr : 0 ≤ r) (hf : Live (F + stop k r 5.65))
    (hd : p.q+(p.rh+p.ω)+r*(0.000413*5.65*1.502) ≤ 1.01) :
    avg₀ (F + stop k r 5.65) ≤ 1.01 := by
  have ht : Integrable (F + stop k r 5.65)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (0:ℝ) 1))) :=
    hf.toPay.int aemeasurable_id
  rw [avg₀,transfer_integral hf.toPay hf.period]
  suffices hh : (∫ x in Ioo 0 1, ∫ y in Ioo 0 1, (F + stop k r 5.65) (y,x)) ≤
      (∫ _ in Ioo (0:ℝ) 1, (1.01:ℝ)) by simpa [setIntegral_const] using hh
  refine setIntegral_mono_on ht.integral_prod_right (integrableOn_const measure_Ioo_lt_top.ne)
    measurableSet_Ioo ?_
  intro x _
  have hs := (e.full h) _ (window_Ioo 0 1) _
    (constant (by linarith only [h.large]) (by norm_num) x _)
  rw [setIntegral_const,smul_eq_mul,volume_real_Ioo,sub_zero,max_eq_left zero_le_one] at hs
  have ws := window_Ioo (0:ℝ) 1
  have hm := gate_mass (density h.large) h.large (by norm_num : (0:ℝ) ≤ 5.65) (by norm_num) ws
  rw [span,volume_real_Ioo,sub_zero,max_eq_left zero_le_one] at hm
  have hx := constant (k:=k) (by linarith only [h.large]) (by norm_num : (0:ℝ) ≤ 0.02) x (Ioo 0 1)
  change (∫ y in Ioo (0:ℝ) 1, F (y,x) + r * gate k (unit k) (Iic 5.65) y) ≤ 1.01
  rw [integral_add (graph_int ws hx.toGraph e.first) (Integrable.const_mul
    ((gate_pay k (unit k) measurableSet_Iic).int_on ws.vol) _),integral_const_mul]
  exact (add_le_add hs (mul_le_mul_of_nonneg_left hm hr)).trans (by simpa [show (1:ℝ)+0.502=1.502 by norm_num] using hd)

theorem admission (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (n : ℕ) : avg₀ (entry k n) ≤ 1.01 :=
  entry_fee (rule hk hu) (paid hk hu n) reserve.pos (entry_live hk hu n) (by norm_num [plan])

end StandardMapModerateThreshold.Meter
