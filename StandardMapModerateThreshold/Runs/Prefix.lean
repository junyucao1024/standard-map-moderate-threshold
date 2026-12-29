module

public import StandardMapModerateThreshold.Runs.Adjacent
public import StandardMapModerateThreshold.Runs.Free

/-!
# A single limiting argument for all finite truncations
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Runs

open Flow hiding level
open Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x z t a b d : ℝ} {h : ℝ → ℝ} {F : Point → ℝ}
variable {p : Policy} {W : ℝ → ℝ}
variable {i j e : ℕ}

local notation "μ₀" => OAI.StandardMapEntropy.area

def floorSeq (F : ℕ → Point → ℝ) (i : ℕ) (z : Torus) :=
  ⨅ j : ℕ, F (i+j) (lift z)

def limit (F : ℕ → Point → ℝ) := envelope (floorSeq F)

structure Family (F : ℕ → Point → ℝ) (c : ℝ) : Prop where
  live : ∀ i, Live (F i)
  price : ∀ i, (∫ z, F i (lift z) ∂μ₀) ≤ c

variable {U T' : ℕ → Point → ℝ}

theorem Family.plus (h : Family U a) (j : Family T' b) :
    Family (fun i => U i+T' i) (a+b) := by
  refine ⟨fun i => (h.live i).add (j.live i),?_⟩
  intro i
  simp only [Pi.add_apply]
  rw [integral_add ((h.live i).toPay.int lift_meas.aemeasurable)
    ((j.live i).toPay.int lift_meas.aemeasurable)]
  exact add_le_add (h.price i) (j.price i)

theorem Family.major (h : Family U a) : Major (floorSeq U) a := by
  have hb (i : ℕ) (z : Torus) : BddBelow (range fun j => U (i+j) (lift z)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨j,rfl⟩; exact (h.live _).nn _
  have he (i : ℕ) (z : Torus) : floorSeq U i z ≤ U i (lift z) := ciInf_le (hb i z) 0
  have hp (i : ℕ) : Pay (floorSeq U i) := by
    obtain ⟨b,hb,hb'⟩ := (h.live i).bd
    exact ⟨Measurable.iInf (fun j => (h.live (i+j)).meas.comp lift_meas),
      fun z => Real.iInf_nonneg (fun _ => (h.live _).nn _),b,hb,
      fun z => (he _ _).trans (hb' _)⟩
  refine ⟨hp,?_,fun i => (integral_mono ((hp i).int aemeasurable_id)
    ((h.live i).toPay.int lift_meas.aemeasurable) (he i)).trans (h.price i)⟩
  intro i j hij z
  apply le_ciInf
  intro e
  have hh := ciInf_le (hb i z) (j-i+e)
  rw [show i+(j-i+e)=j+e by omega] at hh
  exact hh

def Guard (k : ℝ) (U : ℕ → Point → ℝ) (z : Torus) : Prop :=
  ∀ (t : ℤ) (x : ℝ), (∀ᶠ i in atTop, x ≤ U i (node k z t)) →
    x ≤ limit U (torusIter k t z)

theorem Family.guard (h : Family U a) (k : ℝ) : ∀ᵐ z ∂μ₀, Guard k U z := by
  have hh := Flow.Row.available h.major k
  filter_upwards [hh] with z hz
  intro t x hx
  obtain ⟨i,hi⟩ := eventually_atTop.mp hx
  apply le_trans _ (hz t i)
  exact le_ciInf (fun j => hi (i+j) (Nat.le_add_right _ _))

theorem Family.quote (h : Family U a) : Flow.Quote (limit U) a := h.major.quote

def gaps (p : Policy) (k : ℝ) (W : ℝ → ℝ) (i : ℕ) :=
  (frontCost p k W i + single p k W i true i * rest p k W i i) +
  (batch p k W i false i * rev (single p k W i true i) +
    lastPair p k W i i * rev (three p k W (single p k W i false i)))

def gapPrice (J : ℝ) (d : ℝ) := (14.954+d+10.114)+(7.487+J*0.5368)

theorem gap_family {J : ℝ} (l : Law p k W)
    (hJ : Funded p k W J) (he : ∀ i e, pair (start k i) (returnCost p k W i e) ≤ d) : Family (gaps p k W) (gapPrice J d) := by
  have hr (i : ℕ) := (rest_cost l i (by norm_num) (by norm_num : (0.2:ℝ) ≤ 0.2) i).live
  have hs (i : ℕ) := (single_cost l i true i).toLive
  have ht (i : ℕ) := single_cost l i false i
  have hv (i : ℕ) : Live (lastPair p k W i i) := (walks_live l i i).1.high l
  have h₀ : Family (frontCost p k W) (14.954+d) :=
    Family.plus ⟨jointInk_live k,jointInk_price l.large⟩
      (U := jointInk k) (T' := fun i => start k i * returnCost p k W i (i-1))
      ⟨fun i => (start_live _ _).mul (return_live l i _),fun i => he i (i-1)⟩
  have h₁ : Family (fun i => single p k W i true i * rest p k W i i) 10.114 :=
    ⟨fun i => (hs i).mul (hr i),fun i => lone_cost l i i⟩
  have h₂ : Family (fun i => batch p k W i false i * rev (single p k W i true i)) 7.487 :=
    ⟨fun i => (batch_cost l (ht i)).toLive.mul (hs i).flip,fun i => short_cost l i i⟩
  have h₃ : Family (fun i => lastPair p k W i i * rev (three p k W (single p k W i false i))) (J*0.5368) :=
    ⟨fun i => (hv i).mul (three_cost l (ht i)).toLive.flip,fun i => many_cost l hJ i i⟩
  exact (h₀.plus h₁).plus (h₂.plus h₃)

end StandardMapModerateThreshold.Runs

/-!
## Prepayment for an exposed end including a possible last weak letter
-/

namespace StandardMapModerateThreshold.Runs

open Flow hiding level
open Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x z s : ℝ} {S : Set ℝ} {g : ℝ → ℝ}
variable {p : Policy} {W : ℝ → ℝ}
variable {i : ℕ}

def coin : ℝ := 0.0037

theorem coin_pos : 0 < coin := by norm_num [coin]

def cash (p : Policy) (k : ℝ) (W : ℝ → ℝ) (z : Point) :=
  coin + coin * pref k p.Wd W z

theorem cash_live (l : Law p k W) : Live (cash p k W) :=
  (Live.const coin_pos.le).add ((Live.const coin_pos.le).mul (pref_live l.low k))

def coins : Point → ℝ := fun _ => coin
theorem coins_live : Live coins := Live.const coin_pos.le

theorem cash_funded (l : Law p k W) : Deposit p k (cash p k W) coins := by
  refine ⟨(cash_live l).toPay,coins_live.toPay,?_,?_⟩
  · intro S ws g _
    have hi := (l.low.base_pay k (unit k)).int_on ws.vol
    have he := (l.low.low_mass (density l.large) l.large (le_trans (by norm_num) l.w₁)
      (le_trans l.j₂ (by norm_num)) ws (cost l.large ws le_rfl)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (l.iw.trans l.shared.IW)
      (by norm_num)) (span_nn S (by norm_num)))
    change (∫ x in S, coin+coin*baseCost k (unit k) p.Wd W x) ≤ _
    rw [integral_add (integrableOn_const ws.vol) (Integrable.const_mul hi _),
      integral_const_mul,setIntegral_const,smul_eq_mul]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right l.shared.gap
      measureReal_nonneg) l.shared.spare)
    unfold span at he
    unfold coin Wd
    linarith only [he,measureReal_nonneg (s := S) (μ := volume)]
  intro S ws g _
  unfold coins
  rw [setIntegral_const,smul_eq_mul,add_zero,mul_comm]
  exact mul_le_mul_of_nonneg_right (le_trans (by norm_num [coin]) l.shared.space)
    measureReal_nonneg

def purse (p : Policy) (k : ℝ) (W : ℝ → ℝ) := p.roll k W (cash p k W) coins

theorem purse_live (l : Law p k W) (i : ℕ) :
    Live (purse p k W i).1 ∧ Live (purse p k W i).2 :=
  live_roll l (cash_live l) coins_live i

def lone (p : Policy) (k : ℝ) (W : ℝ → ℝ) (i : ℕ) := (purse p k W i).1
def marked (p : Policy) (k : ℝ) (W : ℝ → ℝ) (i : ℕ) := start k i * (purse p k W i).2

theorem lone_family (l : Law p k W) : Family (lone p k W) 1.005 := by
  refine ⟨fun i => (purse_live l i).1,?_⟩
  intro i
  have hh := (cash_funded l).roll l.toRule i
  have hf := (purse_live l i).1
  have ht := first_test l hh hf.period
  apply alone_price hf.toPay hf.period
  intro x
  have he := ht.cap _ (window_Ioo 0 1) _ (constant
    (by linarith only [l.large]) (by norm_num) x _)
  refine he.trans ?_
  norm_num

theorem marked_family (l : Law p k W) : Family (marked p k W) 0.391 := by
  refine ⟨fun i => (start_live _ _).mul (purse_live l i).2,?_⟩
  intro i
  have he := start_price l.large i coins_live coin_pos.le
    (by intro x; norm_num [coins])
  have hh := walk_cost l (cash_funded l) (cash_live l).period coins_live.period i i
  rw [walk_pair l (cash_live l) coins_live] at hh
  exact hh.trans ((add_le_add_left he _).trans (by norm_num [coin]))

end StandardMapModerateThreshold.Runs
