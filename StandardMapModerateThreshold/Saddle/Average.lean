module

public import StandardMapModerateThreshold.Saddle.Account

/-!
# Moving the split to the largest scalar entry of a normalized field
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Saddle

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x : ℝ} {p q g f : ℤ → ℝ}
variable {i j n : ℕ} {a b t L R : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area
open scoped Classical

variable {i e : ℤ} {D : ℝ}
variable {T j : ℤ}
variable {U : Torus}
open Bridge (difference)

variable {l₁ l₂ : ℕ} {φ : Field}
variable (A : Weights)

theorem summit (hk : 1550 ≤ K k) (h : Span (log (M k)) (productDistance k U) (rowWeight 6 k U) (Balance.full k U)
      (clipped k U) (peaks k U) (extras k U) g L R a b D T)
    (ht : ¬∀ i, a ≤ i → i ≤ b → productDistance k U a i ≤ D+2752) :
    ∃ e l₁ l₂ φ, Summit (log (M k)) (productDistance k U) (rowWeight 6 k U) (Balance.full k U)
      (clipped k U) (peaks k U) (extras k U) g L R a b D T e ∧
      Visit k U a b e e l₁ l₂ φ := by
  have ha := h.long
  obtain ⟨t,ht',hm⟩ := Finset.exists_max_image (Finset.Icc a b) (productDistance k U a)
    ⟨a,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp ht'
  have hh (i : ℤ) (hi : a ≤ i) (hi' : i ≤ b) := hm i (Finset.mem_Icc.mpr ⟨hi,hi'⟩)
  have hu : D+2752 < productDistance k U a t :=
    lt_of_not_ge fun he => ht (fun i hi hi' => (hh i hi hi').trans he)
  obtain ⟨x,hx,i,hi,hi',he,hf⟩ := wave_peak k U h₁ h₂
  have hn := near_peak hk hx he
  obtain ⟨hl,hr⟩ := room hk hi hi' h.close (by linarith only [hu]) hn
  have hl' : (a:ℝ)+2751 ≤ i := by
    linarith only [hu,hn,h.nn,h.path.gap (by omega : a ≤ i)]
  have hr' : (i:ℝ)+2751 ≤ b := by
    have he' := h.path.tri a b i
    rw [h.path.symm b i] at he'
    linarith only [hu,hn,h.close,he',h.path.gap hi']
  let p := (i+1-a).toNat
  let q := (b-i).toNat
  have h₃ : i+1 = a+p := by unfold p; omega
  have h₄ : b = i+q := by unfold q; omega
  have hc := exact_field h₃ h₄ (field_positive he) hf
  have hv : Visit k U a b i i p q (normalized k U a x i) :=
    ⟨h₃,h₄,by omega,by omega,hc,le_trans (by
      linarith only [hh i (by omega) hi']) (height_gain hk h₃ h₄ hx he hc)⟩
  refine ⟨i,p,q,_,⟨h,by exact_mod_cast hl',by exact_mod_cast hr',
    fun j hj hj' => (hh j hj hj').trans hn,?_⟩,hv⟩
  rw [peaks,observe,Set.indicator_of_mem (hv.at_peak (kick_pos hk).le),Pi.one_apply]

theorem test_le (hk : 1550 ≤ K k) (hrg : Bridge.regular k U) (h : Visit k U a b e e l₁ l₂ φ) :
    2*A.test k l₁ l₂ (torusIter k e U) ≤ A.α*seg (rowWeight 6 k U) a b +
      A.β*(seg (steps (productDistance k U)) a b - seg (difference k U) a b +
        2*seg (bonds k U) a b + 4.2 + seg (tails k U) a b) + A.γ*((b:ℝ)-a) := by
  have hl := h.left
  have hr := h.right
  have he : (l₁:ℝ) + l₂ - 1 = (b:ℝ)-a := by
    exact_mod_cast (show (l₁:ℤ)+l₂-1 = b-a by omega)
  have hw := rows_bound hk U
  have hs := h.rows (rowWeight 6 k) (weight_shift _ _ _ _)
    (fun j => (by norm_num : (0:ℝ) ≤ 0.756).trans (hw.floor j))
  have ht : rowSum (inward k) l₁ l₂ (torusIter k e U) + 2.2 ≤
      seg (steps (productDistance k U)) a b - seg (difference k U) a b +
        2*seg (bonds k U) a b + 4.2 + seg (tails k U) a b := by
    have he' : seg (difference k U) a b =
        seg (steps (productDistance k U)) a b - seg (plain k U) a b := seg_sub ..
    linarith only [inward_sum hk hrg h,he']
  rw [Weights.test,he,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hs A.an)
    (mul_le_mul_of_nonneg_left ht A.bn)) _

theorem bill_height (hk : 1550 ≤ K k) (hp : 0 ≤ k) (hrg : Bridge.regular k U) (h : Visit k U a b e e l₁ l₂ φ)
    (hn : b ≤ a+n) :
    2*productDistance k U a e + 1509*(seg (peaks k U) a b-1) + 574.3 ≤
    seg (salary A hp n U) a b + 2*productDistance k U a b + 0.2 +
    A.α*seg (rowWeight 6 k U) a b + A.β*(seg (steps (productDistance k U)) a b - seg (difference k U) a b +
        2*seg (bonds k U) a b + 4.2 + seg (tails k U) a b) +
    A.γ*((b:ℝ)-a) := by
  have hl := h.left
  have hr := h.right
  have ha := h.lo
  have hb := h.hi
  have hm := h.at_peak hp
  have hc := h.field.le_score (A.continuous_test hp)
    (mem_caps.mpr (show (12 ≤ l₁ ∧ l₁ ≤ n) ∧ 12 ≤ l₂ ∧ l₂ ≤ n by omega))
    (by omega) (by omega)
  have he := seg_point (f:=fun i => salary A hp n U i - 1509*peaks k U i)
    (fun i => sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (le_max_left _ _) (peaks_nn k U i)).trans
      (peak_wage A hp n U i))) (by omega : a ≤ e) (by omega : e < b)
  rw [seg_sub,seg_mul] at he
  have hv : 574.3+2*(height k l₁ l₂ φ-A.test k l₁ l₂ (torusIter k e U)) ≤ salary A hp n U e := by
    rw [salary,observe,Weights.wage,Set.indicator_of_mem hm]
    exact le_max_of_le_right (add_le_add_right (mul_le_mul_of_nonneg_left hc (by norm_num)) _)
  have hs : peaks k U e = 1 := by rw [peaks,observe,Set.indicator_of_mem hm,Pi.one_apply]
  linarith only [he,hs,hv,h.gain,test_le A hk hrg h]

end StandardMapModerateThreshold.Saddle

/-!
## One complete return charged to its interior dates and its rows
-/

namespace StandardMapModerateThreshold.Saddle

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x H : ℝ} {g u : ℤ → ℝ}
variable {i n l : ℕ} {a b r L R : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area
open scoped Classical

variable {i e : ℤ} {D : ℝ}
variable {T : ℤ}
variable {U : Torus}
open Bridge (difference)

variable {l₁ l₂ : ℕ} {φ : Field}
variable (A : Weights)

private theorem prices {l S W Δ J B Y Z G Q P E F V : ℝ}
    (hl : 0 ≤ l) (hd : D ≤ 5 + l/1000000) (hd' : 0 ≤ D)
    (hw : W+Δ ≤ S+0.0323*l+35.15+Z)
    (hy : 0.87*l-60-Y+Δ ≤ S)
    (h₁ : S-2*H-D ≤ G+Q+1509*(P-1)+(V+Δ+2*F+6.201+0.000001*l)+512.7+2*D+0.00001544*l)
    (h₂ : 2*H+1509*(P-1)+574.3 ≤ E+2*D+0.2+A.α*W + A.β*(S-Δ+2*J+4.2+F) + A.γ*l) (he : B =
      Q+A.c*Y+A.α*Z+V+A.x*Δ+2*F+A.β*(2*J+F)+E) :
    A.x*(S+D) ≤ G+B := by
  have ha := mul_le_mul_of_nonneg_left hw A.an
  have hc := mul_le_mul_of_nonneg_left hy ((by norm_num : (0:ℝ) ≤ 0.008).trans A.cn)
  have hs := mul_le_mul_of_nonneg_right A.slope hl
  have hu := mul_le_mul_of_nonneg_right A.xu hd'
  linarith only [hl,hd,h₁,h₂,he,ha,hc,hs,hu,A.au,A.cu,A.split,A.xn,A.cn,congrArg (· * (S-Δ)) A.split]

theorem transfer (hk : 1550 ≤ K k) (hp : 0 ≤ k) (hr : Bridge.regular k U) (hc : Accounts k U)
    (fund : Refund (productDistance k U) (rowWeight 6 k U) (peaks k U) u)
    (h : Summit (log (M k)) (productDistance k U) (rowWeight 6 k U) (Balance.full k U)
      (clipped k U) (peaks k U) (extras k U) g L R a b D T e)
    (hv : Visit k U a b e e l₁ l₂ φ) (hn : b ≤ a+n) :
    A.x*(seg (steps (productDistance k U)) a b + D) ≤
      seg g (a+1) b + seg u a b + seg (amount A hp n U) a b := by
  have hab := h.initial.trans h.final
  refine prices A (show (0:ℝ) ≤ (b:ℝ)-a by exact_mod_cast sub_nonneg.mpr hab.le)
    h.depth h.nn (hc.1 a b hab.le) (hc.2 a b hab.le)
    (J:=seg (bonds k U) a b) (V:=seg (savings k U) a b) (F:=seg (tails k U) a b) (Q:=seg (Bridge.debit k U) a b)
    (H:=productDistance k U a e) (P:=seg (peaks k U) a b) (E:=seg (salary A hp n U) a b)
    ?_ (by linarith only [h.close,bill_height A hk hp hr hv hn]) ?_
  · obtain ⟨c,r,hc₁,hc₂,hr₁,hr₂,ht⟩ := h.cost fund
    unfold excess at ht
    have h₁ := h.path.tri e a b
    rw [h.path.symm e a] at h₁
    rw [← seg_join _ h.initial.le h.final.le]
    have hg : Bridge.good k U := by
      intro l r hl
      have hd : seg (difference k U) l r =
          seg (steps (productDistance k U)) l r - seg (plain k U) l r := seg_sub ..
      have he := hc.2 l r hl
      unfold Balance.full at he
      linarith only [hd,he]
    linarith only [ht,h₁,h.close,pair hk hr hg h.initial h.last h.peak hc₁ hc₂ hr₁ hr₂,seg_nn (tails_nn hk U) a b]
  unfold amount
  rw [seg_add,premium_sum]

theorem remove (hk : 1550 ≤ K k) (hp : 0 ≤ k) (hr : Bridge.regular k U) (hc : Accounts k U)
    (fund : Refund (productDistance k U) (rowWeight 6 k U) (peaks k U) u)
    (h : Span (log (M k)) (productDistance k U) (rowWeight 6 k U) (Balance.full k U)
      (clipped k U) (peaks k U) (extras k U) g L R a b D T) (hn : b ≤ a+n) :
    A.x*(seg (steps (productDistance k U)) a b + D) ≤
      seg g (a+1) b + seg u a b + seg (amount A hp n U) a b := by
  by_cases hm : ∀ i, a ≤ i → i ≤ b → productDistance k U a i ≤ D+2752
  · have hf := amount_floor A hk hr hp n a b
    have hy := seg_nn h.ypos a b
    have hq := seg_nn h.qpos a b
    have hχ := seg_nn h.ppos a b
    have hg := seg_nn h.strings.nn (a+1) b
    have hu := seg_nn fund.nn a b
    rcases le_or_gt b (a+580000) with hb|hb
    · have he := h.level (fun i hi => by
        unfold peaks observe at hi ⊢
        by_cases hx : torusIter k i U ∈ chi k
        · rw [Set.indicator_of_mem hx,Pi.one_apply]
        rw [Set.indicator_of_notMem hx] at hi
        exact (lt_irrefl _ hi).elim) hb hm
      linarith only [hf,hy,hu,hg,mul_le_mul_of_nonneg_left he A.xn]
    have hs := seg_nn h.path.unit.floor a b
    linarith only [hf,hu,mul_nonneg A.xn hq,h.plateau hb hm,mul_nonneg A.xn hχ,
      mul_le_mul_of_nonneg_right A.xu (add_nonneg hs h.nn)]
  obtain ⟨e,l₁,l₂,φ,hs,hv⟩ := summit hk h hm
  exact transfer A hk hp hr hc fund hs hv hn

end StandardMapModerateThreshold.Saddle

/-!
## Removing disjoint returns and charging the intervening single steps
-/

namespace StandardMapModerateThreshold.Saddle

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x : ℝ} {d : ℤ → ℤ → ℝ}
variable {i j n : ℕ} {a b t : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area
open scoped Classical

variable {i : ℤ}
open High (fee_at fee_nn windowFee)

variable {j : ℤ}
variable {U : Torus}
open Bridge (difference)

variable (A : Weights)

structure Sample (k : ℝ) (U : Torus) : Prop where
  base : 1550 ≤ K k
  reg : Regular (log (M k)) (productDistance k U) (rowWeight 6 k U)
    (Balance.full k U) (clipped k U) (peaks k U) (extras k U)
  purse : Purse (productDistance k U) (rowWeight 6 k U) (peaks k U)
    (shortExtras k U) (Balance.shortPurse k U) 0.00682 false
  good : Bridge.regular k U
  accounts : Accounts k U

theorem ae_sample (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    ∀ᵐ U ∂μ₀, Sample k U := by
  filter_upwards [Balance.ae_regular hk hu,ae_shortPurse hk hu,Bridge.ae_regular hk,
    accounts hk hu] with U h₁ h₂ h₃ h₄
  exact ⟨hk,h₁,h₂,h₃,h₄⟩

def rowCost (A : Weights) (hp : 0 ≤ k) (n : ℕ) (U : Torus) (i : ℤ) :=
  amount A hp n U i + A.x*windowFee (log (M k)) (productDistance k U) 120 i

variable (h : Sample k U)
include h

theorem Sample.cost_nn (hp : 0 ≤ k) (n : ℕ) (i : ℤ) :
    0 ≤ rowCost A hp n U i :=
  add_nonneg (amount_nn A h.base h.good hp n i)
    (mul_nonneg A.xn (fee_nn h.reg.path _ _))

theorem Sample.funds :
    Refund (productDistance k U) (rowWeight 6 k U) (peaks k U) (reserve k U) := by
  refine funded h.base h.purse ?_
  intro a b hab
  have he : seg (difference k U) a b =
      seg (steps (productDistance k U)) a b - seg (plain k U) a b := seg_sub ..
  linarith only [he,h.accounts.1 a b hab]

theorem Sample.step (hp : 0 ≤ k) (ht : 240 ≤ t) (ht' : t ≤ n) :
    ∃ a, 0 ≤ a ∧ a < t ∧ A.x*(excess (productDistance k U) 0 t -
      excess (productDistance k U) 0 a) ≤
      seg (levy k U n) (a+1) t + seg (reserve k U) a t + seg (rowCost A hp n U) a t := by
  have hd := h.reg.path
  have hs := strings h.base h.purse n
  by_cases hc : Clear (productDistance k U) (log (M k)) t 120 t.toNat
  · refine ⟨t-1,by omega,by omega,?_⟩
    have he := hd.excess_step (by omega : 0 ≤ t-1)
    rw [sub_add_cancel] at he
    have hf := fee_at hd (by decide : 0 < 120) (by omega : 0+↑(120:ℕ) ≤ t)
      (by rw [show max (120+120-1) (t-0).toNat = t.toNat by omega]; exact hc)
    have hh : seg (rowCost A hp n U) (t-1) t = rowCost A hp n U (t-1) := by
      simpa using seg_one (rowCost A hp n U) (t-1)
    rw [he,add_sub_cancel_left,hh,sub_add_cancel,seg_empty,zero_add]
    refine le_add_of_nonneg_of_le (seg_nn h.funds.nn _ _) ?_
    exact le_add_of_nonneg_of_le (amount_nn A h.base h.good hp n _)
      (mul_le_mul_of_nonneg_left hf A.xn)
  unfold Clear at hc
  push Not at hc
  obtain ⟨j,hj,hj',hret⟩ := hc
  let a : ℤ := t-j
  have ha : 0 ≤ a := by unfold a; omega
  have hl : a+120 ≤ t := by unfold a; omega
  refine ⟨a,ha,by omega,?_⟩
  have hh := of_return h.reg hs ha ht' hl
    (by rw [show (t-a).toNat = j by unfold a; omega]; exact hret)
  have hv := (hd.decrease ha (show a ≤ t by omega)).trans (add_le_add_right hh.close _)
  refine (mul_le_mul_of_nonneg_left hv A.xn).trans ((remove (n:=n) A h.base hp h.good h.accounts h.funds
    hh (by omega)).trans (add_le_add_right ?_ _))
  exact seg_le fun i _ _ => le_add_of_nonneg_right (mul_nonneg A.xn (fee_nn hd _ _))

theorem Sample.prefix (hp : 0 ≤ k) (n : ℕ) :
    A.x*excess (productDistance k U) 0 n ≤ A.x*excess (productDistance k U) 0 240 +
      (seg (levy k U n) 1 n + seg (reserve k U) 0 n) + seg (rowCost A hp n U) 0 n := by
  rw [← add_assoc,add_assoc _ (seg (reserve k U) 0 n),← seg_add]
  let d := productDistance k U
  let F := levy k U n
  let G := fun i => reserve k U i + rowCost A hp n U i
  have hf : ∀ i, 0 ≤ F i := (strings h.base h.purse n).nn
  have hg : ∀ i, 0 ≤ G i := fun i => add_nonneg (h.funds.nn i) (h.cost_nn A hp n i)
  refine induct_down_to 239
    (fun t => 0 ≤ t → A.x*excess d 0 t ≤ A.x*excess d 0 240 + seg F 1 t + seg G 0 t)
    ?_ ?_ (by omega)
  · intro t ht ht'
    have hh : excess d 0 t ≤ excess d 0 240 := h.reg.path.loss.sub le_rfl ht' (by omega)
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hh A.xn)
      (seg_nn hf 1 t)) (seg_nn hg 0 t)
  intro t ht ht' ih _
  obtain ⟨a,ha,hat,hc⟩ := h.step A hp (by omega : 240 ≤ t) ht'
  rw [add_assoc,← seg_add] at hc
  change A.x*(excess d 0 t - excess d 0 a) ≤ seg F (a+1) t + seg G a t at hc
  rw [← seg_join F (by omega : 1 ≤ a+1) (by omega : a+1 ≤ t),← seg_join G ha hat.le]
  linarith only [ih a hat ha,hc,seg_mono hf (le_refl 1) (by omega : a ≤ a+1)]

theorem Sample.loss (hp : 0 ≤ k) (hn : 1 ≤ n) :
    A.x*excess (productDistance k U) 0 n ≤ A.x*excess (productDistance k U) 0 240 +
      (Steer.outlay k n U + (11.17*seg (shortExtras k U) (-304) (n+304) +
        97.2*seg (peaks k U) (-35) (n+36))) + seg (rowCost A hp n U) 0 n :=
  (h.prefix A hp n).trans (add_le_add_left (add_le_add_right (levy_sum h.base h.purse hn) _) _)

end StandardMapModerateThreshold.Saddle

/-!
## Averaging the entire horizon, including partial prefixes
-/

namespace StandardMapModerateThreshold.Saddle

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x : ℝ}
variable {n : ℕ}

local notation "μ₀" => OAI.StandardMapEntropy.area
open scoped Classical

variable {U : Torus}
variable (A : Weights)

open Survey (peak cutMean fullMean)

def ordinary (A : Weights) (k : ℝ) :=
  (∫ U, Bond.physical k U ∂μ₀) + A.c*fullMean k + A.α*cutMean k + avgSave k +
      A.x*avgDiff k + 2*avgTail k + A.β*(2*avgBond k + avgTail k)

def fee (A : Weights) (hp : 0 ≤ k) (n : ℕ) := ∫ U, A.wage hp n U ∂μ₀

def operating (A : Weights) (hp : 0 ≤ k) (n : ℕ) :=
  ordinary A k + fee A hp n + A.x * singleMean k

theorem row_mean (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (hp : 0 ≤ k) (n : ℕ) :
    Mean (rowCost A hp n) (operating A hp n) := by
  have ht := Survey.rates hk hu
  have hv : Mean (premium A k) (ordinary A k) :=
    ((((((observed k (KernelMean.int_physical k)).add (ht.full.mul A.c)).add (ht.cut.mul A.α)).add
      (savings_mean hk hu)).add ((Bridge.diff_mean hk).mul A.x)).add
        ((observed k (Bridge.tail_mean hk hu).1).mul 2)).add
      ((((observed k (Bridge.bond_mean hk hu).1).mul 2).add
        (observed k (Bridge.tail_mean hk hu).1)).mul A.β)
  exact (hv.add (observed k (A.wage_int hp n))).add ((single_mean hk).mul A.x)

def shortGaps (k : ℝ) := cutMean k + ∫ U, Trim.effective k U ∂μ₀

theorem short_mean (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    Mean (shortExtras k) (shortGaps k) :=
  (Survey.rates hk hu).cut.add (observed k (Trim.int_effective k))

theorem gross (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (hp : 0 ≤ k) (hn : 1 ≤ n) :
    A.x*totalLoss k n ≤ A.x*totalLoss k 240 +
      (1.366*Steer.income k n + (11.17*(((n:ℝ)+608)*shortGaps k) + 97.2*(((n:ℝ)+71)*Survey.peak k))) +
      (n:ℝ) * operating A hp n := by
  have ht := Survey.rates hk hu
  have hq : Expectation (fun U => seg (shortExtras k U) (-304) (n+304))
      (((n:ℝ)+608)*shortGaps k) := by
    convert Survey.frame (short_mean hk hu) n (-304) 304 (by decide) using 2
    push_cast
    ring
  have hχ : Expectation (fun U => seg (peaks k U) (-35) (n+36))
      (((n:ℝ)+71)*Survey.peak k) := by
    convert Survey.frame ht.day n (-35) 36 (by decide) using 2
    push_cast
    ring
  apply ((loss_exp hp n).mul A.x).le
    ((((loss_exp hp 240).mul A.x).add ((Steer.outlay_exp hp n).add
      ((hq.mul 11.17).add (hχ.mul 97.2)))).add ((row_mean A hk hu hp n).start n))
  filter_upwards [ae_sample hk hu] with U h
  exact h.loss A hp hn

theorem gross_scaled (hK : 3130 ≤ K k) (hu : K k ≤ 10000) (hp : 0 ≤ k) (hc : LowCrossing k n) :
    35200*A.x ≤ 3*A.x + 1.366*(2000^2*Steer.income k n / n) +
      11.284*(2000^2*shortGaps k) + 97.32*Low.mass (chi k) + 2000^2*operating A hp n := by
  have hk := preliminary hK
  have hm : (60000:ℝ) ≤ n := by exact_mod_cast hc.1
  have hn : (0:ℝ) < n := by linarith only [hm]
  have hg : 0 ≤ shortGaps k := ((short_mean hk hu).at_date 0).nn
    (.of_forall fun U => add_nonneg (Trail.cut_nn ..) (Trim.effective_nn hk))
  have hχ : 0 ≤ Survey.peak k := measureReal_nonneg
  have hj := Bridge.simple_window hK hu (by decide : 100 ≤ 240) (by decide) ⟨120,rfl⟩
  have he : 2000^2*totalLoss k 240 ≤ 180000 := by
    unfold scaledLoss Low.mass at hj
    have h := Low.peak_mass hK
    unfold Low.mass at h
    unfold totalLoss
    push_cast at hj ⊢
    linarith only [hj,h]
  have hf : 2000^2*(A.x*totalLoss k 240) ≤ 3*A.x*n := by
    linarith only [mul_le_mul_of_nonneg_left he A.xn,mul_le_mul_of_nonneg_left hm A.xn]
  have h₁ := gross A hk hu hp (by have := hc.1; omega : 1 ≤ n)
  have hs : 35200 ≤ 2000^2*beta k n := hc.2.1
  have h₂ := mul_le_mul_of_nonneg_left hs (mul_nonneg A.xn hn.le)
  have h₃ := mul_le_mul_of_nonneg_right hm hg
  have h₄ := mul_le_mul_of_nonneg_right hm hχ
  rw [show Low.mass (chi k) = 2000^2*Survey.peak k by rfl]
  apply le_of_mul_le_mul_right _ hn
  simp only [add_mul,mul_assoc (1.366:ℝ),div_mul_cancel₀ _ hn.ne']
  rw [show totalLoss k n = (n:ℝ)*beta k n by rfl] at h₁
  linarith only [hf,h₁,h₂,h₃,h₄,hχ,hg]

def expenses (A : Weights) (Y Z E G P I O : ℝ) :=
  41 + 484*A.x + 11.284*G + (3.01+2.009*A.x)*E + A.c*Y + A.α*Z + A.x*448 + A.β*30.604 +
    (97.32+241*A.x)*P + 1.366*I + O

theorem necessary (hK : 3130 ≤ K k) (hu : K k ≤ 10000) (hp : 0 ≤ k) (hc : LowCrossing k n) :
    35200*A.x ≤ expenses A (2000^2*fullMean k) (2000^2*cutMean k) (Bridge.charge k)
      (2000^2*shortGaps k) (Low.mass (chi k)) (2000^2*Steer.income k n/n) (2000^2*fee A hp n) := by
  have hk := preliminary hK
  have hg := gross_scaled A hK hu hp hc
  have ht : 2000^2*avgTail k ≤ 0.0034 := (Bridge.tail_mean hk hu).2
  have hd : 2000^2*avgDiff k ≤ 448 := Sharp.row_error hk
  have hb : 2000^2*avgBond k ≤ 15.3 := (Bridge.bond_mean hk hu).2
  have hu' : 2000^2*(2*avgBond k+avgTail k) ≤ 30.604 := by linarith only [hb,ht]
  unfold operating ordinary at hg
  unfold expenses
  have hv : 2000^2*(∫ U, Bond.physical k U ∂μ₀) = Bridge.charge k := rfl
  linarith only [hg,hv,save_le hk hu,ht,mul_le_mul_of_nonneg_left hd A.xn,
    mul_le_mul_of_nonneg_left hu' A.bn,
    mul_le_mul_of_nonneg_left (single_le hk hu) A.xn]

theorem necessary_bounds {Y Z E G P I O : ℝ} (hK : 3130 ≤ K k) (hu : K k ≤ 10000)
    (hp : 0 ≤ k) (hc : LowCrossing k n)
    (hy : 2000^2*fullMean k ≤ Y) (hz : 2000^2*cutMean k ≤ Z) (he : Bridge.charge k ≤ E)
    (hg : 2000^2*shortGaps k ≤ G) (hm : Low.mass (chi k) ≤ P)
    (hi : 2000^2*Steer.income k n/n ≤ I) (ho : 2000^2*fee A hp n ≤ O) :
    35200*A.x ≤ expenses A Y Z E G P I O := by
  apply (necessary A hK hu hp hc).trans
  have h₁ := A.xn
  have h₂ := A.an
  have h₃ : 0 ≤ A.c := by linarith only [A.cn]
  unfold expenses
  gcongr

end StandardMapModerateThreshold.Saddle
