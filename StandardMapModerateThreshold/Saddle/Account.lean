module

public import StandardMapModerateThreshold.Slope.Diagonal
public import StandardMapModerateThreshold.Saddle.Physical
public import StandardMapModerateThreshold.Long.Excursion

/-!
# A continuous charge on each side of the central row
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Saddle

open Real MeasureTheory Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x : ℝ} {y p q : ℤ → ℝ}
variable {i j m n : ℕ} {a b t L : ℤ}

open Slope (tariff cushion pad)
open Decay (left right cost_split tape_left tape_right)
open Motion (tape base acc)
open Finset
variable {U : Torus} {e : ℤ} {l₁ l₂ : ℕ} {φ : Field}

def inward (k : ℝ) (U : Torus) (i : ℤ) :=
  log (|v k U i| + 2*cushion (base k) (v k U (if i < 0 then i+1 else i-1))) / base k

theorem inward_cont (k : ℝ) (i : ℤ) : Continuous (fun U => inward k U i) := by
  let t := exp (-(base k))
  have ht : 0 < t := exp_pos _
  let j := if i < 0 then i+1 else i-1
  have hc := (continuous_const (y:=t)).max (continuous_v k j).abs
  have hd := (continuous_const (y:=t)).max (hc.inv₀ fun U => (ht.trans_le (le_max_left ..)).ne')
  apply (((continuous_v k i).abs.add (continuous_const.mul hd)).log _).div_const
  intro U
  exact (add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos (by norm_num : (0:ℝ) < 2) (ht.trans_le (le_max_left ..)))).ne'

private theorem pad_inward {L : ℝ} {c : ℕ → ℝ} {i : ℕ} {x : ℝ}
    (h : ∀ a, i = a+1 → c a = x) : pad L c i ≤ cushion L x := by
  cases i with
  | zero => exact le_max_left ..
  | succ i => rw [pad,h _ rfl]

theorem arms_le (hk : 1550 ≤ K k) (U : Torus) (m n : ℕ) :
    acc (tariff (base k) (tape k (left U))) m + acc (tariff (base k) (tape k (right k U))) n ≤
      rowSum (inward k) (m+1) (n+1) U := by
  have hl := (Steer.base_rule hk).pos.le
  rw [rowSum,cost_split]
  apply add_le_add
  · refine sum_le_sum fun i hi => div_le_div_of_nonneg_right
      (log_le_log (add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos (by norm_num : (0:ℝ) < 2) (Slope.pad_pos ..))) ?_) hl
    rw [tape_left,ite_eq_left (show -(i:ℤ)-1 < 0 by omega)]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (pad_inward ?_) (by norm_num))
    rintro a rfl
    rw [tape_left]
    congr 1
    omega
  refine sum_le_sum fun i hi => div_le_div_of_nonneg_right
    (log_le_log (add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos (by norm_num : (0:ℝ) < 2) (Slope.pad_pos ..))) ?_) hl
  rw [tape_right,ite_eq_right (show ¬ (i:ℤ)+1 < 0 by omega)]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (pad_inward ?_) (by norm_num))
  rintro a rfl
  rw [tape_right]
  congr 1
  omega

private theorem log_once {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hm : y ≤ exp (base k)) :
    log (x + cushion (base k) y) ≤ log x + log (1+1/(x*y)) := by
  rw [← log_mul hx.ne' (by positivity)]
  apply log_le_log (add_pos_of_nonneg_of_pos hx.le ((exp_pos _).trans_le (le_max_left ..)))
  rw [mul_add,mul_one,show x*(1/(x*y)) = 1/y by field_simp]
  apply add_le_add le_rfl
  rw [abs_of_pos hy,exp_neg,one_div]
  exact max_le (by simpa only [one_div] using one_div_le_one_div_of_le hy hm)
    (by simpa only [one_div] using one_div_le_one_div_of_le hy (le_max_right (exp (base k))⁻¹ y))

private theorem log_pair {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hm : y ≤ exp (base k)) :
    log (x + 2*cushion (base k) y) ≤ log x + 2 * log (1+1/(x*y)) := by
  have h₁ : 0 < cushion (base k) y := (exp_pos _).trans_le (le_max_left ..)
  have h₂ := log_le_log (mul_pos hx (show 0 < x+2*cushion (base k) y by positivity))
    (show x*(x+2*cushion (base k) y) ≤ (x+cushion (base k) y)^2 by
      linarith only [sq_nonneg (cushion (base k) y)])
  rw [log_mul hx.ne' (by positivity),log_pow] at h₂
  push_cast at h₂
  linarith only [h₂,log_once hx hy hm]

theorem inward_le (hk : 1550 ≤ K k) (hr : Bridge.regular k U) (e i : ℤ) :
    inward k (torusIter k e U) i ≤ plain k U (i+e) +
      2*bonds k U (if i < 0 then i+e+1 else i+e) := by
  have hc (j : ℤ) : |v k U j| ≤ exp (base k) := by
    rw [Steer.base_exp hk,M_eq]
    linarith only [v_le (kick_pos hk).le U j]
  have hd (j : ℤ) := log_pair (hr (i+e)) (hr j) (hc j)
  unfold inward
  rw [v_shift,v_shift]
  unfold bonds plain
  rw [Bridge.bond_at,observe,ell_shift,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (Steer.base_rule hk).pos.le
  have he (x : ℝ) : cushion (base k) x = cushion (base k) |x| := by simp [cushion]
  split
  · rw [add_right_comm i,add_sub_cancel_right,mul_comm |v k U (i+e+1)|,he]
    exact hd _
  rw [show i-1+e=i+e-1 by omega,he]
  exact hd _

private theorem interior_split {p q : ℕ} (hl : e+1 = a+p) (hr : b = e+q) (F : ℤ → ℝ) :
    ∑ i ∈ interiorRows p q, F i = seg F (a-e) 0 + seg F 1 (b-e) := by
  have h : interiorRows p q = Ico (a-e) 0 ∪ Ico 1 (b-e) := by
    ext i
    simp only [interiorRows,mem_erase,mem_Ioo,mem_union,mem_Ico]
    omega
  rw [h,sum_union]
  · rfl
  rw [disjoint_left]
  intro i hi he
  have := mem_Ico.mp hi
  have := mem_Ico.mp he
  omega

theorem inward_sum (hk : 1550 ≤ K k) (hr : Bridge.regular k U) (h : Visit k U a b e e l₁ l₂ φ) :
    rowSum (inward k) l₁ l₂ (torusIter k e U) ≤ seg (plain k U) a b +
      2*seg (bonds k U) a b + 2 + seg (tails k U) a b := by
  have hl := h.left
  have hu := h.right
  have hl' := h.lo
  have hu' := h.hi
  have hx : a ≤ e := by omega
  have ht : e+1 ≤ b := by omega
  have hv := Bridge.diff_cap hk U e
  have hp : -plain k U e ≤ 2 + seg (tails k U) a b := by
    have hs : 0 ≤ rowNorm k U e := (rowNorm_bounds (kick_pos hk).le U e).1
    change rowNorm k U e - plain k U e ≤ 2 + tails k U e at hv
    linarith only [hv,hs,seg_point (tails_nn hk U) hx ht]
  rw [rowSum,interior_split hl hu]
  have h₁ : seg (inward k (torusIter k e U)) (a-e) 0 ≤
      seg (fun i => plain k U (i+e) + 2*bonds k U (i+(e+1))) (a-e) 0 := by
    apply seg_le
    intro i hi hi'
    have hh := inward_le hk hr e i
    rw [ite_eq_left hi',add_assoc] at hh
    exact hh
  have h₂ : seg (inward k (torusIter k e U)) 1 (b-e) ≤
      seg (fun i => plain k U (i+e) + 2*bonds k U (i+e)) 1 (b-e) := by
    apply seg_le
    intro i hi hi'
    simpa only [ite_eq_right (show ¬i<0 by omega)] using inward_le hk hr e i
  rw [seg_add,seg_mul,seg_translate,seg_translate,sub_add_cancel,zero_add,zero_add,
    show a-e+(e+1)=a+1 by omega] at h₁
  rw [seg_add,seg_mul,seg_translate,seg_translate,sub_add_cancel,add_comm 1] at h₂
  have h₃ := seg_join (plain k U) hx (by omega : e ≤ b)
  have h₄ := seg_join (bonds k U) (by omega : a+1 ≤ e+1) ht
  have h₅ := seg_mono (bonds_nn hk U) (show a ≤ a+1 by omega) (le_refl b)
  rw [← seg_join (plain k U) (by omega : e ≤ e+1) ht,seg_one] at h₃
  linarith only [h₁,h₂,h₃,h₄,h₅,hp]

end StandardMapModerateThreshold.Saddle

/-!
## Weights for the peak test and the pathwise removal inequality
-/

namespace StandardMapModerateThreshold.Saddle

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x : ℝ}
variable {i n l : ℕ} {a b r : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area
open scoped Classical

variable {i : ℤ}
variable {U : Torus}
open Bridge (difference)

structure Weights where
  x : ℝ
  α : ℝ
  β : ℝ
  γ : ℝ
  c : ℝ
  xn : 0 ≤ x
  xu : x ≤ 0.25
  ratio : 2.2*x ≤ α
  an : 0 ≤ α
  au : α ≤ 0.6
  bn : 0 ≤ β
  cn : 0.008 ≤ c
  cu : c ≤ 0.1
  split : x + α + β + c = 1
  slope : γ + 0.0323*α + 0.000022 ≤ 0.87*c

variable (A : Weights)

def Accounts (k : ℝ) (U : Torus) :=
  (∀ a b : ℤ, a ≤ b → seg (rowWeight 6 k U) a b + seg (difference k U) a b ≤
    seg (steps (productDistance k U)) a b + 0.0323*((b:ℝ)-a) + 35.15 + seg (clipped k U) a b) ∧
  ∀ a b : ℤ, a ≤ b → 0.87*((b:ℝ)-a) - 60 - seg (Balance.full k U) a b +
    seg (difference k U) a b ≤ seg (steps (productDistance k U)) a b

theorem accounts (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    ∀ᵐ U ∂μ₀, Accounts k U := by
  filter_upwards [Trail.full_bound hk hu,Trail.cut_bound hk hu] with U hf hc
  have he (a b : ℤ) : seg (difference k U) a b =
      seg (steps (productDistance k U)) a b - seg (plain k U) a b := seg_sub ..
  constructor
  · intro a b hab
    rw [he]
    unfold clipped
    linarith only [hc a b hab,show (a:ℝ) ≤ b by exact_mod_cast hab]
  intro a b hab
  rw [he]
  unfold Balance.full
  linarith only [hf a b hab]

def Weights.test (A : Weights) (k : ℝ) : Penalty := fun l r U =>
  (A.α * rowSum (rowWeight 6 k) l r U + A.β * (rowSum (inward k) l r U + 2.2) +
    A.γ * (l + r - 1 : ℝ))/2

theorem Weights.continuous_test (_hk : 0 ≤ k) (l r : ℕ) : Continuous (A.test k l r) := by
  exact (((continuous_const.mul (continuous_rowSum (continuous_rowWeight 6 k) l r)).add
    (continuous_const.mul ((continuous_rowSum (inward_cont k) l r).add continuous_const))).add continuous_const).div_const _

def Weights.limit (A : Weights) := max 1509 (5880*A.x)

def Weights.wage (A : Weights) {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :=
  (chi k).indicator fun U => max A.limit
    (574.3 + 2*(scores k (A.test k) (A.continuous_test hk) (caps 12 n n)).best U)

theorem Weights.limit_nn : 0 ≤ A.limit :=
  le_max_of_le_left (by norm_num)

theorem Weights.wage_nn (hk : 0 ≤ k) (n : ℕ) (U : Torus) : 0 ≤ A.wage hk n U :=
  Set.indicator_nonneg (fun _ _ => le_max_of_le_left A.limit_nn) _

theorem Weights.wage_int (hk : 0 ≤ k) (n : ℕ) : Integrable (A.wage hk n) μ₀ :=
  ((integrable_const _).sup ((integrable_const _).add
    ((Scores.integrable _).const_mul _))).indicator (peak_measurable _ _ _ _)

def salary (A : Weights) (hk : 0 ≤ k) (n : ℕ) := observe k (A.wage hk n)

theorem peak_wage (hk : 0 ≤ k) (n : ℕ) (U : Torus) (i : ℤ) :
    A.limit*peaks k U i ≤ salary A hk n U i := by
  unfold salary peaks observe Weights.wage
  by_cases hh : torusIter k i U ∈ chi k
  · rw [Set.indicator_of_mem hh,Set.indicator_of_mem hh,Pi.one_apply,mul_one]
    exact le_max_left _ _
  rw [Set.indicator_of_notMem hh,Set.indicator_of_notMem hh,mul_zero]

def premium (A : Weights) (k : ℝ) (U : Torus) (i : ℤ) :=
  Bridge.debit k U i + A.c*Balance.full k U i + A.α*clipped k U i +
    savings k U i + A.x*difference k U i + 2*tails k U i + A.β*(2*bonds k U i + tails k U i)

def amount (A : Weights) (hk : 0 ≤ k) (n : ℕ) (U : Torus) (i : ℤ) :=
  premium A k U i + salary A hk n U i

theorem premium_sum (k : ℝ) (U : Torus) (a b : ℤ) :
    seg (premium A k U) a b =
      seg (Bridge.debit k U) a b + A.c*seg (Balance.full k U) a b +
      A.α*seg (clipped k U) a b + seg (savings k U) a b +
      A.x*seg (difference k U) a b + 2*seg (tails k U) a b +
      A.β*(2*seg (bonds k U) a b + seg (tails k U) a b) := by
  unfold premium
  simp only [seg_add,seg_mul]

theorem premium_floor (hk : 1550 ≤ K k) (_hr : Bridge.regular k U) (i : ℤ) :
    2.2*A.x*extras k U i + 0.008*Balance.full k U i ≤ premium A k U i := by
  have hy : 0 ≤ Balance.full k U i := Trail.full_nn ..
  have hz : 0 ≤ clipped k U i := Trail.cut_nn ..
  have hs : 0 ≤ savings k U i := savings_nn hk i
  unfold premium
  apply le_trans _ (le_add_of_nonneg_right
    (mul_nonneg A.bn (add_nonneg (mul_nonneg (by norm_num) (bonds_nn hk U i)) (tails_nn hk U i))))
  have hd : 0 ≤ Bridge.debit k U i := Bond.physical_nn hk
  rw [extras]
  linarith only [mul_le_mul_of_nonneg_right A.ratio hz,hd,mul_le_mul_of_nonneg_right A.xu hd,
    mul_le_mul_of_nonneg_right A.cn hy,hs,mul_nonneg A.xn (Bridge.difference_nn (kick_pos hk).le U i),
    tails_nn hk U i]

theorem premium_nn (hk : 1550 ≤ K k) (hr : Bridge.regular k U) (i : ℤ) :
    0 ≤ premium A k U i := le_trans (add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) A.xn) (add_nonneg (Trail.cut_nn ..) (Bond.physical_nn hk)))
    (mul_nonneg (by norm_num) (Trail.full_nn ..))) (premium_floor A hk hr i)

theorem amount_nn (hk : 1550 ≤ K k) (hr : Bridge.regular k U) (hp : 0 ≤ k) (n : ℕ) (i : ℤ) :
    0 ≤ amount A hp n U i :=
  add_nonneg (premium_nn A hk hr i) (A.wage_nn hp n _)

theorem amount_floor (hk : 1550 ≤ K k) (hr : Bridge.regular k U) (hp : 0 ≤ k) (n : ℕ)
    (a b : ℤ) :
    2.2*A.x*seg (extras k U) a b + 0.008*seg (Balance.full k U) a b +
      5880*A.x*seg (peaks k U) a b ≤ seg (amount A hp n U) a b := by
  rw [← seg_mul,← seg_mul,← seg_add,← seg_mul,← seg_add]
  apply seg_le
  intro i _ _
  exact add_le_add (premium_floor A hk hr i) ((mul_le_mul_of_nonneg_right (le_max_right ..)
    (peaks_nn _ _ i)).trans (peak_wage A hp n U i))

end StandardMapModerateThreshold.Saddle
