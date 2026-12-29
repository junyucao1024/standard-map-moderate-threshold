module

public import StandardMapModerateThreshold.Trail.Accounts
public import StandardMapModerateThreshold.Bridge.Wave
public import StandardMapModerateThreshold.Trim.Broad
public import StandardMapModerateThreshold.High.Local

/-!
# The moderate-kick errors and the clear-interval inequality
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Bridge

open Real Det Bond Large MeasureTheory intervalIntegral Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k z a b g : ℝ} {i n : ℕ}

open Long
local notation "μ₀" => OAI.StandardMapEntropy.area
variable {u : Torus} {i a b : ℤ}

theorem ae_regular (hk : 1550 ≤ K k) : ∀ᵐ u ∂μ₀, regular k u := by
  have hr := Fine.unit_pos hk
  filter_upwards [Flow.Row.level_pos hk hr] with u h i
  exact (div_pos_iff_of_pos_right hr).mp (h i)

theorem diff_mean (hk : 1550 ≤ K k) :
    Mean (difference k) (distanceMean k 1 - (∫ z, ell k z ∂μ₀)) := by
  have he : rowNorm k = observe k (fun z => productDistance k z 0 1) := by
    funext z i
    rw [rowNorm,observe,productDistance_shift,zero_add,add_comm (1:ℤ)]
  have hn : Mean (rowNorm k) (distanceMean k 1) := by
    rw [he]
    simpa using! observed k (integrable_productDistance k (kick_pos hk).le 0 1)
  exact hn.sub (observed k (ell_integrable hk))

def debit (k : ℝ) := observe k (physical k)
def charge (k : ℝ) := 2000^2 * (∫ z, physical k z ∂μ₀)

theorem charge_le (hK : 3130 ≤ K k) (hu : K k ≤ 10000) :
    charge k + 11.095 * Low.mass (chi k) ≤ 63.91 := by
  have hk := preliminary hK
  have hp := integral_nonneg (μ:=μ₀) (f:=physical k) (fun _ => physical_nn hk)
  have he := mul_le_mul_of_nonneg_right (show 1550*3130 ≤ 1550*K k by linarith only [hK])
    (add_nonneg hp (mul_nonneg (by norm_num : (0:ℝ) ≤ 11.095)
      (show 0 ≤ (μ₀).real (chi k) from measureReal_nonneg)))
  unfold charge Low.mass
  linarith only [he.trans (Trim.W.physical_all hK hu)]

theorem clear (hk : 1550 ≤ K k) (hab : a < b) (hn : b ≤ a+580000)
    (hp : seg (peaks k u) a b < 1) :
    seg (plain k u) a b - seg (debit k u) a b ≤ Short.detLog k (productDistance k u a b) := by
  obtain ⟨n,hn',hn'',rfl⟩ : ∃ n : ℕ, 0 < n ∧ n ≤ 580000 ∧ b = a+n :=
    ⟨(b-a).toNat,by omega,by omega,by omega⟩
  have h := Bond.bound hk (torusIter k a u) hn' hn''
  rw [penalty_zero hp,sub_zero,productDistance_shift,zero_add,add_comm (n:ℤ)] at h
  rw [plain,debit,seg_observe,seg_observe]
  exact h

def good (k : ℝ) (u : Torus) :=
  ∀ a b : ℤ, a ≤ b → ((b:ℝ)-a)*0.87 - 60 - seg (observe k (Trail.fullError k) u) a b ≤
    seg (plain k u) a b

theorem surplus (hk : 1550 ≤ K k) (hu : good k u) (hab : a+100 ≤ b) :
    Short.detLog k (productDistance k u a b) ≤ productDistance k u a b + 0.24/2000^2 +
      0.004*(excess (productDistance k u) a b + seg (observe k (Trail.fullError k) u) a b) := by
  have hp := (kick_pos hk).le
  have hs := seg_le (a:=a) (b:=b) (f:=plain k u) (g:=steps (productDistance k u))
    (fun i _ _ => sub_nonneg.mp (difference_nn hp u i))
  have hh := (hu a b (by omega)).trans hs
  have hb : (a:ℝ)+100 ≤ b := by exact_mod_cast hab
  rcases le_total 1 (productDistance k u a b) with hd|hd
  · have hm : 1554 ≤ M k := by rw [M_eq]; linarith only [hk]
    have ht : 1/(M k^2 * log (M k)) ≤ 1 / (1554^2 * 7) :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num)
        (mul_le_mul (pow_le_pow_left₀ (by norm_num) hm 2)
          (log_M_gt hk).le (by norm_num) (sq_nonneg _))
    have hf := det_surplus (n := 2) hk (u := productDistance k u a b)
      (by push_cast; linarith only [hd])
    have hy := seg_nn (f:=observe k (Trail.fullError k) u) (fun i => Trail.full_nn k (torusIter k i u)) a b
    have he := (forward hk u).loss.pos a b (by omega)
    linarith only [ht,hf,he,hy]
  unfold excess
  linarith only [hh,hb,hd,Short.detLog_le hk (productDistance_nonneg k hp u a b)]

theorem window (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (hn : 100 ≤ n)
    (hn' : n ≤ 580000) (he : Even n) :
    0.996 * scaledLoss k n ≤ 449 + charge k + (n:ℝ)/2 * Low.mass (chi k) := by
  have hp := (kick_pos hk).le
  obtain ⟨hyi,hy⟩ := Trail.full_mean hk hu
  have hi := (High.orbit_exp k n (ell_integrable hk)).sub
    (High.orbit_exp k n (KernelMean.int_physical k))
  have hs : Expectation (fun u => productDistance k u 0 n) (distanceMean k n) :=
    ⟨integrable_productDistance k hp _ _,rfl⟩
  have hh := (hs.add (Expectation.const (0.24/2000^2))).add
    (((loss_exp hp n).add ((observed k hyi).start n)).mul 0.004)
  have hd := (hi.sub (High.penalty_exp k he)).le hh ((Trail.full_bound hk hu).mono fun u h =>
    (Bond.bound hk u (by omega : 0 < n) hn').trans (surplus hk h (by omega)))
  unfold totalLoss at hd
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn₁ : (100:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := mul_le_mul_of_nonneg_left (Sharp.row_error hk) hn₀.le
  have h₂ := mul_le_mul_of_nonneg_left hy hn₀.le
  apply le_of_mul_le_mul_left _ hn₀
  unfold scaledLoss charge Low.mass
  linarith only [h₁,h₂,hd,beta_mul_length hp n,hn₁]

theorem simple_window (hK : 3130 ≤ K k) (hu : K k ≤ 10000) (hn : 100 ≤ n)
    (hn' : n ≤ 580000) (he : Even n) :
    scaledLoss k n ≤ 516 + 0.503 * (n:ℝ) * Low.mass (chi k) := by
  have hk := preliminary hK
  have hp : 0 ≤ Low.mass (chi k) := mul_nonneg (sq_nonneg _) measureReal_nonneg
  linarith only [window hk hu hn hn' he,charge_le hK hu,hp,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hp]

end StandardMapModerateThreshold.Bridge
