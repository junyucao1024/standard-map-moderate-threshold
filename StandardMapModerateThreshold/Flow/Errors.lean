module

public import StandardMapModerateThreshold.Flow.Coverage
public import StandardMapModerateThreshold.High.Physical

/-!
# The two interval estimates at every high kick
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal
open Long High

local notation "μ₀" => OAI.StandardMapEntropy.area

variable {k T u X d m : ℝ} {z : Torus} {i : ℤ}

theorem fit (hk : 10000 ≤ K k) (hm : exp (γ * -d) ≤ m)
    (hx : X ≤ log (max 1 (T/u))/log (M k)) :
    exp (γ * (X-d)) ≤ boost m T τ u := by
  let l := log (max 1 (T/u))
  have hl : 0 ≤ l := log_nonneg (le_max_left _ _)
  have hM : 10000 ≤ M k := by rw [M_eq]; linarith only [hk]
  have hc := log_pos (by norm_num : (1:ℝ) < 10000)
  have hL := log_le_log (by norm_num : (0:ℝ) < 10000) hM
  have h₁ : γ*X ≤ l*τ := by
    have hu := hx.trans (div_le_div_of_nonneg_left hl hc hL)
    apply (mul_le_mul_of_nonneg_left hu gamma_pos.le).trans
    change (log 10000*τ)*(l/log 10000) ≤ l*τ
    exact le_of_eq (by field_simp)
  rw [sub_eq_add_neg,mul_add,add_comm (γ * X),exp_add,boost,rpow_def_of_pos
    (zero_lt_one.trans_le (le_max_left _ _))]
  exact mul_le_mul hm (exp_le_exp.mpr h₁) (exp_pos _).le ((exp_pos _).le.trans hm)

theorem first_fit (hk : 10000 ≤ K k) (hi : 0 < level k (highScale k) z i) :
    exp (γ * (0.89-plain k z i)) ≤ GA (level k (highScale k) z i) := by
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  have ht : 0 < log (M k) := by linarith only [high_log hk]
  have hv : 0 < |v k z i| := by
    simpa using (lt_div_iff₀ (zero_lt_one.trans_le (scale_high hk))).mp hi
  have he : (10000:ℝ)/level k (highScale k) z i = M k/|v k z i| := by
    unfold level highScale; field_simp
  rw [show 0.89-plain k z i = (1-plain k z i)-0.11 by ring]
  apply fit hk first_discount
  rw [he,plain,observe,ell_shift]
  conv_lhs => lhs; rw [← div_self ht.ne']
  rw [← sub_div,
    ← log_div hm.ne' hv.ne']
  exact div_le_div_of_nonneg_right
    (log_le_log (div_pos hm hv) (le_max_right _ _)) ht.le

theorem second_fit (hk : 10000 ≤ K k) (hi : 0 < level k (highScale k) z i) :
    exp (γ * (clip k z i - 0.028)) ≤ GB (level k (highScale k) z i) := by
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  have ht : 0 < log (M k) := by linarith only [high_log hk]
  have hv : 0 < |v k z i| := by
    simpa using (lt_div_iff₀ (zero_lt_one.trans_le (scale_high hk))).mp hi
  have he : (2000:ℝ)/level k (highScale k) z i = (M k/5)/|v k z i| := by
    unfold level highScale; field_simp; norm_num
  apply fit hk second_discount
  rw [he,clip,observe,ell_shift,← sub_div,← log_div (by positivity) hv.ne']
  exact max_le (div_nonneg (log_nonneg (le_max_left _ _)) ht.le)
    (div_le_div_of_nonneg_right (log_le_log (by positivity) (le_max_right _ _)) ht.le)

def y (k : ℝ) := rowA.day k (highScale k) GA
def zed (k : ℝ) := rowB.day k (highScale k) GB

theorem y_mean (hk : 10000 ≤ K k) : Integrable (y k) μ₀ ∧ 10^8*(∫ u, y k u ∂μ₀) ≤ 450 := by
  have hh := (marketA hk).quote budgetA scheduleA
  exact ⟨hh.int,(mul_le_mul_of_nonneg_left hh.le (by norm_num : (0:ℝ) ≤ 10^8)).trans Row.billA⟩

theorem z_mean (hk : 10000 ≤ K k) :
    Integrable (zed k) μ₀ ∧ 10^8*(∫ u, zed k u ∂μ₀) ≤ 435 := by
  have hh := (marketB hk).quote budgetB scheduleB
  exact ⟨hh.int,(mul_le_mul_of_nonneg_left hh.le (by norm_num : (0:ℝ) ≤ 10^8)).trans Row.billB⟩

theorem debts (hk : 10000 ≤ K k) :
    ∀ᵐ u ∂μ₀, Debts k u (observe k (y k) u) (observe k (zed k) u) := by
  have hp := Row.level_pos (k := k) (by linarith only [hk])
    (zero_lt_one.trans_le (scale_high hk))
  have h₁ := (marketA hk).paid (f := fun u i => 0.89-plain k u i)
    budgetA scheduleA (hp.mono fun u hu => ⟨hu,fun i => first_fit hk (hu i)⟩)
  have h₂ := (marketB hk).paid (f := fun u i => clip k u i-0.028)
    budgetB scheduleB (hp.mono fun u hu => ⟨hu,fun i => second_fit hk (hu i)⟩)
  filter_upwards [h₁,h₂] with u hu hv
  refine ⟨fun i => Row.day_nn _ _ _ _ _,fun i => Row.day_nn _ _ _ _ _,?_,?_⟩
  · intro a b hab
    have he := hu a b hab
    rw [seg_sub (fun _ => 0.89) (plain k u),seg_const _ hab] at he
    change _ ≤ 36 + seg (observe k (y k) u) a b at he
    linarith only [he]
  intro a b hab
  have he := hv a b hab
  rw [seg_sub (clip k u) (fun _ => 0.028),seg_const _ hab] at he
  change _ ≤ 36 + seg (observe k (zed k) u) a b at he
  linarith only [he]

def errors (hk : 10000 ≤ K k) : Errors k :=
  ⟨observe k (y k),observe k (zed k),∫ u, y k u ∂μ₀,∫ u, zed k u ∂μ₀,
    observed k (y_mean hk).1,observed k (z_mean hk).1,
    (y_mean hk).2,(z_mean hk).2,debts hk⟩

end StandardMapModerateThreshold.Flow
