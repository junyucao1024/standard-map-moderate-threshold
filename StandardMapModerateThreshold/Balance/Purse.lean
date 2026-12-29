module

public import StandardMapModerateThreshold.Balance.Witness
public import StandardMapModerateThreshold.Balance.Physical
public import StandardMapModerateThreshold.Balance.Cone

/-!
# One short-prefix charge for both readings
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Balance

open Real MeasureTheory Set Filter Long OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x ρ Λ : ℝ} {d : ℤ → ℤ → ℝ} {w p q f u : ℤ → ℝ}
variable {i n : ℕ} {a b : ℤ}

def missingRate (hard : Bool) (i : ℕ) : ℝ := if hard then 0.2218 else 0.9986 - Glide.startRate i

structure Purse (d : ℤ → ℤ → ℝ) (w p q f : ℤ → ℝ) (δ : ℝ := 0) (hard : Bool := true) : Prop where
  rows : Budget d w 0.756
  fn : ∀ i, 0 ≤ f i
  pn : ∀ i, 0 ≤ p i
  qn : ∀ i, 0 ≤ q i
  upper : ∀ {a b : ℤ}, a ≤ b →
    seg f a b ≤ (if hard then 0.0323 else 0.031245)*((b:ℝ)-a)+35.15+seg q a b
  drop : ∀ {a b : ℤ}, a+2 ≤ b → d a b < 0.746*seg w a b →
    seg (steps d) a b + reduction (b-a).toNat ≤ seg w a b
  failed : ∀ {a b : ℤ}, a < b → b ≤ a+304 → seg p a b < 1 →
    d a b < prefixRate hard (b-a).toNat*seg w a b →
      (if b = a+1 then missingRate hard (b-a).toNat else missingRate hard (b-a).toNat-δ) * seg w a b ≤ seg f a b

theorem Purse.reverse {δ : ℝ} {hard : Bool} (h : Purse d w p q f δ hard) (hp : Path Λ d) :
    Purse (flipPath d) (backwards w) (backwards p) (backwards q) (backwards f) δ hard := by
  refine ⟨h.rows.reverse hp,fun _ => h.fn _,fun _ => h.pn _,fun _ => h.qn _,?_,?_,?_⟩
  · intro a b hab
    rw [seg_rev,seg_rev,← High.reverse_length a b]
    exact h.upper (neg_le_neg hab)
  · intro a b hab hd'
    rw [steps_reverse hp,seg_rev,seg_rev]
    rw [seg_rev,flipPath,hp.symm] at hd'
    rw [show b-a = -a - -b by omega]
    exact h.drop (by omega) hd'
  intro a b hab hb hm hd
  rw [show b-a = -a - -b by omega] at hd ⊢
  rw [seg_rev] at hm
  rw [seg_rev,flipPath,hp.symm] at hd
  rw [seg_rev,seg_rev]
  simp only [show b = a+1 ↔ -a = -b+1 by omega]
  exact h.failed (by omega) (by omega) hm hd

theorem det_mono (hk : 1550 ≤ K k) (hρ : 0 ≤ ρ) (ht : ρ ≤ x) :
    Short.detLog k ρ ≤ Short.detLog k x := by
  have hm : 1 ≤ M k := by rw [M_eq]; linarith only [hk]
  have hp := zero_lt_one.trans_le hm
  have h₁ := one_le_rpow hm hρ
  have h₂ := rpow_le_rpow_of_exponent_le hm ht
  have hu := one_le_mul_of_one_le_of_one_le h₁ (h₁.trans h₂)
  unfold Short.detLog
  apply div_le_div_of_nonneg_right _ ((by norm_num : (0:ℝ) ≤ 7).trans (log_M_gt hk).le)
  apply log_le_log (by positivity)
  rw [rpow_neg hp.le,rpow_neg hp.le]
  have hv : (M k)^ρ * (M k)^x * ((M k)^(-ρ) - (M k)^(-x)) = (M k)^x - (M k)^ρ := by
    rw [rpow_neg hp.le,rpow_neg hp.le]; field_simp
  rw [rpow_neg hp.le,rpow_neg hp.le] at hv
  linarith only [hv,le_mul_of_one_le_left
    (sub_nonneg.mpr (inv_anti₀ (zero_lt_one.trans_le h₁) h₂)) hu]

theorem det_cut (hk : 1550 ≤ K k) (hx : 0.756 ≤ x) (hρ : 0 ≤ ρ) (hd : ρ ≤ 0.778*x) :
    Short.detLog k ρ ≤ 0.7782*x := by
  apply (det_mono hk hρ hd).trans
  have hw : 1554 ≤ M k := by rw [M_eq]; linarith only [hk]
  have hs := Long.det_surplus (n := 1) hk (u := 0.778*x) (by push_cast; linarith only [hx])
  rw [pow_one] at hs
  have he : 1 / (M k * log (M k)) ≤ 1 / (1554 * 7) :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (mul_le_mul hw (log_M_gt hk).le (by norm_num) (by linarith only [hw]))
  linarith only [hs,he,hd,hx]

theorem det_cut_loose {i : ℕ} (hk : 1550 ≤ K k) (hx : 0.756 ≤ x) (hρ : 0 ≤ ρ) (hd : ρ ≤ Glide.startRate i*x) :
    Short.detLog k ρ ≤ (Glide.startRate i+0.0002)*x := by
  apply (det_mono hk hρ hd).trans
  have hw : 1554 ≤ M k := by rw [M_eq]; linarith only [hk]
  have hs := Long.det_surplus (n := 1) hk (u := Glide.startRate i*x) (by
    push_cast; linarith only [mul_le_mul_of_nonneg_right (Glide.startRate_bounds i).1
      (by linarith only [hx] : 0 ≤ x),hx])
  rw [pow_one] at hs
  have he : 1 / (M k * log (M k)) ≤ 1 / (1554 * 7) :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (mul_le_mul hw (log_M_gt hk).le (by norm_num) (by linarith only [hw]))
  linarith only [hs,he,hd,hx]

def purse (k : ℝ) (U : Torus) (i : ℤ) :=
  rowWeight 6 k U i - plain k U i + Bridge.debit k U i

theorem ae_purse (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    ∀ᵐ U ∂OAI.StandardMapEntropy.area, Purse (productDistance k U)
      (rowWeight 6 k U) (peaks k U) (extras k U) (purse k U) := by
  filter_upwards [Trail.cut_bound hk hu] with U hc
  have hd := (process hk).path U
  have hw := rows_bound hk U
  have hn : ∀ i, 0 ≤ Bridge.debit k U i := fun _ => Bond.physical_nn hk
  refine ⟨hw,fun i => add_nonneg (sub_nonneg.mpr
    ((High.log_le_step (kick_pos hk).le U i).trans (hw.step i))) (hn i),peaks_nn _ _,
    fun i => add_nonneg (Trail.cut_nn _ _) (hn i),?_,fun h => forced hk h hw,?_⟩
  · intro a b hab
    simp only [ite_true]
    unfold purse extras clipped
    rw [seg_add,seg_sub,seg_add]
    have hh : (a:ℝ) ≤ b := by exact_mod_cast hab
    linarith only [hh,hc a b hab]
  intro a b hab hn ht h
  have hh : (a:ℝ)+1 ≤ b := by exact_mod_cast (by omega : a+1 ≤ b)
  have hl : 0.756 ≤ seg (rowWeight 6 k U) a b := by linarith only [hw.lower hab.le,hh]
  have hm := (Bridge.clear hk hab (by omega) ht).trans (det_cut hk hl (hd.nonneg a b) h.le)
  unfold purse
  simp only [sub_zero,ite_self,seg_add,seg_sub,missingRate,ite_true]
  linarith only [hm]

end StandardMapModerateThreshold.Balance
