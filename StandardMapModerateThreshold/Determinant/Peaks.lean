module

public import StandardMapModerateThreshold.Determinant.Residual
public import StandardMapModerateThreshold.Fields.Cost

/-!
# Boundary propagation in both directions
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Det

open Matrix
open scoped ComplexConjugate
open Real OAI.StandardMapEntropy

variable {k δ : ℝ} {z : Torus} {n : ℕ} {i : Fin n} {X : ℤ → ℂ}

structure Chain (k : ℝ) (z : Torus) (n : ℕ) (i : Fin n) (δ : ℝ) (X : ℤ → ℂ) : Prop where
  pos : 0 < δ
  cap : ∀ j, ‖X j‖ ≤ 1
  center : X i.val = 1
  row : ∀ j : ℤ, 0 ≤ j → j < n → ‖(v k z j : ℂ)*X j-X (j-1)-X (j+1)‖ ≤ δ
  edge : ∀ j : ℤ, (j = -1 ∨ j = 0 ∨ j = n-1 ∨ j = n) → ‖X j‖^2 ≤ 762*δ

abbrev block (k : ℝ) (z : Torus) (n : ℕ) := segment (torusSegmentCoefficient k z 0) n

theorem Pivot.chain {u : Fin n → ℂ} (h : Pivot (block k z n) i δ u) (hn : n ≤ 580000) :
    Chain k z n i δ (extend u) := by
  refine ⟨h.pos,h.extended_cap,(extend_fin u i).trans h.normalized,?_,?_⟩
  · intro j h₁ h₂
    obtain ⟨l,rfl⟩ := index h₁ h₂
    have he := h.row l
    rwa [equation,coefficient_eq,zero_add] at he
  have he : √(n:ℝ) ≤ 762 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, (show (n:ℝ) ≤ 580000 by exact_mod_cast hn).trans (by norm_num)⟩
  have hb := h.boundary.trans (mul_le_mul_of_nonneg_right he h.pos.le)
  have hl : ‖pad u 0‖^2 ≤ 762*δ := (le_add_of_nonneg_right (sq_nonneg _)).trans hb
  have hr : ‖pad u (n-1)‖^2 ≤ 762*δ := (le_add_of_nonneg_left (sq_nonneg _)).trans hb
  have hi := i.isLt
  rintro j (rfl|rfl|rfl|rfl)
  · simpa [extend] using hl
  · rwa [extend,ite_eq_right (by decide),ite_eq_right (by omega)]
  · rwa [extend,ite_eq_right (by omega),ite_eq_right (by omega)]
  · simpa [extend,show (n:ℤ) ≠ -1 by omega] using hr

theorem Chain.diagonal (h : Chain k z n i δ X) : |v k z i.val| ≤ 2+δ := by
  have he := h.row i.val (by omega) (by omega)
  rw [h.center,mul_one] at he
  have ht := norm_sub_norm_le (v k z i.val : ℂ) (X (i.val-1))
  rw [Complex.norm_real,Real.norm_eq_abs] at ht
  have hu := norm_sub_norm_le ((v k z i.val:ℂ)-X (i.val-1)) (X (i.val+1))
  linarith only [he,ht,hu,h.cap (i.val-1),h.cap (i.val+1)]

theorem Chain.step (h : Chain k z n i δ X) (hk : 1550 ≤ K k) {j : ℤ} (hl : 0 ≤ j) (hr : j < n)
    {d : ℤ} (hd : d = 1 ∨ d = -1) {B : ℝ} (hb : ‖X j‖ ≤ B) (ha : ‖X (j-d)‖ ≤ B) :
    ‖X (j+d)‖ ≤ M k*B + δ := by
  have he : ‖(v k z j:ℂ)*X j-X (j-d)-X (j+d)‖ ≤ δ := by
    rcases hd with rfl|rfl
    · exact h.row j hl hr
    rw [sub_neg_eq_add,← sub_eq_add_neg,sub_right_comm]
    exact h.row j hl hr
  have hl' := norm_sub_norm_le (X (j+d)) ((v k z j:ℂ)*X j-X (j-d))
  rw [norm_sub_rev (X (j+d))] at hl'
  have hr' := norm_sub_le ((v k z j:ℂ)*X j) (X (j-d))
  have hv := v_le (kick_pos hk).le z j
  have ht : ‖(v k z j:ℂ)*X j‖ ≤ (K k+2)*B := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hv hb (norm_nonneg _) (by linarith)
  have hn : 0 ≤ B := (norm_nonneg _).trans hb
  rw [M_eq]
  linarith only [ht,he,ha,hn,hl',hr']

theorem edge_plus {r : ℝ} (h : r^2 ≤ 762*δ) (hd : δ ≤ 1) :
    r+δ/1000 ≤ √(765*δ) := by
  have hn : 0 ≤ δ := by linarith only [h,sq_nonneg r]
  have hu : r ≤ 28 := le_of_sq_le_sq (by linarith only [h,hd]) (by norm_num)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  linarith only [h,mul_le_mul_of_nonneg_right hu hn,mul_le_mul_of_nonneg_right hd hn,hn]

theorem Chain.propagate (h : Chain k z n i δ X) (hk : 1550 ≤ K k) (hd : δ ≤ 1)
    {a d : ℤ} (ha : a = 0 ∧ d = 1 ∨ a = n-1 ∧ d = -1) (r : ℕ) (hr : r < n) :
    max ‖X (a+d*r)‖ ‖X (a+d*r-d)‖ + δ/1000 ≤ M k^r * √(765*δ) := by
  induction r with
  | zero =>
    rw [pow_zero,one_mul,Nat.cast_zero,mul_zero,add_zero]
    apply edge_plus _ hd
    rcases le_total ‖X a‖ ‖X (a-d)‖ with hb|hb
    · rw [max_eq_right hb]
      exact h.edge _ (by omega)
    rw [max_eq_left hb]
    exact h.edge _ (by omega)
  | succ r ih =>
    let y := a+d*r
    let B := max ‖X y‖ ‖X (y-d)‖
    have hB : 0 ≤ B := le_max_of_le_left (norm_nonneg _)
    have hm : 1554 ≤ M k := by rw [M_eq]; linarith
    have hl : 0 ≤ y ∧ y < n := by
      unfold y
      rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp <;> omega
    have ht : ‖X (y+d)‖ ≤ M k*B+δ :=
      h.step hk hl.1 hl.2 (by omega) (le_max_left _ _) (le_max_right _ _)
    have hu : ‖X y‖ ≤ M k*B+δ := by
      have hh : ‖X y‖ ≤ B := le_max_left _ _
      linarith only [hh,mul_le_mul_of_nonneg_right hm hB,hB,h.pos]
    rw [Nat.cast_succ,mul_add,mul_one,← add_assoc,add_sub_cancel_right,pow_succ',
      mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : 0 ≤ M k))
    change max ‖X (y+d)‖ ‖X y‖ + δ/1000 ≤ M k*(B + δ/1000)
    linarith only [max_le ht hu,mul_le_mul_of_nonneg_right hm h.pos.le,h.pos]

def depth {n : ℕ} (i : Fin n) := min i.val (n-1-i.val)

theorem Chain.reach (h : Chain k z n i δ X) (hk : 1550 ≤ K k) (hd : δ ≤ 1) :
    1 ≤ M k^(2*depth i) * (765*δ) := by
  have he : ∃ a d : ℤ, (a = 0 ∧ d = 1 ∨ a = n-1 ∧ d = -1) ∧
      (a+d*(depth i):ℤ) = i.val := by
    rcases le_total i.val (n-1-i.val) with hl|hl
    · exact ⟨0,1,.inl ⟨rfl,rfl⟩,by simp [depth,min_eq_left hl]⟩
    exact ⟨n-1,-1,.inr ⟨rfl,rfl⟩,by simp [depth,min_eq_right hl]; omega⟩
  obtain ⟨a,d,ha,he⟩ := he
  have ht := h.propagate hk hd ha (depth i) (lt_of_le_of_lt (min_le_left _ _) i.isLt)
  rw [he,h.center,norm_one] at ht
  have hu : 1 ≤ M k^(depth i) * √(765*δ) :=
    (le_add_of_le_of_nonneg (le_max_left _ _) (div_nonneg h.pos.le (by norm_num))).trans ht
  have hr := pow_le_pow_left₀ (by norm_num) hu 2
  rw [one_pow,mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) h.pos.le),← pow_mul,
    Nat.mul_comm] at hr
  exact hr

theorem base_lower (hk : 1550 ≤ K k) : 1554 ≤ M k := by rw [M_eq]; linarith

theorem base_one (hk : 1550 ≤ K k) : 1 < M k := by linarith only [base_lower hk]

theorem small_delta (hk : 1550 ≤ K k) {r : ℕ} (hr : 1 ≤ r) (hd : δ < (M k^r)⁻¹) :
    δ < 0.01 := by
  have hm := base_one hk
  have hl := pow_le_pow_right₀ hm.le hr
  rw [pow_one] at hl
  rw [← one_div] at hd
  exact hd.trans_le ((one_div_le_one_div_of_le (by norm_num)
    ((base_lower hk).trans hl)).trans (by norm_num))

theorem Chain.deep (h : Chain k z n i δ X) (hk : 1550 ≤ K k) {r : ℕ}
    (hd : δ < (M k^(2*r+1))⁻¹) : r < depth i := by
  have hm := base_one hk
  have hd' := small_delta hk (by omega) hd
  have hp : 0 < M k := by linarith
  by_contra! ht
  have hl := pow_le_pow_right₀ hm.le (Nat.mul_le_mul_left 2 ht)
  have hu := (h.reach hk (by linarith)).trans
    (mul_le_mul_of_nonneg_right hl (mul_nonneg (by norm_num : (0:ℝ) ≤ 765) h.pos.le))
  rw [← one_div,lt_div_iff₀ (by positivity),pow_succ] at hd
  have hl' := mul_le_mul_of_nonneg_left (show (765:ℝ) ≤ M k by linarith only [base_lower hk])
    (mul_nonneg h.pos.le (pow_nonneg hp.le (2*r)))
  linarith only [hl',hu,hd]

theorem Chain.log_price (h : Chain k z n i δ X) (hk : 1550 ≤ K k)
    (hd : δ ≤ 0.01) :
    log |v k z i.val| / log (M k) ≤ log δ / log (M k) + Short.oddWeight n i.val := by
  have hp := base_one hk
  have hm : 0 < M k := by linarith
  have hV : |v k z i.val| ≤ 2.01 := by linarith only [h.diagonal,hd]
  have he : (2.01:ℝ) ≤ δ * M k^(2*depth i+1) := by
    have ht := mul_le_mul_of_nonneg_left (h.reach hk (by linarith)) (by norm_num : (0:ℝ) ≤ 2.01)
    have hu := mul_le_mul_of_nonneg_left (base_lower hk)
      (mul_nonneg h.pos.le (pow_nonneg hm.le (2*depth i)))
    rw [pow_succ]
    linarith only [ht,hu,mul_nonneg h.pos.le (pow_nonneg hm.le (2*depth i))]
  have hh : log |v k z i.val| ≤ log (δ*M k^(2*depth i+1)) := by
    apply le_trans _ (log_le_log (by norm_num) he)
    rcases (abs_nonneg (v k z i.val)).eq_or_lt with h'|h'
    · rw [← h',log_zero]; exact log_nonneg (by norm_num)
    exact log_le_log h' hV
  rw [log_mul h.pos.ne' (by positivity),log_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat] at hh
  apply (div_le_div_of_nonneg_right hh (log_pos hp).le).trans_eq
  rw [add_div,mul_div_cancel_right₀ _ (log_pos hp).ne']
  rfl

end StandardMapModerateThreshold.Det

/-!
## From a small pivot to a capped physical peak
-/

namespace StandardMapModerateThreshold.Det

open Matrix
open scoped ComplexConjugate
open Real OAI.StandardMapEntropy

variable {k δ : ℝ} {z : Torus} {n : ℕ} {i : Fin n} {X : ℤ → ℂ}

theorem Chain.real_error (h : Chain k z n i δ X) {j : ℤ} (hl : 0 ≤ j) (hr : j < n) :
    |v k z j*(X j).re-(X (j-1)).re-(X (j+1)).re| ≤ δ := by
  have he := (Complex.abs_re_le_norm _).trans (h.row j hl hr)
  simpa using he

def truncate (n : ℕ) (X : ℤ → ℂ) (j : ℤ) :=
  if 0 ≤ j ∧ j < n then (X j).re else 0

theorem edge_estimate {r : ℝ} (hk : 1550 ≤ K k) (hd : δ < (M k^11)⁻¹)
    (hr : r^2 ≤ 762*δ) : r ≤ 0.75*(M k^5)⁻¹ := by
  have hp := base_one hk
  have hm : 0 < M k := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  apply hr.trans
  apply (mul_le_mul_of_nonneg_left hd.le (by norm_num : (0:ℝ) ≤ 762)).trans
  rw [mul_pow,inv_pow,← pow_mul]
  norm_num
  field_simp
  linarith only [base_lower hk]

theorem delta_estimate (hk : 1550 ≤ K k) (hd : δ < (M k^11)⁻¹) :
    δ ≤ 0.125*(M k^5)⁻¹ := by
  have hp := base_one hk
  have hm : 0 < M k := by linarith
  apply hd.le.trans
  field_simp
  have h := pow_le_pow_right₀ hp.le (by decide : 1 ≤ 6)
  rw [pow_one] at h
  linarith only [h,base_lower hk]

theorem Chain.trunc_error (h : Chain k z n i δ X) (hk : 1550 ≤ K k) (hd : δ < (M k^11)⁻¹)
    (j : ℤ) : |v k z j*truncate n X j-truncate n X (j-1)-truncate n X (j+1)| ≤ (M k^5)⁻¹ := by
  have hp := base_one hk
  have hm : 0 < M k := by linarith
  have he (t : ℤ) (ht : t = -1 ∨ t = 0 ∨ t = n-1 ∨ t = n) :
      |(X t).re| ≤ 0.75*(M k^5)⁻¹ :=
    (Complex.abs_re_le_norm _).trans (edge_estimate hk hd (h.edge t ht))
  have hu := h.deep hk (r := 5) hd
  unfold depth at hu
  have hδ := delta_estimate hk hd
  have hn : 0 ≤ (M k^5)⁻¹ := by positivity
  by_cases hj : 0 ≤ j ∧ j < n
  · have hy := abs_le.mp (h.real_error hj.1 hj.2)
    rw [truncate,ite_eq_left hj,truncate,truncate,abs_le]
    by_cases h₁ : j = 0
    · rw [ite_eq_right (by omega),ite_eq_left (by omega)]
      constructor <;> linarith only [hy,hδ,hn,abs_le.mp (he (j-1) (by omega))]
    rw [ite_eq_left (by omega)]
    split
    · constructor <;> linarith only [hy,hδ,hn]
    constructor <;> linarith only [hy,hδ,hn,abs_le.mp (he (j+1) (by omega))]
  rw [truncate,ite_eq_right hj,mul_zero,truncate,truncate]
  split
  · rw [ite_eq_right (by omega),sub_zero,zero_sub,abs_neg]
    linarith only [he (j-1) (by omega),hn]
  rw [sub_zero,zero_sub,abs_neg]
  split
  · linarith only [he (j+1) (by omega),hn]
  rwa [abs_zero]

theorem center_range {j : ℤ} (ht : 5 < depth i) (hj : j.natAbs ≤ 5) :
    1 ≤ j+(i.val:ℤ) ∧ j+(i.val:ℤ)+1 < n := by
  unfold depth at ht
  omega

theorem Chain.center_error (h : Chain k z n i δ X) {j : ℤ} (hl : 1 ≤ j) (hr : j+1 < n) :
    |v k z j*truncate n X j-truncate n X (j-1)-truncate n X (j+1)| ≤ δ := by
  have ha : 0 ≤ j ∧ j < n := ⟨le_trans zero_le_one hl,lt_of_lt_of_le (lt_add_one j) hr.le⟩
  have hb : 0 ≤ j-1 ∧ j-1 < n := ⟨sub_nonneg.mpr hl,(sub_one_lt _).trans ha.2⟩
  have hc : 0 ≤ j+1 ∧ j+1 < n := ⟨add_nonneg ha.1 one_pos.le,hr⟩
  rw [truncate,ite_eq_left ha,truncate,ite_eq_left hb,truncate,ite_eq_left hc]
  exact h.real_error ha.1 ha.2

theorem Chain.twelve (h : Chain k z n i δ X) (hk : 1550 ≤ K k) (hd : δ < (M k^11)⁻¹) :
    torusIter k i.val z ∈ chi k := by
  have ht := h.deep hk (r := 5) hd
  refine ⟨fun j => truncate n X (j+i.val),?_,?_,?_⟩
  · dsimp only
    rw [zero_add,truncate,ite_eq_left (by omega),h.center,Complex.one_re]
  · intro j _ _
    dsimp only [truncate]
    split
    · exact (Complex.abs_re_le_norm _).trans (h.cap _)
    norm_num
  intro j _ _
  rw [residual,v_shift,show (j-1)+(i.val:ℤ) = j+i.val-1 by omega,
    show (j+1)+(i.val:ℤ) = j+i.val+1 by omega]
  dsimp only
  split
  · next hj =>
    obtain ⟨ha,hb⟩ := center_range ht hj
    exact (h.center_error ha hb).trans hd.le
  exact h.trunc_error hk hd _

end StandardMapModerateThreshold.Det
