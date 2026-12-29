module

public import StandardMapModerateThreshold.Slow.Approximation
public import StandardMapModerateThreshold.Oscillation.Variation

/-!
# Sign and separation bounds at the slower phase
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Slow

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z s t a r B g d : ℝ} {h : ℕ} {u v : Arm k B}

theorem same_sign (h : |x-y| < |y|) : 0 < x*y := by
  have he := abs_lt.mp h
  rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hy] at he
    exact mul_pos (by linarith only [he.1]) (by linarith only [he.1,he.2])
  rw [abs_of_nonpos hy] at he
  exact mul_pos_of_neg_of_neg (by linarith only [he.2]) (by linarith only [he.1,he.2])

theorem trans_sign (h : 0 < x*y) (g : 0 < y*z) : 0 < x*z := by
  rcases mul_pos_iff.mp h with h|h <;> rcases mul_pos_iff.mp g with g|g
  · exact mul_pos h.1 g.2
  · exact (lt_asymm h.2 g.1).elim
  · exact (lt_asymm h.2 g.1).elim
  exact mul_pos_of_neg_of_neg h.1 g.2

structure Safe (u v : Arm k B) (t : ℝ) : Prop where
  fast : 0.001 ≤ |u.wave t|
  slow : 0.18/span v ≤ |v.wave t|
  next : 155 ≤ |v.future t|

variable (hs : Range v)
include hs

theorem Range.rates (ht : |t| ≤ 1.001*turns k) :
    v.rate t/v.ρ ∈ Icc 0.955 1.045 := by
  have hv := abs_le.mp (v.real_coarse ht)
  have hp := mul_le_mul_of_nonneg_left hs.slow v.posρ.le
  rw [mem_Icc,le_div_iff₀ v.posρ,div_le_iff₀ v.posρ]
  constructor <;> linarith only [hv.1,hv.2,hp,v.posρ]

theorem Range.tight (hx : Centered k x) (ht : t ∈ patch k x)
    (hy : y ∈ patch k x) (h : |t-y| ≤ margin k)
    (hg : 155 ≤ |v.future t|) (hc : v.Contribution y d) : |d| ≤ 0.0083 := by
  have he := future_diff v hx hy ht h
  have hf := abs_sub_abs_le_abs_sub (v.future t) (v.future y)
  exact (hc.tight 138 (by norm_num) (by linarith only [he,hf,hg,hs.slow])).trans (by norm_num)

theorem Range.wave (hx : Centered k x) (ht : t ∈ patch k x)
    (hy : y ∈ patch k x) (h : |t-y| ≤ margin k) :
    |v.wave t-v.wave y| ≤ 0.0001/span v := by
  rw [le_div_iff₀ (span_pos v)]
  apply (mul_le_mul_of_nonneg_right (wave_diff v hx hy ht h) (span_pos v).le).trans
  have hm := mul_le_mul_of_nonneg_left hs.slow (margin_pos v.hi).le
  have hh := mul_le_mul_of_nonneg_left hs.kick (margin_pos v.hi).le
  have ht' := mul_le_mul_of_nonneg_right hm (span_pos v).le
  linarith only [ht',hh,margin_scale v.hi]

def factor (v : Arm k B) (y d : ℝ) :=
  (v.rate y/v.ρ)^2 * (v.wave y + 2/K k + d/K k)

theorem factor_near (hy : |y| ≤ 1.001*turns k) (hd : |d| ≤ 0.0083)
    (he : |g - model v y| ≤ 0.001 / M k) :
    |g - factor v y d| ≤ 0.0102/K k := by
  have hk : 0 < K k := by linarith only [v.hi]
  have h₁ := hs.rates hy
  have hm : 0.001/M k ≤ 0.001/K k := div_le_div_of_nonneg_left (by norm_num) hk
    (by rw [M_eq]; linarith only)
  have h₂ : |factor v y d - model v y| ≤ 1.045^2 * (0.0083/K k) := by
    rw [factor,model,← mul_sub,add_sub_cancel_left,abs_mul,abs_div,abs_of_pos hk,
      abs_of_nonneg (sq_nonneg _)]
    gcongr
    · linarith only [h₁.1]
    exact h₁.2
  apply (abs_sub_le _ (model v y) _).trans
  rw [abs_sub_comm (model v y)]
  apply (add_le_add (he.trans hm) h₂).trans
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) hk.le

theorem factor_sign (hx : Centered k x) (ht : t ∈ patch k x) (hy : y ∈ patch k x)
    (h : |t-y| ≤ margin k) (hg : 0.18/span v ≤ |v.wave t|) (hd : |d| ≤ 0.0083)
    (he : |g - model v y| ≤ 0.001 / M k) :
    0.16/span v ≤ |factor v y d| ∧ 0.16/span v ≤ |g| ∧ 0 < g*v.wave t := by
  have hp := span_pos v
  have hk : 0 < K k := by linarith only [v.hi]
  have hv := hs.wave hx ht hy h
  have h₁ : |v.wave y + 2/K k + d/K k - v.wave t| ≤ 0.003/span v := by
    rw [show v.wave y + 2/K k + d/K k - v.wave t =
      v.wave y - v.wave t + (2+d)/K k by rw [add_div]; ring]
    apply (abs_add_le _ _).trans
    rw [abs_sub_comm,abs_div,abs_of_pos hk]
    have ha : |2+d| ≤ 2.0083 :=
      (abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith only [hd])
    apply (add_le_add hv (div_le_div_of_nonneg_right ha hk.le)).trans
    rw [← le_sub_iff_add_le',← sub_div,div_le_div_iff₀ hk hp]
    linarith only [hs.kick,hk]
  have h₂ : 0.177/span v ≤ |v.wave y + 2/K k + d/K k| := by
    have hh := abs_sub_abs_le_abs_sub (v.wave t) (v.wave y + 2/K k + d/K k)
    rw [abs_sub_comm] at h₁
    rw [show (0.177:ℝ)=0.18-0.003 by norm_num,sub_div]
    linarith only [h₁,hh,hg]
  have h₃ : 0.161/span v ≤ |factor v y d| := by
    rw [factor,abs_mul,abs_of_nonneg (sq_nonneg _)]
    apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by norm_num) (hs.rates (hx.bound hy)).1 2)
      h₂ (by positivity) (sq_nonneg _))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) hp.le
  have h₄ := (factor_near hs (hx.bound hy) hd he).trans
    (show 0.0102/K k ≤ 0.001/span v from (div_le_div_iff₀ hk hp).mpr
      (by linarith only [hs.kick,hk]))
  have h₅ : 0.16/span v ≤ |factor v y d| :=
    (div_le_div_of_nonneg_right (by norm_num) hp.le).trans h₃
  refine ⟨h₅,?_,?_⟩
  · rw [show (0.16:ℝ)=0.161-0.001 by norm_num,sub_div]
    rw [abs_sub_comm] at h₄
    linarith only [h₃,h₄,abs_sub_abs_le_abs_sub (factor v y d) g]
  apply trans_sign (same_sign (h₄.trans_lt ((div_lt_div_of_pos_right (by norm_num) hp).trans_le h₅)))
  rw [factor,mul_assoc]
  exact mul_pos (pow_pos (div_pos (v.rate_pos (hx.bound hy)) v.posρ) _)
    (same_sign (h₁.trans_lt ((div_lt_div_of_pos_right (by norm_num) hp).trans_le hg)))

omit hs in
theorem term_factor (v : Arm k B) (s d : ℝ) :
    v.term s d = v.ρ^2 * factor v s d := by
  rw [Arm.term,factor,div_pow,← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ v.posρ.ne')]

omit hs in
private theorem reciprocals {f g : ℝ} (hr : 0 < r) (hK : 0 < a)
    (hf : 0.16/r ≤ |f|) (hg : 0.16/r ≤ |g|) (he : |g-f| ≤ 0.0102/a) :
    |1/f-1/g| ≤ (0.0102/a) / (0.16/r)^2 := by
  have hp : 0 < 0.16/r := by positivity
  have hf' := abs_pos.mp (hp.trans_le hf)
  have hg' := abs_pos.mp (hp.trans_le hg)
  rw [div_sub_div _ _ hf' hg',one_mul,mul_one,abs_div,abs_mul,sq]
  exact div_le_div₀ (by positivity) he (by positivity)
    (mul_le_mul hf hg hp.le (abs_nonneg _))

theorem slow_error (hx : Centered k x) (ht : t ∈ patch k x) (hy : y ∈ patch k x)
    (h : |t-y| ≤ margin k) (hg : 0.18/span v ≤ |v.wave t|) (hd : |d| ≤ 0.0083)
    (he : |g - model v y| ≤ 0.001 / M k) :
    |1/v.term y d - (1/v.ρ^2)/g| ≤ 0.41 ∧ 0 < g*v.wave t := by
  obtain ⟨hh,hg',hp⟩ := factor_sign hs hx ht hy h hg hd he
  have hr := v.posρ
  have hK : 0 < K k := by linarith only [v.hi]
  have hq := reciprocals (span_pos v) hK hh hg' (factor_near hs (hx.bound hy) hd he)
  refine ⟨?_,hp⟩
  rw [term_factor,← div_div,div_right_comm,div_right_comm (1:ℝ) (v.ρ^2) g,
    ← sub_div,abs_div,abs_of_pos (by positivity : 0 < v.ρ^2),div_le_iff₀ (by positivity)]
  apply hq.trans
  have ht' := turns_pos v.hi
  unfold span
  field_simp
  rw [turns_sq v.hi]
  linarith only [kick_scale v.hi,hK]

end StandardMapModerateThreshold.Slow

/-!
## A polynomial whose sign detects matches away from the exceptional arcs
-/

namespace StandardMapModerateThreshold.Slow

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z t a B p q d : ℝ} {h : ℕ} {u v : Arm k B}

open Polynomial

theorem fast_error (hx : Centered k x) (ht : t ∈ patch k x) (hy : y ∈ patch k x)
    (h : |t-y| ≤ margin k) (hf : 0.001 ≤ |u.wave t|) (hd : u.Contribution y d) :
    0.54 ≤ |1/u.term y d| ∧ 0 < (1/u.term y d) * u.wave t := by
  have hk : 0 < K k := by linarith only [u.hi]
  have hs := wave_fine u hx hy ht h
  have he : |(2+d)/K k| ≤ 0.000401 := by
    rw [abs_div,abs_of_pos hk,div_le_iff₀ hk]
    apply (abs_add_le _ _).trans
    rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [u.hi,hd.coarse]
  have hu : |u.wave y + 2/K k + d/K k - u.wave t| ≤ 0.000403 := by
    rw [show u.wave y + 2/K k + d/K k - u.wave t = u.wave y-u.wave t+(2+d)/K k by
      rw [add_div]; ring]
    apply (abs_add_le _ _).trans
    rw [abs_sub_comm]
    linarith only [he,hs]
  have hv := u.rate_pos (hx.bound hy)
  have hq : 0 < u.term y d * u.wave t := by
    rw [Arm.term,mul_assoc]
    exact mul_pos (pow_pos hv _) (same_sign (hu.trans_lt (by linarith only [hf])))
  refine ⟨?_,?_⟩
  · have hb : |u.wave y + 2/K k + d/K k| ≤ 1.001 := by
      rw [add_assoc,← add_div]
      apply (abs_add_le _ _).trans
      have ht : |u.wave y| ≤ 1 := abs_cos_le_one _
      linarith only [ht,he]
    have hm : |u.term y d| ≤ 1.35^2 * 1.001 := by
      rw [Arm.term,abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (pow_le_pow_left₀ hv.le
        ((u.speed_range (hx.bound hy)).2.trans (by linarith only [u.maxρ])) _) hb (abs_nonneg _) (by norm_num)
    rw [abs_div,abs_one,le_div_iff₀ (abs_pos.mpr hd.nz)]
    linarith only [hm]
  rw [one_div]
  rcases mul_pos_iff.mp hq with hq|hq
  · exact mul_pos (inv_pos.mpr hq.1) hq.2
  exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr hq.1) hq.2

private theorem subtraction {x y z e : ℝ} (hx : 0.54 ≤ |x|) (hy : |y-z| ≤ 0.41)
    (he : |e - (x + y)| ≤ 0.001) : 0 < (e-z)*x := by
  apply same_sign
  rw [show e-z-x = (e-(x+y))+(y-z) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith only [he,hy,hx])

theorem sign_model (hs : Range v) (hx : Centered k x)
    (ht : t ∈ patch k x) (hy : y ∈ patch k x) (h : |t-y| ≤ margin k)
    (hh : u.Hit v a y) (hg : Safe u v t)
    (he : |p-u.residual v a y| ≤ 0.006246/M k)
    (hq : |q-model v y| ≤ 0.001/M k) :
    0 < (p*q-1/v.ρ^2) * (u.wave t * v.wave t) := by
  obtain ⟨d,e,hd,hf,hr⟩ := hh
  obtain ⟨h₁,h₂⟩ := fast_error hx ht hy h hg.fast hd
  have hd' := hs.tight hx ht hy h hg.next hf
  obtain ⟨h₃,h₄⟩ := slow_error hs hx ht hy h hg.slow hd' hq
  rw [hr] at he
  have hm : 0.006246/M k ≤ 0.001 := (div_le_iff₀ (sizeP u.hi)).mpr
    (by linarith only [size_min u.hi])
  have hj := trans_sign (subtraction h₁ h₃ (he.trans hm)) h₂
  have hn := left_ne_zero_of_mul (ne_of_gt h₄)
  rw [← div_mul_cancel₀ (1/v.ρ^2) hn,← sub_mul,mul_mul_mul_comm]
  exact mul_pos hj h₄

def Detect (u v : Arm k B) (a x : ℝ) (P : ℝ[X]) :=
  ∀ t ∈ patch k x, Safe u v t → t ∉ free u v a x →
    ∃ y ∈ patch k x, |t-y| ≤ margin k ∧ 0 < P.eval y * (u.wave t * v.wave t)

theorem detector (u : Arm k B) (a : ℝ) (hs : Range v) (hx : Centered k x) :
    ∃ P : ℝ[X], P.natDegree ≤ 17+degree v ∧ Detect u v a x P := by
  obtain ⟨P,hP,hp⟩ := u.residual_approx v a hx
  obtain ⟨Q,hQ,hq⟩ := model_approx hs hx
  refine ⟨P*Q-Polynomial.C (1/v.ρ^2),(natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (Nat.add_le_add hP hQ)) (by rw [natDegree_C]; omega)),?_⟩
  intro t ht hg hn
  obtain ⟨y,hy,hh,hd⟩ := near_hit hn
  refine ⟨y,hy,hd,?_⟩
  rw [eval_sub,eval_mul,eval_C]
  exact sign_model hs hx ht hy hd hh hg (hp y hy) (hq y hy)

end StandardMapModerateThreshold.Slow
