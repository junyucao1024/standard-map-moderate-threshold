module

public import StandardMapModerateThreshold.Slow.Mismatch
public import StandardMapModerateThreshold.Oscillation.Previous
public import StandardMapModerateThreshold.Oscillation.Average

/-!
# Exceptional arcs in the slow case
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Slow

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x s t a r B : ℝ} {h : ℕ} {u v : Arm k B}

def removed (u v : Arm k B) :=
  narrow u 0.001 ∪ narrow v (0.18/span v) ∪ exceptional v 155

theorem removed_meas (u v : Arm k B) : MeasurableSet (removed u v) :=
  ((narrow_meas _ _).union (narrow_meas _ _)).union (exceptional_meas _ _)

theorem safe_outside (hr : Range v) (ht : t ∉ removed u v) : Safe u v t := by
  have hf : 0.001 ≤ |u.wave t| := le_of_not_ge fun h => ht (Or.inl (Or.inl h))
  have hs : 0.18/span v ≤ |v.wave t| := le_of_not_ge fun h => ht (Or.inl (Or.inr h))
  refine ⟨hf,hs,le_of_not_ge fun h => ht (Or.inr ⟨?_,h⟩)⟩
  have hk : 0 < K k := by linarith only [v.hi]
  have hp : 102 ≤ K k * |v.wave t| := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hs hk.le)
    rw [← mul_div_assoc,le_div_iff₀ (span_pos v)]
    linarith only [hr.kick,hk]
  have he : potential k (v.phase t) = 2 + K k * v.wave t := rfl
  rw [he]
  have hl := abs_sub_abs_le_abs_sub (K k*v.wave t) (2+K k*v.wave t)
  rw [abs_sub_comm,add_sub_cancel_right,abs_of_pos (by norm_num : 0 < (2:ℝ)),
    abs_mul,abs_of_pos hk] at hl
  linarith only [hp,hl]

theorem slow_upper (hs : Range v) (hx : Centered k x) :
    v.phase (x+turns k/2)-v.phase (x-turns k/2) ≤ 1.022*span v := by
  apply (avg_rate v hx).2.trans
  exact mul_le_mul_of_nonneg_right (by linarith only [hs.slow]) (span_pos v).le

theorem slow_cut (hs : Range v) (hx : Centered k x) :
    len (narrow v (0.18/span v)) (x-turns k/2) (x+turns k/2) ≤ 0.19 * turns k / span v := by
  obtain ⟨ha,hb⟩ := patch_endpoints v.hi x
  have hm := turns_pos v.hi
  have hst : x-turns k/2 ≤ x+turns k/2 := by linarith only [hm]
  have h := arm_curve v hx ha hb hst
  have hp := span_pos v
  have hg := span_ge v
  have he := narrow_cost h (a := 0.955*v.ρ)
    (fun _ hz => (le_div_iff₀ v.posρ).mp
      (hs.rates (hx.bound (between ha hb (Ioo_subset_Icc_self hz)))).1)
    (r := 0.18/span v) (by positivity) (div_le_self (by norm_num) hg)
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<0.955) v.posρ)
  apply he.trans
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right hp]
  have hu := slow_upper hs hx
  unfold span at hg hu
  linarith only [hg,hu]

theorem slow_next (hs : Range v) (hx : Centered k x) :
    len (exceptional v 155) (x-turns k/2) (x+turns k/2) ≤ 0.012 * turns k := by
  obtain ⟨ha,hb⟩ := patch_endpoints v.hi x
  have hm := turns_pos v.hi
  have hst : x-turns k/2 ≤ x+turns k/2 := by linarith only [hm]
  have h := arm_curve v hx ha hb hst
  have ht := Ioo_subset_Icc_self.trans (between ha hb)
  have he := exceptional_cost h hx ht (by norm_num) (by norm_num : (155:ℝ) ≤ 400)
    (a := 0.955*v.ρ) (fun _ hz => (le_div_iff₀ v.posρ).mp (hs.rates (hx.bound (ht hz))).1)
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<0.955) v.posρ)
  apply he.trans
  have hu := slow_upper hs hx
  have hg := span_ge v
  unfold span at hg hu
  linarith only [hg,hu]

theorem fast_cut (hu : u.ρ = 1) (hx : Centered k x) :
    len (narrow u 0.001) (x-turns k/2) (x+turns k/2) ≤ 0.0015 * turns k := by
  obtain ⟨ha,hb⟩ := patch_endpoints u.hi x
  have hm := turns_pos u.hi
  have hst : x-turns k/2 ≤ x+turns k/2 := by linarith only [hm]
  have h := arm_curve u hx ha hb hst
  have hr := Ioo_subset_Icc_self.trans (between ha hb)
  have he := narrow_cost h (a := 0.65*u.ρ)
    (fun _ hz => (u.speed_range (hx.bound (hr hz))).1)
    (by norm_num) (by norm_num : (0.001:ℝ) ≤ 0.18)
  have hl := (avg_rate u hx).2
  rw [hu] at he hl
  linarith only [he,hl,turns_min u.hi]

theorem cap (hr : Range v) {P : Polynomial ℝ} (hp : P.natDegree ≤ 17+degree v) :
    (P.natDegree:ℝ) ≤ 5.1*span v + 30 + 0.02 * turns k ∧ (P.natDegree:ℝ) ≤ turns k := by
  have h : (P.natDegree:ℝ) ≤ 17+(degree v:ℝ) := by exact_mod_cast hp
  constructor <;> linarith only [h,degree_cap v,hr.short,turns_min v.hi]

theorem collar_price (hr : Range v) {P : Polynomial ℝ} (hp : P.natDegree ≤ 17+degree v) (s t : ℝ) :
    len (collar (zeros P) (margin k)) s t ≤ 0.000001 * turns k := by
  apply (collar_size _ (margin_pos v.hi).le _ _).trans
  have hh := (Nat.cast_le.mpr (zeros_card P)).trans (cap hr hp).2
  rw [mul_comm]
  exact mul_le_mul (by linarith only [margin_le v.hi]) hh (Nat.cast_nonneg _) (by norm_num)

theorem total_price (hu : u.ρ = 1) (hr : Range v) (hx : Centered k x)
    {P : Polynomial ℝ} (hp : P.natDegree ≤ 17+degree v) (a : ℝ) :
    let s := x-turns k/2
    let t := x+turns k/2
    len (free u v a x ∪ removed u v ∪ collar (zeros P) (margin k)) s t ≤
      len (free u v a x) s t + 0.014*turns k + 0.19*turns k/span v := by
  intro s t
  apply (len_union _ _ _ _).trans
  apply (add_le_add (len_union _ _ _ _) (collar_price hr hp s t)).trans
  have he := (len_union (narrow u 0.001 ∪ narrow v (0.18/span v)) (exceptional v 155) s t).trans
    (add_le_add ((len_union _ _ _ _).trans (add_le_add (fast_cut hu hx) (slow_cut hr hx)))
      (slow_next hr hx))
  unfold removed
  linarith only [he,turns_pos v.hi]

end StandardMapModerateThreshold.Slow

/-!
## The one-window exclusion when the speed ratio is at most one eighth
-/

namespace StandardMapModerateThreshold.Slow

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x s t a B : ℝ} {h : ℕ} {u v : Arm k B}

theorem reciprocal_price (hr : Range v) :
    0.19 * turns k/span v ≤ 0.19*(turns k - 8*span v + 8) := by
  rw [div_le_iff₀ (span_pos v)]
  linarith only [mul_nonneg (sub_nonneg.mpr (span_ge v))
    (show 0 ≤ turns k - 8*span v by linarith only [hr.short])]

private theorem count_price {J H D N G W : ℝ} (he : 1 ≤ J) (hH : 100 ≤ H)
    (hD : D ≤ 0.19*(H-8*J+8)) (hN : N ≤ 5.1*J + 30 + 0.02*H)
    (hG : G ≤ W + 0.014*H + D)
    (h : 0.828*H/2 ≤ 1.25*G + 0.25*(N+2*(1.022*J)+2) ∨
      0.91*H/2 ≤ 1.35*G + 0.25*(N+2*(1.022*J)+2)) : 0.0321*H ≤ W := by
  rcases h with h|h <;> linarith only [h,he,hH,hD,hN,hG]

theorem exclusion (hu : u.ρ = 1) (hr : Range v) (a : ℝ) (hx : Centered k x) : Gap u v a x := by
  obtain ⟨P,hP,hp⟩ := Slow.detector u a hr hx
  let s := x-turns k/2
  let t := x+turns k/2
  obtain ⟨ha,hb⟩ := patch_endpoints v.hi x
  have hst : s ≤ t := by unfold s t; linarith only [turns_pos v.hi]
  have hi : Ioo s t ⊆ patch k x := Ioo_subset_Icc_self.trans (between ha hb)
  have H := arm_curve u hx ha hb hst
  have G := arm_curve v hx ha hb hst
  apply gap_of_len u v a x hi
  apply count_price (span_ge v) (turns_min v.hi) (reciprocal_price hr)
    (cap hr hP).1 (total_price hu hr hx hP a)
  have hl := slow_upper hr hx
  rcases fast_average u hx hu with h₁|h₁
  · have he := hp.bound hi H G h₁.1 (removed_meas _ _) (fun _ _ => safe_outside hr)
    left
    linarith only [he,h₁.2,hl]
  have he := hp.bound hi H G h₁.1 (removed_meas _ _) (fun _ _ => safe_outside hr)
  right
  linarith only [he,h₁.2,hl]

end StandardMapModerateThreshold.Slow
