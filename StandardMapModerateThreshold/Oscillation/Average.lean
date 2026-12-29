module

public import StandardMapModerateThreshold.Oscillation.Curve

/-!
# Mean velocity across a window by reflection at its midpoint
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Oscillation

open Expansion Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z s t a b B g : ℝ} {u : Arm k B}

theorem avg_point (u : Arm k B) (hx : Centered k x) (ht : t ∈ patch k x) :
    |u.rate t+u.rate (2*x-t)-2*u.ρ| ≤ 0.343 * u.ρ^2 := by
  have hr : 2*x-t ∈ patch k x := by
    change |2*x-t-x| ≤ _
    rw [show 2*x-t-x = -(t-x) by ring,abs_neg]
    exact ht
  have hh : |t|+|2*x-t| ≤ 1.002*turns k := by
    unfold Centered at hx
    change |t-x| ≤ _ at ht
    rcases abs_choice t with h₁|h₁ <;> rcases abs_choice (2*x-t) with h₂|h₂ <;>
      linarith only [h₁,h₂,(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hx).1,(abs_le.mp hx).2,
        turns_pos u.hi]
  have h₁ := u.real_rate (hx.bound ht)
  have h₂ := u.real_rate (hx.bound hr)
  have he : 34.2 * u.ρ ^ 2 / M k * (|t|+|2*x-t|) ≤ 0.343*u.ρ^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (sizeP u.hi)]
    linarith only [mul_le_mul_of_nonneg_left
      (show |t|+|2*x-t| ≤ 0.01002*M k by linarith only [hh,turns_factor u.hi]) (sq_nonneg u.ρ),
      mul_nonneg (sq_nonneg u.ρ) (sizeP u.hi).le]
  rw [show u.rate t+u.rate (2*x-t)-2*u.ρ =
    (u.rate t-u.ρ)+(u.rate (2*x-t)-u.ρ) by ring]
  apply (abs_add_le _ _).trans
  rw [mul_add] at he
  exact (add_le_add h₁ h₂).trans he

theorem avg_rate (u : Arm k B) (hx : Centered k x) :
    let a := x-turns k/2
    let b := x+turns k/2
    (1-0.172*u.ρ)*(u.ρ*turns k) ≤ u.phase b-u.phase a ∧
    u.phase b-u.phase a ≤ (1+0.172*u.ρ)*(u.ρ*turns k) := by
  intro a b
  have hm := turns_pos u.hi
  have hw : b-a = turns k := by unfold a b; ring
  have hab : a ≤ b := by linarith only [hw,hm]
  obtain ⟨ha,hb⟩ := patch_endpoints u.hi x
  let f := fun t => u.phase t - u.phase (2*x-t)
  let g := fun t => u.rate t + u.rate (2*x-t)
  have hc : Curve f g a b := by
    refine ⟨hab,?_,u.rate_cont.add (u.rate_cont.comp (continuous_const.sub continuous_id)) |>.continuousOn,?_⟩
    · intro z _
      have ht := (u.phase_deriv (2*x-z)).hasDerivAt.comp z ((hasDerivAt_id' z).const_sub (2*x))
      simpa only [f,g,mul_neg_one,sub_neg_eq_add,Function.comp_def] using!
        (u.phase_deriv z).hasDerivAt.sub ht
    intro z hz
    have hs := (abs_le.mp (avg_point u hx (between ha hb hz))).1
    have he := mul_le_mul_of_nonneg_right u.maxρ u.posρ.le
    unfold g; linarith only [hs,he,u.posρ]
  have hl := hc.lower (a := 2*u.ρ-0.343*u.ρ^2) fun z hz => by
    unfold g
    linarith only [(abs_le.mp (avg_point u hx (between ha hb (Ioo_subset_Icc_self hz)))).1]
  have hu := hc.upper (a := 2*u.ρ+0.343*u.ρ^2) fun z hz => by
    unfold g
    linarith only [(abs_le.mp (avg_point u hx (between ha hb (Ioo_subset_Icc_self hz)))).2]
  unfold f at hl hu
  rw [show 2*x-b=a by unfold a b; ring,show 2*x-a=b by unfold a b; ring,hw] at hl hu
  constructor <;> linarith only [hl,hu,mul_nonneg (sq_nonneg u.ρ) hm.le]

theorem rate_osc (u : Arm k B) (hx : Centered k x) (hs : s ∈ patch k x) (ht : t ∈ patch k x) :
    |u.rate t - u.rate s| ≤ 0.34 := by
  have h₁ := (u.rate_lip (hx.bound hs) (hx.bound ht)).trans
    (mul_le_mul_of_nonneg_left (patch_diff ht hs) (by have := sizeP u.hi; positivity))
  apply h₁.trans
  rw [div_mul_eq_mul_div, div_le_iff₀ (sizeP u.hi)]
  have hu := pow_le_pow_left₀ u.posρ.le u.maxρ 2
  linarith only [mul_le_mul_of_nonneg_right hu (turns_pos u.hi).le,turns_factor u.hi]

theorem fast_average (u : Arm k B) (hx : Centered k x) (hu : u.ρ = 1) :
    let s := x-turns k/2
    let t := x+turns k/2
    ((∀ z ∈ Ioo s t, u.rate z ≤ 1.25) ∧ 0.828*turns k ≤ u.phase t-u.phase s) ∨
    ((∀ z ∈ Ioo s t, u.rate z ≤ 1.35) ∧ 0.91*turns k ≤ u.phase t-u.phase s) := by
  intro s t
  have hm := turns_pos u.hi
  have hw : t-s = turns k := by unfold s t; ring
  have hst : s ≤ t := by linarith only [hw,hm]
  obtain ⟨ha,hb⟩ := patch_endpoints u.hi x
  have he : Ioo s t ⊆ patch k x := Ioo_subset_Icc_self.trans (between ha hb)
  by_cases hh : ∀ z ∈ Ioo s t, u.rate z ≤ 1.25
  · have h₁ := (avg_rate u hx).1
    rw [hu] at h₁
    exact Or.inl ⟨hh,by unfold s t; linarith only [h₁]⟩
  push Not at hh
  obtain ⟨z,hz,hl⟩ := hh
  refine Or.inr ⟨fun y hy => ?_,?_⟩
  · simpa [hu] using (u.speed_range (hx.bound (he hy))).2
  rw [← hw]
  apply (arm_curve u hx ha hb hst).lower
  intro y hy
  linarith only [hl,(abs_le.mp (rate_osc u hx (he hz) (he hy))).1]

end StandardMapModerateThreshold.Oscillation
