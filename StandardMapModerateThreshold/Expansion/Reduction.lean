module

public import StandardMapModerateThreshold.Expansion.Pull
public import StandardMapModerateThreshold.Decay.Integral
public import StandardMapModerateThreshold.Flow.Errors

/-!
# Reduction to oscillation of the two real phases
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z s t a b r : ℝ} {i j n h l : ℕ} {hk : 10000 ≤ K k}

theorem chosen_speed (H : Run hk x y i j) (hn : n ∈ good (base k) (history k x y j)) :
    rapid k x y (date j n) = pw (base k) (levelAt (history k x y j) (n+1)) := by
  have hv := (good_spec hn).1
  rw [rapid,scale0,date,levelAt,history,H.scale (show 12+(n+1) ≤ 1512 by omega),
    ← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]

theorem arm_range (hk : 10000 ≤ K k) (hd : |s-t| ≤ 0.5) :
    pw (base k) s ≤ pw (base k) (max s t) ∧
    pw (base k) (max s t) ≤ turns k * pw (base k) s := by
  refine ⟨(regime hk).mono (le_max_left _ _),?_⟩
  rw [← half_power hk,← pw_add]
  apply (regime hk).mono
  exact max_le (by linarith only) (by linarith only [(abs_le.mp hd).1])

theorem normalize {B : ℝ} (h : Exclusion k) (u v : Arm k B)
    (hb : u.V = B ∨ v.V = B) (a x : ℝ) (hx : Centered k x) : Gap u v a x := by
  rcases hb with h₁|h₂
  · exact h u v a x (by rw [Arm.ρ,h₁,div_self u.bp.ne']) hx
  exact (h v u a x (by rw [Arm.ρ,h₂,div_self v.bp.ne']) hx).swap

theorem Exclusion.local_test (hk : 10000 ≤ K k) (he : Exclusion k) : Match.Local hk := by
  intro x t a b y i j l n h hd hy hs h₁ h₂ hh
  obtain ⟨r₁,r₂⟩ := runs hd hy hs
  let X := levelAt (history k x y j) (n+1)
  let Y := levelAt (history k x (mirror k x y) l) (h+1)
  let C := max X Y
  let B := pw (base k) C
  have hr := arm_range hk hh
  have hl := arm_range (s := Y) (t := X) hk (by rw [abs_sub_comm]; exact hh)
  rw [max_comm] at hl
  have hu : rapid k x y (date j n) = pw (base k) X := chosen_speed r₁ h₁
  have hv : rapid k x (mirror k x y) (date l h) = pw (base k) Y := chosen_speed r₂ h₂
  let u : Arm k B := ⟨x,y,date j n,1,abs_one,r₁.entry h₁,hu.le.trans hr.1,
    hr.2.trans (mul_le_mul_of_nonneg_left hu.ge (turns_pos hk).le)⟩
  let v : Arm k B := ⟨x,mirror k x y,date l h,-1,by norm_num,r₂.entry h₂,hv.le.trans hl.1,
    hl.2.trans (mul_le_mul_of_nonneg_left hv.ge (turns_pos hk).le)⟩
  have hb : u.V = B ∨ v.V = B := by
    rcases le_total X Y with hx|hx
    · right
      exact hv.trans (congrArg (pw (base k)) (max_eq_right hx).symm)
    left
    exact hu.trans (congrArg (pw (base k)) (max_eq_left hx).symm)
  have hc : C ≤ label i + 1511.002 := (top_bounds r₁.trip r₂.trip h₁ h₂).2
  have hf := scale_fuzz hk hc
  have hp : B*(3*mesh (base k) i) ≤ fuzz k :=
    hf.trans (by rw [fuzz,← mul_one_div 12]; gcongr; norm_num)
  have hw : B*(Match.spacing (base k)*Match.length (base k) C + 3*mesh (base k) i) ≤
      fuzz k := by
    rw [mul_add,fuzz]
    unfold B
    rw [spacing_width hk]
    rw [← mul_one_div (12:ℝ)]
    linarith only [hf]
  have ht := transport (y := y) u v (success k x j l) (normalize he u v hb (potential k x))
    (length_norm hk C) hp (by linarith only [spacing_small (regime hk)]) hw
  have hm : Transport y (Match.length (base k) C) (3*mesh (base k) i)
      (Match.spacing (base k)) (success k x j l) := by
    apply ht
    intro z hz hz'
    obtain ⟨r,s,_,_,hr',ht₁,ht₂⟩ := hz.2.2
    have hB : B ≠ 0 := (pw_pos _ _).ne'
    apply u.hit v hz' _ _ hr'
    · have hq : u.realArg (B*(z-y)) = z := by
        change y + 1*(B*(z-y))/B = z
        rw [one_mul,mul_div_cancel_left₀ _ hB,add_sub_cancel]
      rw [Arm.tapeAt,hq]
      exact facing hk hz.1 ht₁ (good_spec h₁).1
    have hq : v.realArg (B*(z-y)) = mirror k x z := by
      change mirror k x y + -1*(B*(z-y))/B = mirror k x z
      rw [neg_one_mul,neg_div,mul_div_cancel_left₀ _ hB,mirror,mirror]
      ring
    rw [Arm.tapeAt,hq]
    exact facing hk hz.2.1 ht₂ (good_spec h₂).1
  intro s hs'
  obtain ⟨J,hJ,hj,h'⟩ := hm s hs'
  exact ⟨J,hJ,hj,fun z _ => h' z⟩

theorem loss (hk : 10000 ≤ K k) (h : Exclusion k) : LossControl k :=
  (Flow.errors hk).control hk (kick_pos (low hk)).le
    (Decay.scalar (Zoom.early_payment hk) (h.local_test hk).exclusions.rare.tests _)

end StandardMapModerateThreshold.Expansion
