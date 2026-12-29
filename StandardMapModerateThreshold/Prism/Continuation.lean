module

public import StandardMapModerateThreshold.Prism.Pivots

/-!
# Continuation and differentiation on the displaced segment
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Prism

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open Motion hiding slope
open scoped Topology ENNReal

variable {k x y z t s D : ℝ} {n : ℕ} {hk : 1550 ≤ K k}
variable {p w : Plane}

open Relay (unit_one)
open Metric

theorem Near.first (hw : Near k p w n) (hk : 1550 ≤ K k) (hn : 0 < n) :
    |w.1-p.1| ≤ 0.002 := by
  have ht := (le_mul_of_one_le_left (abs_nonneg _) (unit_one hk)).trans (hw 0 hn)
  rw [Shadow.phases_zero,Shadow.phases_zero] at ht
  exact ht.trans (by norm_num [tol])

private theorem cross {s t : Set ℝ} (hs : IsPreconnected s) (ht : IsClosed t)
    (h : ∀ y ∈ s, y ∈ t → t ∈ 𝓝 y) (he : (s ∩ t).Nonempty) : s ⊆ t := by
  have hh : s ∩ t ⊆ s ∩ interior t := fun _ hx =>
    ⟨hx.1,mem_interior_iff_mem_nhds.mpr (h _ hx.1 hx.2)⟩
  have hv : s ⊆ interior t ∪ tᶜ := fun x hx => (em (x ∈ t)).imp
    (fun hm => (hh (show x ∈ s ∩ t from ⟨hx,hm⟩)).2) id
  intro x hx
  by_contra hc
  obtain ⟨y,_,hy,hn⟩ := hs _ _ isOpen_interior ht.isOpen_compl hv (he.mono hh) ⟨x,hx,hc⟩
  exact hn (interior_subset hy)

theorem Pass.exists (h : Pass k p n) (hk : 1550 ≤ K k) (hy : |y-p.2| < 0.5) :
    ∃ x, Along k p (x,y) n := by
  let D := closedBall p 0.5 ∩ {w | Along k p w n}
  let T := Prod.snd '' D
  have ht : IsClosed T :=
    ((isCompact_closedBall _ _).inter_right (closed k p n)).image continuous_snd |>.isClosed
  have hd (w : Plane) (hw : Along k p w n) (hy : w.2 ∈ ball p.2 0.5) : w ∈ D := by
    refine ⟨?_,hw⟩
    rw [mem_closedBall,Prod.dist_eq,Real.dist_eq]
    exact max_le ((hw.1.first hk (by have := h.long; omega)).trans (by norm_num)) (mem_ball.mp hy).le
  have ho : ∀ z ∈ ball p.2 0.5, z ∈ T → T ∈ 𝓝 z := by
    rintro _ hz ⟨w,hw,rfl⟩
    obtain ⟨X,_,he⟩ := h.implicit hk hw.2 (by rwa [mem_ball,Real.dist_eq] at hz)
    have hc : Tendsto (fun z : ℝ => (p,z)) (𝓝 w.2) (𝓝 (p,w.2)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hc.eventually he,isOpen_ball.mem_nhds hz] with z he' hz'
    exact ⟨_,hd _ he' hz',rfl⟩
  have hp : p ∈ D := hd _ ⟨near_refl _ _ _,rfl⟩ (mem_ball_self (by norm_num))
  have hs : ball p.2 0.5 ⊆ T := cross (convex_ball _ _).isPreconnected ht ho
    ⟨p.2,mem_ball_self (by norm_num),p,hp,rfl⟩
  obtain ⟨w,hw,rfl⟩ := hs (show y ∈ ball p.2 0.5 by rwa [mem_ball,Real.dist_eq])
  exact ⟨w.1,hw.2⟩

open scoped Classical

def region (k : ℝ) (n : ℕ) (y : ℝ) := {p : Plane | Pass k p n ∧ |y-p.2| < 0.5}

def out (k : ℝ) (n : ℕ) (y : ℝ) (p : Plane) :=
  if h : ∃ x, Along k p (x,y) n then h.choose else p.1

def moved (k : ℝ) (n : ℕ) (y : ℝ) (p : Plane) : Plane := (out k n y p,y)

theorem moved_along (hk : 1550 ≤ K k) (hp : p ∈ region k n y) : Along k p (moved k n y p) n := by
  have he := hp.1.exists hk hp.2
  rw [moved,out,dite_eq_left he]
  exact he.choose_spec

theorem out_cont (hk : 1550 ≤ K k) (n : ℕ) (y : ℝ) :
    ContinuousOn (out k n y) (region k n y) := by
  intro p hp
  obtain ⟨X,ht,he⟩ := hp.1.implicit hk (moved_along hk hp) hp.2
  have hf : Tendsto (fun z : Plane => (z,y)) (𝓝[region k n y] p) (𝓝 (p,y)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.continuousAt.prodMk_nhds tendsto_const_nhds)
  refine (ht.comp hf).congr' ?_
  filter_upwards [hf.eventually he,self_mem_nhdsWithin] with w hw hw'
  exact (show Pass k w n from hw'.1).unique hk hw (moved_along hk hw') rfl

def jac (k : ℝ) (n : ℕ) (y : ℝ) (p : Plane) :=
  (F (vals k p) n).re / (F (vals k (moved k n y p)) n).re

def skew (k : ℝ) (n : ℕ) (y : ℝ) (p : Plane) :=
  (F (vals k p) n).im / (F (vals k (moved k n y p)) n).re

theorem out_diff (hk : 1550 ≤ K k) (hp : p ∈ region k n y) :
    HasFDerivWithinAt (out k n y) (planeDual (jac k n y p) (skew k n y p)) (region k n y) p := by
  have hw := moved_along hk hp
  apply section_deriv (fun w => phases k w n) _ _ _ _ _ _ _ _
    (phase_deriv k (moved k n y p) n).1 (phase_deriv k p n).1 (hp.1.secure hk hw.1).ne
    (out_cont hk n y p hp) _ hw.2
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (moved_along hk hw).2

end StandardMapModerateThreshold.Prism
