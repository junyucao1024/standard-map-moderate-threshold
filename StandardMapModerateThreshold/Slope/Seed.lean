module

public import StandardMapModerateThreshold.Slope.Tangent

/-!
# Simultaneous records in the two directions
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Slope

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x : ℝ} {z f : ℤ → ℝ}
variable {i j l : ℕ} {t : ℤ}

open Motion Glide
open Steer (base_rule)
open Decay (scale label left right)
open Decay (slice initial)
variable {z : Torus} {hk : 1550 ≤ K k} {l : ℕ} {t : ℝ}

def Selected (hk : 1550 ≤ K k) (z : Torus) (i j : ℕ) :=
  (orbitTrack hk z).Record 0.511 j ∧ (orbitTrack hk z).near j i

structure Seed (hk : 1550 ≤ K k) (z : Torus) (i j : ℕ) : Prop where
  positive : 0 < j
  record : (orbitTrack hk z).Record 0.515 j
  earned : (orbitTrack hk z).Earned i j
  range : (orbitTrack hk z).f j ∈ Icc (label i) (label i+1)

theorem Seed.scale (h : Seed hk z i j) :
    Decay.scale (tape k z) j ∈ Icc (pw (base k) (label i)) (pw (base k) (label i+1)) := by
  rw [← pw_tau (base_rule hk)]
  exact ⟨(base_rule hk).mono h.range.1,(base_rule hk).mono h.range.2⟩

structure Pair (hk : 1550 ≤ K k) (x t : ℝ) (i j l : ℕ) : Prop where
  hi : 21 ≤ label i
  neg : Seed hk (left (slice x t)) i j
  pos : Seed hk (right k (slice x t)) i l

theorem Pair.scale (h : Pair hk x t i j l) :
    initial k (slice x t) j l ∈ Icc (pw (base k) (label i)) (pw (base k) (label i+1)) :=
  ⟨h.neg.scale.1.trans (le_max_left _ _),max_le h.neg.scale.2 h.pos.scale.2⟩

theorem Pair.initial_pos (h : Pair hk x t i j l) :
    0 < initial k (slice x t) j l :=
  (pw_pos _ _).trans_le h.scale.1

end StandardMapModerateThreshold.Slope
