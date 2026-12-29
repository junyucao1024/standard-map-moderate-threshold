module

public import StandardMapModerateThreshold.Decay.Exponential
public import StandardMapModerateThreshold.Decay.Pointwise

/-!
# Spacing of test intervals and the two initial speeds
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Decay

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Set Flow

variable {s : Finset ℕ} {i : ℕ} {a b C : ℝ} {Z : ℝ → ℝ}

open Motion

def spacing : ℕ := 1524*4096
def mesh (L : ℝ) (i : ℕ) := pw L (-label i-1523)
def width (L : ℝ) (i : ℕ) := 0.00074 * pw L (-label i)
def firstSize (L : ℝ) := pw L (-10)
def epsilon (L : ℝ) := pw L (-1520)

variable {L : ℝ}

theorem bound_power (h : Regime L) {y z : ℝ} (hy : y+1 ≤ z) :
    10000*pw L y ≤ pw L z := by
  apply le_trans _ (h.mono hy)
  rw [pw_add,pw_one,mul_comm]
  exact mul_le_mul_of_nonneg_left h.size (pw_pos _ _).le

theorem mesh_gap (h : Regime L) (i : ℕ) : 2*mesh L i ≤ width L i := by
  unfold mesh width
  linarith only [bound_power h (by linarith only : -label i-1523+1 ≤ -label i),
    pw_pos L (-label i-1523)]

theorem spacing_gap (h : Regime L) (i j : ℕ) (hij : i+spacing ≤ j) :
    4000000*width L j ≤ mesh L i := by
  have ht : (i:ℝ)+1524*4096 ≤ j := by unfold spacing at hij; exact_mod_cast hij
  have hh : -label j+1 ≤ -label i-1523 := by unfold label; linarith only [ht]
  unfold width mesh
  linarith only [bound_power h hh,pw_pos L (-label j)]

theorem entry_gap (h : Regime L) (hi : 13 ≤ label i) :
    4000000*width L i ≤ firstSize L := by
  unfold width firstSize
  linarith only [bound_power h (by linarith only [hi] : -label i+1 ≤ -10),pw_pos L (-label i)]

theorem mesh_mul (h : Regime L) (hi : C ≤ pw L (label i+1)) :
    2*mesh L i*C ≤ epsilon L ∧ mesh L i*C ≤ 0.00001 := by
  have he : mesh L i*C ≤ pw L (-1522) := by
    apply (mul_le_mul_of_nonneg_left hi (pw_pos _ _).le).trans
    rw [← pw_add,show -label i - 1523 + (label i+1) = -1522 by ring]
  have ht := bound_power h (by norm_num : (-1522:ℝ)+1 ≤ -1520)
  have hu : pw L (-1522) ≤ 0.00001 :=
    h.pow_cert 2 1 1 100000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)
  exact ⟨by unfold epsilon; linarith only [he,ht,pw_pos L (-1522)],he.trans hu⟩

theorem test_size (h : Regime L) (hi : C ∈ Icc (pw L (label i)) (pw L (label i+1))) :
    mesh L i ≤ 0.00074/C ∧ 0.00074/C ≤ width L i := by
  have hp := (pw_pos _ _).trans_le hi.1
  constructor
  · rw [le_div_iff₀ hp]
    exact (mesh_mul h hi.2).2.trans (by norm_num)
  rw [width,pw_neg,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pw_pos _ _) hi.1) (by norm_num)

def slice (x t : ℝ) := liftProjection (x,t)
def family {k : ℝ} (hk : 10000 ≤ K k) (x t : ℝ) := rules hk (slice x t)

variable {k x t : ℝ} {hk : 10000 ≤ K k} {z : Torus} {j l : ℕ}

structure Seed (hk : 10000 ≤ K k) (z : Torus) (i j : ℕ) : Prop where
  positive : 0 < j
  record : (orbitTrack hk z).Record 0.563 j
  range : (orbitTrack hk z).f j ∈ Icc (label i) (label i+1)

theorem Seed.scale (h : Seed hk z i j) :
    Decay.scale (tape k z) j ∈ Icc (pw (base k) (label i)) (pw (base k) (label i+1)) := by
  rw [← pw_tau (regime hk)]
  exact ⟨(regime hk).mono h.range.1,(regime hk).mono h.range.2⟩

def initial (k : ℝ) (z : Torus) (j l : ℕ) :=
  max (scale (tape k (left z)) j) (scale (tape k (right k z)) l)

structure Pair (hk : 10000 ≤ K k) (x t : ℝ) (i j l : ℕ) : Prop where
  hi : 13 ≤ label i
  neg : Seed hk (left (slice x t)) i j
  pos : Seed hk (right k (slice x t)) i l

theorem Pair.scale (h : Pair hk x t i j l) :
    initial k (slice x t) j l ∈ Icc (pw (base k) (label i)) (pw (base k) (label i+1)) :=
  ⟨h.neg.scale.1.trans (le_max_left _ _),max_le h.neg.scale.2 h.pos.scale.2⟩

theorem Pair.initial_pos (h : Pair hk x t i j l) :
    0 < initial k (slice x t) j l :=
  (pw_pos _ _).trans_le h.scale.1

theorem eligible_pair (hi : 13 ≤ label i) (h : eligible hk (slice x t) i) :
    ∃ j l, Pair hk x t i j l := by
  obtain ⟨j,hj,hr,hu⟩ := Track.width _ h.1
  obtain ⟨l,hl,hr',hu'⟩ := Track.width _ h.2
  exact ⟨j,l,hi,⟨hj,hr,hu⟩,⟨hl,hr',hu'⟩⟩

/-- A local two-path test is only required on one interval at a time,
with the two dates and the base point fixed in advance. -/
def Tests (hk : 10000 ≤ K k) :=
  ∀ ⦃x t : ℝ⦄ ⦃i j l : ℕ⦄, Pair hk x t i j l →
    ∀ ⦃a b : ℝ⦄, t ∈ Ico a b →
    (b-a)*initial k (slice x t) j l ∈ Icc 0.00074 0.00075 →
    ∃ Z, Price (family hk x) i a b (mesh (base k) i) Z

def Tests.stage (h : Tests hk) (x : ℝ) (hi : 13 ≤ label i) :
    Stage continuousSchedule (family hk x) i (mesh (base k) i) (width (base k) i) where
  pos := pw_pos _ _
  gap := mesh_gap (regime hk) i
  stop t := ⟨_,full hk (slice x t) i,last_le⟩
  active := {t | eligible hk (slice x t) i}
  free t ht := ⟨_,vacant ht,credit_le⟩
  test t ht := by
    obtain ⟨j,l,hp⟩ := eligible_pair hi (hk := hk) (x := x) (t := t) ht
    obtain ⟨h₁,h₂⟩ := test_size (regime hk) hp.scale
    refine ⟨_,h₁,h₂,fun a b hmem hl hu => ?_⟩
    have hc := hp.initial_pos
    have hu' := mul_le_mul_of_nonneg_right hu hc.le
    rw [add_mul,div_mul_cancel₀ _ hc.ne'] at hu'
    obtain ⟨Z,hz⟩ := h hp hmem ⟨(div_le_iff₀ hc).mp hl,by
      linarith only [hu',(mesh_mul (regime hk) hp.scale.2).2]⟩
    exact hz.block (hmem.1.trans hmem.2.le)

theorem Tests.fund (h : Tests hk) (x : ℝ) (A : ℕ)
    (hab : firstSize (base k) ≤ b-a) :
    ∃ Z, Pay Z ∧ (∀ t ∈ Ico a b, Reserve (family hk x t) (grid A) (4096*1524*Z t)) ∧
      (∫ t in Ico a b, Z t) ≤ b-a := by
  have hl : a ≤ b := sub_nonneg.mp ((pw_pos _ _).le.trans hab)
  obtain ⟨U,hu,hr,hp⟩ := packages (s := grid A) (by decide : 0 < spacing)
    (fun i hi => ⟨h.stage x (mem_grid.mp hi).1⟩) (spacing_gap (regime hk)) hl
    fun i hi => (entry_gap (regime hk) (mem_grid.mp hi).1).trans hab
  let z (t) := (4096*1524:ℝ)⁻¹*U t
  have hz : Pay z := (pay_const (by norm_num : (0:ℝ) ≤ (4096*1524:ℝ)⁻¹)).mul hu
  refine ⟨z,hz,fun t ht => ?_,?_⟩
  · rw [show (4096*1524:ℝ)*z t = U t from mul_inv_cancel_left₀ (by norm_num) _]
    exact hr t ht
  unfold z
  rw [integral_const_mul,inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 4096*1524)]
  simpa only [show (spacing:ℝ) = 4096*1524 by norm_num [spacing]] using hp

end StandardMapModerateThreshold.Decay
