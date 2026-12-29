module

public import StandardMapModerateThreshold.Slope.Pointwise
public import StandardMapModerateThreshold.Decay.Lattice

/-!
# From the average loss on a short interval to exponential credit
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Slope

open Real MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x : ℝ} {d : ℤ → ℤ → ℝ} {y p q : ℤ → ℝ}
variable {i : ℕ} {a b t s : ℤ}

open Motion Glide
open Decay (Rule)

variable {A : Deal}

open Decay (Block discount)
variable {p a b d : ℝ} {q : ℝ → Rule} {Z : ℝ → ℝ}

structure Risk (A : Deal) (p : ℝ) where
  schedule : Decay.Schedule
  low : ℝ
  high : ℝ
  ord : low ≤ high
  cap : schedule.bid (A.ticket 1 1) 2
  free : schedule.bid (-0.000001) discount
  quote : ∀ y ∈ Icc (0:ℝ) 1, schedule.bid (A.ticket 1 y) (low+(high-low)*y)
  budget : (1-p)*low + p*high ≤ discount

/-- A lattice with full positive step and a fractional negative step.
The two slopes can be tuned independently of the width of a chart. -/
def Risk.discrete (A : Deal) {h q d : ℝ} (hn : A.net = h) (ha : A.rate = h+d)
    (hh : h ∈ Icc (0.1:ℝ) 1) (hq : q ∈ Icc (0.5:ℝ) 1)
    (hd : d ∈ Icc (0:ℝ) h) (he : q*(1+h) = 1)
    (hb : (1-p)*(1-q*d)+p*(1+h) ≤ discount) : Risk A p := by
  have hh₀ : 0 < h := by linarith only [hh.1]
  have hq₀ : 0 < q := by linarith only [hq.1]
  have hl := mul_le_of_le_one_left hh₀.le hq.2
  have hm : 0.05 ≤ q*h := by
    linarith only [mul_le_mul hq.1 hh.1 (by norm_num) hq₀.le]
  have hs := mul_nonneg hq₀.le hd.1
  have ht := mul_le_mul_of_nonneg_left hd.2 hq₀.le
  have ho : 1-q*d ≤ 1+h := by linarith only [hh₀,hs]
  refine ⟨Decay.latticeSchedule hh₀ hq₀ he,_,_,ho,?_,?_,?_,hb⟩
  · change Decay.bid h q _ _
    unfold Deal.ticket
    rw [hn,ha]
    exact ⟨by linarith only [hm],by linarith only,by linarith only [hh.2],
      by linarith only [hl,hh.2,hq₀]⟩
  · change Decay.bid h q _ discount
    unfold discount
    exact ⟨by linarith only [hm],by linarith only [hh₀],by norm_num,by linarith only [hq.1]⟩
  intro y hy
  change Decay.bid h q _ _
  unfold Deal.ticket
  rw [hn,ha]
  have hu := mul_le_of_le_one_left hd.1 hq.2
  exact ⟨by linarith only [ht,mul_nonneg (sub_nonneg.mpr ho) hy.1],
    by linarith only [mul_le_of_le_one_right (add_nonneg hh₀.le hd.1) hy.2],
    by linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hy.2)],
    by linarith only [mul_nonneg (sub_nonneg.mpr hl) hy.1,hq₀]⟩

structure Price (A : Deal) (p : ℝ) (q : ℝ → Rule) (i : ℕ) (a b d : ℝ) (Z : ℝ → ℝ) : Prop where
  int : IntegrableOn Z (Ico a b)
  price : (∫ t in Ico a b, Z t) ≤ (b-a)*p
  unit : ∀ t ∈ Ico a b, Z t ∈ Icc 0 1
  test : ∀ x ∈ Ico a b, ∀ t ∈ Ico a b, |x-t| ≤ 2*d → q x i (A.ticket 1 (Z t))

theorem Price.block (h : Price A p q i a b d Z) (hr : Risk A p) (hab : a ≤ b) :
    Block hr.schedule q i a b d discount := by
  have hc := integrableOn_const (C := hr.low) (μ := volume)
    (s := Ico a b) measure_Ico_lt_top.ne
  let U := hr.high-hr.low
  have hu : 0 ≤ U := sub_nonneg.mpr hr.ord
  refine ⟨_,hc.add (h.int.const_mul U),?_,
    fun x hx t ht hh => ⟨_,h.test x hx t ht hh,hr.quote _ (h.unit t ht)⟩⟩
  simp only [Pi.add_apply]
  rw [integral_add hc (h.int.const_mul _),integral_const_mul,
    setIntegral_const,volume_real_Ico,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul]
  have he := mul_le_mul_of_nonneg_left h.price hu
  unfold U at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left hr.budget (sub_nonneg.mpr hab)]

end StandardMapModerateThreshold.Slope

/-!
## Separated grids at the initial and delayed scales
-/

namespace StandardMapModerateThreshold.Slope

open Real MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x : ℝ} {y z p : ℤ → ℝ}
variable {i j l : ℕ} {a b t s L N : ℤ}

open Motion Glide
open Steer (base_rule)
open Decay (Reserve label slice initial)

variable {L : ℝ}
variable {z : Torus} {hk : 1550 ≤ K k} {A : Deal}

open Decay (Stage packages)
open Flow
open Relay (firstSize)
variable {C x t p a b : ℝ} {j l i : ℕ}

def spacing : ℕ := 2352*4096
def mesh (L : ℝ) (i : ℕ) := pw L (-label i-2351)
def width (L : ℝ) (i : ℕ) := 0.00035 * pw L (-label i)
def epsilon (L : ℝ) := pw L (-2348)

variable {L : ℝ}

theorem bound_power (h : Base L) {y z : ℝ} (hy : y+1 ≤ z) :
    1554*pw L y ≤ pw L z := by
  apply le_trans _ (h.mono hy)
  rw [pw_add,pw_one,mul_comm]
  exact mul_le_mul_of_nonneg_left h.size (pw_pos _ _).le

theorem mesh_gap (h : Base L) (i : ℕ) : 2*mesh L i ≤ width L i := by
  unfold mesh width
  linarith only [bound_power h (by linarith only : -label i-2351+1 ≤ -label i-1),
    bound_power h (by linarith only : -label i-1+1 ≤ -label i),
    pw_pos L (-label i-2351)]

theorem spacing_gap (h : Base L) (i j : ℕ) (hij : i+spacing ≤ j) :
    4000000*width L j ≤ mesh L i := by
  have ht : (i:ℝ)+2352*4096 ≤ j := by unfold spacing at hij; exact_mod_cast hij
  have hh : -label j+1 ≤ -label i-2351 := by unfold label; linarith only [ht]
  unfold width mesh
  linarith only [bound_power h hh,pw_pos L (-label j)]

theorem entry_gap (h : Base L) (hi : 21 ≤ label i) :
    4000000*width L i ≤ firstSize L := by
  unfold width firstSize
  linarith only [bound_power h (by linarith only [hi] : -label i+1 ≤ -18),pw_pos L (-label i)]

theorem mesh_mul (h : Base L) (hi : C ≤ pw L (label i+1)) :
    2*mesh L i*C ≤ epsilon L ∧ mesh L i*C ≤ 0.00001 := by
  have he : mesh L i*C ≤ pw L (-2350) := by
    apply (mul_le_mul_of_nonneg_left hi (pw_pos _ _).le).trans
    rw [← pw_add,show -label i - 2351 + (label i+1) = -2350 by ring]
  have ht := bound_power h (by norm_num : (-2350:ℝ)+1 ≤ -2348)
  have hu : pw L (-2350) ≤ 0.00001 :=
    h.cert 2 1 1 100000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)
  exact ⟨by unfold epsilon; linarith only [he,ht,pw_pos L (-2350)],he.trans hu⟩

theorem test_size (h : Base L) (hi : C ∈ Icc (pw L (label i)) (pw L (label i+1))) :
    mesh L i ≤ 0.00035/C ∧ 0.00035/C ≤ width L i := by
  have hp := (pw_pos _ _).trans_le hi.1
  constructor
  · rw [le_div_iff₀ hp]
    exact (mesh_mul h hi.2).2.trans (by norm_num)
  rw [width,pw_neg,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pw_pos _ _) hi.1) (by norm_num)

def Deal.family (A : Deal) (hk : 1550 ≤ K k) (x t : ℝ) := A.rules hk (slice x t)

theorem eligible_pair (hi : 21 ≤ label i) (h : eligible hk (slice x t) i) :
    ∃ j l, Pair hk x t i j l := by
  obtain ⟨j,hj,hr,hu,he⟩ := Track.width _ h.1
  obtain ⟨l,hl,hr',hu',he'⟩ := Track.width _ h.2
  exact ⟨j,l,hi,⟨hj,hr,he,hu⟩,⟨hl,hr',he',hu'⟩⟩

/-- N local two-path test is only required on one interval at a time,
with the two dates and the base point fixed in advance. -/
def Tests (A : Deal) (p : ℝ) (hk : 1550 ≤ K k) :=
  ∀ ⦃x t : ℝ⦄ ⦃i j l : ℕ⦄, Pair hk x t i j l →
    ∀ ⦃a b : ℝ⦄, t ∈ Ico a b →
    (b-a)*initial k (slice x t) j l ∈ Icc 0.00035 0.00036 →
    ∃ Z, Price A p (A.family hk x) i a b (mesh (base k) i) Z

def Tests.stage (h : Tests A p hk) (hr : Risk A p) (x : ℝ) (hi : 21 ≤ label i) :
    Stage hr.schedule (A.family hk x) i (mesh (base k) i) (width (base k) i) where
  pos := pw_pos _ _
  gap := mesh_gap (base_rule hk) i
  stop t := ⟨_,full A hk (slice x t) i,hr.cap⟩
  active := {t | eligible hk (slice x t) i}
  free t ht := ⟨_,vacant ht,hr.free⟩
  test t ht := by
    obtain ⟨j,l,hp⟩ := eligible_pair hi (hk := hk) (x := x) (t := t) ht
    obtain ⟨h₁,h₂⟩ := test_size (base_rule hk) hp.scale
    refine ⟨_,h₁,h₂,fun a b hmem hl hu => ?_⟩
    have hc := hp.initial_pos
    have hu' := mul_le_mul_of_nonneg_right hu hc.le
    rw [add_mul,div_mul_cancel₀ _ hc.ne'] at hu'
    obtain ⟨Z,hz⟩ := h hp hmem ⟨(div_le_iff₀ hc).mp hl,by
      linarith only [hu',(mesh_mul (base_rule hk) hp.scale.2).2]⟩
    exact hz.block hr (hmem.1.trans hmem.2.le)

theorem Tests.fund (h : Tests A p hk) (hr : Risk A p) (x : ℝ) (N : ℕ)
    (hab : firstSize (base k) ≤ b-a) :
    ∃ Z, Pay Z ∧ (∀ t ∈ Ico a b, Reserve (A.family hk x t) (grid N) (4096*2352*Z t)) ∧
      (∫ t in Ico a b, Z t) ≤ b-a := by
  have hl : a ≤ b := sub_nonneg.mp ((pw_pos _ _).le.trans hab)
  obtain ⟨U,hu,hr,hp⟩ := packages (s := grid N) (by decide : 0 < spacing)
    (fun i hi => ⟨h.stage hr x (mem_grid.mp hi).1⟩) (spacing_gap (base_rule hk)) hl
    fun i hi => (entry_gap (base_rule hk) (mem_grid.mp hi).1).trans hab
  let z (t) := (4096*2352:ℝ)⁻¹*U t
  have hz : Pay z := (pay_const (by norm_num : (0:ℝ) ≤ (4096*2352:ℝ)⁻¹)).mul hu
  refine ⟨z,hz,fun t ht => ?_,?_⟩
  · rw [show (4096*2352:ℝ)*z t = U t from mul_inv_cancel_left₀ (by norm_num) _]
    exact hr t ht
  unfold z
  rw [integral_const_mul,inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 4096*2352)]
  simpa only [show (spacing:ℝ) = 4096*2352 by norm_num [spacing]] using hp

end StandardMapModerateThreshold.Slope
