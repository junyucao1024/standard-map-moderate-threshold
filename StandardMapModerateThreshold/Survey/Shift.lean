module

public import StandardMapModerateThreshold.Balance.Tally

/-!
# Reversing the tests at time zero
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Survey

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k : ℝ} {q f : ℤ → ℝ}
variable {i n : ℕ} {a b : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area
variable {U : Torus}

open Charts

theorem rev_chi (h : U ∈ chi k) : rev k U ∈ chi k := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun i => f (-i), by simpa using hf.1,fun i hl hr =>
    hf.2.1 _ (by omega) (by omega),?_⟩
  intro i hl hr
  rw [residual,rev_v,show -(i-1) = -i+1 by omega,show -(i+1) = -i-1 by omega,
    sub_right_comm]
  simpa only [Int.natAbs_neg,residual] using hf.2.2 (-i) (by omega) (by omega)

theorem swap_iter (k : ℝ) (U : Torus) (i : ℤ) :
    torusIter k i U.swap = rev k (torusIter k (-i-1) U) := by
  have he : U.swap = rev k (torusIter k (-1) U) := by
    change U.swap = rev k ((torusStep k ^ (-1:ℤ)) U)
    rw [zpow_neg_one]
    simp [rev,torusStep,Prod.swap]
  rw [he,rev_iter,← torusIter_add,sub_eq_add_neg]

theorem swap_shift (k : ℝ) (U : Torus) (i : ℤ) :
    torusIter k i U.swap = (torusIter k (-i) U).swap := by
  rw [swap_iter,← torusIter_zero k (torusIter k (-i) U).swap,swap_iter,← torusIter_add]
  congr 2
  omega

theorem swap_dist (k : ℝ) (U : Torus) :
    productDistance k U.swap = flipPath (productDistance k U) := by
  have hv (a b : ℤ) (hab : a ≤ b) :
      productDistance k U.swap a b = productDistance k U (-a) (-b) := by
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, b = a+n := ⟨(b-a).toNat,by omega⟩
    have ht := productDistance_forward k (torusIter k a U.swap) 0 n
    rw [swap_shift,torusSegmentTransfer_reverse_norm,
      ← productDistance_forward,productDistance_shift] at ht
    rw [← swap_shift,productDistance_shift] at ht
    rw [zero_add,zero_add,neg_add_cancel,zero_add,add_comm (n:ℤ),
      add_comm (-(n:ℤ)),productDistance_symm k U] at ht
    rwa [neg_add]
  ext a b
  rcases le_total a b with h|h
  · exact hv a b h
  rw [flipPath,productDistance_symm k U.swap,productDistance_symm k U]
  exact hv b a h

theorem swap_peaks (k : ℝ) (U : Torus) :
    peaks k U.swap = backwards (peaks k U) := by
  classical
  ext i
  have hv (V : Torus) : rev k V ∈ chi k ↔ V ∈ chi k :=
    ⟨fun h => by simpa [rev_involutive k V] using rev_chi h,rev_chi⟩
  rw [backwards,peaks,observe,observe,swap_iter]
  simp only [indicator,Pi.one_apply]
  exact if_congr (hv _) rfl rfl

theorem swap_weights (k : ℝ) (U : Torus) :
    rowWeight 6 k U.swap = backwards (rowWeight 6 k U) := by
  ext i
  rw [backwards,rowWeight,rowWeight,v,v,q,q,swap_iter]
  rfl

theorem peaks_shift (k : ℝ) (U : Torus) (a : ℤ) :
    peaks k (torusIter k a U) = fun i => peaks k U (i+a) := funext fun _ => obs_shift ..

end StandardMapModerateThreshold.Survey

/-!
## One-direction tests and the two simultaneous events
-/

namespace StandardMapModerateThreshold.Survey

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x ρ : ℝ}
variable {i j m n : ℕ} {a b : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area
variable {wide : Bool} {U : Torus}

def marginal (k : ℝ) (wide : Bool) (m : ℕ) :=
  {U : Torus | Seen (productDistance k U) (rowWeight 6 k U) 0 wide m}

def passes (k : ℝ) (wide : Bool) (m : ℕ) (hard : Bool) :=
  {U : Torus | Alternative (productDistance k U) (rowWeight 6 k U) (peaks k U) 0 wide m hard}

def joint (k : ℝ) (wide : Bool) (m n : ℕ) :=
  passes k wide m wide ∩ Prod.swap ⁻¹' passes k false n wide

def score (k x : ℝ) (U : Torus) := Balance.row (productDistance k U) x 0

def price (k x : ℝ) (wide : Bool) (m : ℕ) := (marginal k wide m).indicator (score k x)
def jointPrice (k x : ℝ) (wide : Bool) (m n : ℕ) := (joint k wide m n).indicator (score k x)

theorem peak_meas (k : ℝ) (a b : ℤ) : Measurable (fun U => seg (peaks k U) a b) := by
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact (measurable_const.indicator (peak_measurable k _ _ _)).comp
    (continuous_torusIter k i).measurable

theorem bill_cont (hk : 0 ≤ k) (a b : ℤ) :
    Continuous (fun U => bill (productDistance k U) (rowWeight 6 k U) a b) := by
  refine Continuous.max ?_ continuous_const
  exact continuous_finsetSum _ fun i _ => (continuous_const.mul
    (continuous_productDistance k hk _ _)).add (continuous_const.mul (continuous_rowWeight _ k _))

theorem event_meas (hk : 0 ≤ k) (wide : Bool) (ρ : ℝ) (m : ℕ) :
    MeasurableSet {U : Torus | ∃ j, 304 ≤ j ∧ j ≤ max 1024 m ∧
      Out (productDistance k U) (rowWeight 6 k U) 0 wide ρ j} := by
  rw [ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  by_cases hh : 304 ≤ j ∧ j ≤ max 1024 m
  · simp only [hh.1,hh.2,true_and]
    exact (isClosed_le ((continuous_productDistance k hk _ _).sub
      (continuous_productDistance k hk _ _)) ((continuous_const.mul
        (bill_cont hk _ _)).add continuous_const)).measurableSet
  rw [show {U : Torus | 304 ≤ j ∧ j ≤ max 1024 m ∧
      Out (productDistance k U) (rowWeight 6 k U) 0 wide ρ j} = ∅ from
    eq_empty_iff_forall_notMem.mpr fun _ hu => hh ⟨hu.1,hu.2.1⟩]
  exact MeasurableSet.empty

theorem passes_meas (hk : 0 ≤ k) (wide : Bool) (m : ℕ) (hard : Bool) : MeasurableSet (passes k wide m hard) := by
  have hh : MeasurableSet {U | Pass (productDistance k U) (rowWeight 6 k U) (peaks k U) 0 hard} := by
    have he : {U | Pass (productDistance k U) (rowWeight 6 k U) (peaks k U) 0 hard} =
        ⋂ i : ℕ, ⋂ (_ : 1 ≤ i ∧ i ≤ 304), {U | 1 ≤ seg (peaks k U) 0 (0+i)} ∪
          {U | prefixRate hard i*seg (rowWeight 6 k U) 0 (0+i) ≤ productDistance k U 0 (0+i)} := by
      ext U
      simp only [Pass,mem_ofPred_eq,mem_iInter,mem_union,imp_iff_not_or,not_lt,not_and_or,or_assoc]
    rw [he]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.union
      (measurableSet_le measurable_const (peak_meas _ _ _)) ?_
    exact (isClosed_le (continuous_const.mul (continuous_finsetSum _ fun _ _ =>
      continuous_rowWeight 6 k _)) (continuous_productDistance k hk _ _)).measurableSet
  exact ((measurableSet_lt (peak_meas k 0 (0+36)) measurable_const).inter hh).inter
    ((measurableSet_le measurable_const (peak_meas k 0 (0+304))).union
      (event_meas hk wide (Balance.rate wide) m))

theorem joint_meas (hk : 0 ≤ k) (wide : Bool) (m n : ℕ) :
    MeasurableSet (joint k wide m n) :=
  (passes_meas hk wide m wide).inter ((passes_meas hk false n wide).preimage measurable_swap)

theorem score_int (hk : 0 ≤ k) (x : ℝ) : Integrable (score k x) μ₀ :=
  (integrable_const _).add ((integrable_productDistance k hk _ _).const_mul _)

theorem price_int (hk : 0 ≤ k) (x : ℝ) (wide : Bool) (m : ℕ) :
    Integrable (price k x wide m) μ₀ :=
  (score_int hk x).indicator (event_meas hk wide _ m)

theorem joint_int (hk : 0 ≤ k) (x : ℝ) (wide : Bool) (m n : ℕ) :
    Integrable (jointPrice k x wide m n) μ₀ := (score_int hk x).indicator (joint_meas hk wide m n)

theorem price_nn (hk : 1550 ≤ K k) (hx : x ∈ Icc (0:ℝ) 1) (wide : Bool) (m : ℕ) :
    0 ≤ price k x wide m U := indicator_nonneg (fun V _ => ((forward hk V).unit.floor 0).trans
      (row_range (forward hk V) hx 0).1) _

end StandardMapModerateThreshold.Survey

/-!
## Translating a witness without moving its cut
-/

namespace StandardMapModerateThreshold.Survey

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x ρ : ℝ}
variable {i j m n : ℕ} {a t N : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area
variable {wide : Bool} {U : Torus}

theorem shift_mix (k : ℝ) (U : Torus) (a : ℤ) :
    mix (productDistance k (torusIter k a U)) (rowWeight 6 k (torusIter k a U)) =
    fun i => mix (productDistance k U) (rowWeight 6 k U) (i+a) :=
  funext fun i => by rw [mix,steps_shift,weight_shift,mix]

theorem add_out (k : ℝ) (U : Torus) (a : ℤ) (wide : Bool) (ρ : ℝ) (j : ℕ) :
    Out (productDistance k (torusIter k a U)) (rowWeight 6 k (torusIter k a U)) 0 wide ρ j ↔
      Out (productDistance k U) (rowWeight 6 k U) a wide ρ j := by
  simp only [Out,bill,productDistance_shift,shift_mix,seg_translate,zero_add]
  simp only [add_comm _ a,Int.cast_add,add_sub_add_left_eq_sub]

theorem marginal_iff (k : ℝ) (U : Torus) (a : ℤ) (wide : Bool) (m : ℕ) :
    torusIter k a U ∈ marginal k wide m ↔
      Seen (productDistance k U) (rowWeight 6 k U) a wide m := by
  simp only [marginal,Seen,mem_ofPred_eq,add_out]

theorem add_passes (k : ℝ) (U : Torus) (a : ℤ) (wide : Bool) (m : ℕ) (hard : Bool) :
    torusIter k a U ∈ passes k wide m hard ↔
      Alternative (productDistance k U) (rowWeight 6 k U) (peaks k U) a wide m hard := by
  have hw : rowWeight 6 k (torusIter k a U) = fun i => rowWeight 6 k U (i+a) :=
    funext fun _ => weight_shift ..
  simp only [passes,Balance.Alternative,Late,mem_ofPred_eq,add_out]
  simp only [Ready,Pass,productDistance_shift,hw,peaks_shift,seg_translate,zero_add]
  simp only [add_comm _ a]

theorem add_joint (k : ℝ) (U : Torus) (a N : ℤ) (wide : Bool) :
    torusIter k a U ∈ joint k wide (N-a).toNat a.toNat ↔ Dual (productDistance k U)
      (rowWeight 6 k U) (peaks k U) a N wide := by
  have ht := (swap_shift k U (-a)).symm
  rw [neg_neg] at ht
  rw [joint,mem_inter_iff,mem_preimage,ht,add_passes,add_passes,swap_dist,swap_weights,
    swap_peaks,Dual]

theorem add_score (k x : ℝ) (U : Torus) (a : ℤ) :
    score k x (torusIter k a U) = Balance.row (productDistance k U) x a := by
  rw [score,Balance.row,steps_shift,zero_add,Balance.row]

def start (k x : ℝ) (wide : Bool) (n : ℕ) (U : Torus) (t : ℤ) :=
  price k x wide ((n:ℤ)-t).toNat (torusIter k t U)

def hit (k x : ℝ) (wide : Bool) (n : ℕ) (U : Torus) (t : ℤ) :=
  if 0 ≤ t ∧ t < n then jointPrice k x wide ((n:ℤ)-t).toNat t.toNat (torusIter k t U)
  else 0

theorem start_le (hk : 1550 ≤ K k) (hx : x ∈ Icc (0:ℝ) 1) (wide : Bool)
    (n : ℕ) (U : Torus) (t : ℤ) :
    start k x wide n U t ≤ Balance.row (productDistance k U) x t := by
  rw [start,price,← add_score]
  apply indicator_le_self'
  intro _ _
  exact ((forward hk _).unit.floor 0).trans (row_range (forward hk _) hx 0).1

theorem start_pos (h : 0 < start k x wide n U t) :
    Seen (productDistance k U) (rowWeight 6 k U) t wide ((n:ℤ)-t).toNat :=
  (marginal_iff ..).mp (of_not_not fun he => by
    rw [start,price,indicator_of_notMem he] at h
    exact lt_irrefl _ h)

theorem hit_nn (hk : 1550 ≤ K k) (hx : x ∈ Icc (0:ℝ) 1) (wide : Bool)
    (n : ℕ) (U : Torus) (t : ℤ) : 0 ≤ hit k x wide n U t := by
  unfold hit
  split
  · exact indicator_nonneg (fun V _ => ((forward hk V).unit.floor 0).trans
      (row_range (forward hk V) hx 0).1) _
  exact le_rfl

theorem hit_covered (ha : 0 ≤ t) (hb : t < n)
    (hv : Dual (productDistance k U) (rowWeight 6 k U) (peaks k U) t n wide) :
    hit k x wide n U t = Balance.row (productDistance k U) x t := by
  rw [hit,ite_eq_left ⟨ha,hb⟩,jointPrice,indicator_of_mem ((add_joint ..).mpr hv),add_score]

end StandardMapModerateThreshold.Survey
