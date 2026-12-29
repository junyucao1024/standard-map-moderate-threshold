module

public import StandardMapModerateThreshold.Survey.Shift

/-!
# Integration with a time dependent horizon
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Survey

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x : ℝ}
variable {i j m n l : ℕ}

local notation "μ₀" => OAI.StandardMapEntropy.area
variable {wide : Bool} {U : Torus}

def extra (k : ℝ) := 268*(μ₀).real (R5 k)
def freq (k x : ℝ) (wide : Bool) (m : ℕ) := ∫ U, price k x wide m U ∂μ₀
def augmented (k x : ℝ) (wide : Bool) (m : ℕ) := freq k x wide m + extra k
def jointFreq (k x : ℝ) (wide : Bool) (m l : ℕ) := ∫ U, jointPrice k x wide m l U ∂μ₀

def total (k x : ℝ) (wide : Bool) (n : ℕ) :=
  2000^2 * (∑ i ∈ Finset.range n, augmented k x wide (n-i)) / n

def simultaneous (k x : ℝ) (wide : Bool) (n : ℕ) :=
  2000^2 * (∑ i ∈ Finset.range n, jointFreq k x wide (n-i) i) / n

theorem zero_mem : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩

theorem augmented_nn (hk : 1550 ≤ K k) (hx : x ∈ Icc (0:ℝ) 1) (wide : Bool)
    (m : ℕ) : 0 ≤ augmented k x wide m :=
  add_nonneg (integral_nonneg (fun _ => price_nn hk hx wide m)) (by unfold extra; positivity)

theorem total_nn (hk : 1550 ≤ K k) (hx : x ∈ Icc (0:ℝ) 1) (wide : Bool)
    (n : ℕ) : 0 ≤ total k x wide n :=
  div_nonneg (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => augmented_nn hk hx wide _)) (by positivity)

theorem augmented_mono (hk : 1550 ≤ K k) (hx : x ∈ Icc (0:ℝ) 1) (wide : Bool) :
    Monotone (augmented k x wide) := by
  intro i j hij
  have h := price_int (kick_pos hk).le x wide
  unfold augmented freq
  apply add_le_add_left _ (extra k)
  apply integral_mono (h i) (h j)
  intro U
  by_cases hm : U ∈ marginal k wide i
  · have hn : U ∈ marginal k wide j := by
      obtain ⟨l,hl,hb,ho⟩ := hm
      exact ⟨l,hl,by omega,ho⟩
    simp only [price,indicator_of_mem hm,indicator_of_mem hn,le_refl]
  rw [price,indicator_of_notMem hm]
  exact price_nn hk hx wide _

theorem expectation_range (k : ℝ) (n : ℕ) (F : ℕ → Torus → ℝ)
    (hi : ∀ i, Integrable (F i) μ₀) {X : Torus → ℤ → ℝ}
    (he : ∀ U, ∀ i : ℕ, i < n → X U i = F i (torusIter k i U)) :
    Expectation (fun U => seg (X U) 0 n)
      (∑ i ∈ Finset.range n, ∫ U, F i U ∂μ₀) := by
  have hf : (fun U => seg (X U) 0 n) =
      fun U => ∑ i ∈ Finset.range n, F i (torusIter k i U) := by
    ext U
    refine (by simpa only [zero_add] using seg_range (X U) 0 n :
      seg (X U) 0 n = ∑ i ∈ Finset.range n, X U i).trans ?_
    exact Finset.sum_congr rfl fun i hm => he U i (Finset.mem_range.mp hm)
  rw [hf]
  have hg (i : ℕ) (_ : i ∈ Finset.range n) :
      Integrable (fun U => F i (torusIter k i U)) μ₀ := (observed k (hi i)).int _
  refine ⟨integrable_finsetSum _ hg,?_⟩
  rw [integral_finsetSum _ hg]
  exact Finset.sum_congr rfl fun i _ => integral_torusIter k i (F i)

theorem start_exp (hk : 0 ≤ k) (x : ℝ) (wide : Bool) (n : ℕ) :
    Expectation (fun U => seg (start k x wide n U) 0 n)
      (∑ i ∈ Finset.range n, freq k x wide (n-i)) := by
  refine expectation_range k n (fun i => price k x wide (n-i))
    (fun i => price_int hk x wide _) ?_
  intro U i _
  simp only [start,Int.toNat_sub]

theorem hit_exp (hk : 0 ≤ k) (x : ℝ) (wide : Bool) (n : ℕ) :
    Expectation (fun U => seg (hit k x wide n U) 0 n)
      (∑ i ∈ Finset.range n, jointFreq k x wide (n-i) i) := by
  refine expectation_range k n (fun i => jointPrice k x wide (n-i) i)
    (fun i => joint_int hk x wide _ _) ?_
  intro U i hi
  rw [hit,ite_eq_left (by omega),Int.toNat_natCast,show ((n:ℤ)-i).toNat = n-i by omega]

end StandardMapModerateThreshold.Survey

/-!
## Time averaging for the two directions
-/

namespace StandardMapModerateThreshold.Survey

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x : ℝ} {p f : ℤ → ℝ}
variable {i m n l : ℕ} {a b N : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area
variable {wide : Bool}

open Finset

def Coupling (k x : ℝ) (wide : Bool) (C : ℝ := 1.04) :=
  ∀ m l, jointFreq k x wide m l ≤ C * augmented k 0 false l * augmented k x wide m

private theorem scale_product {a b c n C : ℝ} (hn : 0 < n) (h : n*a ≤ C*b*c) :
    2000^2*a/n ≤ C/2000^2*(2000^2*b/n)*(2000^2*c/n) := by
  field_simp
  linarith only [h]

theorem coupled_sum {C : ℝ} {p : ℕ → ℝ} (hk : 1550 ≤ K k) (hn : 0 < n) (hx : x ∈ Icc (0:ℝ) 1)
    (hc : ∀ i, i < n → p i ≤ C * augmented k 0 false i * augmented k x wide (n-i))
    (hC : 0 ≤ C := by norm_num) :
    2000^2 * (∑ i ∈ range n, p i) / n ≤
      C/2000^2 * total k 0 false n * total k x wide n := by
    apply scale_product (Nat.cast_pos.mpr hn)
    have hh := High.opposite (N:=n)
      (p:=fun i => 1.04 * p i)
      (f:=fun i => C * augmented k 0 false i)
      (fun _ _ h => mul_le_mul_of_nonneg_left (augmented_mono hk zero_mem false h) hC)
      (augmented_mono hk hx wide) (augmented_nn hk hx wide)
      (fun i hi => by linarith only [hc i hi])
    rw [← Finset.mul_sum,← Finset.mul_sum] at hh
    linarith only [hh]

theorem coupled {C : ℝ} (hk : 1550 ≤ K k) (hn : 0 < n) (hx : x ∈ Icc (0:ℝ) 1)
    (hc : Coupling k x wide C) (hC : 0 ≤ C := by norm_num) :
    simultaneous k x wide n ≤ C/2000^2 * total k 0 false n * total k x wide n :=
  coupled_sum (p:=fun i => jointFreq k x wide (n-i) i) hk hn hx
    (fun i _ => hc (n-i) i) hC

theorem total_eq (hn : 0 < n) (k x : ℝ) (wide : Bool) :
    total k x wide n =
    2000^2 * (∑ i ∈ range n, freq k x wide (n-i))/n + 2000^2 * extra k := by
  simp only [total,augmented,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  field_simp

end StandardMapModerateThreshold.Survey

/-!
## Short loss windows at a first crossing
-/

namespace StandardMapModerateThreshold.Survey

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k : ℝ}
variable {n : ℕ} {R : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area
variable {U : Torus}

def predict (k : ℝ) (n : ℕ) := (n:ℝ) * ((totalLoss k 2919 - totalLoss k 1459)/1460) +
  (n:ℝ) * err (log (M k)) 1460 + totalLoss k 2920

theorem predict_exp (hk : 1550 ≤ K k) (hn : 2920 ≤ n) :
    Expectation (fun U => seg (forecast (log (M k)) (productDistance k U)) 0 n)
      (predict k n) := by
  simp_rw [short_gain ((process hk).path _) (show 2920 ≤ (n:ℤ) by omega),Int.cast_natCast]
  exact (((((process hk).window 1459 1460).translate 1).start n).add
    (Expectation.const _)).add (loss_exp (kick_pos hk).le 2920)

theorem small_error (hk : 1550 ≤ K k) {R : ℕ} (hr : R ≤ 1500) :
    2000^2 * err (log (M k)) R ≤ 0.001 := by
  have hm : 1554 ≤ M k := by rw [M_eq]; linarith only [hk]
  have hl := Sharp.log_lower hk
  have ht : (R:ℝ) ≤ 1500 := by exact_mod_cast hr
  have he : exp (-4*log (M k)) ≤ 1/(1554^4) := by
    rw [neg_mul,exp_neg,show (4:ℝ) = ↑(4:ℕ) by norm_num,exp_natCast_mul,
      exp_log (by linarith only [hm] : 0 < M k),one_div]
    exact inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hm _)
  have hp := mul_le_mul ht he (exp_pos _).le (by norm_num)
  rw [err,← mul_div_assoc,div_le_iff₀ (by linarith only [hl] : 0 < log (M k))]
  linarith only [hp,hl]

theorem predict_le (hK : 3130 ≤ K k) (hu : K k ≤ 10000) (hn : 60000 ≤ n) :
    2000^2 * predict k n ≤ n * (1059+3012*Low.mass (chi k)) := by
  have hk := preliminary hK
  have hp := (kick_pos hk).le
  have he : 2000^2 * totalLoss k 2920 ≤ 2920 * (516+0.503*2920*Low.mass (chi k)) := by
    unfold totalLoss
    rw [Nat.cast_ofNat,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (Bridge.simple_window (n:=2920) hK hu
      (by decide) (by decide) ⟨1460,rfl⟩) (by norm_num)
  have hy : 0 ≤ Low.mass (chi k) := mul_nonneg (sq_nonneg _) measureReal_nonneg
  have hm : (60000:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hb : 2000^2 * ((totalLoss k 2919 - totalLoss k 1459)/1460 + err (log (M k)) 1460)
      ≤ 1032.001 + 2937.52 * Low.mass (chi k) := by
    linarith only [he,Long.total_nn hp 1459,total_mono hk (by decide : 2919 ≤ 2920),
      small_error hk (by decide : 1460 ≤ 1500)]
  unfold predict
  linarith only [mul_le_mul_of_nonneg_left hb hn',he,hm,mul_le_mul_of_nonneg_right hm hy,hy]

end StandardMapModerateThreshold.Survey

/-!
## Stationary expectations of marginal costs
-/

namespace StandardMapModerateThreshold.Survey

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x ρ : ℝ}
variable {i n : ℕ} {L R : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area
variable {wide : Bool} {U : Torus}

def fullMean (k : ℝ) := ∫ U, Trail.fullError k U ∂μ₀
def cutMean (k : ℝ) := ∫ U, Trail.cutError k U ∂μ₀
def gaps (k : ℝ) := cutMean k + ∫ U, Bond.physical k U ∂μ₀
def peak (k : ℝ) := (μ₀).real (chi k)

structure Rates (k : ℝ) : Prop where
  full : Mean (Balance.full k) (fullMean k)
  cut : Mean (clipped k) (cutMean k)
  bill : Mean (extras k) (gaps k)
  day : Mean (peaks k) (peak k)

theorem rates (hk : 1550 ≤ K k) (hu : K k ≤ 10000) : Rates k := by
  have hc := observed k (Trail.cut_mean hk hu).1
  exact ⟨observed k (Trail.full_mean hk hu).1,hc,hc.add (observed k
    (KernelMean.int_physical k)),peaks_mean k⟩

theorem frame {X : Torus → ℤ → ℝ} (h : Mean X ρ) (n : ℕ) (L R : ℤ) (hlr : L ≤ R) :
    Expectation (fun U => seg (X U) L (n+R)) (((n:ℝ)+R-L)*ρ) := by
  simpa only [Int.cast_add,Int.cast_natCast] using
    h.on (show L ≤ (n:ℤ)+R by omega)

theorem end_frame {X : Torus → ℤ → ℝ} (h : Mean X ρ) (n : ℕ) :
    Expectation (fun U => seg (X U) 0 (n+1024)) (((n:ℝ)+1024)*ρ) := by
  simpa only [Int.cast_ofNat,Int.cast_zero,sub_zero] using frame h n 0 1024 (by decide)

theorem wide_average (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (n : ℕ) :
    (∑ i ∈ Finset.range n, freq k 0 true (n-i)) ≤
      3.098 * totalLoss k n + (1.24*((n+1024)*fullMean k)+1.88*((n+1024)*cutMean k)) +
      (3150*((n+1024)*peak k)+26.54*((n+1024)*gaps k)) := by
  have hr := rates hk hu
  have hp := (kick_pos hk).le
  apply (start_exp hp 0 true n).le
    ((((loss_exp hp n).mul 3.098).add (((end_frame hr.full n).mul 1.24).add
      ((end_frame hr.cut n).mul 1.88))).add (((end_frame hr.day n).mul 3150).add
      ((end_frame hr.bill n).mul 26.54)))
  filter_upwards [Balance.ae_regular hk hu] with V hv
  exact hv.wide (by omega) (fun i => (start_le hk zero_mem true n V i).trans
    (row_range hv.path zero_mem i).2) (fun _ _ _ h => start_pos h)

theorem tally_average (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (hn : 2920 ≤ n)
    (hx : x ∈ Icc (0:ℝ) 1) :
    (∑ i ∈ Finset.range n, freq k x false (n-i)) ≤
      gain x * totalLoss k n + (2.8*(n*fullMean k) + 2582*((n+1024)*peak k) +
      10.14*((n+1024)*gaps k)) + 0.575*predict k n +
      (1/0.6146)*((∑ i ∈ Finset.range n, jointFreq k 0 true (n-i) i) +
        12*((n+1314)*gaps k) + 72*((n+777)*peak k)) := by
  have hr := rates hk hu
  have hp := (kick_pos hk).le
  have hq : Expectation (fun U => seg (extras k U) (-757) (n+557))
      (((n:ℝ)+1314)*gaps k) := by
    convert frame hr.bill n (-757) 557 (by decide) using 2
    push_cast
    ring
  have hd : Expectation (fun U => seg (peaks k U) (-488) (n+289))
      (((n:ℝ)+777)*peak k) := by
    convert frame hr.day n (-488) 289 (by decide) using 2
    push_cast
    ring
  have he := (((hr.full.start n).mul 2.8).add ((end_frame hr.day n).mul 2582)).add
    ((end_frame hr.bill n).mul 10.14)
  have hg := (((hit_exp hp 0 true n).add (hq.mul 12)).add (hd.mul 72)).mul (1/0.6146)
  apply (start_exp hp x false n).le
    (((((loss_exp hp n).mul (gain x)).add he).add ((predict_exp hk hn).mul 0.575)).add hg)
  filter_upwards [Balance.ae_regular hk hu,ae_purse hk hu] with V hv hv'
  rw [one_div,inv_mul_eq_div]
  exact hv.tally hv' (by omega) hx (start_le hk hx false n V)
    (fun _ _ _ h => start_pos h) (hit_nn hk zero_mem true n V)
    (fun i h => ite_eq_right (by omega)) (fun i h => ite_eq_right (by omega)) (by
      intro i h₁ h₂ hh
      rw [hit_covered h₁ h₂ hh,Balance.row,zero_mul,add_zero,sub_zero])

end StandardMapModerateThreshold.Survey

/-!
## Uniform charge bounds and the first crossing
-/

namespace StandardMapModerateThreshold.Survey

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x : ℝ}
variable {j n : ℕ} {r R : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area

theorem overshoot (hK : 3130 ≤ K k) (hc : LowCrossing k n) : scaledLoss k n ≤ 35334 := by
  have hk := preliminary hK
  have hh : 60000 < n := by
    rcases hc.1.eq_or_lt with h|h
    · subst n
      exact False.elim ((Low.start hK).not_ge hc.2.1)
    exact h
  have hn : (60000 : ℝ) < n := by exact_mod_cast hh
  have hi : (n : ℝ) * (scaledLoss k n - 35200) ≤ 2 * (2000^2) :=
    first_overshoot (Q := 2000^2) (kick_pos hk).le (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 35200) hc hh
  linarith only [hi,mul_le_mul_of_nonneg_right hn.le (sub_nonneg.mpr hc.2.1)]

structure Allowance (k Y Z G P : ℝ) : Prop where
  full : 2000^2 * fullMean k ≤ Y
  cut : 2000^2 * cutMean k ≤ Z
  gaps : 2000^2 * Survey.gaps k ≤ G
  peaks : 2000^2 * peak k ≤ P
  extra : 2000^2 * Survey.extra k ≤ 201

theorem extra_le (hK : 3130 ≤ K k) : 2000^2 * extra k ≤ 201 := by
  rw [extra,mul_left_comm]
  change 268 * Low.mass (R5 k) ≤ _
  linarith only [Low.radius_mass hK]

private theorem extend {M r R j : ℝ} (hm : 60000 ≤ M) (hj : 0 ≤ j)
    (hj' : j ≤ 1314) (hr : 2000^2 * r ≤ R) (hp : 0 ≤ R) :
    2000^2 * ((M+j)*r) ≤ M * (1.022*R) := by
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hr (by linarith only [hm,hj] : 0 ≤ M+j)).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hm,hj']) hp

variable {Y Z G P : ℝ}

theorem Allowance.wide_le (h : Allowance k Y Z G P) (hk : 1550 ≤ K k)
    (hu : K k ≤ 10000) (hn : 60000 ≤ n) (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hg : 0 ≤ G)
    (hp : 0 ≤ P) :
    total k 0 true n ≤ 3.098 * scaledLoss k n +
      1.022*(1.24*Y+1.88*Z+3150*P+26.54*G) + 201 := by
  have hm : (60000:ℝ) ≤ n := by exact_mod_cast hn
  have he {r R : ℝ} := extend (r:=r) (R:=R) (j:=1024) hm (by norm_num) (by norm_num)
  rw [total_eq (by omega)]
  apply add_le_add _ h.extra
  rw [div_le_iff₀ (by linarith only [hm] : (0:ℝ) < n)]
  have hh := wide_average hk hu n
  unfold scaledLoss
  unfold totalLoss at hh
  linarith only [hh,he h.full hy,he h.cut hz,he h.gaps hg,he h.peaks hp]

def fixed (Y G P : ℝ) :=
  2.8*Y + 1.022*(2582*P+10.14*G) + 0.575*(1059+3012*P) +
  1.022*(12*G+72*P)/0.6146 + 201

theorem Allowance.tally_le (h : Allowance k Y Z G P) (hK : 3130 ≤ K k)
    (hu : K k ≤ 10000) (hn : 60000 ≤ n) (hx : x ∈ Icc (0:ℝ) 1) (hg : 0 ≤ G)
    (hp : 0 ≤ P) :
    total k x false n ≤ gain x * scaledLoss k n + simultaneous k 0 true n / 0.6146 +
      fixed Y G P := by
  have hk := preliminary hK
  have hm : (60000:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith only [hm]
  have he {r R : ℝ} := extend (r:=r) (R:=R) (j:=1024) hm (by norm_num) (by norm_num)
  rw [total_eq (by omega),fixed,← add_assoc]
  apply add_le_add _ h.extra
  have hh := tally_average hk hu (by omega : 2920 ≤ n) hx
  have ht := predict_le hK hu hn
  have hv : Low.mass (chi k) ≤ P := h.peaks
  have hb := extend (j:=1314) hm (by norm_num) le_rfl h.gaps hg
  have hd := extend (j:=777) hm (by norm_num) (by norm_num) h.peaks hp
  unfold scaledLoss simultaneous
  unfold totalLoss at hh
  rw [div_le_iff₀ hn',add_mul,add_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ hn'.ne']
  norm_num only [div_eq_mul_inv, OfScientific.ofScientific] at hh ⊢
  linarith only [hh,ht,he h.gaps hg,he h.peaks hp,hb,hd,
    mul_le_mul_of_nonneg_left hv hn'.le,mul_le_mul_of_nonneg_left h.full hn'.le]

end StandardMapModerateThreshold.Survey
