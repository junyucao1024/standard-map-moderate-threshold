module

public import StandardMapModerateThreshold.Steer.Pair
public import StandardMapModerateThreshold.Survey.Range

/-!
# Summing the ordinary and specified early alternatives
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (base)

variable {k x : ℝ} {w : ℕ → ℝ} {i j m : ℕ} {wide : Bool}
variable {U : Torus}

open Motion (Plane)
open Filter
open scoped Topology
variable {D : Set Plane}

open MeasureTheory
open scoped ENNReal
local notation "μ₀" => OAI.StandardMapEntropy.area
variable {a b : ℝ} {F : Torus → ℝ≥0∞}
variable {f g : Torus → ℝ}

def askFor (wide : Bool) (m : ℕ) (a : ↥slots) : Request := ⟨wide,m,a.1,a.2⟩

def billFor (k : ℝ) (g : Torus → ℝ) (wide : Bool) (m : ℕ) :=
  (∫ U in Survey.marginal k wide m, g U ∂μ₀) + Survey.extra k

theorem Price.total_out (h : Price k f g) (k₁ : Bool) (m : ℕ) :
    (∑ a ∈ slots.attach, ∫ U in goal k (askFor k₁ m a), g U ∂μ₀) ≤
      billFor k g k₁ m := by
  let v := fun a : ℕ => if a = 0 then (∫ U in Survey.marginal k k₁ m, g U ∂μ₀)
    else (μ₀).real (R5 k)
  calc
    _ ≤ ∑ a ∈ slots.attach, v a := by
      apply sum_le_sum
      intro a _
      unfold v goal askFor
      by_cases he : a.val = 0
      · simp only [ite_eq_left he,le_refl]
      simp only [ite_eq_right he]
      apply (setIntegral_mono h.gout.integrableOn (integrable_const (1:ℝ)).integrableOn h.high).trans
      rw [setIntegral_const,smul_eq_mul,mul_one]
      exact ((measurePreserving_torusIter k (a.val:ℤ)).measureReal_preimage
        (peak_measurable _ _ _ _).nullMeasurableSet).le
    _ = _ := by
      rw [sum_attach,slots,sum_insert (by simp)]
      have he : ∑ i ∈ Ico 36 304, v i = ∑ _i ∈ Ico (36:ℕ) 304, (μ₀).real (R5 k) := by
        apply sum_congr rfl
        intro i hi
        have := mem_Ico.mp hi
        exact ite_eq_right (by omega)
      rw [he,sum_const,Nat.card_Ico,nsmul_eq_mul,billFor,Survey.extra]
      norm_num [v]

theorem bill_score (hk : 0 ≤ k) (x : ℝ) (wide : Bool) (m : ℕ) :
    billFor k (Survey.score k x) wide m = Survey.augmented k x wide m := by
  have hm : MeasurableSet (Survey.marginal k wide m) := Survey.event_meas hk wide _ m
  rw [Survey.augmented,Survey.freq,Survey.price,integral_indicator hm,billFor]

theorem total_volume (hk : 0 ≤ k) (m : ℕ) :
    (∑ a ∈ slots.attach, (μ₀).real (goal k (askFor false m a))) ≤ Survey.augmented k 0 false m := by
  have h := (unit_price k).total_out false m
  simp only [billFor,setIntegral_const,smul_eq_mul,mul_one] at h
  rw [← bill_score hk,billFor]
  simpa only [Survey.score,row,zero_mul,sub_zero,add_zero,setIntegral_const,smul_eq_mul,mul_one] using h

private theorem cover {ι : Type*} {E : Set Torus} {S : ι → Set Torus}
    (hf : Integrable f μ₀) (hn : 0 ≤ f) (hE : MeasurableSet E)
    (hS : ∀ i, MeasurableSet (S i)) (J : Finset ι) (hc : ∀ U ∈ E, ∃ i ∈ J, U ∈ S i) :
    (∫ U in E, f U ∂μ₀) ≤ ∑ i ∈ J, ∫ U in S i, f U ∂μ₀ := by
  let F := fun i => (S i).indicator f
  have hi (i) (_ : i ∈ J) : Integrable (F i) μ₀ := hf.indicator (hS i)
  have he : E.indicator f ≤ fun U => ∑ i ∈ J, F i U := by
    intro U
    have ha (i) (_ : i ∈ J) : 0 ≤ F i U := Set.indicator_nonneg (fun v _ => hn v) _
    by_cases hu : U ∈ E
    · obtain ⟨i,hi',hu'⟩ := hc U hu
      have hh := single_le_sum ha hi'
      rw [Set.indicator_of_mem hu,← Set.indicator_of_mem hu' f]
      exact hh
    rw [Set.indicator_of_notMem hu]
    exact sum_nonneg ha
  have hv := integral_mono (hf.indicator hE) (integrable_finsetSum J hi) he
  rw [integral_indicator hE,integral_finsetSum J hi] at hv
  simpa only [F,integral_indicator (hS _)] using hv

theorem Price.combine {C₀ θ : ℝ} (h : Price k f g) (hc : Estimate θ k C₀) (hk : 1550 ≤ K k) (wide : Bool) (m l : ℕ) :
    (∫ U in Survey.joint k wide m l, adjusted θ k f U ∂μ₀) ≤
      C₀ * Survey.augmented k 0 false l * billFor k g wide m := by
  let i := askFor wide m
  let j := askFor false l
  let D : (↥slots × ↥slots) → Set Torus := fun w => joint k (i w.2) (j w.1)
  have hp := (kick_pos hk).le
  have he : ∀ U ∈ Survey.joint k wide m l, ∃ w ∈ slots.attach ×ˢ slots.attach, U ∈ D w := by
    intro U hu
    obtain ⟨v,hv,hv'⟩ := split_input hk hu.1
    obtain ⟨u,hu,hu'⟩ := split_input (k:=k) (wide:=false) (m:=l) (U:=U.swap) hk hu.2
    exact ⟨(⟨u,hu⟩,⟨v,hv⟩),by simp, hv',hu'⟩
  have hd : ∀ w, MeasurableSet (D w) := fun w => joint_meas hp (i w.2) (j w.1)
  apply (cover (adjusted_int (θ:=θ) hp h.fin) (adjusted_nn (θ:=θ) k h.low) (Survey.joint_meas hp wide m l) hd _ he).trans
  rw [sum_product]
  have hi (x) : 0 ≤ ∫ U in goal k (i x), g U ∂μ₀ := integral_nonneg h.base
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left (total_volume hp l) hc.cp)
    (h.total_out wide m) (sum_nonneg fun x _ => hi x)
    (mul_nonneg hc.cp (Survey.augmented_nn hk Survey.zero_mem false _)))
  rw [mul_sum _ _ (C₀:ℝ),sum_mul_sum]
  exact sum_le_sum fun a _ => sum_le_sum fun b _ => h.pair hc hk (i b) (j a)

theorem full_credit {m : ℕ} (hk : 1550 ≤ K k) (hu : U ∈ Survey.passes k wide m true) :
    credit 0.588168 k U = 1 := by
  have hh := hu.1.2 1 (le_refl _) (by decide)
    ((seg_mono (peaks_nn _ _) le_rfl (by norm_num : (0:ℤ)+(1:ℕ) ≤ 0+36)).trans_lt hu.1.1)
  rw [Nat.cast_one,seg_one] at hh
  change 0.778 * rowWeight 6 k U 0 ≤ _ at hh
  unfold credit allowance steps
  exact ite_eq_left (by linarith only [hh,(rows_bound hk U).floor 0])

theorem coupling (hk : 1550 ≤ K k) : Survey.Coupling k 0 true 1.11 := by
  intro m l
  have hp := (kick_pos hk).le
  have h := (unit_price k).combine (general_estimate k) hk true m l
  have he : Set.EqOn (adjusted 0.588168 k (fun _ => 1)) (fun _ => 1) (Survey.joint k true m l) := by
    intro U hu
    rw [adjusted,reduction,full_credit hk hu.1,full_credit (U:=U.swap) (m:=l) (wide:=false) hk hu.2,
      mul_one,mul_one]
  rw [setIntegral_congr_fun (Survey.joint_meas hp _ _ _) he] at h
  rw [Survey.jointFreq,Survey.jointPrice,integral_indicator (Survey.joint_meas hp _ _ _),
    ← bill_score hp 0 true]
  simpa only [billFor,Survey.score,row,zero_mul,sub_zero,add_zero] using h

end StandardMapModerateThreshold.Steer

/-!
## Change of the first row under the physical motion
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (A)

variable {k s t x r : ℝ} {n : ℕ}
variable {U V : Torus} {d : ℤ → ℤ → ℝ}

open Motion (Plane)

variable {z : Plane}

theorem norm_one (k : ℝ) (U : Torus) :
    1 ≤ ‖transferStep (v k U 0)‖ := step_pos _

theorem gap_small (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (hv : |v k U 0| ≤ 0.082*M k) :
    0.075 ≤ rowWeight 6 k U 0 - rowNorm k U 0 := by
  have hm : 1554 ≤ M k := by rw [M_eq]; linarith only [hk]
  have hs : 0 < ‖transferStep (v k U 0)‖ := zero_lt_one.trans_le (norm_one _ _)
  have he : 2 * ‖transferStep (v k U 0)‖ ≤ max (M k/6) (|v k U 0|+2) :=
    le_trans (by linarith only [transferStep_norm (v k U 0),hv,hm]) (le_max_left _ _)
  have hz := log_le_log (by positivity) he
  rw [log_mul (by norm_num) hs.ne'] at hz
  rw [rowWeight,rowNorm_eq,← sub_div,le_div_iff₀ (log_growthBase_pos k (kick_pos hk).le)]
  linarith only [KernelMean.log_end hk hu,hz,log_two_gt_d9]

theorem gap_middle (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (hv : |v k U 0| ≤ 0.151*M k) :
    0.009 ≤ rowWeight 6 k U 0 - rowNorm k U 0 := by
  have hm : 1554 ≤ M k := by rw [M_eq]; linarith only [hk]
  have hp : 0 < M k/6 := by linarith only [hm]
  have hs : 0 < ‖transferStep (v k U 0)‖ := zero_lt_one.trans_le (norm_one _ _)
  have he : ‖transferStep (v k U 0)‖ / (M k/6) ≤ 0.912 :=
    (div_le_iff₀ hp).mpr (by linarith only [transferStep_norm (v k U 0),hv,hm])
  have hz := log_le_sub_one_of_pos (div_pos hs hp)
  rw [log_div hs.ne' hp.ne'] at hz
  rw [rowWeight,rowNorm_eq,← sub_div,le_div_iff₀ (log_growthBase_pos k (kick_pos hk).le)]
  linarith only [KernelMean.log_end hk hu,hz,he,
    log_le_log hp (le_max_left (M k/6) (|v k U 0|+2))]

theorem Branch.potential_dist (h : Branch k z t n) (hs : |s| ≤ 0.575) :
    |v k (liftProjection (moved k z t n s)) 0 - v k (liftProjection z) 0| *
      |v k (liftProjection z) 0| ≤ 3.62*M k := by
  let d := ξ k z t n s 0
  have ht : |potential k z.1*d| ≤ 0.576 := by
    have hd : |potential k z.1*d-s| ≤ 0.000354*|s| := h.next hs
    linarith only [hd,abs_sub_abs_le_abs_sub (potential k z.1*d) s,hs]
  rw [abs_mul] at ht
  change |potential k (z.1+d)-potential k z.1| * |potential k z.1| ≤ 3.62 * growthBase k
  apply (mul_le_mul_of_nonneg_right (Motion.step_bound h.kick _ _) (abs_nonneg _)).trans
  have hm := growthBase_ge_four k h.kick
  linarith only [hm,mul_le_mul_of_nonneg_left ht (show 0 ≤ growthBase k by linarith only [hm])]

private theorem distance_le {A D : ℝ} (hk : 1550 ≤ K k)
    (hv : A*M k ≤ |v k U 0|) (hd : 0 ≤ D) (he : 3.62 ≤ D*A)
    (h : |v k V 0 - v k U 0| * |v k U 0| ≤ 3.62*M k) :
    |v k V 0 - v k U 0| ≤ D := by
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  have hp := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3.62) he) hd
  apply le_of_mul_le_mul_right _ ((mul_pos hp hm).trans_le hv)
  exact h.trans ((mul_le_mul_of_nonneg_right he hm.le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv hd))

private theorem row_diff (hk : 1550 ≤ K k) (hx : 0 ≤ x)
    (hr : 0 < r) (hb : r+s ≤ |v k U 0|)
    (hv : |v k V 0 - v k U 0| ≤ s) (ht : s+1 ≤ 7.3485*x*r) :
    rowNorm k U 0-rowNorm k V 0 ≤ x := by
  have he : |v k U 0| - |v k V 0| ≤ s :=
    (abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm ..).le.trans hv)
  have hh : r ≤ |v k V 0| := by linarith only [he,hb]
  have hp := hr.trans_le hh
  have ht₁ : 0 < ‖transferStep (v k U 0)‖ := zero_lt_one.trans_le (norm_one _ _)
  have hi := log_le_sub_one_of_pos (div_pos ht₁ hp)
  have hj : ‖transferStep (v k U 0)‖ / |v k V 0| ≤ 1+7.3485*x := by
    rw [div_le_iff₀ hp]
    linarith only [he,transferStep_norm (v k U 0),ht,mul_le_mul_of_nonneg_left hh hx]
  rw [log_div ht₁.ne' hp.ne'] at hi
  have hl : log |v k V 0| / log (M k) ≤ rowNorm k V 0 := High.log_le_step (kick_pos hk).le V 0
  apply (sub_le_sub_left hl _).trans
  rw [rowNorm_eq,← sub_div,div_le_iff₀ (log_growthBase_pos k (kick_pos hk).le)]
  linarith only [hi,hj,mul_le_mul_of_nonneg_left (Sharp.log_lower hk).le hx]

theorem row_middle (hk : 1550 ≤ K k) (hv : 0.082*M k ≤ |v k U 0|)
    (h : |v k V 0 - v k U 0| * |v k U 0| ≤ 3.62*M k) :
    rowNorm k U 0-rowNorm k V 0 ≤ 0.08 := by
  have hm : 1554 ≤ M k := by rw [M_eq]; linarith only [hk]
  apply row_diff hk (by norm_num) (by norm_num : (0:ℝ) < 82) _
    (distance_le hk hv (D:=45) (by norm_num) (by norm_num) h) (by norm_num)
  linarith only [hm,hv]

end StandardMapModerateThreshold.Steer

/-!
## Paying for displacement from the spare unit in the row bound
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance

variable {k : ℝ} {U V : Torus}

private theorem log_tail {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y-x ≤ y * (log y - log x) := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  have h₁ := mul_le_mul_of_nonneg_left h hy.le
  rw [mul_sub y (x/y),mul_div_cancel₀ _ hy.ne'] at h₁
  linarith only [h₁]

private theorem step_slack (hk : 1550 ≤ K k) (U : Torus)
    (hu : 217 ≤ |v k U 0|) :
    29.9 ≤ ((|v k U 0|+2)*log (M k)) * (15*(rowWeight 6 k U 0-rowNorm k U 0)) := by
  have hm : 0 < log (M k) := log_growthBase_pos k (kick_pos hk).le
  have hs := zero_lt_one.trans_le (norm_one k U)
  have hq : 0 < |v k U 0|+2 := by positivity
  have h := log_tail hs hq
  have hg := mul_le_mul_of_nonneg_left
    (log_le_log hq (le_max_right (M k/6) _)) hq.le
  rw [rowWeight,rowNorm_eq,← sub_div,← mul_div_assoc,
    mul_assoc _ (log (M k)),mul_div_cancel₀ _ hm.ne']
  have hx : ‖transferStep (v k U 0)‖ ≤ |v k U 0|+0.006 := by
    apply (transferStep_frobenius _).trans
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [← sq_abs (v k U 0)]
    linarith only [hu]
  linarith only [h,hg,hx]

private theorem displacement {D J L : ℝ} (hk : 1550 ≤ K k)
    (hd : |v k V 0 - v k U 0| * |v k U 0| ≤ 3.62*M k)
    (hl : L*M k ≤ |v k U 0|) (hp : 0 < L) (he : 3.62 ≤ D*L)
    (hj : 0 < J) (hs : 1 ≤ J) (hr : D+2 ≤ (J-1)*(L*1554-D)) :
    ((|v k U 0|+2)*log (M k)) * (rowNorm k U 0-rowNorm k V 0) ≤ J*(D+1) := by
  have hm : 1554 ≤ M k := by rw [M_eq]; linarith only [hk]
  have hu := hp.trans_le (le_mul_of_one_le_right hp.le (show 1 ≤ M k by linarith only [hm]) |>.trans hl)
  have hb : 0 ≤ D := (pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3.62) he) hp.le).le
  have ht : |v k V 0 - v k U 0| ≤ D := by
    apply le_of_mul_le_mul_right _ hu
    exact hd.trans ((mul_le_mul_of_nonneg_right he (by linarith only [hm])).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl hb))
  have ha : |v k U 0| - |v k V 0| ≤ D :=
    (abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm ..).le.trans ht)
  have hq : 0 < |v k U 0|+2 := by positivity
  have hx : |v k U 0|+2 ≤ J*|v k V 0| := by
    have hy : L*1554-D ≤ |v k V 0| := by
      linarith only [mul_le_mul_of_nonneg_left hm hp.le,hl,ha]
    linarith only [ha,hr,mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hs)]
  have hv := pos_of_mul_pos_right (hq.trans_le hx) hj.le
  have hg := log_tail (zero_lt_one.trans_le (norm_one k U)) hv
  have hm' : 0 < log (M k) := log_growthBase_pos k (kick_pos hk).le
  have h₁ : log |v k V 0| / log (M k) ≤ rowNorm k V 0 := High.log_le_step (kick_pos hk).le V 0
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left h₁ _) (mul_pos hq hm').le).trans ?_
  rw [rowNorm_eq,← sub_div,mul_assoc,mul_div_cancel₀ _ hm'.ne']
  rcases le_total (log ‖transferStep (v k U 0)‖ - log |v k V 0|) 0 with hh|hh
  · exact (mul_nonpos_of_nonneg_of_nonpos hq.le hh).trans (by positivity)
  apply (mul_le_mul_of_nonneg_right hx hh).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [ha,hg,transferStep_norm (v k U 0)]) hj.le

theorem tight_entry (hk : 1550 ≤ K k) (hu : 0.151*M k ≤ |v k U 0|)
    (hd : |v k V 0 - v k U 0| * |v k U 0| ≤ 3.62*M k) :
    rowWeight 6 k U 0 + 0.36077 - 11.17*(rowWeight 6 k U 0-rowNorm k U 0) ≤
      (1-0.715+0.715*rowNorm k V 0)*1.366 := by
  have hm : 1554 ≤ M k := by rw [M_eq]; linarith only [hk]
  have h₁ : 219 ≤ |v k U 0|+2 := by linarith only [hm,hu]
  have hq : 0 < |v k U 0|+2 := by positivity
  have hg := (Sharp.log_lower hk).le
  have hp : 1600 ≤ (|v k U 0|+2)*log (M k) := by
    linarith only [mul_le_mul_of_nonneg_left hg hq.le,h₁]
  have hw := step_slack hk U (by linarith only [h₁])
  have he : 0 < (|v k U 0|+2)*log (M k) := by linarith only [hp]
  apply le_of_mul_le_mul_left _ he
  have ht := displacement (D:=24) (J:=1.13) hk hd hu (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [ht,hw,hp,mul_le_mul_of_nonneg_left (rowNorm_bounds (kick_pos hk).le U 0).2 he.le]

end StandardMapModerateThreshold.Steer

/-!
## A first-row weight paid by the output alone
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance

variable {k s t : ℝ} {w : ℕ → ℝ} {n : ℕ}
variable {U V : Torus}

open Motion (Plane)

variable {z : Plane}

open Filter
open scoped Topology
variable {d : Plane}

open MeasureTheory
open scoped ENNReal
local notation "μ₀" => OAI.StandardMapEntropy.area

def ticket (w s : ℝ) := max 0 ((w + 0.36077 - 11.17*(w-s))/1.366)

def entry (k : ℝ) (U : Torus) := ticket (rowWeight 6 k U 0) (rowNorm k U 0)

theorem entry_cont (hk : 0 ≤ k) : Continuous (entry k) := by
  have hw := continuous_rowWeight 6 k 0
  have hs : Continuous (fun U => rowNorm k U 0) := continuous_productDistance k hk _ _
  exact continuous_const.max (((hw.add continuous_const).sub
    (continuous_const.mul (hw.sub hs))).div_const _)

theorem entry_nn (k : ℝ) : 0 ≤ entry k := fun _ => le_max_left ..

theorem entry_le (hk : 0 ≤ k) (U : Torus) : entry k U ≤ 1 := by
  unfold entry ticket
  refine max_le zero_le_one ?_
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1.366)]
  linarith only [rowNorm_le_weight hk 6 U 0,(rowNorm_bounds hk U 0).2]

theorem entry_int (hk : 0 ≤ k) : Integrable (entry k) μ₀ :=
  (integrable_const (1:ℝ)).mono' (entry_cont hk).aestronglyMeasurable
    (.of_forall fun U => by rw [norm_eq_abs,abs_of_nonneg (entry_nn k U)]; exact entry_le hk U)

theorem paid_entry (hk : 1550 ≤ K k) (hu : K k ≤ 10000)
    (h : |v k V 0 - v k U 0| * |v k U 0| ≤ 3.62*M k) :
    entry k U ≤ Survey.score k 0.715 V := by
  have hp := (kick_pos hk).le
  have hw := rowWeight_le hp (d:=6) (by norm_num) U 0
  have hs := rowNorm_bounds hp V 0
  change ticket _ _ ≤ 1-0.715+0.715*rowNorm k V 0
  refine max_le (by linarith only [hs.1]) ?_
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1.366)]
  rcases le_total |v k U 0| (0.082*M k) with h₁|h₁
  · have hm : 1554 ≤ M k := by rw [M_eq]; linarith only [hk]
    have hr : rowWeight 6 k U 0 ≤ 0.86 := by
      rw [rowWeight,max_eq_left (by linarith only [hm,h₁] : |v k U 0|+2 ≤ M k/6),
        div_le_iff₀ (log_growthBase_pos k hp),log_div (by linarith only [hm]) (by norm_num)]
      have hz := log_le_log (by norm_num : (0:ℝ) < 2^2) (by norm_num : (2:ℝ)^2 ≤ 6)
      rw [log_pow] at hz
      push_cast at hz
      linarith only [KernelMean.log_end hk hu,hz,log_two_gt_d9]
    linarith only [hr,hs.1,gap_small hk hu h₁]
  rcases le_total |v k U 0| (0.151*M k) with h₂|h₂
  · linarith only [hw,gap_middle hk hu h₂,row_middle hk h₁ h]
  exact tight_entry hk h₂ h

theorem weighted (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    Price k (entry k) (Survey.score k 0.715) := by
  have hp := (kick_pos hk).le
  have hs : Continuous (Survey.score k 0.715) := continuous_const.add
    (continuous_const.mul (continuous_productDistance k hp _ _))
  refine ⟨(entry_cont hp).measurable,hs.measurable,entry_int hp,Survey.score_int hp 0.715,entry_nn k,?_,?_,?_⟩
  · intro U
    change (0:ℝ) ≤ 1-0.715+0.715*rowNorm k U 0
    linarith only [(rowNorm_bounds hp U 0).1]
  · intro U
    change 1-0.715+0.715*rowNorm k U 0 ≤ 1
    linarith only [(rowNorm_bounds hp U 0).2]
  intro z t s n h hs
  exact paid_entry hk hu (h.potential_dist hs)

end StandardMapModerateThreshold.Steer

/-!
## Finite averages of the weighted joint event
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance

variable {k : ℝ} {i n m : ℕ} {wide : Bool}
variable {U V : Torus}

open Filter
open scoped Topology
open MeasureTheory
open scoped ENNReal
local notation "μ₀" => OAI.StandardMapEntropy.area

open Survey (augmented total)

def charge (k : ℝ) (m n : ℕ) := (Survey.joint k false m n).indicator (adjusted 0.625 k (entry k))
def income (k : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, ∫ U, charge k (n-i) i U ∂μ₀

theorem charge_int (hk : 0 ≤ k) (m n : ℕ) : Integrable (charge k m n) μ₀ :=
  (adjusted_int (θ:=0.625) hk (entry_int hk)).indicator (Survey.joint_meas hk false _ _)

theorem charge_nn (k : ℝ) (m n : ℕ) (U : Torus) : 0 ≤ charge k m n U :=
  Set.indicator_nonneg (fun V _ => adjusted_nn (θ:=0.625) k (entry_nn k) V) _

theorem charge_le (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (m l : ℕ) :
    (∫ U, charge k m l U ∂μ₀) ≤ 1.073 * augmented k 0 false l * augmented k 0.715 false m := by
  rw [charge,integral_indicator (Survey.joint_meas (kick_pos hk).le false m l),
    ← bill_score (kick_pos hk).le 0.715 false]
  exact (weighted hk hu).combine (weighted_estimate k) hk false _ _

theorem income_bound (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (hn : 0 < n) :
    2000^2 * income k n / n ≤ 1.073/2000^2 * total k 0 false n * total k 0.715 false n :=
  Survey.coupled_sum (wide:=false) hk hn (by constructor <;> norm_num)
    (fun _ _ => charge_le hk hu _ _) (by norm_num)

end StandardMapModerateThreshold.Steer
