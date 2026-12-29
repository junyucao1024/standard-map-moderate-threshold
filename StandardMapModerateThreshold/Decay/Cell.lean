module

public import StandardMapModerateThreshold.Decay.Scale
public import StandardMapModerateThreshold.High.Physical

/-!
# An exact five-step maximum persists within each initial cell
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Decay

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Set Flow Motion

variable {x k t r : ℝ} {u : Field} {z : Torus} {A B n m : ℕ} {hk : 10000 ≤ K k}

theorem low (hk : 10000 ≤ K k) : 1550 ≤ K k := by linarith only [hk]

theorem root_eq (hk : 10000 ≤ K k) : firstSize (base k) = (M k ^ 10)⁻¹ := by
  rw [firstSize,pw_neg,show pw (base k) 10 = M k ^ 10 by
    rw [pw,mul_comm,show (10:ℝ) = ↑(10:ℕ) from by norm_num,exp_natCast_mul,exp_base hk]]

theorem v_dist (hk' : 0 ≤ k) (x t r : ℝ) (i : ℤ) :
    |v k (slice x t) i - v k (slice x r) i| ≤
      2*π*M k*(M k ^ i.natAbs * |t-r|) := by
  rw [slice,slice,v,v,q,q,← liftProjection_iter,← liftProjection_iter]
  have ht := liftIter_lipschitz k hk' i (x,t) (x,r)
  rw [Prod.dist_eq,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq] at ht
  apply (potential_lipschitz k (liftIter k i (x,r)).1 (liftIter k i (x,t)).1 hk').trans
  apply mul_le_mul_of_nonneg_left _ (by
    have := growthBase_ge_four k hk'
    exact mul_nonneg (by positivity) (by linarith only [this]))
  rw [← Real.dist_eq]
  exact (le_max_left _ _).trans ht

private theorem root_error {D : ℝ} (hd : 10000 ≤ D) :
    2*π*D*(D^4*(2*(D^10)⁻¹)) ≤ (D^4)⁻¹ := by
  have hp : 0 < D := by linarith only [hd]
  rw [show 2*π*D*(D^4*(2*(D^10)⁻¹)) = (4*π/D)*(D^4)⁻¹ by field_simp; ring]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one hp).mpr (by
    linarith only [hd,Real.pi_lt_four]))

theorem v_close (hk : 10000 ≤ K k) (x : ℝ) (hr : |t-r| ≤ 2*firstSize (base k))
    {i : ℤ} (hl : -5 < i) (hu : i < 5) :
    |v k (slice x t) i - v k (slice x r) i| ≤ (M k ^ 4)⁻¹ := by
  have hd : 10000 ≤ M k := by rw [M_eq]; linarith only [hk]
  have hp : 1 ≤ M k := by linarith only [hd]
  rw [root_eq hk] at hr
  refine (v_dist (kick_pos (low hk)).le x t r i).trans (le_trans ?_ (root_error hd))
  have hm : 0 < M k := zero_lt_one.trans_le hp
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_right₀ hp (show i.natAbs ≤ 4 by omega)) hr (abs_nonneg _) (by positivity))
    (by positivity)

theorem support (hk : 10000 ≤ K k) (hf : Admissible k (slice x r) u 5 5 0)
    (hr : |t-r| ≤ 2*firstSize (base k)) : slice x t ∈ R5 k := by
  refine ⟨u,hf.1,hf.2.1,fun i hl hu => ?_⟩
  have he := hf.exact_step hl hu
  have hs := v_close hk x hr (i := i) hl hu
  rw [residual,show v k (slice x t) i*u i-u (i-1)-u (i+1) =
    (v k (slice x t) i-v k (slice x r) i)*u i by linear_combination he,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf.2.1 i hl.le hu.le)).trans hs

private theorem neighbor {v u : ℝ} (hu : |u| ≤ 1) (hv : |v*u| ≤ 2) :
    |u| ≤ 2*Large.W v := by
  rw [abs_mul] at hv
  rcases le_total 1 |v| with ht|ht
  · rw [Large.W_of_one ht,← mul_div_assoc,mul_one,le_div_iff₀ (zero_lt_one.trans_le ht),mul_comm]
    exact hv
  rw [Large.W,max_eq_left ht]; linarith only [hu]

theorem peak_fee (hk : 10000 ≤ K k) (hf : Admissible k z u (n+1) (m+1) 0)
    (hn : 1 ≤ n) (hm : 1 ≤ m) : 12 ≤ Det.fee k z := by
  have h (i : ℤ) (hl : -1 ≤ i) (hu : i ≤ 1) : |u i| ≤ 2*Large.W (v k z i) := by
    apply neighbor (hf.2.1 i (by omega) (by omega))
    have he := hf.exact_step (i := i) (by omega) (by omega)
    rw [show v k z i*u i = u (i-1) + u (i+1) by linarith only [he]]
    apply (abs_add_le _ _).trans
    linarith only [hf.2.1 (i-1) (by omega) (by omega),hf.2.1 (i+1) (by omega) (by omega)]
  by_contra! he
  have ht := Det.unmarked (low hk) (z := z) (j := 0) (by simpa using he)
  rw [zero_sub,zero_add] at ht
  obtain ⟨_,_,hf'⟩ := central hf
  rw [← hf'] at ht
  linarith only [ht.1,ht.2,h (-1) le_rfl (by norm_num),h 1 (by norm_num) le_rfl,
    abs_add_le (u (-1)) (u 1)]

theorem cost_nn (hk : 10000 ≤ K k) (z : Torus) (n m : ℕ) :
    0 ≤ High.price k (n+1) (m+1) z := by
  have hb (w : Torus) (j : ℕ) : 0 ≤ (orbitTrack hk w).B j := by
    have h := (orbitTrack hk w).B_mono (Nat.zero_le j)
    rwa [(orbitTrack hk w).zero] at h
  have hr (w : Torus) (j : ℕ) : 0 ≤ acc (row (base k) (tape k w)) j :=
    Finset.sum_nonneg (fun _ _ => row_nn (regime hk) _ _)
  rw [High.price,split_weight hk,split_norm]
  push_cast
  linarith only [hb (left z) n,hb (right k z) m,hr (left z) n,hr (right k z) m,
    Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) m]

theorem short_height (hk : 10000 ≤ K k) (h : Admissible k z u (n+1) (m+1) 0)
    (hs : n+1 < 5 ∨ m+1 < 5) :
    StandardMapModerateThreshold.height k (n+1) (m+1) u ≤ 4 := by
  rw [StandardMapModerateThreshold.height]
  change -log _/base k ≤ 4
  rcases hs with hn|hm
  · have hh := (ends h).1.height (reading_rows hk _) h.endSize_pos
    linarith only [hh,(track (reading_rows hk (left z))).height_le n,
      show (n:ℝ) ≤ 3 by exact_mod_cast (show n ≤ 3 by omega)]
  have hh := (ends h).2.height (reading_rows hk _) h.endSize_pos
  linarith only [hh,(track (reading_rows hk (right k z))).height_le m,
    show (m:ℝ) ≤ 3 by exact_mod_cast (show m ≤ 3 by omega)]

def deep (k : ℝ) (z : Torus) := ∃ u, Admissible k z u 5 5 0

theorem shallow (hk : 10000 ≤ K k) (hk' : 0 ≤ k) (hz : ¬deep k z) :
    best hk' A B z ≤ (1/3)*Det.fee k z := by
  unfold best
  rcases scores_attained k (High.continuous_price hk') (caps 3 A B) z with he|
    ⟨⟨n,m⟩,hh,u,hu,he⟩
  · rw [he]; exact mul_nonneg (by norm_num) (Det.fee_nonneg (low hk) z)
  obtain ⟨⟨hn,_⟩,hm,_⟩ := mem_caps.mp hh
  rcases n with _|n
  · omega
  rcases m with _|m
  · omega
  have hs : n+1 < 5 ∨ m+1 < 5 := by
    by_contra! h
    exact hz ⟨u,hu.restrict h.1 h.2 (fun _ _ _ => le_rfl)⟩
  rw [he]
  change StandardMapModerateThreshold.height k (n+1) (m+1) u - High.price k (n+1) (m+1) z ≤ _
  linarith only [short_height hk hu hs,cost_nn hk z n m,peak_fee hk hu (by omega) (by omega)]

end StandardMapModerateThreshold.Decay

/-!
## Integrating the envelope over a fixed central coordinate
-/

namespace StandardMapModerateThreshold.Decay

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Set Flow Motion

variable {x a b k t : ℝ} {A B n : ℕ} {hk : 10000 ≤ K k}

def Early (hk : 10000 ≤ K k) :=
  ∀ (x a b : ℝ), firstSize (base k) ≤ b-a →
    ∀ A, ∃ W, Pay W ∧ (∀ t ∈ Ico a b,
      Counts hk (left (slice x t)) A (W t)) ∧
      (∫ t in Ico a b, W t) ≤ 365*(b-a)

theorem Early.reflect (h : Early hk) (x : ℝ) (hab : firstSize (base k) ≤ b-a) (B : ℕ) :
    ∃ V, Pay V ∧ (∀ t ∈ Ico a b, Counts hk (right k (slice x t)) B (V t)) ∧
      (∫ t in Ico a b, V t) ≤ 365*(b-a) := by
  let c := phi k x
  have he : c-a-(c-b) = b-a := by abel
  obtain ⟨W,hw,hr,ht⟩ := h x (c-b) (c-a) (by rwa [he]) B
  let V := fun t => W (c-t)
  let Z := (Ioi a).piecewise V (fun _ => (B:ℝ))
  have hv : Pay V := hw.comp (measurable_const.sub measurable_id)
  have hz : Pay Z := paid_piece hv (pay_const (Nat.cast_nonneg _)) measurableSet_Ioi
  refine ⟨Z,hz,fun t ht' => ?_,?_⟩
  · rcases ht'.1.eq_or_lt with rfl|hl
    · rw [show Z a = (B:ℝ) from piecewise_eq_of_notMem _ _ _ (show a ∉ Ioi a from lt_irrefl _)]
      intro n hn
      have hu (j : ℕ) : early hk (right k (slice x a)) j ≤ 1 := by unfold early; split <;> norm_num
      have hh := Finset.sum_le_sum (s := Finset.range n) (fun i _ => hu i)
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hh
      linarith only [hh,show (n:ℝ) ≤ B by exact_mod_cast hn,Nat.cast_nonneg (α := ℝ) n]
    have hr' := hr (c-t) ⟨sub_le_sub_left ht'.2.le _,sub_lt_sub_left hl _⟩
    have hs : right k (slice x t) = left (slice x (c-t)) := by
      rw [right,slice,← liftProjection_iter,liftIter,zpow_one]; rfl
    rw [hs,show Z t = V t from piecewise_eq_of_mem _ _ _ (show t ∈ Ioi a from hl)]
    exact hr'
  have hl : a ≤ b := sub_nonneg.mp ((pw_pos _ _).le.trans hab)
  have hh : (∫ t in Ico a b, Z t) = ∫ t in Ico a b, V t := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ico.symm,setIntegral_congr_set Ioo_ae_eq_Ico.symm]
    exact setIntegral_congr_fun measurableSet_Ioo (fun t ht =>
      piecewise_eq_of_mem _ _ _ (show t ∈ Ioi a from ht.1))
  rw [hh]
  unfold V
  rw [setIntegral_congr_set Ico_ae_eq_Ioc,← intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_of_le (sub_le_sub_left hl _),
    setIntegral_congr_set Ico_ae_eq_Ioc.symm]
  rwa [he] at ht

variable {W V Z : ℝ → ℝ}

theorem best_pay (hk' : 0 ≤ k) (A B : ℕ) : Pay (best hk' A B) := by
  obtain ⟨C,hc⟩ := (scores k (High.price k) (High.continuous_price hk') (caps 3 A B)).bounded
  exact ⟨best_meas _ _ _,best_nn _ _ _,C,(best_nn hk' A B 0).trans (hc _),hc⟩

theorem slice_meas (x : ℝ) : Measurable (slice x) :=
  measurable_liftProjection.comp (measurable_const.prodMk measurable_id)

theorem mean_reimbursement (hab : a ≤ b) (hw : Pay W) (hv : Pay V) (hz : Pay Z)
    (hu : (∫ x in Ico a b, W x) ≤ 365*(b-a)) (hu' : (∫ x in Ico a b, V x) ≤ 365*(b-a))
    (hc : (∫ x in Ico a b, Z x) ≤ b-a) :
    IntegrableOn (fun x => reimbursement (W x) (V x) (Z x)) (Ico a b) ∧
    (∫ x in Ico a b, reimbursement (W x) (V x) (Z x)) ≤ 7850*(b-a) := by
  have hd := integrableOn_const (C := (1540*0.37:ℝ)) (s := Ico a b) (μ := volume)
    measure_Ico_lt_top.ne
  have h₁ := hw.int_on (S := Ico a b) (μ := volume) measure_Ico_lt_top.ne
  have h₂ := hv.int_on (μ := volume) (S := Ico a b) measure_Ico_lt_top.ne
  have h₃ := hz.int_on (μ := volume) (S := Ico a b) measure_Ico_lt_top.ne
  have hwv : IntegrableOn (fun x => W x + V x) (Ico a b) := h₁.add h₂
  have h₄ : IntegrableOn (fun x => 1540*0.37+0.603*(W x+V x)) (Ico a b) :=
    hd.add (hwv.const_mul 0.603)
  refine ⟨(h₄.add (h₃.const_mul 15240)).div_const _,?_⟩
  unfold reimbursement
  rw [integral_div,integral_add h₄ (h₃.const_mul 15240),integral_add hd (hwv.const_mul 0.603),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_add h₁ h₂,
    setIntegral_const,volume_real_Ico,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul,
    div_le_iff₀ (by norm_num : (0:ℝ)<2.077)]
  linarith only [hu,hu',hc,hab]

theorem on_cell (he : Early hk) (ht : Tests hk) (hk' : 0 ≤ k) (A B : ℕ)
    (x : ℝ) (hab : firstSize (base k) ≤ b-a) :
    (∫ t in Ico a b, best hk' A B (slice x t)) ≤ 7850*(b-a) := by
  obtain ⟨W,hw,hw',hu⟩ := he x a b hab A
  obtain ⟨V,hv,hv',hu'⟩ := he.reflect x hab B
  obtain ⟨Z,hz,hz',hc⟩ := ht.fund x A hab
  have hl : a ≤ b := sub_nonneg.mp ((pw_pos _ _).le.trans hab)
  obtain ⟨h₁,h₂⟩ := mean_reimbursement hl hw hv hz hu hu' hc
  apply le_trans _ h₂
  refine setIntegral_mono_on (((best_pay hk' A B).comp (slice_meas x)).int_on
    measure_Ico_lt_top.ne) h₁ measurableSet_Ico fun t h => ?_
  exact Estimate.best_le ⟨hw' t h,hv' t h,hz.nn t,hz' t h⟩ hk'

end StandardMapModerateThreshold.Decay
