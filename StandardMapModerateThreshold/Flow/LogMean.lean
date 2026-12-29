module

public import StandardMapModerateThreshold.Flow.LogRows

/-!
# A clipped power on a subinterval of the density range
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal

variable {p : Row} {G : ℝ → ℝ} {T t k r D δ : ℝ} {S : Set ℝ}

theorem Row.Weights.point_pay (hw : p.Weights G) (hb : p.Budget) : Pay (p.point G) :=
  ⟨hw.high.meas.comp (measurable_const.max measurable_id),fun _ => hb.b0.trans (hw.frozen _).1,
   p.B,hw.high.cap,fun _ => (hw.frozen _).2⟩

theorem clipped_integral (hb : p.Budget) (hw : p.Weights (boost p.b T t))
    (hl : p.l ≤ T) (ht : t < 1) :
    (∫ u in Ioc 0 T, p.point (boost p.b T t) u - p.b) =
      (T*p.b-p.l * boost p.b T t p.l) * t / (1-t) := by
  let f := boost p.b T t
  have hT := hb.lpos.trans_le hl
  have hi : IntegrableOn (p.point f) (Ioc 0 T) := (hw.point_pay hb).int_on measure_Ioc_lt_top.ne
  have h₁ : EqOn (p.point f) (fun _ => f p.l) (Ioc 0 p.l) := by
    intro u hu; rw [Row.point,max_eq_left hu.2]
  have h₂ : EqOn (p.point f) f (Ioc p.l T) := by intro u hu; rw [Row.point,max_eq_right hu.1.le]
  have he : (∫ u in Ioc 0 T, p.point f u) =
      p.l * f p.l + (T*p.b-p.l*f p.l)/(1-t) := by
    rw [← Ioc_union_Ioc_eq_Ioc hb.lpos.le hl,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc (hi.mono_set (Ioc_subset_Ioc le_rfl hl))
      (hi.mono_set (Ioc_subset_Ioc hb.lpos.le le_rfl)),
      setIntegral_congr_fun measurableSet_Ioc h₁,setIntegral_congr_fun measurableSet_Ioc h₂,
      setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hb.lpos.le,smul_eq_mul]
    unfold f
    rw [boost_integral hb.lpos.le hl le_rfl ht, boost_high hT le_rfl]
  change (∫ u in Ioc 0 T, p.point f u - p.b) = (T*p.b-p.l*f p.l)*t/(1-t)
  rw [integral_sub hi (integrableOn_const measure_Ioc_lt_top.ne),he,
    setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hT.le,smul_eq_mul]
  have hh := (sub_pos.mpr ht).ne'
  generalize f p.l = y
  field_simp
  ring

theorem clipped_mean (hb : p.Budget) (hw : p.Weights (boost p.b T t))
    (hl : p.l ≤ T) (ht : t < 1)
    (hk : 1550 ≤ K k) (hd : Density k r D T) (hs : Window S) (hc : Cost k S δ) :
    (∫ x in S, p.frozen k r (boost p.b T t) x) ≤
      volume.real S * p.b + (D * ((T*p.b-p.l*boost p.b T t p.l)*t/(1-t))) * span S δ := by
  let G := boost p.b T t
  have hi := (hw.pay hb k r).int_on hs.vol
  have hf : IntegrableOn (fun x => p.frozen k r G x - p.b) S :=
    Integrable.sub hi (integrableOn_const hs.vol)
  have hg : IntegrableOn (fun u => p.point G u - p.b) (Ioc 0 T) :=
    Integrable.sub ((hw.point_pay hb).int_on measure_Ioc_lt_top.ne)
      (integrableOn_const measure_Ioc_lt_top.ne)
  have he := hd.on_range hk hs hc le_rfl le_rfl hf hg
    (fun u _ => sub_nonneg.mpr (hw.frozen u).1) (fun _ _ _ => le_rfl) (by
      intro x _ ht' hx
      have hy := (lt_of_not_ge fun hu => hx ⟨ht',hu⟩).le
      unfold Row.frozen Row.point G
      rw [boost_high (hb.lpos.trans_le hl) (hy.trans (le_max_right _ _)),sub_self])
  unfold G at he
  rw [integral_sub hi (integrableOn_const hs.vol),setIntegral_const,smul_eq_mul,
    clipped_integral hb hw hl ht] at he
  exact sub_le_iff_le_add'.mp he

theorem clipped_avg (hb : p.Budget) (hw : p.Weights (boost p.b T t))
    (hl : p.l ≤ T) (ht : t < 1) (ht0 : 0 ≤ t)
    (hk : 1550 ≤ K k) (hd : Density k r D T) (hs : Window S) (hc : Cost k S δ)
    (hδ : 0 ≤ δ) (hq : D*((T*p.b-p.l*p.floor)*t/(1-t)) ≤ p.q-p.b)
    (hω : (p.q-p.b)*δ ≤ p.ω) :
    (∫ x in S, p.frozen k r (boost p.b T t) x) ≤ p.q * volume.real S + p.ω := by
  have he := clipped_mean hb hw hl ht hk hd hs hc
  have hv := mul_le_mul_of_nonneg_left hw.left hb.lpos.le
  have hh := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hv (T*p.b)) ht0) (sub_nonneg.mpr ht.le))
      hd.pos.le).trans hq
  have hi := mul_le_mul_of_nonneg_right hh (span_nn S hδ)
  unfold span at he hi
  linarith only [hi,he,hω]

theorem marketB (hk : 10000 ≤ K k) : rowB.Market k (highScale k) GB := by
  have hk' : 1550 ≤ K k := by linarith only [hk]
  refine Row.high_market hk shapeB weightsB rfl rfl (by norm_num [rowB])
    (by norm_num [rowB,Row.width]) ?_
  intro S hs
  exact clipped_avg budgetB weightsB (by norm_num [rowB]) (by norm_num [τ]) (by norm_num [τ])
    hk' (wide_density hk) hs (cost hk' hs (le_refl δ₀)) delta_nn
    (by norm_num [rowB,τ]) (by norm_num [rowB,δ₀])

end StandardMapModerateThreshold.Flow

/-!
## The full-period logarithmic deficit and its exponential remainder
-/

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal

variable {k x u : ℝ}

def deficit (k x : ℝ) := log (M k) - log (A k x)

theorem deficit_le {c : ℝ} (hk : 1550 ≤ K k) (hs : M k / K k ≤ c + 0.30685) :
    IntegrableOn (deficit k) (Ioo 0 1) ∧ (∫ x in Ioo 0 1, deficit k x) ≤ c := by
  have h := potential_average (kick_pos hk)
  unfold OAI.StandardMapEntropy.area at h
  rw [integral_fun_fst (fun q => log |torusPotential k q|)] at h
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h
  rw [← UnitAddCircle.intervalIntegral_preimage 0,zero_add,← oo_eq zero_le_one] at h
  simp only [torusPotential,cosine_coe] at h
  change log (π*k) ≤ (∫ x in Ioo 0 1, log (A k x)) at h
  rw [show π*k = K k/2 by unfold K; ring] at h
  have hp : 1 < K k/2 := by linarith only [hk]
  have hi : IntegrableOn (fun x => log (A k x)) (Ioo 0 1) := by
    by_contra hn
    exact ((log_pos hp).trans_le h).ne' (integral_undef hn)
  have hl : 0 < K k := by linarith only [hk]
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  have hd := log_le_sub_one_of_pos (div_pos hm hl)
  rw [log_div hm.ne' hl.ne'] at hd
  rw [log_div hl.ne' (by norm_num)] at h
  refine ⟨Integrable.sub (integrableOn_const measure_Ioo_lt_top.ne) hi,?_⟩
  unfold deficit
  rw [integral_sub (integrableOn_const measure_Ioo_lt_top.ne) hi,setIntegral_const,smul_eq_mul,
    volume_real_Ioo,sub_zero,max_eq_left zero_le_one,one_mul]
  linarith only [h,hd,hs,log_two_lt_d9]

theorem deficit_period (hk : 10000 ≤ K k) :
    IntegrableOn (deficit k) (Ioo 0 1) ∧ (∫ x in Ioo 0 1, deficit k x) ≤ 0.694 := by
  apply deficit_le (by linarith only [hk])
  rw [div_le_iff₀ (by linarith only [hk] : 0 < K k),M_eq]
  linarith only [hk]

theorem ratio (hk : 10000 ≤ K k) (hx : 0 < rad k (highScale k) x) :
    deficit k x = log (10000 / rad k (highScale k) x) := by
  have hr := zero_lt_one.trans_le (scale_high hk)
  have ha : 0 < A k x := by simpa using (lt_div_iff₀ hr).mp hx
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  unfold deficit
  rw [← log_div hm.ne' ha.ne',rad,highScale]
  congr 1
  field_simp

theorem five_power : (5:ℝ)^τ ≤ 1.1284 := by
  have hh := power_box (m := 1) (T := 5) (u := 1) (l := 1) (h := 1.1284)
    1000000 5 1 1000000 1128400 (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  simpa [boost,τ,max_eq_right (by norm_num : (1:ℝ) ≤ 5)] using hh.2

theorem secant (hx : 0 ≤ x) (hl : x ≤ log 5) :
    exp (x * τ) ≤ 1 + 0.08*x := by
  have ht : 0 < τ := by norm_num [τ]
  have hz := log_pos (by norm_num : (1:ℝ) < 5)
  have he : exp (log 5 * τ) ≤ 1.1284 := by
    rw [← rpow_def_of_pos (by norm_num : (0:ℝ) < 5)]
    exact five_power
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_mul,exp_zero,mul_zero,add_zero]
  have hs := convexOn_exp.secant_mono (mem_univ 0) (mem_univ (x*τ))
    (mem_univ (log 5*τ)) (mul_pos h ht).ne' (mul_pos hz ht).ne'
    (mul_le_mul_of_nonneg_right hl ht.le)
  rw [exp_zero,sub_zero,sub_zero] at hs
  have hh : (exp (log 5 * τ)-1)/(log 5*τ) ≤ 16/15 := by
    rw [div_le_iff₀ (mul_pos hz ht),τ]
    unfold τ at he
    linarith only [he,log_five_gt_d9]
  have hc := (div_le_iff₀ (mul_pos h ht)).mp (hs.trans hh)
  unfold τ at hc ⊢
  linarith only [hc]

def tail (u : ℝ) := GA u - GA 2000 - (0.92683*τ)*(log 2000 - log u)

theorem GA_top : GA 2000 = 0.92683 * 5^τ := by
  rw [GA,boost_low (by norm_num) (by norm_num),show (10000:ℝ)/2000 = 5 by norm_num]

theorem tail_nn (hu : u ∈ Ioc (0:ℝ) 2000) : 0 ≤ tail u := by
  have hh : (10000:ℝ)/u = 5 * (2000/u) := by ring
  have hp := log_le_log hu.1 hu.2
  have h₁ : 0 ≤ (log 2000 - log u)*τ :=
    mul_nonneg (sub_nonneg.mpr hp) (by norm_num [τ])
  have h₂ := Real.add_one_le_exp ((log 2000 - log u)*τ)
  have h₃ := le_mul_of_one_le_left (sub_nonneg.mpr (by linarith only [h₁,h₂] :
      1 ≤ exp ((log 2000 - log u)*τ))) (one_le_rpow (by norm_num : (1:ℝ) ≤ 5)
        (by norm_num [τ] : 0 ≤ τ))
  rw [tail,GA_top,GA,boost_low hu.1 (by linarith only [hu.2]),hh,
    mul_rpow (by norm_num) (div_nonneg (by norm_num) hu.1.le),
    rpow_def_of_pos (div_pos (by norm_num) hu.1),log_div (by norm_num) hu.1.ne']
  linarith only [h₂,h₃]

theorem tail_formula :
    IntegrableOn tail (Ioc 0 2000) ∧
    (∫ u in Ioc 0 2000, tail u) = 2000 * (GA 2000*τ/(1-τ) - 0.92683*τ) := by
  have hi : IntegrableOn GA (Ioc 0 2000) :=
    boost_integrable le_rfl (by norm_num) (by norm_num [τ]) _
  have hl : IntegrableOn log (Ioc 0 2000) := intervalIntegral.intervalIntegrable_log'.1
  have h₁ : IntegrableOn (fun u => GA u - GA 2000) (Ioc 0 2000) :=
    Integrable.sub hi (integrableOn_const measure_Ioc_lt_top.ne)
  have h₂ : IntegrableOn (fun u => log 2000 - log u) (Ioc 0 2000) :=
    Integrable.sub (integrableOn_const measure_Ioc_lt_top.ne) hl
  refine ⟨Integrable.sub h₁ (Integrable.const_mul h₂ _),?_⟩
  have he : (∫ u in Ioc 0 2000, GA u) = (2000*GA 2000)/(1-τ) := by
    unfold GA
    rw [boost_integral le_rfl (by norm_num) (by norm_num) (by norm_num [τ]),zero_mul,sub_zero]
  unfold tail
  rw [integral_sub h₁ (Integrable.const_mul h₂ _),integral_sub hi (integrableOn_const
      measure_Ioc_lt_top.ne),he,integral_const_mul,
    integral_sub (integrableOn_const measure_Ioc_lt_top.ne) hl,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2000) (f := log),
    integral_log,volume_real_Ioc,sub_zero,max_eq_left (by norm_num),log_zero]
  unfold τ
  ring

theorem tail_limit : (∫ u in Ioc 0 2000, tail u) ≤ 2000*(0.92683*1.1284*0.075/0.925 -
    0.92683*0.075) := by
  rw [tail_formula.2,GA_top]
  have he := five_power
  unfold τ at he ⊢
  rw [show (1:ℝ)-0.075=0.925 by norm_num]
  gcongr

theorem GA_small (hu : u ∈ Ioc (0:ℝ) 2000) :
    GA u - 0.92683 * (1 + 0.08*log (10000/u)) ≤ tail u := by
  have hl : log 2000 ≤ log 10000 := log_le_log (by norm_num) (by norm_num)
  have h := log_le_log hu.1 hu.2
  have he : log 10000 = log 5 + log 2000 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [tail,GA_top,log_div (by norm_num) hu.1.ne']
  have hv := five_power
  unfold τ at hv ⊢
  linarith only [h,he,hv,log_five_gt_d9]

theorem GA_large (hu : 2000 ≤ u) (hv : u ≤ 10000) :
    GA u - 0.92683 * (1 + 0.08*log (10000/u)) ≤ 0 := by
  have hp : 0 < u := by linarith only [hu]
  have hi := log_nonneg ((one_le_div hp).mpr hv)
  have hj : log (10000/u) ≤ log 5 := log_le_log (div_pos (by norm_num) hp)
    ((div_le_iff₀ hp).mpr (by linarith only [hu]))
  rw [GA,boost_low hp hv,rpow_def_of_pos (div_pos (by norm_num) hp)]
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (secant hi hj) (by norm_num))

theorem avgA (hk : 10000 ≤ K k) :
    (∫ x in Ioo 0 1, rowA.frozen k (highScale k) GA x) ≤ rowA.q := by
  let S := Ioo (0:ℝ) 1
  let r := highScale k
  let c := (0.92683:ℝ)
  let f := fun x => rowA.frozen k r GA x - c * (1 + 0.08 * deficit k x)
  have hk' : 1550 ≤ K k := by linarith only [hk]
  have hw : Window S := window_Ioo _ _
  have hi := (weightsA.pay budgetA k r).int_on hw.vol
  obtain ⟨hj,hh⟩ := deficit_period hk
  have ht : IntegrableOn (fun x => 1 + 0.08 * deficit k x) S :=
    Integrable.add (integrableOn_const hw.vol) (Integrable.const_mul hj _)
  have hf : IntegrableOn f S := Integrable.sub hi (Integrable.const_mul ht _)
  have he (x : ℝ) (hx : 0 < rad k r x) :
      f x ≤ GA (rad k r x) - 0.92683 * (1+0.08*log (10000 / rad k r x)) := by
    unfold f Row.frozen Row.point
    rw [ratio hk hx]
    exact sub_le_sub_right (boost_anti (by norm_num) (by norm_num) (by norm_num [τ])
      hx (le_max_right _ _)) _
  have hq := (wide_density hk).on_range hk' hw (cost_period hk') le_rfl le_rfl hf
    tail_formula.1 (fun _ hu => tail_nn hu) (fun x _ hx => (he x hx.1).trans (GA_small hx))
    (fun x _ hp hx => (he x hp).trans (GA_large
      (lt_of_not_ge (fun hv => hx ⟨hp,hv⟩)).le (high_cap hk _)))
  unfold f S at hq
  rw [integral_sub hi (Integrable.const_mul ht _),integral_const_mul,
    integral_add (integrableOn_const hw.vol) (Integrable.const_mul hj _),
    setIntegral_const,smul_eq_mul,volume_real_Ioo,sub_zero,max_eq_left zero_le_one,
    integral_const_mul,span_period,mul_one] at hq
  change (∫ x in Ioo 0 1, rowA.frozen k r GA x) ≤ 0.98045
  unfold c at hq
  linarith only [hq,hh,tail_limit]

theorem periodic_charge {f : ℝ → ℝ} {C : ℝ} (hf : Pay f) (hp : Function.Periodic f 1)
    (hc : 0 ≤ C) (hu : (∫ x in Ioo 0 1, f x) ≤ C) {S : Set ℝ} (hw : Window S) :
    (∫ x in S, f x) ≤ C * (volume.real S + 1) := by
  obtain ⟨a,b,hab,rfl⟩ := hw.as_interval
  rw [volume_real_Ioo,max_eq_left (sub_nonneg.mpr hab),oo_eq hab]
  rw [oo_eq zero_le_one] at hu
  have hs (n : ℕ) : (∫ x in a..a+n, f x) ≤ C*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,← intervalIntegral.integral_add_adjacent_intervals
        (hf.interval _ _) (hf.interval _ _),hp.intervalIntegral_add_eq (a+n) 0,zero_add,mul_add,mul_one]
      exact add_le_add ih hu
  let n := ⌈b-a⌉₊
  have he : b ≤ a+n := by linarith only [show b-a ≤ (n:ℝ) from Nat.le_ceil _]
  apply le_trans (intervalIntegral.integral_mono_interval le_rfl hab he
    (Eventually.of_forall hf.nn) (hf.interval _ _))
  exact (hs n).trans (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (sub_nonneg.mpr hab)).le hc)

theorem average_periodic {p : Row} {G : ℝ → ℝ} {r : ℝ} {S : Set ℝ}
    (hb : p.Budget) (hw : p.Weights G)
    (hp : (∫ x in Ioo 0 1, p.frozen k r G x) ≤ p.q) (hs : Window S) :
    (∫ x in S, p.frozen k r G x) ≤ p.q * volume.real S + (p.q-p.b) := by
  let f := p.frozen k r G
  have hf := hw.pay hb k r
  have hg : Pay (fun x => f x - p.b) :=
    ⟨hf.meas.sub measurable_const,fun x => sub_nonneg.mpr (hw.frozen _).1,p.B,hw.high.cap,
      fun x => (sub_le_self _ hb.b0).trans (hw.frozen _).2⟩
  have he : Function.Periodic (fun x => f x - p.b) 1 := by
    intro x
    have hh : rad k r (x+1) = rad k r x := by simpa using rad_period k r x 1
    simp only [f,Row.frozen,hh]
  have hi : (∫ x in Ioo 0 1, f x - p.b) ≤ p.q-p.b := by
    rw [integral_sub (hf.int_on measure_Ioo_lt_top.ne) (integrableOn_const measure_Ioo_lt_top.ne),
      setIntegral_const,volume_real_Ioo,sub_zero,max_eq_left zero_le_one,one_smul]
    exact sub_le_sub_right hp _
  have hj := periodic_charge hg he (sub_nonneg.mpr hb.bq) hi hs
  unfold f at hj
  rw [integral_sub (hf.int_on hs.vol) (integrableOn_const hs.vol),setIntegral_const,smul_eq_mul] at hj
  linarith only [hj]

theorem marketA (hk : 10000 ≤ K k) : rowA.Market k (highScale k) GA := by
  refine Row.high_market hk shapeA weightsA rfl rfl (by norm_num [rowA])
    (by norm_num [rowA,Row.width]) ?_
  intro S hs
  rw [show rowA.ω = rowA.q-rowA.b by norm_num [rowA]]
  exact average_periodic budgetA weightsA (avgA hk) hs

end StandardMapModerateThreshold.Flow
