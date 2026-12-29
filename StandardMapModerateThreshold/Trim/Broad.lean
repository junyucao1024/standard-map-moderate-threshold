module

public import StandardMapModerateThreshold.Trim.Remote

/-!
# A one-dimensional bound at a radius-three peak
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Trim.W

open Real Large MeasureTheory Set Charts OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z s t a b r L g p : ℝ}

/-- A unit-bounded entry and its admissible product with the adjacent coefficient. -/
def Allowed (a x : ℝ) : Prop := |x| ≤ 1 ∧ a*x ∈ Icc (-0.000036:ℝ) 2.000036

theorem Allowed.neg (h : Allowed a x) : Allowed (-a) (-x) := by simpa [Allowed] using h

theorem Allowed.pos (h : Allowed a x) (ha : 0.009 ≤ a) : -0.004 ≤ x := by
  by_contra! he
  linarith only [mul_le_mul_of_nonpos_right ha (by linarith only [he] : x ≤ 0),he,h.2.1]

theorem Allowed.product (hx : Allowed a x) : |a| *|x| ≤ 2.000036 := by
  rw [← abs_mul,abs_le]
  exact ⟨by linarith only [hx.2.1],hx.2.2⟩

def cap (y : ℝ) := 2.004 * Det.R 2 y

theorem Allowed.upper (hx : Allowed a x) (ha : |t| ≤ |a|+0.0013) : |x| ≤ cap t := by
  rw [cap,Det.R,mul_one_div,le_div_iff₀ (by positivity),mul_max_of_nonneg _ _ (abs_nonneg _)]
  refine max_le (by linarith only [hx.1]) ?_
  linarith only [hx.product,hx.1,mul_le_mul_of_nonneg_left ha (abs_nonneg x)]

/-- With the left coefficient fixed, the two left entries have the same
one-sided bound. The right entries only need individual bounds. -/
theorem Allowed.width (hx : Allowed a x) (hy : Allowed a y) (ha : |t| ≤ |a|+0.0013)
    (ht : 0.011 ≤ |t|) : |x-y| ≤ cap t + 0.004 := by
  have hc := abs_le.mp (hx.upper ha)
  have hd := abs_le.mp (hy.upper ha)
  have hv : 0.009 ≤ |a| := by linarith only [ht,ha]
  rw [abs_le]
  rcases le_abs.mp hv with h|h
  · constructor <;> linarith only [hx.pos h,hy.pos h,hc.2,hd.2]
  have h' : 0.009 ≤ -a := by linarith only [h]
  constructor <;> linarith only [hx.neg.pos h',hy.neg.pos h',hc.1,hd.1]

def band (r t : ℝ) := (Icc (-r) r).indicator (1 : ℝ → ℝ) t
def spread (t : ℝ) := 6.012*Det.R 2 t + 0.0041 + band 0.011 t

theorem band_nn : 0 ≤ band r t := indicator_nonneg (fun _ _ => zero_le_one) _

theorem band_mem (h : |t| ≤ r) : band r t = 1 := indicator_of_mem (abs_le.mp h) _

theorem spread_nn (t : ℝ) : 0 ≤ spread t :=
  add_nonneg (add_nonneg (mul_nonneg (by norm_num)
    (Det.R_pos (by norm_num) _).le) (by norm_num)) band_nn

theorem span {x' y' b' z' : ℝ}
    (h : |z-x-y| ≤ 0.00005) (h' : |z'-x'-y'| ≤ 0.00005)
    (hx : Allowed a x) (hx' : Allowed a x') (hy : Allowed b y) (hy' : Allowed b' y')
    (hr : |a| ≤ |b|) (hr' : |a| ≤ |b'|)
    (ha : |t| ≤ |a|+0.0013) : |z-z'| ≤ spread t := by
  have he : |z-z'| ≤ |x-x'| + |y-y'| + 0.0001 := by
    rw [abs_le]
    have hh := abs_le.mp h
    have hh' := abs_le.mp h'
    constructor <;> linarith only [hh,hh',le_abs_self (x-x'),neg_le_abs (x-x'),
      le_abs_self (y-y'),neg_le_abs (y-y')]
  apply he.trans
  unfold spread
  rcases le_or_gt 0.011 |t| with ht|ht
  · have h₀ := hx.width hx' ha ht
    have h₁ := hy.upper (show |t| ≤ |b|+0.0013 by linarith only [ha,hr])
    have h₂ := hy'.upper (show |t| ≤ |b'|+0.0013 by linarith only [ha,hr'])
    unfold cap at h₀ h₁ h₂
    linarith only [h₀,h₁,h₂,abs_sub y y',band_nn (r := 0.011) (t := t)]
  rw [band_mem ht.le,Det.R,max_eq_left (by linarith only [ht])]
  linarith only [abs_sub x x',hx.1,hx'.1,abs_sub y y',hy.1,hy'.1]

def slab (k s r L : ℝ) : Set Plane :=
  {p | |p.1| ≤ 2.00005 ∧ |p.2| ≤ L ∧ loc k 1 s r p.1 p.2 ∈ wide k ∧
    |v k (loc k 1 s r p.1 p.2) (-1)| ≤ |v k (loc k 1 s r p.1 p.2) 1|}

theorem slab_measurable (k s r L : ℝ) : MeasurableSet (slab k s r L) := by
  have h : Continuous (fun p : Plane => loc k 1 s r p.1 p.2) :=
    ((continuous_pt _ _ _).comp continuous_fst).prodMk ((continuous_pt _ _ _).comp continuous_snd)
  exact (measurableSet_le measurable_fst.abs measurable_const).inter
    ((measurableSet_le measurable_snd.abs measurable_const).inter
    ((((peak_measurable _ _ _ _).preimage h.measurable)).inter
      (measurableSet_le ((continuous_v k (-1)).comp h).abs.measurable
        ((continuous_v k 1).comp h).abs.measurable)))

theorem near_prev (k x s r a : ℝ) :
    v k (loc k 1 s r x a) (-1) = torusPotential k (pt k 1 r a) := by rw [v,prev]; rfl

theorem slab_width (hk : 1550 ≤ K k) (hs : Sign s) (hr : Sign r) (hL : L ≤ 24.01)
    (hx : (x,a) ∈ slab k s r L) (hy : (y,a) ∈ slab k s r L) : |x-y| ≤ spread a := by
  obtain ⟨h₁,ha,⟨f,hf⟩,ho⟩ := hx
  obtain ⟨h₂,_,⟨g,hg⟩,ho'⟩ := hy
  have hf' := pair_cap hf hk (c := -1) (.inr rfl)
  have hg' := pair_cap hg hk (c := -1) (.inr rfl)
  simp only [near_prev] at hf' hg' ho ho'
  refine span (close hk hs h₁ hf) (close hk hs h₂ hg) hf' hg'
    (pair_cap hf hk (c := 1) (.inl rfl)) (pair_cap hg hk (c := 1) (.inl rfl))
    ho ho' ?_
  rw [potential_at (by linarith only [hk]) Sign.one hr,one_mul]
  have ht := potential_diff hk Sign.one (show |a| ≤ 24.01 from ha.trans hL)
  have hu := abs_sub_abs_le_abs_sub a (Cert.potential (K k) (2*1) a)
  rw [abs_sub_comm a] at hu
  norm_num at ht hu ⊢
  linarith only [ht,hu]

end StandardMapModerateThreshold.Trim.W

/-!
## Integration on the chart with the smaller adjacent coefficient
-/

namespace StandardMapModerateThreshold.Trim.W

open Metric Real Large MeasureTheory Set Charts OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z s t a r L B : ℝ}

theorem band_int (L r : ℝ) : IntegrableOn (band r) (Icc (-L) L) :=
  (integrableOn_const measure_Icc_lt_top.ne).indicator measurableSet_Icc

theorem band_mean (hl : r ≤ L) (hr : 0 ≤ r) :
    (∫ t in Icc (-L) L, band r t) = 2*r := by
  unfold band
  rw [integral_indicator_one measurableSet_Icc,Measure.real,Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc (neg_le_neg hl) hl)]
  change volume.real (Icc (-r) r) = _
  rw [volume_real_Icc,max_eq_left (sub_nonneg.mpr (neg_le_self hr))]
  ring

def charge (L : ℝ) := 6.012 * (2*(1+log (L/2))) + 0.0041*(2*L) + 0.022

theorem spread_int (L : ℝ) :
    IntegrableOn spread (Icc (-L) L) ∧
    (2 ≤ L → (∫ t in Icc (-L) L, spread t) = charge L) := by
  let S := Icc (-L) L
  have h₁ : IntegrableOn (fun t => 6.012*Det.R 2 t) S :=
    ((Det.R_cont (by norm_num)).integrableOn_Icc).const_mul _
  have h₂ : IntegrableOn (fun t => 6.012*Det.R 2 t + 0.0041) S :=
    h₁.add (integrableOn_const measure_Icc_lt_top.ne)
  refine ⟨h₂.add (band_int _ _),fun hL => ?_⟩
  unfold spread
  have hn : -L ≤ L := by linarith only [hL]
  unfold S at h₁ h₂
  rw [integral_add h₂ (band_int _ _),
    integral_add h₁ (integrableOn_const measure_Icc_lt_top.ne),
    band_mean (by linarith only [hL]) (by norm_num),
    setIntegral_const,smul_eq_mul,volume_real_Icc,max_eq_left (sub_nonneg.mpr hn),
    integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hn,
    Det.R_range (by norm_num) hL,charge]
  ring

theorem volume_slab (hk : 1550 ≤ K k) (hs : Sign s) (hr : Sign r) (hl : 2 ≤ L) (hL : L ≤ 24.01) :
    volume (slab k s r L) ≤ ENNReal.ofReal (charge L) := by
  have h := spread_int L
  have hm : MeasurableSet (Icc (-L) L) := measurableSet_Icc
  have hn : 0 ≤ᵐ[volume] (Icc (-L) L).indicator spread :=
    Filter.Eventually.of_forall (indicator_nonneg fun x _ => spread_nn x)
  rw [← h.2 hl,Measure.volume_eq_prod,Measure.prod_apply_symm (slab_measurable k s r L),
    ← integral_indicator hm,ofReal_integral_eq_lintegral_ofReal (h.1.integrable_indicator hm) hn]
  apply lintegral_mono
  intro t
  dsimp only
  by_cases ht : t ∈ Icc (-L) L
  · rw [indicator_of_mem ht]
    apply (Real.volume_le_diam _).trans
    rw [ediam_le_iff]
    intro x hx y hy
    rw [edist_dist,Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (slab_width hk hs hr hL hx hy)
  have he : (fun x => (x,t)) ⁻¹' slab k s r L = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun _ hx => ht (abs_le.mp hx.2.1))
  rw [he,measure_empty]
  exact bot_le

theorem slab_cost (hk : 1550 ≤ K k) (hs : Sign s) (hr : Sign r) (hl : 2 ≤ L) (hL : L ≤ 24.01)
    (hc : 0 ≤ charge L) : cost k (patch k 1 s r (slab k s r L)) ≤ charge L := by
  have hp : 0 < K k := by linarith only [hk]
  have he := volume_slab hk hs hr hl hL
  refine (patch_measure hp Sign.one hs hr (slab_measurable k s r L)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)).trans ?_
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hc)

private theorem selected (hk : 1550 ≤ K k) (hl : 2 ≤ L) (hL : L ≤ 24.01)
    (hd : (L+2)^3 < (L-B)*14415000) {Z : Torus} (hz : Z ∈ wide k)
    (hb : |v k Z (-1)| ≤ B) (ho : |v k Z (-1)| ≤ |v k Z 1|) :
    Z ∈ four (fun s r => patch k 1 s r (slab k s r L)) := by
  have hv : |torusPotential k Z.1| ≤ 2.000036 := by
    obtain ⟨u,hu⟩ := hz
    exact center_cap hu hk
  have hp : 0 < K k := by linarith only [hk]
  rw [v,prev] at hb
  obtain ⟨s,hs,fx⟩ := nearest hp Z.1
  obtain ⟨r,hr,fa⟩ := nearest hp Z.2
  obtain ⟨x,he,hx⟩ := fx 1 Sign.one
  obtain ⟨a,hg,ha⟩ := fa 1 Sign.one
  rw [← he] at hv
  rw [← hg] at hb
  have he' : loc k 1 s r x a = Z := Prod.ext he hg
  have hx' : |x| ≤ 2.00005 := coordinate_bound hk Sign.one hs hx hv (by norm_num) (by norm_num)
    (by norm_num)
  have ha' := coordinate_bound hk Sign.one hr ha hb (by linarith only [hl]) (by linarith only [hL]) hd
  subst Z
  exact four_mem hs hr (mem_patch hk Sign.one hs hr (hx'.trans (by norm_num))
    (ha'.trans (by linarith only [hL])) ⟨hx',ha',hz,ho⟩)

theorem nearby_area (hk : 1550 ≤ K k) (hl : 2 ≤ L) (hL : L ≤ 24.01)
    (hd : (L+2)^3 < (L-B)*14415000) :
    scaled k (nearby k B) * π^2 ≤ 2 * charge L := by
  have hc : 0 ≤ charge L := by
    have hh := log_nonneg ((one_le_div (by norm_num : (0:ℝ)<2)).mpr hl)
    unfold charge
    positivity
  apply cost_four (S := fun s r => patch k 1 s r (slab k s r L))
  · rintro z ⟨hz,h⟩
    rcases le_total |v k z (-1)| |v k z 1| with ho|ho
    · exact .inl (selected hk hl hL hd hz (h.elim id (ho.trans ·)) ho)
    apply Or.inr
    apply selected hk hl hL hd (reverse hz)
    · rw [rev_v,neg_neg]
      exact h.elim (ho.trans ·) id
    rwa [rev_v,rev_v,neg_neg]
  intro s hs
  rw [two_mul]
  exact add_le_add (slab_cost hk hs hs hl hL hc) (slab_cost hk hs hs.neg hl hL hc)

end StandardMapModerateThreshold.Trim.W

/-!
## Radius-three mass and unweighted short-product costs
-/

namespace StandardMapModerateThreshold.Trim.W

open Real Large MeasureTheory Set Charts OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k z B : ℝ}

local notation "μ₀" => OAI.StandardMapEntropy.area

/-- Charge the two ordered slices by the reciprocal envelope and use
the tail estimate when both adjacent coefficients exceed 24. -/
theorem wide_bound (hK : 3130 ≤ K k) :
    amount (scale k*K k) (wide k) ≤ 5.7 := by
  have hk := preliminary hK
  have ht : wide k ⊆ nearby k 24 ∪ remote k 24 := by
    intro z hz
    rcases le_or_gt |v k z (-1)| 24 with h|h
    · exact .inl ⟨hz,.inl h⟩
    rcases le_or_gt |v k z 1| 24 with h'|h'
    · exact .inl ⟨hz,.inr h'⟩
    exact .inr ⟨hz,h.le,h'.le⟩
  have hp : 0 ≤ K k := by linarith only [hk]
  have hu := mul_nonneg (scale_pos hk).le hp
  have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(24.005/2)/(2^2*3))
  rw [log_div (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num),log_pow] at hh
  push_cast at hh
  have hc : charge 24.005 ≤ 43 := by
    unfold charge
    linarith only [hh,log_two_lt_d9,log_three_lt_d9]
  have hb : scaled k (nearby k 24) ≤ 8.74 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < π^2)
    have hv := nearby_area (B:=24) hk (by norm_num : (2:ℝ) ≤ 24.005)
      (by norm_num) (by norm_num)
    linarith only [hc,hv,pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 2]
  have he : amount (scale k * K k) (nearby k 24) ≤ 0.625 * scaled k (nearby k 24) := by
    rw [scaled,amount,sq,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (scale_upper hK) hp)
      measureReal_nonneg
  apply (amount_mono hu ht).trans ((amount_union hu _ _).trans _)
  linarith only [remote_bound hk,he,hb]

theorem radius_bound (hK : 3130 ≤ K k) :
    amount (scale k*K k) (R3 k) ≤ 5.7 := by
  have hk := preliminary hK
  exact (amount_mono (mul_nonneg (scale_pos hk).le (by linarith only [hk]))
    (widen hk)).trans (wide_bound hK)

theorem physical_all (hK : 3130 ≤ K k) (hu : K k ≤ 10000) :
    1550*K k * ((∫ z, Bond.physical k z ∂μ₀) + 11.095*(μ₀).real (chi k)) ≤
      27 + 4.095*5.7 + 7*0.4491 := by
  have hk := preliminary hK
  have he (S : Set Torus) : 1550*K k * (μ₀).real S ≤ amount (scale k*K k) S :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (scale_ge hk)
      (by linarith only [hk])) measureReal_nonneg
  exact (KernelMean.price_bound hk hu).trans (add_le_add
    (add_le_add_right (mul_le_mul_of_nonneg_left ((he _).trans (radius_bound hK)) (by norm_num)) _)
    (mul_le_mul_of_nonneg_left ((he _).trans (radius_five hK)) (by norm_num)))

end StandardMapModerateThreshold.Trim.W
