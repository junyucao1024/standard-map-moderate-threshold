module

public import StandardMapModerateThreshold.Trim.Price
public import StandardMapModerateThreshold.KernelMean.Average

/-!
# The smaller of the first two moduli at a radius-three peak
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Trim.W

open Real Large MeasureTheory Set Charts OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x z s a r B : ℝ} {i : ℕ}
variable {Z : Torus} {u : Field} {c : ℤ}

abbrev ShortField (k : ℝ) (Z : Torus) (u : Field) :=
  Admissible k Z u 3 3 (fun _ => tolerance k)

theorem residual_cap (hk : 1550 ≤ K k) : tolerance k ≤ 0.000036 := tolerance_cap hk

theorem reverse (h : Z ∈ wide k) : rev k Z ∈ wide k := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun i => f (-i),by simpa using hf.1,fun i hl hr =>
    hf.2.1 _ (by omega) (by omega),?_⟩
  intro i hl hr
  rw [residual,rev_v,show -(i-1) = -i+1 by omega,show -(i+1) = -i-1 by omega,
    sub_right_comm]
  exact hf.2.2 _ (by omega) (by omega)

theorem center (h : ShortField k Z u) :
    |torusPotential k Z.1-u (-1)-u 1| ≤ tolerance k := by
  have he := h.2.2 0 (by decide) (by decide)
  rwa [residual,h.1,mul_one,zero_sub,zero_add,v,q_zero] at he

theorem first (h : ShortField k Z u) (hi : Direction c) :
    |v k Z c * u c-1-u (c*2)| ≤ tolerance k := by
  have he := h.2.2 c (by rcases hi with rfl|rfl <;> decide)
    (by rcases hi with rfl|rfl <;> decide)
  rcases hi with rfl|rfl
  · rwa [residual,sub_self,h.1,show (1:ℤ)+1 = 1*2 by rfl] at he
  rwa [residual,neg_add_cancel,h.1,show (-1:ℤ)-1 = (-1)*2 by rfl,sub_right_comm] at he

theorem second (h : ShortField k Z u) (hi : Direction c) :
    |v k Z (c*2) * u (c*2) - u c - u (c*3)| ≤ tolerance k := by
  have he := h.2.2 (c*2) (by rcases hi with rfl|rfl <;> decide)
    (by rcases hi with rfl|rfl <;> decide)
  rcases hi with rfl|rfl
  · exact he
  rw [sub_right_comm]
  exact he

theorem pair_cap (h : ShortField k Z u) (hk : 1550 ≤ K k) (hi : Direction c) :
    |u c| ≤ 1 ∧ v k Z c*u c ∈ Icc (-0.000036:ℝ) 2.000036 := by
  refine ⟨h.2.1 _ (by rcases hi with rfl|rfl <;> decide) (by rcases hi with rfl|rfl <;> decide),?_⟩
  have he := abs_le.mp ((first h hi).trans (residual_cap hk))
  have hu := abs_le.mp (h.2.1 (c*2) (by rcases hi with rfl|rfl <;> decide)
    (by rcases hi with rfl|rfl <;> decide))
  exact ⟨by linarith only [he.1,hu.1],by linarith only [he.2,hu.2]⟩

theorem center_cap (h : ShortField k Z u) (hk : 1550 ≤ K k) :
    |torusPotential k Z.1| ≤ 2.000036 := by
  have he := abs_le.mp ((center h).trans (residual_cap hk))
  have hl := abs_le.mp (pair_cap h hk (c := -1) (.inr rfl)).1
  have hr := abs_le.mp (pair_cap h hk (c := 1) (.inl rfl)).1
  rw [abs_le]
  constructor <;> linarith only [he,hl,hr]

theorem close (hk : 1550 ≤ K k) (hs : Sign s)
    (hx : |x| ≤ 2.00005) (h : ShortField k (loc k 1 s r x a) u) :
    |x-u (-1)-u 1| ≤ 0.00005 := by
  have he := (center h).trans (residual_cap hk)
  change |torusPotential k (pt k 1 s x) - _ - _| ≤ _ at he
  rw [potential_at (by linarith only [hk]) Sign.one hs,one_mul] at he
  have hm := potential_diff hk Sign.one hx
  norm_num at hm he
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he,hm,
    le_abs_self (Cert.potential (K k) 2 x - x),neg_le_abs (Cert.potential (K k) 2 x - x)]

def nearby (k B : ℝ) := {z ∈ wide k | |v k z (-1)| ≤ B ∨ |v k z 1| ≤ B}

end StandardMapModerateThreshold.Trim.W

/-!
## Selecting the more expensive of the two readings
-/

namespace StandardMapModerateThreshold.Trim.W

open Large Metric
open scoped ENNReal
open Real Set MeasureTheory intervalIntegral OAI.StandardMapEntropy Low Charts

variable {k x a b p s : ℝ}
variable {R : ℝ}

def slack (k : ℝ) := 0.584 * tolerance k

theorem slack_nn (hk : 1550 ≤ K k) : 0 ≤ slack k := by
  have hm := zero_lt_one.trans (Det.base_one hk)
  unfold slack tolerance
  positivity

def strip (k s R : ℝ) : Set Plane :=
  {z | z.1 ∈ Charts.unitInterval ∧ z.2 ∈ Ioc (0:ℝ) 1 ∧ window k s z.1 ∧
    R ≤ A k z.2 ∧ 12 ≤ A k (phi k z.1 - z.2) ∧ |defect k z.2 z.1| ≤ 2 * (E k s z.2 + slack k)}

def trace (k s R : ℝ) := project '' strip k s R

theorem strip_measurable (k s R : ℝ) : MeasurableSet (strip k s R) := by
  have hc := (cont_V k).measurable
  have ha := (cont_A k).measurable
  have hp := (cont_phi k).measurable
  have hf : Measurable (fun z : Plane => defect k z.2 z.1) :=
    ((hc.comp measurable_fst).sub (measurable_const.div (hc.comp measurable_snd))).sub
      (measurable_const.div (hc.comp ((hp.comp measurable_fst).sub measurable_snd)))
  exact (measurable_fst measurableSet_Ioc).inter ((measurable_snd measurableSet_Ioc).inter
    ((measurableSet_le ((continuous_coord k 1 s).measurable.comp measurable_fst).abs
      measurable_const).inter ((measurableSet_le measurable_const (ha.comp measurable_snd)).inter
        ((measurableSet_le measurable_const
          (ha.comp ((hp.comp measurable_fst).sub measurable_snd))).inter
          (measurableSet_le hf.abs (measurable_const.mul (((E_cont k s).measurable.comp measurable_snd).add measurable_const)))))))

variable {z : Torus}

theorem mem_trace (hx : (x : OAI.StandardMapEntropy.Circle) = z.1)
    (hp : (p : OAI.StandardMapEntropy.Circle) = z.2) (hx' : x ∈ Charts.unitInterval)
    (hp' : p ∈ Ioc (0:ℝ) 1) (hw : window k s x) (hl : R ≤ |v k z (-1)|)
    (hr : 12 ≤ |v k z 1|) (hg : |gap k z| ≤ 2 * (E k s p + slack k)) : z ∈ trace k s R := by
  obtain ⟨h₀,h₁,h₂⟩ := real_defect hx hp k
  refine ⟨(x,p),⟨hx',hp',hw,?_,?_,?_⟩,Prod.ext hx hp⟩
  · change R ≤ |V k p|; rw [h₁]; exact hl
  · change 12 ≤ |V k (phi k x-p)|; rw [h₂]; exact hr
  change |defect k p x| ≤ _
  rw [defect,h₀,h₁,h₂]
  exact hg

def rise (k s p : ℝ) := Large.height k s 1 p + 4.02*slack k / Γ k

theorem rise_nonneg (hk : 1550 ≤ K k) (s p : ℝ) : 0 ≤ rise k s p := by
  have hp : 0 < K k := by linarith only [hk]
  exact add_nonneg (height_nonneg zero_le_one hp _ _)
    (div_nonneg (mul_nonneg (by norm_num) (slack_nn hk)) (Γ_pos hp).le)

theorem finite_support (k R : ℝ) : volume (support k R) ≠ ∞ :=
  ne_top_of_le_ne_top (measure_Ioc_lt_top (μ:=volume) (a:=(0:ℝ)) (b:=1)).ne (measure_mono inter_subset_left)

theorem rise_integrable (k s R : ℝ) : IntegrableOn (rise k s) (support k R) :=
  (height_integrable k s R 1).add (integrableOn_const (finite_support k R))

theorem strip_width (hk : 1550 ≤ K k) (hs : Sign s)
    (hx : (x,p) ∈ strip k s R) (ha : (a,p) ∈ strip k s R) : |x-a| ≤ rise k s p := by
  obtain ⟨_,_,hx,_,hl,hx'⟩ := hx
  obtain ⟨_,_,ha,_,hr,ha'⟩ := ha
  have hd := width hk hs hx ha hl hr hx' ha'
  change Γ k * |x-a| ≤ 4.02 * (E k s p + slack k) at hd
  rw [rise,Large.height,div_mul_eq_mul_div,← add_div,le_div_iff₀ (Γ_pos (by linarith : 0 < K k))]
  unfold E at hd
  linarith only [hd]

theorem strip_section (hk : 1550 ≤ K k) (hs : Sign s) (p : ℝ) :
    volume ((fun x => (x,p)) ⁻¹' strip k s R) ≤
      ENNReal.ofReal ((support k R).indicator (rise k s) p) := by
  by_cases h : p ∈ support k R
  · rw [indicator_of_mem h]
    apply (Real.volume_le_diam _).trans
    rw [ediam_le_iff]
    intro x hx a ha
    rw [edist_dist,Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (strip_width hk hs hx ha)
  have he : (fun x => (x,p)) ⁻¹' strip k s R = ∅ := eq_empty_iff_forall_notMem.mpr
    fun _ hx => h ⟨hx.2.1,hx.2.2.2.1⟩
  rw [he,measure_empty]
  exact bot_le

theorem strip_volume (hk : 1550 ≤ K k) (hs : Sign s) :
    volume (strip k s R) ≤ ENNReal.ofReal (∫ p in support k R, rise k s p) := by
  have hm := support_measurable k R
  have hi := (rise_integrable k s R).integrable_indicator hm
  have hn : 0 ≤ᵐ[volume] (support k R).indicator (rise k s) := Filter.Eventually.of_forall
    (indicator_nonneg (fun p _ => rise_nonneg hk s p))
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm (strip_measurable k s R),
    ← MeasureTheory.integral_indicator hm,ofReal_integral_eq_lintegral_ofReal hi hn]
  exact lintegral_mono (strip_section (R := R) hk hs)

theorem trace_area (hk : 1550 ≤ K k) (hs : Sign s) :
    area.real (trace k s R) ≤ ∫ p in support k R, rise k s p := by
  have h : strip k s R ⊆ cell 0 := by
    rintro z ⟨hx,hp,_⟩
    exact ⟨hx,by simpa using hp⟩
  rw [Measure.real,trace,project_measure_cell (strip_measurable k s R) h]
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top (strip_volume (R := R) hk hs)).trans_eq
  exact ENNReal.toReal_ofReal (setIntegral_nonneg (support_measurable k R)
    (fun p _ => rise_nonneg hk s p))

theorem allowance (hk : 1550 ≤ K k) : scale k * (4.02 * slack k) ≤ 0.131 := by
  have hm := zero_lt_one.trans (Det.base_one hk)
  rw [slack,tolerance,← one_div,← mul_div_assoc,← mul_div_assoc,
    ← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 18*M k)]
  have hs : scale k ≤ M k := (scale_le k).trans (by rw [M_eq]; linarith only)
  linarith only [hm,hs]

theorem trace_price (hk : 1550 ≤ K k) (hs : Sign s) {C : ℝ}
    (hd : Large.charge k (lift k 1 s 0) (support k R) ≤ C) :
    2*π*amount (scale k * K k) (trace k s R) ≤ 6.1104*C + 0.131 := by
  have hi := trace_area (R := R) hk hs
  change OAI.StandardMapEntropy.area.real (trace k s R) ≤ ∫ p in support k R, rise k s p at hi
  have hg : 0 < Γ k := Γ_pos (by linarith only [hk])
  have hw : volume.real (support k R) ≤ 1 := by
    apply (measureReal_mono inter_subset_left (measure_Ioc_lt_top (μ:=volume) (a:=(0:ℝ)) (b:=1)).ne).trans
    simp
  have hh : (∫ _p in support k R, 4.02*slack k / Γ k) ≤ 4.02*slack k / Γ k := by
    rw [setIntegral_const,smul_eq_mul]
    exact mul_le_of_le_one_left
      (div_nonneg (mul_nonneg (by norm_num) (slack_nn hk)) hg.le) hw
  unfold rise at hi
  rw [integral_add (height_integrable k s R 1) (integrableOn_const (finite_support k R))] at hi
  have hh' := hi.trans (add_le_add_right hh _)
  unfold Large.height at hh'
  rw [MeasureTheory.integral_const_mul,div_mul_eq_mul_div,← add_div,le_div_iff₀ hg] at hh'
  have hp := scale_pos hk
  have ht := mul_le_mul_of_nonneg_left hh' hp.le
  change scale k * (∫ p in support k R, density k (lift k 1 s 0) p) ≤ _ at hd
  have he : 2*π*amount (scale k * K k) (trace k s R) = scale k *
      (OAI.StandardMapEntropy.area.real (trace k s R) * Γ k) := by
    unfold amount Γ
    ring
  linarith only [he,ht,hd,allowance hk]

theorem both_bound (hk : 1550 ≤ K k) {T : Set Torus}
    (ht : T ⊆ both k (trace k 1 R ∪ trace k (-1) R)) {C D : ℝ}
    (h : ∀ s, Sign s → Large.charge k (lift k 1 s 0) (support k R) ≤ C)
    (hD : 0 ≤ D) (hC : 4*(6.1104*C + 0.131) ≤ 2*3.1415*D) :
    amount (scale k * K k) T ≤ D := by
  have hc := mul_nonneg (scale_pos hk).le (by linarith only [hk] : 0 ≤ K k)
  apply (amount_mono hc ht).trans ((amount_both hc _ _).trans _)
  apply (mul_le_mul_of_nonneg_left (amount_union hc _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*π)
  linarith only [hC, trace_price hk Sign.one (h 1 Sign.one),
    trace_price hk Sign.negOne (h _ Sign.negOne),mul_le_mul_of_nonneg_right pi_gt_d4.le hD,hD]

end StandardMapModerateThreshold.Trim.W

/-!
## Precision needed when both neighbors are large
-/

namespace StandardMapModerateThreshold.Trim.W

open Real Large MeasureTheory Set Charts OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z s t a B p d : ℝ}
variable {Z : Torus} {u : Field} {c : ℤ}

theorem small_entry (h : ShortField k Z u) (hk : 1550 ≤ K k)
    (hi : Direction c) (ha : 12 ≤ |v k Z c|) : |u c| ≤ 0.167 := by
  have hv := (pair_cap h hk hi).2
  have he : |v k Z c| * |u c| ≤ 2.000036 := by
    rw [← abs_mul,abs_le]
    exact ⟨by linarith only [hv.1],hv.2⟩
  linarith only [he,mul_le_mul_of_nonneg_right ha (abs_nonneg (u c))]

theorem small_center (h : ShortField k Z u) (hk : 1550 ≤ K k)
    (hl : 12 ≤ |v k Z (-1)|) (hr : 12 ≤ |v k Z 1|) :
    |torusPotential k Z.1| ≤ 0.335 := by
  have hh := abs_le.mp ((center h).trans (residual_cap hk))
  have h₁ := abs_le.mp (small_entry h hk (.inr rfl) hl)
  have h₂ := abs_le.mp (small_entry h hk (.inl rfl) hr)
  rw [abs_le]
  constructor <;> linarith only [hh,h₁,h₂]

theorem remote_chart (h : ShortField k Z u) (hk : 1550 ≤ K k)
    (hl : 12 ≤ |v k Z (-1)|) (hr : 12 ≤ |v k Z 1|) :
    ∃ s x : ℝ, Sign s ∧ x ∈ Charts.unitInterval ∧ window k s x ∧
      (x : OAI.StandardMapEntropy.Circle) = Z.1 := by
  have hp : 0 < K k := by linarith only [hk]
  obtain ⟨s,hs,hx⟩ := nearest hp Z.1
  obtain ⟨t,he,ht⟩ := hx _ Sign.one
  have hb := small_center h hk hl hr
  rw [← he] at hb
  have hw : |t| ≤ 0.34 := coordinate_bound hk Sign.one hs ht hb
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨s,lift k 1 s t,hs,lift_mem hk Sign.one hs (hw.trans (by norm_num)),
    by rw [window,coord_lift Sign.one hs hp]; exact hw,he⟩

private theorem reciprocal (ha : 12 ≤ |a|) {ε : ℝ} (he : |a*x-1-y| ≤ ε)
    (hy : max 1 |d| * |y| ≤ 1.51) :
    |x-1/a| + ε/2 ≤ 1.52*(W a*W d) + 0.584*ε := by
  have hp : 1 ≤ |a| := by linarith only [ha]
  have ha' : 0 < |a| := zero_lt_one.trans_le hp
  have hi : |a| * |x-1/a| ≤ |y| + ε := by
    rw [← abs_mul,mul_sub,mul_div_cancel₀ _ (abs_pos.mp ha'),abs_le]
    rw [abs_le] at he
    constructor <;> linarith only [he,le_abs_self y,neg_le_abs y]
  have hD : 0 < max 1 |d| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hn := (abs_nonneg _).trans he
  have hl : |y| ≤ 1.52 * W d := by
    rw [W,← mul_div_assoc,le_div_iff₀ hD]
    linarith only [hy]
  rw [W,max_eq_right hp]
  apply le_of_mul_le_mul_left _ ha'
  rw [mul_add |a| (1.52*_ ),mul_left_comm |a| (1.52:ℝ),← mul_assoc |a|,mul_one_div_cancel ha'.ne']
  linarith only [hi,hl,mul_le_mul_of_nonneg_right ha hn,hn]

theorem remote_entry (hk : 1550 ≤ K k) (hs : Sign s) (h : ShortField k Z u)
    (hi : Direction c) (hv : 12 ≤ |v k Z c|)
    (hx : (x : OAI.StandardMapEntropy.Circle) = Z.1) (hw : window k s x)
    (hp : (p : OAI.StandardMapEntropy.Circle) = q k Z c) :
    |u c - 1/v k Z c| + tolerance k/2 ≤ E k s p + slack k := by
  have h₁ := first h hi
  have h₂ := (second h hi).trans (residual_cap hk)
  have hu : |u (c*3)| ≤ 1 := h.2.1 _ (by rcases hi with rfl|rfl <;> decide)
    (by rcases hi with rfl|rfl <;> decide)
  have hy : |u (c*2)| ≤ 1 := h.2.1 _ (by rcases hi with rfl|rfl <;> decide)
    (by rcases hi with rfl|rfl <;> decide)
  have ht : |v k Z (c*2)| * |u (c*2)| ≤ 1.168 := by
    rw [← abs_mul,abs_le]
    constructor <;> linarith only [abs_le.mp h₂,abs_le.mp hu,abs_le.mp (small_entry h hk hi hv)]
  rw [two_step k hi hx hp] at ht
  have he : v k Z c = V k p := by rw [v,← hp]; rfl
  rw [he] at h₁ hv ⊢
  apply reciprocal hv h₁
  rw [max_mul_of_nonneg _ _ (abs_nonneg _),one_mul]
  have hh := mul_le_mul_of_nonneg_right (delta (by linarith only [hk]) hs hw p)
    (abs_nonneg (u (c*2)))
  unfold A at hh
  exact max_le (by linarith only [hy]) (by linarith only [ht,hy,hh])

def remote (k B : ℝ) := {z ∈ wide k | B ≤ |v k z (-1)| ∧ B ≤ |v k z 1|}

theorem remote_cover (hk : 1550 ≤ K k) (hB : 12 ≤ B) :
    remote k B ⊆ both k (trace k 1 B ∪ trace k (-1) B) := by
  rintro z ⟨⟨u,hu⟩,hl,hr⟩
  have hl' := hB.trans hl
  have hr' := hB.trans hr
  obtain ⟨s,x,hs,hx,hw,he⟩ := remote_chart hu hk hl' hr'
  let p := AddCircle.equivIoc (1:ℝ) 0 z.2
  let a := AddCircle.equivIoc (1:ℝ) 0 (rev k z).2
  have hp : (p.val : OAI.StandardMapEntropy.Circle) = z.2 := AddCircle.coe_equivIoc
  have ha : (a.val : OAI.StandardMapEntropy.Circle) = (rev k z).2 := AddCircle.coe_equivIoc
  have hp' : p.val ∈ Ioc (0:ℝ) 1 := by simpa using p.property
  have ha' : a.val ∈ Ioc (0:ℝ) 1 := by simpa using a.property
  have hg : |gap k z| ≤ (E k s p.val + slack k) + (E k s a.val + slack k) := by
    have hu₁ := remote_entry hk hs hu (.inr rfl) hl' he hw (hp.trans (prev _ _).symm)
    have hu₂ := remote_entry hk hs hu (.inl rfl) hr' he hw (ha.trans (rev_snd _ _))
    have hd : gap k z = (torusPotential k z.1-u (-1)-u 1) +
        ((u (-1)-1/v k z (-1))+(u 1-1/v k z 1)) := by unfold gap; abel
    rw [hd]
    apply ((abs_add_le _ _).trans (add_le_add (center hu) (abs_add_le _ _))).trans
    linarith only [hu₁,hu₂]
  have h : trace k s B ⊆ trace k 1 B ∪ trace k (-1) B := by
    rcases hs with rfl|rfl
    · exact subset_union_left
    exact subset_union_right
  rcases le_total (E k s a.val) (E k s p.val) with h₁|h₁
  · exact .inl (h (mem_trace he hp hx hp' hw hl hr' (by linarith only [hg,h₁])))
  refine .inr (h (mem_trace (z := rev k z) he ha hx ha' hw ?_ ?_ ?_))
  · rw [rev_v,neg_neg]; exact hr
  · rw [rev_v]; exact hl'
  rw [gap_rev]
  linarith only [hg,h₁]

theorem remote_bound (hk : 1550 ≤ K k) :
    amount (scale k * K k) (remote k 24) ≤ 0.232 :=
  both_bound hk (remote_cover hk (by norm_num)) (fun _ _ => charge_outer hk _)
    (by norm_num) (by norm_num)

end StandardMapModerateThreshold.Trim.W
