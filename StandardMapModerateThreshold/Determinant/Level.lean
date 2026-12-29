module

public import StandardMapModerateThreshold.Large.Partition
public import StandardMapModerateThreshold.Determinant.Fee

/-!
# Two simultaneous truncations of the reciprocal for every kick on the ray
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Det

open Matrix
open scoped ComplexConjugate
open Real Set MeasureTheory intervalIntegral OAI.StandardMapEntropy Large

def R (r y : ℝ) := 1 / max r |y|

variable {k r a b x : ℝ}

theorem R_pos (hr : 0 < r) (y : ℝ) : 0 < R r y := by unfold R; positivity

theorem R_cont (hr : 0 < r) : Continuous (R r) :=
  continuous_const.div (continuous_const.max continuous_id.abs) (fun _ => by positivity)

theorem R_mul (hr : 0 < r) (y : ℝ) : R r y * |y| ≤ 1 := by
  rw [R,div_mul_eq_mul_div,one_mul,div_le_one (by positivity)]
  exact le_max_right _ _

theorem R_half (hr : 0 < r) (hx : r ≤ x) :
    (∫ y in (0:ℝ)..x, R r y) = 1 + log (x/r) := by
  have he : EqOn (R r) (fun _ => 1/r) (uIcc 0 r) := by
    rw [uIcc_of_le hr.le]
    intro y hy
    rw [R,abs_of_nonneg hy.1,max_eq_left hy.2]
  have hf : EqOn (R r) (fun y => 1/y) (uIcc r x) := by
    rw [uIcc_of_le hx]
    intro y hy
    rw [R,abs_of_pos (hr.trans_le hy.1),max_eq_right hy.1]
  rw [← integral_add_adjacent_intervals ((R_cont hr).intervalIntegrable 0 r)
    ((R_cont hr).intervalIntegrable r x),integral_congr he,intervalIntegral.integral_const,
    integral_congr hf,integral_one_div (by rw [uIcc_of_le hx]; exact fun h => hr.not_ge h.1),
    sub_zero,smul_eq_mul,mul_div_cancel₀ _ hr.ne']

theorem R_range (hr : 0 < r) (hx : r ≤ x) :
    (∫ y in -x..x, R r y) = 2*(1+log (x/r)) := by
  have he := integral_comp_neg (a := 0) (b := x) (R r)
  have hn (y : ℝ) : R r (-y) = R r y := by simp [R]
  simp only [hn,neg_zero] at he
  rw [← integral_add_adjacent_intervals ((R_cont hr).intervalIntegrable (-x) 0)
    ((R_cont hr).intervalIntegrable 0 x),← he,R_half hr hx,two_mul]

theorem V_bound (hk : 1550 ≤ K k) (x : ℝ) : V k x ∈ Icc (-(M k)) (M k) := by
  have h := potential_bound k x (kick_pos hk).le
  exact abs_le.mp (show |potential k x| ≤ growthBase k by linarith only [h])

theorem R_arc (e : Arc k a b) (hk : 1550 ≤ K k) (hr : 0 < r) (hm : r ≤ M k) :
    K k * (∫ x in a..b, R r (V k x)) ≤ 1.01*(b-a) + 0.161*(2*(1+log (M k/r))) := by
  have hn := fun x => (R_pos hr x).le
  have h := integral_inside (R_cont hr) hn (V_bound hk a) (V_bound hk b)
  rw [R_range hr hm] at h
  exact (e.price_of_mul hk (R_cont hr) hn (R_mul hr)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left h (by norm_num)) _)

abbrev Circ := OAI.StandardMapEntropy.Circle

theorem R_average (hk : 1550 ≤ K k) (hr : 0 < r) (hm : r ≤ M k) :
    K k * (∫ p : Circ, R r (torusPotential k p)) ≤ 1.01 + 0.644*(1+log (M k/r)) := by
  have hc : Continuous (fun x => R r (V k x)) := (R_cont hr).comp (cont_V k)
  rw [← UnitAddCircle.intervalIntegral_preimage 0,zero_add]
  change K k * (∫ x in (0:ℝ)..1, R r (V k x)) ≤ _
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1/2))
    (hc.intervalIntegrable (1/2) 1),mul_add]
  have h₁ := R_arc (first_arc_above hk) hk hr hm
  have h₂ := R_arc (second_arc_above hk) hk hr hm
  linarith only [h₁,h₂]

def upperW (k : ℝ) := 1.654 + 0.644*log (M k)
def upperU (k : ℝ) := 1.654 + 1.288*log (M k)

theorem W_average (hk : 1550 ≤ K k) :
    K k * (∫ p : Circ, W (torusPotential k p)) ≤ upperW k := by
  have h := R_average hk one_pos (base_one hk).le
  rw [div_one] at h
  apply h.trans_eq
  unfold upperW
  ring

theorem U_average (hk : 1550 ≤ K k) :
    K k * (∫ p : Circ, U k (torusPotential k p)) ≤ upperU k := by
  have hm := base_one hk
  have hp := zero_lt_one.trans hm
  have he : 1/M k ≤ M k := (div_le_self zero_le_one hm.le).trans hm.le
  have h := R_average hk (by positivity) he
  rw [show M k/(1/M k) = M k*M k by rw [one_div,div_inv_eq_mul],log_mul hp.ne' hp.ne'] at h
  apply h.trans_eq
  unfold upperU
  ring

theorem log_transfer {c L : ℝ} (hc : 0 < c) (hk : c ≤ K k) (hl : log (c+4) ≤ L) :
    c * log (M k) ≤ c*L + (K k-c) := by
  have hp : 0 < M k := by rw [M_eq]; linarith
  have he : 0 < c+4 := by positivity
  have h := log_le_sub_one_of_pos (div_pos hp he)
  rw [log_div hp.ne' he.ne'] at h
  have hu : M k/(c+4) ≤ K k/c := by
    rw [div_le_div_iff₀ he hc,M_eq]
    linarith only [hk]
  linarith only [mul_le_mul_of_nonneg_left (h.trans (sub_le_sub_right hu 1)) hc.le,
    mul_le_mul_of_nonneg_left hl hc.le,mul_div_cancel₀ (K k) hc.ne']

theorem W_uniform {c L : ℝ} (hk : 1550 ≤ K k) (hc : 0 < c)
    (hc' : c ≤ K k) (hl : log (c+4) ≤ L) (hn : 0 ≤ L) :
    c * (∫ p : Circ, W (torusPotential k p)) ≤ 1.654+0.644*L := by
  have he := mul_le_mul_of_nonneg_left (W_average hk) hc.le
  unfold upperW at he
  apply le_of_mul_le_mul_left _ (by linarith : 0 < K k)
  linarith only [he,log_transfer hc hc' hl,hc',mul_le_mul_of_nonneg_right hc' hn]

theorem U_uniform {c L : ℝ} (hk : 1550 ≤ K k) (hc : 0 < c)
    (hc' : c ≤ K k) (hl : log (c+4) ≤ L) (hn : 0 ≤ L) :
    c * (∫ p : Circ, U k (torusPotential k p)) ≤ 1.654+1.288*L := by
  have he := mul_le_mul_of_nonneg_left (U_average hk) hc.le
  unfold upperU at he
  apply le_of_mul_le_mul_left _ (by linarith : 0 < K k)
  linarith only [he,log_transfer hc hc' hl,hc',mul_le_mul_of_nonneg_right hc' hn]

end StandardMapModerateThreshold.Det

/-!
## Small potential levels from the two monotone half periods
-/

namespace StandardMapModerateThreshold.Det

open Matrix
open scoped ComplexConjugate
open Real MeasureTheory Set OAI.StandardMapEntropy Large

variable {k a b r : ℝ}

theorem crossing_width (hk : 1550 ≤ K k) (hr : r ≤ 70) (hle : a ≤ b)
    (hv : ∀ x ∈ Icc a b, V k x ∈ Icc (-r) r) :
    6*K k * (b-a) ≤ 2*r := by
  have h₁ := hv a (left_mem_Icc.mpr hle)
  have h₂ := hv b (right_mem_Icc.mpr hle)
  rcases hle.eq_or_lt with he|he
  · rw [he,sub_self,mul_zero]; linarith only [h₁.1,h₁.2]
  obtain ⟨x,hx,hd⟩ := exists_hasDerivAt_eq_slope (V k) (phiSecond k) he
    (cont_V k).continuousOn (fun y _ => hasDerivAt_potential k y)
  have ht := second_large hk ((abs_le.mpr (hv x (Ioo_subset_Icc_self hx))).trans hr)
  have hb := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hle)
  rw [← abs_of_nonneg (sub_nonneg.mpr hle),← abs_mul, (eq_div_iff (sub_pos.mpr he).ne').mp hd,
    abs_of_nonneg (sub_nonneg.mpr hle)] at hb
  exact hb.trans (abs_le.mpr ⟨by linarith only [h₁.2,h₂.1],by linarith only [h₁.1,h₂.2]⟩)

theorem level_half (e : Arc k a b) (hk : 1550 ≤ K k) (hr : 0 ≤ r) (hr' : r ≤ 70) :
    K k * volume.real (piece k a b (-r) r) ≤ r/3 := by
  rcases (piece k a b (-r) r).eq_empty_or_nonempty with he|hn
  · rw [he,measureReal_empty,mul_zero]; exact div_nonneg hr (by norm_num)
  obtain ⟨l,u,hle,he⟩ := e.interval_piece hn
  have h : ∀ x ∈ Icc l u, V k x ∈ Icc (-r) r := by
    intro x hx
    rw [← he] at hx
    exact hx.2
  rw [he,volume_real_Icc,max_eq_left (sub_nonneg.mpr hle)]
  linarith only [crossing_width hk hr' hle h]

theorem level_period (hk : 1550 ≤ K k) (hr : 0 ≤ r) (hr' : r ≤ 70) :
    K k * volume.real (Ioc (0:ℝ) 1 ∩ {x | |V k x| ≤ r}) ≤ 2*r/3 := by
  have h : Ioc (0:ℝ) 1 ∩ {x | |V k x| ≤ r} ⊆
      piece k 0 (1/2) (-r) r ∪ piece k (1/2) 1 (-r) r := by
    rintro x ⟨hx,hv⟩
    have hh := abs_le.mp (show |V k x| ≤ r from hv)
    rcases le_total x (1/2) with he|he
    · exact .inl ⟨⟨hx.1.le,he⟩,hh⟩
    exact .inr ⟨⟨he,hx.2⟩,hh⟩
  have hu := (piece_compact k 0 (1/2) (-r) r).union (piece_compact k (1/2) 1 (-r) r)
  have he := (measureReal_mono (μ := volume) h hu.measure_lt_top.ne).trans
    (measureReal_union_le _ _)
  apply (mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ K k)).trans
  rw [mul_add]
  exact (add_le_add (level_half (first_arc_above hk) hk hr hr')
    (level_half (second_arc_above hk) hk hr hr')).trans_eq (by ring)

theorem level (hk : 1550 ≤ K k) (hr : 0 ≤ r) (hr' : r ≤ 70) :
    K k * volume.real {p : Circ | |torusPotential k p| ≤ r} ≤ 2*r/3 := by
  have hm : MeasurableSet {p : Circ | |torusPotential k p| ≤ r} :=
    (isClosed_le (continuous_torusPotential _).abs continuous_const).measurableSet
  rw [← (AddCircle.measurePreserving_mk (1:ℝ) 0).measureReal_preimage hm.nullMeasurableSet,
    Measure.real,Measure.restrict_apply' measurableSet_Ioc,zero_add,inter_comm]
  exact level_period hk hr hr'

end StandardMapModerateThreshold.Det
