module

public import StandardMapModerateThreshold.Large.Signed
public import StandardMapModerateThreshold.Low.Mass

/-!
# The first return in the intermediate range
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Large

open Real Set MeasureTheory intervalIntegral OAI.StandardMapEntropy Low Charts

variable {k x p s t : ℝ}

theorem phase_middle (hk : 1550 ≤ K k) (hx : |x| ≤ 71)
    (ht : t = |Cert.potential (K k) (2*1) x|) (hb : t ∈ Icc 12 70) :
    Cert.phase (K k) (2*1) x ∈ Icc (0.49*t^2) (0.505*t^2) := by
  have hp : 0 < K k := by linarith
  have he : abs (t - |x|) ≤ 0.03 := by
    rw [ht]
    apply (abs_abs_sub_abs_le _ _).trans
    have h := potential_diff hk Sign.one hx
    norm_num at h ⊢
    linarith only [h]
  have hl : 0.996*t ≤ |x| := by linarith only [hb.1,(abs_le.mp he).2]
  have hu : |x| ≤ 1.004*t := by linarith only [hb.1,(abs_le.mp he).1]
  have hn : 0 ≤ t := by linarith only [hb.1]
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hs hv
  have h₁ : |x-2*1| ≤ 73 := (abs_sub _ _).trans (by norm_num; linarith only [hx])
  have h₂ : |x-2*1| ≤ 1.2*t :=
    (abs_sub _ _).trans (by norm_num; linarith only [hu,hb.1])
  have hd : (x-2*1)^4 ≤ 73^2*(1.2*t)^2 := by
    have h := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h₁ 2)
      (pow_le_pow_left₀ (abs_nonneg _) h₂ 2) (sq_nonneg _) (sq_nonneg _)
    rw [← pow_add] at h
    change |x-2*1|^4 ≤ _ at h
    rw [← abs_pow,abs_of_nonneg (show 0 ≤ (x-2*1)^4 by positivity)] at h
    exact h
  have he' := Cert.phase_upper hp (2*1) x
  have hk' : (57000000:ℝ) ≤ 24*K k^2 := by nlinarith only [hk]
  have hf := (mul_le_mul_of_nonneg_left hk' (sub_nonneg.mpr he')).trans
    ((Cert.phase_lower hp (2*1) x).trans hd)
  constructor
  · linarith only [hf,hs,sq_nonneg t]
  linarith only [he',hv,sq_nonneg t]

theorem return_potential (hk : 1550 ≤ K k) {w : ℝ} (hw : |x| ≤ w) :
    (|x|-|Cert.potential (K k) (2*1) x|)*14415000 ≤ (w+2)^2*(|x|+2) := by
  have h := le_abs_self (|x|-|Cert.potential (K k) (2*1) x|)
  rw [abs_sub_comm] at h
  apply (mul_le_mul_of_nonneg_right (h.trans (abs_abs_sub_abs_le _ _))
    (by norm_num : (0:ℝ) ≤ 14415000)).trans
  apply (potential_diff hk Sign.one (le_refl |x|)).trans
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (add_le_add_left hw _) _) (by positivity)

theorem return_bound (hk : 1550 ≤ K k) (hb : t ∈ Icc 12 70)
    (hl : 0.49*t^2-24 ≤ |x|) (hu : |x| ≤ 0.505*t^2+14) :
    0.25*t^2 ≤ |Cert.potential (K k) (2*1) x| := by
  have hn : 0 ≤ t := by linarith only [hb.1]
  rcases le_total t 30 with h|h
  · have hw : |x| ≤ 470 := by linarith only [hu,pow_le_pow_left₀ hn h 2]
    have he := return_potential hk hw
    norm_num at he ⊢
    linarith only [he,hl,pow_le_pow_left₀ (by norm_num) hb.1 2]
  have hw : |x| ≤ 2490 := by linarith only [hu,pow_le_pow_left₀ hn hb.2 2]
  have he := return_potential hk hw
  norm_num at he ⊢
  linarith only [he,hl,pow_le_pow_left₀ (by norm_num) h 2]

theorem return_step {j : ℕ} {r : ℝ} (hk : 1550 ≤ K k) (hs : Sign s) (hr : Sign r)
    (hj : detuning j k ∈ Icc (-6:ℝ) 9)
    (ht : t = |Cert.potential (K k) (2*1) x|) (hx : |x| ≤ 71) (hb : t ∈ Icc 12 70) :
    0.25*t^2 ≤ |torusPotential k
      (2 • pt k 1 r x + kick k (pt k 1 r x) - pt k 1 s 0)| := by
  let d := 2+2*detuning j k-2*(1+parity j)*r*s
  let u := (1:ℝ)*parity j*s*r
  let y := u*(Cert.phase (K k) (2*1) x - d)
  have hu : Sign u := ((Sign.one.mul (parity_sign j)).mul hs).mul hr
  have ht' : Turn k j 1 r s d u := ⟨by linarith,Sign.one,hr,hs,rfl,rfl⟩
  have he : y+parity j*0 = u*(Cert.phase (K k) (2*1) x - d) := by rw [mul_zero,add_zero]
  rw [ht'.next_step he,potential_at ht'.K_pos Sign.one ((parity_sign j).mul hs),one_mul]
  have hd : d ∈ Icc (-14:ℝ) 24 := by
    have he' : |2*(1+parity j)*r*s| ≤ 4 := by
      rw [abs_mul,hs.abs,mul_one,abs_mul,hr.abs,mul_one,abs_mul]
      have := abs_add_le 1 (parity j)
      rw [(parity_sign j).abs] at this
      norm_num at this ⊢
      linarith only [this]
    unfold d
    constructor
    · linarith only [hj.1,(abs_le.mp he').2]
    linarith only [hj.2,(abs_le.mp he').1]
  have hg := phase_middle hk hx ht hb
  have hy : |y| = Cert.phase (K k) (2*1) x-d := by
    unfold y
    rw [abs_mul,hu.abs,one_mul,abs_of_nonneg]
    apply sub_nonneg.mpr (hd.2.trans (le_trans _ hg.1))
    linarith only [pow_le_pow_left₀ (by norm_num) hb.1 2]
  apply return_bound hk hb
  · rw [hy]
    exact sub_le_sub hg.1 hd.2
  rw [hy,← sub_neg_eq_add]
  exact sub_le_sub hg.2 hd.1

def Near (k : ℝ) := ∃ j, detuning j k ∈ Icc (-6:ℝ) 9

theorem return_lower (hk : 1550 ≤ K k) (hj : Near k) (hs : Sign s)
    (hb : A k p ∈ Icc 12 70) : 0.25*A k p^2 ≤ A k (phi k p - lift k 1 s 0) := by
  obtain ⟨j,hj⟩ := hj
  have hp : 0 < K k := by linarith only [hk]
  obtain ⟨r,hr,hf⟩ := nearest hp (p : OAI.StandardMapEntropy.Circle)
  obtain ⟨x,he,hx⟩ := hf 1 Sign.one
  have ht : A k p = |torusPotential k (pt k 1 r x)| := by rw [he]; rfl
  have hv : |x| ≤ 71 := coordinate_bound hk Sign.one hr hx
    (ht ▸ hb.2 : |torusPotential k (pt k 1 r x)| ≤ 70) (by norm_num) (by norm_num) (by norm_num)
  rw [potential_at hp Sign.one hr,one_mul] at ht
  have h := return_step hk hs hr hj ht hv hb
  rw [he, ← coe_phi] at h
  exact h

end StandardMapModerateThreshold.Large

/-!
## Payment for intermediate potentials by a cubic reciprocal
-/

namespace StandardMapModerateThreshold.Large

open Real Set MeasureTheory intervalIntegral OAI.StandardMapEntropy Low Charts

variable {k x a b p s : ℝ}

theorem second_large (hk : 1550 ≤ K k) (hx : A k x ≤ 70) :
    6*K k ≤ |phiSecond k x| := by
  have hp : 0 < K k := by linarith
  have hc : K k * |cos (2*π*x)| ≤ 72 := by
    rw [← abs_of_pos hp,← abs_mul,show K k*cos (2*π*x) = V k x-2 by rw [V_eq]; ring]
    exact (abs_sub _ _).trans (by norm_num; exact (add_le_add_left hx (2:ℝ)).trans (by norm_num))
  have hc' : |cos (2*π*x)| ≤ 0.05 := le_of_mul_le_mul_left (by linarith only [hc,hk]) hp
  have hs : 0.99 ≤ |sin (2*π*x)| := by
    have he := pow_le_pow_left₀ (abs_nonneg _) hc' 2
    rw [sq_abs] at he
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    linarith only [he,sin_sq_add_cos_sq (2*π*x)]
  rw [second_abs hp]
  have hπ : (6.28:ℝ) ≤ 2*π := by linarith only [pi_gt_d4]
  linarith only [mul_le_mul hπ (mul_le_mul_of_nonneg_left hs hp.le)
    (by positivity : 0 ≤ K k*0.99) (by positivity),hp]

theorem return_weight (hk : 1550 ≤ K k) (hj : Near k) (hs : Sign s)
    (hb : A k p ∈ Icc 12 70) :
    weight k (phi k p - lift k 1 s 0) ≤ 4*W (A k p)^2 := by
  have ht := return_lower hk hj hs hb
  have ha : 1 ≤ A k p := by linarith only [hb.1]
  have hb' : 1 ≤ A k (phi k p - lift k 1 s 0) := by
    linarith only [pow_le_pow_left₀ (by norm_num) hb.1 2,ht]
  rw [weight_eq hb',weight_A,weight_eq ha]
  have hp : 0 < A k p := by linarith only [ha]
  apply (one_div_le_one_div_of_le (by positivity) ht).trans
  exact le_of_eq (by field_simp; ring)

theorem middle_point (hk : 1550 ≤ K k) (hj : Near k) (hs : Sign s)
    (hb : A k p ∈ Icc 12 70) :
    K k*density k (lift k 1 s 0) p ≤
      (2/3) * (W (A k p)^3*|phiSecond k p|) := by
  have hp : 0 < K k := by linarith only [hk]
  unfold density
  rw [← weight_A k p]
  have hw := W_pos (A k p)
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (return_weight hk hj hs hb) hw.le) hp.le).trans
  generalize W (A k p) = w at hw ⊢
  linarith only [mul_le_mul_of_nonneg_left (second_large hk hb.2) (pow_nonneg hw.le 3)]

theorem SignedArc.middle_density (e : SignedArc k a b) (hk : 1550 ≤ K k) (hj : Near k)
    (hs : Sign s) (hb : ∀ x ∈ Icc a b, A k x ∈ Icc 12 70) :
    K k * (∫ x in a..b, density k (lift k 1 s 0) x) ≤ 1/432 := by
  have hc : Continuous (fun y => W y^3) := W_cont.pow 3
  have hn (y : ℝ) : 0 ≤ W y^3 := pow_nonneg (W_pos _).le _
  have he (y : ℝ) : W (-y)^3 = W y^3 := by rw [W_neg]
  have hi := (density_cont k (lift k 1 s 0)).intervalIntegrable (μ := volume) a b
  have hg := ((hc.comp (cont_A k)).mul (cont_second k).abs).intervalIntegrable
    (μ := volume) a b
  have hm := integral_mono_on e.le (hi.const_mul (K k)) (hg.const_mul (2/3))
    (fun x hx => middle_point hk hj hs (hb x hx))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hm
  apply hm.trans
  change 2/3*(∫ x in a..b, W (A k x)^3*|phiSecond k x|) ≤ _
  rw [e.v_integral hc hn he e.side]
  have hu := integral_inside hc hn (hb a (left_mem_Icc.mpr e.le)) (hb b (right_mem_Icc.mpr e.le))
  exact (mul_le_mul_of_nonneg_left (hu.trans W_cube_integral) (by norm_num : (0:ℝ) ≤ 2/3)).trans
    (by norm_num)

end StandardMapModerateThreshold.Large

/-!
## Cutting the monotone arcs into closed subintervals
-/

namespace StandardMapModerateThreshold.Large

open Real Set MeasureTheory intervalIntegral OAI.StandardMapEntropy Low Charts

variable {k x a b p s t : ℝ}

def piece (k a b l r : ℝ) := Icc a b ∩ V k ⁻¹' Icc l r

def charge (k t : ℝ) (S : Set ℝ) := scale k * (∫ x in S, density k t x)

variable {l r L R : ℝ} {S U T : Set ℝ}

theorem piece_compact (k a b l r : ℝ) : IsCompact (piece k a b l r) :=
  isCompact_Icc.inter_right (isClosed_Icc.preimage (cont_V _))

theorem piece_sub (k a b l r : ℝ) : piece k a b l r ⊆ Icc a b := inter_subset_left

theorem Arc.interval_piece (e : Arc k a b) (h : (piece k a b l r).Nonempty) :
    ∃ u w, u ≤ w ∧ piece k a b l r = Icc u w := by
  have hc := piece_compact k a b l r
  obtain ⟨u,hu⟩ := hc.exists_isLeast h
  obtain ⟨w,hw⟩ := hc.exists_isGreatest h
  refine ⟨u,w,hu.2 hw.1,Subset.antisymm (fun x hx => ⟨hu.2 hx,hw.2 hx⟩) ?_⟩
  intro x hx
  have hu' : V k u ∈ Icc l r := hu.1.2
  have hw' : V k w ∈ Icc l r := hw.1.2
  have hx' : x ∈ Icc a b := ⟨hu.1.1.1.trans hx.1,hx.2.trans hw.1.1.2⟩
  refine ⟨hx',?_⟩
  change V k x ∈ Icc l r
  rcases e.mono with hm|hm
  · exact ⟨hu'.1.trans (hm hu.1.1 hx' hx.1),(hm hx' hw.1.1 hx.2).trans hw'.2⟩
  exact ⟨hw'.1.trans (hm hx' hw.1.1 hx.2),(hm hu.1.1 hx' hx.1).trans hu'.2⟩

theorem Arc.pay (e : Arc k a b) (hs : 0 ≤ l ∨ r ≤ 0) (hr : 0 ≤ R)
    (h : ∀ u w, SignedArc k u w → (∀ x ∈ Icc u w, V k x ∈ Icc l r) →
      scale k * (∫ x in u..w, density k t x) ≤ L*(w-u)+R) :
    charge k t (piece k a b l r) ≤ L*volume.real (piece k a b l r)+R := by
  rcases (piece k a b l r).eq_empty_or_nonempty with he|hn
  · simpa [charge,he] using hr
  obtain ⟨u,w,hle,he⟩ := e.interval_piece hn
  have hend (x : ℝ) (hx : x ∈ Icc u w) : V k x ∈ Icc l r :=
    (show x ∈ piece k a b l r from he.symm ▸ hx).2
  have side : FixedSign (V k) u w := hs.imp (fun hl x hx => hl.trans (hend x hx).1)
    (fun hl x hx => (hend x hx).2.trans hl)
  have he' : SignedArc k u w := ⟨e.sub hle (he ▸ piece_sub _ _ _ _ _),side⟩
  rw [charge,he,volume_real_Icc,max_eq_left (sub_nonneg.mpr hle),integral_Icc_eq_integral_Ioc,
    ← integral_of_le hle]
  exact h u w he' hend

theorem charge_union (hk : 1550 ≤ K k) (hu : IsCompact U) (ht : IsCompact T)
    (hs : S ⊆ U ∪ T) : charge k t S ≤ charge k t U + charge k t T := by
  have h (V : Set ℝ) (hc : IsCompact V) : IntegrableOn (density k t) V :=
    (density_cont k t).continuousOn.integrableOn_compact hc
  have hn (V : Set ℝ) : 0 ≤ᵐ[volume.restrict V] density k t :=
    Filter.Eventually.of_forall (density_nonneg k t)
  have hm := setIntegral_mono_set (h _ (hu.union ht)) (hn _) (Filter.Eventually.of_forall hs)
  rw [← sdiff_union_self,setIntegral_union disjoint_sdiff_left ht.measurableSet
    ((h _ hu).mono_set sdiff_subset) (h _ ht)] at hm
  have hl := setIntegral_mono_set (h _ hu) (hn _) (Filter.Eventually.of_forall
    (show U \ T ⊆ U from sdiff_subset))
  rw [charge,charge,charge,← mul_add]
  exact mul_le_mul_of_nonneg_left (hm.trans (add_le_add_left hl _)) (scale_pos hk).le

theorem Arc.pay_tail (e : Arc k a b) (t : ℝ)
    (hR : 0 < R) {D : ℝ} (hD : 0 ≤ D)
    (price : ∀ {a b : ℝ}, SignedArc k a b → (∀ x ∈ Icc a b, R ≤ A k x) →
      scale k * (∫ x in a..b, density k t x) ≤ 0.0042*(b-a) + D)
    (hs : R ≤ l ∨ r ≤ -R) :
    charge k t (piece k a b l r) ≤ 0.0042*volume.real (piece k a b l r)+D := by
  apply e.pay (hs.imp (fun h => by linarith) (fun h => by linarith)) hD
  intro u w he hv
  apply price he
  intro x hx
  rcases hs with h|h
  · exact (h.trans (hv x hx).1).trans (le_abs_self _)
  exact (show R ≤ -V k x by linarith only [h,(hv x hx).2]).trans (neg_le_abs _)

theorem Arc.pay_high (e : Arc k a b) (hk : 1550 ≤ K k) (t : ℝ)
    (hs : 70 ≤ l ∨ r ≤ -70) :
    charge k t (piece k a b l r) ≤ 0.0042*volume.real (piece k a b l r)+0.003 :=
  e.pay_tail t (by norm_num) (by norm_num) (fun f => f.high_density hk t) hs

theorem Arc.pay_outer (e : Arc k a b) (hk : 1550 ≤ K k) (t : ℝ)
    (hs : 24 ≤ l ∨ r ≤ -24) :
    charge k t (piece k a b l r) ≤ 0.0042*volume.real (piece k a b l r)+0.00847 :=
  e.pay_tail t (by norm_num) (by norm_num) (fun f => f.outer_density hk t) hs

theorem Arc.pay_middle (e : Arc k a b) (hk : 1550 ≤ K k) (hj : Near k) (hs : Sign s)
    (h : (l = 12 ∧ r = 70) ∨ (l = -70 ∧ r = -12)) :
    charge k (lift k 1 s 0) (piece k a b l r) ≤ 1/432 := by
  have hc : 0 ≤ l ∨ r ≤ 0 :=
    h.imp (fun p => by rw [p.1]; norm_num) (fun p => by rw [p.2]; norm_num)
  suffices h' : charge k (lift k 1 s 0) (piece k a b l r) ≤ 0*volume.real (piece k a b l r)+1/432 by
    simpa using h'
  apply e.pay hc (by norm_num)
  intro u w he hv
  rw [zero_mul,zero_add]
  apply le_trans (mul_le_mul_of_nonneg_right (scale_le k)
    (intervalIntegral.integral_nonneg he.le (fun x _ => density_nonneg _ _ _)))
  apply he.middle_density hk hj hs
  intro x hx
  have ht := hv x hx
  unfold A
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rwa [abs_of_nonneg (by linarith only [ht.1] : 0 ≤ V k x)]
  rw [abs_of_nonpos (by linarith only [ht.2] : V k x ≤ 0)]
  constructor
  · linarith only [ht.2]
  linarith only [ht.1]

theorem high_length (k : ℝ) (hle : a ≤ b) (hR : 0 < R) :
    volume.real (piece k a b R (K k + 3)) + volume.real (piece k a b (-(K k + 3)) (-R)) ≤ b-a := by
  have h₁ := piece_compact k a b R (K k + 3)
  have h₂ := piece_compact k a b (-(K k + 3)) (-R)
  have hd : Disjoint (piece k a b R (K k + 3)) (piece k a b (-(K k + 3)) (-R)) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hl : R ≤ V k x := hx.2.1
    have hr : V k x ≤ -R := hy.2.2
    linarith
  rw [← measureReal_union hd h₂.measurableSet h₁.measure_lt_top.ne h₂.measure_lt_top.ne]
  exact (measureReal_mono (union_subset (piece_sub _ _ _ _ _) (piece_sub _ _ _ _ _))).trans
    (by rw [volume_real_Icc,max_eq_left (sub_nonneg.mpr hle)])

def active (k a b : ℝ) := Icc a b ∩ {p : ℝ | 12 ≤ A k p}

theorem active_compact (k a b : ℝ) : IsCompact (active k a b) :=
  isCompact_Icc.inter_right (isClosed_le continuous_const (cont_A _))

theorem active_cover (hk : 1550 ≤ K k) (a b : ℝ) :
    active k a b ⊆ (piece k a b 12 70 ∪ piece k a b (-70) (-12)) ∪
      (piece k a b 70 (K k + 3) ∪ piece k a b (-(K k + 3)) (-70)) := by
  rintro x ⟨hx,h⟩
  have hu : |V k x| ≤ (K k + 3) := potential_cap hk x
  change 12 ≤ |V k x| at h
  rcases le_total 0 (V k x) with hp|hp
  · rw [abs_of_nonneg hp] at h hu
    rcases le_total (V k x) 70 with hl|hl
    · exact .inl (.inl ⟨hx,h,hl⟩)
    exact .inr (.inl ⟨hx,hl,hu⟩)
  rw [abs_of_nonpos hp] at h hu
  rcases le_total (-70) (V k x) with hl|hl
  · exact .inl (.inr ⟨hx,hl,show V k x ≤ -12 by linarith only [h]⟩)
  exact .inr (.inr ⟨hx,show -(K k + 3) ≤ V k x by linarith only [hu],hl⟩)

theorem Arc.charge_bound (e : Arc k a b) (hk : 1550 ≤ K k) (hj : Near k) (hs : Sign s) :
    charge k (lift k 1 s 0) (active k a b) ≤ 0.0042*(b-a) + 0.01063 := by
  have hp := piece_compact k a b
  apply (charge_union hk ((hp _ _).union (hp _ _)) ((hp _ _).union (hp _ _))
    (active_cover hk a b)).trans
  apply (add_le_add (charge_union hk (hp _ _) (hp _ _) (Subset.refl _))
    (charge_union hk (hp _ _) (hp _ _) (Subset.refl _))).trans
  apply (add_le_add (add_le_add (e.pay_middle hk hj hs (.inl ⟨rfl,rfl⟩))
    (e.pay_middle hk hj hs (.inr ⟨rfl,rfl⟩)))
    (add_le_add (e.pay_high hk _ (.inl le_rfl)) (e.pay_high hk _ (.inr le_rfl)))).trans
  linarith only [high_length k e.le (by norm_num : (0:ℝ) < 70)]

theorem charge_bound (hk : 1550 ≤ K k) (hj : Near k) (hs : Sign s) :
    charge k (lift k 1 s 0) (active k 0 1) ≤ 0.02546 := by
  have hc : active k 0 1 ⊆ active k 0 (1/2) ∪ active k (1/2) 1 := by
    rintro x ⟨hx,hy⟩
    rcases le_total x (1/2) with h|h
    · exact .inl ⟨⟨hx.1,h⟩,hy⟩
    exact .inr ⟨⟨h,hx.2⟩,hy⟩
  exact (charge_union hk (active_compact _ _ _) (active_compact _ _ _) hc).trans
    ((add_le_add ((first_arc_above hk).charge_bound hk hj hs)
      ((second_arc_above hk).charge_bound hk hj hs)).trans (by norm_num))

theorem density_bound (hk : 1550 ≤ K k) (hj : Near k) (hs : Sign s) :
    scale k * (∫ x in Ioc (0:ℝ) 1,
      {p | 12 ≤ A k p}.indicator (density k (lift k 1 s 0)) x) ≤ 0.02546 := by
  rw [← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator (isClosed_le continuous_const (cont_A k)).measurableSet]
  exact charge_bound hk hj hs

end StandardMapModerateThreshold.Large
