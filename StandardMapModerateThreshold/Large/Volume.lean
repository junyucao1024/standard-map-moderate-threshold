module

public import StandardMapModerateThreshold.Large.Partition

/-!
# The narrow center and the variation of the opposite potential
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Large

open Real Set MeasureTheory intervalIntegral OAI.StandardMapEntropy Low Charts

variable {k x a b p s t : ℝ}

theorem V_lip (hk : 0 < K k) (x y : ℝ) :
    |V k x - V k y| ≤ Γ k * |x-y| := by
  rw [V_eq,V_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hk]
  apply (mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le _ _) hk.le).trans_eq
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*π),Γ]
  ring

theorem coord_abs (hk : 0 < K k) (hs : Sign s) (x y : ℝ) :
    |coord k 1 s x-coord k 1 s y| = Γ k * |x-y| := by
  have he : coord k 1 s x-coord k 1 s y = -s*(Γ k*(x-y)) := by unfold coord; ring
  rw [he,abs_mul,abs_neg,hs.abs,one_mul,abs_mul,abs_of_pos (Γ_pos hk)]

theorem V_coord (hk : 0 < K k) (hs : Sign s) (t : ℝ) :
    V k t = Cert.potential (K k) (2*1) (coord k 1 s t) := by
  have h := potential_at hk Sign.one hs (coord k 1 s t)
  rw [pt,lift_coord Sign.one hs hk,one_mul] at h
  exact h

def window (k s t : ℝ) := |coord k 1 s t| ≤ 0.34

theorem middle_window (hx : window k s x) (hy : window k s a) (hb : b ∈ Ioo x a) :
    window k s b := by
  have h : coord k 1 s b ∈ uIcc (coord k 1 s x) (coord k 1 s a) := by
    have he (z : ℝ) : coord k 1 s z = -Γ k*s*z + (2+Γ k/4) := by unfold coord; ring
    simp only [he]
    rcases le_total 0 (-Γ k*s) with hp|hp
    · exact mem_uIcc_of_le (add_le_add_left (mul_le_mul_of_nonneg_left hb.1.le hp) _)
        (add_le_add_left (mul_le_mul_of_nonneg_left hb.2.le hp) _)
    exact mem_uIcc_of_ge (add_le_add_left (mul_le_mul_of_nonpos_left hb.2.le hp) _)
      (add_le_add_left (mul_le_mul_of_nonpos_left hb.1.le hp) _)
  exact abs_le.mpr (uIcc_subset_Icc (abs_le.mp hx) (abs_le.mp hy) h)

theorem V_window (hk : 1550 ≤ K k) (hs : Sign s) (ht : window k s t) : |V k t| ≤ 0.35 := by
  have hp : 0 < K k := by linarith
  let x := coord k 1 s t
  have hx : |x| ≤ 0.34 := ht
  rw [V_coord hp hs]
  have h := abs_sub_abs_le_abs_sub (Cert.potential (K k) (2*1) x) x
  have he := potential_diff hk Sign.one hx
  norm_num at he h ⊢
  linarith only [he,hx,h]

theorem phi_window (hk : 1550 ≤ K k) (hs : Sign s)
    (hx : window k s x) (ha : window k s a) :
    |phi k x-phi k a| ≤ 0.35*|x-a| := by
  wlog h : x < a generalizing x a
  · rcases (not_lt.mp h).eq_or_lt with he|he
    · simp [he]
    rw [abs_sub_comm,abs_sub_comm x]
    exact this ha hx he
  obtain ⟨b,hb,he⟩ := exists_hasDerivAt_eq_slope (phi k) (V k) h
    (cont_phi k).continuousOn (fun y _ => hasDerivAt_phi k y)
  rw [abs_sub_comm,abs_sub_comm x,← (eq_div_iff (sub_pos.mpr h).ne').mp he,abs_mul]
  exact mul_le_mul_of_nonneg_right (V_window hk hs (middle_window hx ha hb)) (abs_nonneg _)

theorem V_window_lower (hk : 1550 ≤ K k) (hs : Sign s)
    (hx : window k s x) (ha : window k s a) :
    0.9999 * (Γ k * |x-a|) ≤ |V k x-V k a| := by
  have hp : 0 < K k := by linarith
  rw [V_coord hp hs,V_coord hp hs,← coord_abs hp hs]
  have h := Cert.center_diff hk (by norm_num : |(2:ℝ)*1| ≤ 2)
    (le_trans hx (by norm_num)) (le_trans ha (by norm_num))
  norm_num [Cert.B] at h ⊢
  linarith only [h]

theorem inv_difference {y : ℝ} (hx : 12 ≤ |x|) (hy : 12 ≤ |y|) :
    144 * |1/x-1/y| ≤ |x-y| := by
  have hp : x ≠ 0 := abs_pos.mp (by linarith only [hx])
  have hq : y ≠ 0 := abs_pos.mp (by linarith only [hy])
  have h : (144:ℝ) ≤ |x| * |y| := by
    exact le_trans (by norm_num : (144:ℝ) ≤ 12*12) (mul_le_mul hx hy (by norm_num) (abs_nonneg _))
  apply (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq
  rw [← abs_mul,← abs_mul,show x*y*(1/x-1/y) = y-x by field_simp,abs_sub_comm]

def defect (k p x : ℝ) := V k x-1/V k p-1/V k (phi k x-p)

theorem width (hk : 1550 ≤ K k) (hs : Sign s)
    (hx : window k s x) (ha : window k s a)
    (hl : 12 ≤ A k (phi k x-p)) (hr : 12 ≤ A k (phi k a-p))
    (hx' : |defect k p x| ≤ 2*t) (ha' : |defect k p a| ≤ 2*t) :
    Γ k*|x-a| ≤ 4.02*t := by
  have hp : 0 < K k := by linarith
  have hv := V_lip hp (phi k x-p) (phi k a-p)
  rw [sub_sub_sub_cancel_right] at hv
  have hm := hv.trans (mul_le_mul_of_nonneg_left (phi_window hk hs hx ha) (Γ_pos hp).le)
  have he : V k x - V k a =
      (defect k p x - defect k p a) + (1/V k (phi k x-p)-1/V k (phi k a-p)) := by
    unfold defect
    abel
  have hd := V_window_lower hk hs hx ha
  rw [he] at hd
  have hd' := hd.trans ((abs_add_le _ _).trans (add_le_add_left
    ((abs_sub _ _).trans (add_le_add hx' ha')) _))
  have hn := mul_nonneg (Γ_pos hp).le (abs_nonneg (x-a))
  linarith only [hd',hn,(inv_difference hl hr).trans hm]

theorem delta (hk : 0 < K k) (hs : Sign s) (hx : window k s x) (p : ℝ) :
    A k (phi k p-lift k 1 s 0) ≤ A k (phi k p-x)+0.34 := by
  rw [← sub_le_iff_le_add']
  apply (abs_sub_abs_le_abs_sub _ _).trans
  apply (V_lip hk _ _).trans
  rw [sub_sub_sub_cancel_left,← coord_abs hk hs,coord_lift Sign.one hs hk,sub_zero]
  exact hx

end StandardMapModerateThreshold.Large

/-!
## Recovering the first field value from two residual equations
-/

namespace StandardMapModerateThreshold.Large

open Real Set MeasureTheory intervalIntegral OAI.StandardMapEntropy Low Charts

variable {k x a b p s : ℝ}

open Cert

variable {u w y d : ℝ}

theorem short_entry (ha : 12 ≤ |a|) (hy : |y| ≤ 1) (h : |a*x-1-y| ≤ ε) :
    |x| ≤ 0.167 := by
  have he : |a*x| ≤ 1 + |y| + ε := by
    rw [abs_le] at h hy ⊢
    constructor <;> linarith only [h,le_abs_self y,neg_le_abs y]
  rw [abs_mul] at he
  have hh := (mul_le_mul_of_nonneg_right ha (abs_nonneg x)).trans he
  norm_num [ε] at hh
  linarith only [hy,hh]

theorem second_entry (hx : |x| ≤ 0.167) (hy : |y| ≤ 1) (hu : |u| ≤ 1)
    (h : |b*y-x-u| ≤ ε) (hd : |d| ≤ |b|+0.34) :
    max 1 |d| * |y| ≤ 1.51 := by
  have he : |b*y| ≤ 0.167+1+ε := by
    rw [abs_le] at h hx hu ⊢
    constructor <;> linarith only [h,hx,hu]
  rw [abs_mul] at he
  norm_num [ε] at he
  rw [max_mul_of_nonneg _ _ (abs_nonneg _),one_mul]
  refine max_le (by linarith only [hy]) ?_
  linarith only [mul_le_mul_of_nonneg_right hd (abs_nonneg y),hy,he]

theorem pay_entry {m C : ℝ} (hm : 1500 ≤ m) (ha : 12 ≤ |a|) (ha' : |a| ≤ m)
    (hd : |d| ≤ m) (he : |a*x-1-y| ≤ (m^4)⁻¹) (hy : max 1 |d| * |y| ≤ C) :
    |x-1/a| + (m^4)⁻¹/2 ≤ (C+0.01)*(W a*W d) := by
  have hp : 1 ≤ |a| := by linarith only [ha]
  have hp' : a ≠ 0 := abs_pos.mp (by linarith only [ha])
  have hi : |a| * |x-1/a| ≤ |y| + (m^4)⁻¹ := by
    rw [← abs_mul,mul_sub,mul_div_cancel₀ _ hp',abs_le]
    rw [abs_le] at he
    constructor <;> linarith only [he,le_abs_self y,neg_le_abs y]
  let D := max 1 |d|
  have hD : 0 < D := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hD' : D ≤ m := max_le (by linarith only [hm]) hd
  have hl := mul_le_mul_of_nonneg_left hi hD.le
  have hm' : 0 < m := by linarith only [hm]
  have hr := mul_le_mul ha' hD' hD.le hm'.le
  change D * |y| ≤ _ at hy
  rw [W,W,max_eq_right hp,one_div_mul_one_div,mul_one_div,le_div_iff₀
    (mul_pos (abs_pos.mpr hp') hD)]
  change (|x-1/a|+(m^4)⁻¹/2)*(|a| * D) ≤ _
  have hm₁ : m * (m^4)⁻¹ ≤ 0.001 := by
    rw [show m * (m^4)⁻¹ = (m^3)⁻¹ by field_simp]
    exact (Solution.small_inv hm (by decide)).le.trans (by norm_num)
  have hm₂ : m*m * (m^4)⁻¹ ≤ 0.001 := by
    rw [show m*m * (m^4)⁻¹ = (m^2)⁻¹ by field_simp]
    exact (Solution.small_inv hm (by decide)).le.trans (by norm_num)
  have ht : 0 ≤ (m^4)⁻¹ := by positivity
  linarith only [hl,hy,mul_le_mul_of_nonneg_right hr ht,
    mul_le_mul_of_nonneg_right hD' ht,hm₁,hm₂]

theorem entry_error (hk : 1550 ≤ K k) (ha : 12 ≤ |a|) (ha' : |a| ≤ M k) (hd : |d| ≤ M k)
    (he : |a*x-1-y| ≤ (M k^4)⁻¹) (hg : |b*y-x-u| ≤ ε) (hy : |y| ≤ 1) (hu : |u| ≤ 1)
    (hd' : |d| ≤ |b|+0.34) :
    |x-1/a| + (M k^4)⁻¹/2 ≤ 1.52*(W a*W d) :=
  (pay_entry (by rw [M_eq]; linarith) ha ha' hd he
    (second_entry (short_entry ha hy (he.trans (resid_le hk))) hy hu hg hd')).trans_eq (by norm_num)

variable {z : Torus} {f : Field} {i : ℤ}

theorem first_test (hk : 1550 ≤ K k) (hf : PeakField k z f) (hi : Direction i) :
    |v k z i*f i-1-f (i*2)| ≤ ε := by
  have he := hf.error hk hi (n := 1) (by decide) (by decide)
  rwa [mul_one,sub_self,mul_zero,hf.1,show (1:ℤ)+1 = 2 by decide] at he

theorem entry_cap (hk : 1550 ≤ K k) (hf : PeakField k z f) (hi : Direction i)
    (ha : 12 ≤ |v k z i|) : |f i| ≤ 0.167 :=
  short_entry ha (hf.bound hi (by decide) (by decide)) (first_test hk hf hi)

theorem center_precise (hf : PeakField k z f) :
    |torusPotential k z.1-f (-1)-f 1| ≤ (M k^4)⁻¹ := by
  have he := hf.2.2 0 (by decide) (by decide)
  rwa [residual,hf.1,mul_one,zero_sub,zero_add,v,q_zero] at he

theorem center_test (hk : 1550 ≤ K k) (hf : PeakField k z f) :
    |torusPotential k z.1-f (-1)-f 1| ≤ ε := by
  have he := (hf.2.2 0 (by decide) (by decide)).trans (resid_le hk)
  rwa [residual,hf.1,mul_one,zero_sub,zero_add,v,q_zero] at he

theorem center_cap (hk : 1550 ≤ K k) (hf : PeakField k z f)
    (hl : 12 ≤ |v k z (-1)|) (hr : 12 ≤ |v k z 1|) :
    |torusPotential k z.1| ≤ 0.335 := by
  have h := center_test hk hf
  have hl' := abs_le.mp (entry_cap hk hf (.inr rfl) hl)
  have hr' := abs_le.mp (entry_cap hk hf (.inl rfl) hr)
  norm_num [ε,abs_le] at h
  rw [abs_le]
  constructor <;> linarith only [hl',hr',h]

theorem center_chart (hk : 1550 ≤ K k) (hz : z ∈ large k) :
    ∃ s x : ℝ, Sign s ∧ x ∈ Charts.unitInterval ∧ window k s x ∧
      (x : OAI.StandardMapEntropy.Circle) = z.1 := by
  have hp : 0 < K k := by linarith
  obtain ⟨s,hs,hx⟩ := nearest hp z.1
  obtain ⟨a,he,ha⟩ := hx _ Sign.one
  obtain ⟨⟨f,hf⟩,hl,hr⟩ := hz
  have hb := center_cap hk hf hl hr
  rw [← he] at hb
  have hw : |a| ≤ 0.34 := coordinate_bound hk Sign.one hs ha hb
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨s,lift k 1 s a,hs,lift_mem hk Sign.one hs (hw.trans (by norm_num)),
    by rw [window,coord_lift Sign.one hs hp]; exact hw,he⟩

def E (k s p : ℝ) := 1.52 * density k (lift k 1 s 0) p

theorem E_cont (k s : ℝ) : Continuous (E k s) :=
  continuous_const.mul (density_cont _ _)

theorem two_step (k : ℝ) (hi : Direction i)
    (hx : (x : OAI.StandardMapEntropy.Circle) = z.1)
    (hp : (p : OAI.StandardMapEntropy.Circle) = q k z i) :
    v k z (i*2) = V k (phi k p-x) := by
  have ht := directed_step k z hi 1
  rw [mul_one,sub_self,mul_zero,q_zero,← hp,← hx,← coe_phi,← AddCircle.coe_sub] at ht
  rw [v,show (2:ℤ) = 1+1 by decide,ht]
  rfl

theorem field_error (hk : 1550 ≤ K k) (hs : Sign s)
    (hf : PeakField k z f) (hi : Direction i) (hv : 12 ≤ |v k z i|)
    (hx : (x : OAI.StandardMapEntropy.Circle) = z.1) (hw : window k s x)
    (hp : (p : OAI.StandardMapEntropy.Circle) = q k z i) :
    |f i - 1/v k z i| + (M k ^4)⁻¹/2 ≤ E k s p := by
  have h := hf.precise hi (n := 1) (by decide) (by decide)
  rw [mul_one,sub_self,mul_zero,hf.1,show (1:ℤ)+1 = 2 by decide] at h
  have h₂ := hf.error hk hi (n := 2) (by decide) (by decide)
  rw [show (2:ℤ)-1 = 1 by decide,mul_one,two_step k hi hx hp] at h₂
  have he : v k z i = V k p := by rw [v,← hp]; rfl
  rw [he] at h hv ⊢
  have hb (w : ℝ) : |V k w| ≤ M k := (potential_cap hk w).trans (by rw [M_eq]; linarith)
  exact entry_error hk hv (hb p) (hb _) h h₂
    (hf.bound hi (by decide) (by decide)) (hf.bound hi (by decide) (by decide))
    (delta (by linarith only [hk]) hs hw p)

end StandardMapModerateThreshold.Large

/-!
## Selecting the more expensive of the two readings
-/

namespace StandardMapModerateThreshold.Large

open Real Set MeasureTheory intervalIntegral OAI.StandardMapEntropy Low Charts

variable {k x a p s : ℝ}
variable {R C : ℝ}

def tube (k s R C : ℝ) : Set Plane :=
  {z | z.1 ∈ Charts.unitInterval ∧ z.2 ∈ Ioc (0:ℝ) 1 ∧ window k s z.1 ∧
    R ≤ A k z.2 ∧ 12 ≤ A k (phi k z.1 - z.2) ∧ |defect k z.2 z.1| ≤ 2 * (C * E k s z.2)}

def image (k s R C : ℝ) := project '' tube k s R C

theorem tube_measurable (k s R C : ℝ) : MeasurableSet (tube k s R C) := by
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
          (measurableSet_le hf.abs (measurable_const.mul (measurable_const.mul ((E_cont k s).measurable.comp
            measurable_snd))))))))

variable {z : Torus}

theorem real_defect
    (hx : (x : OAI.StandardMapEntropy.Circle) = z.1)
    (hp : (p : OAI.StandardMapEntropy.Circle) = z.2) (k : ℝ) :
    V k x = torusPotential k z.1 ∧ V k p = v k z (-1) ∧ V k (phi k x-p) = v k z 1 := by
  rw [v,prev,v,← rev_snd,rev,← hx,← hp]
  refine ⟨rfl,rfl,?_⟩
  change V k (phi k x-p) = torusPotential k (2 • (x : OAI.StandardMapEntropy.Circle) +
    kick k (x : OAI.StandardMapEntropy.Circle) - (p : OAI.StandardMapEntropy.Circle))
  rw [← coe_phi,← AddCircle.coe_sub]
  rfl

def gap (k : ℝ) (z : Torus) := torusPotential k z.1-1/v k z (-1)-1/v k z 1

theorem gap_rev (k : ℝ) (z : Torus) : gap k (rev k z) = gap k z := by
  rw [gap,rev_v,rev_v,neg_neg,sub_right_comm]
  rfl

theorem mem_image (hx : (x : OAI.StandardMapEntropy.Circle) = z.1)
    (hp : (p : OAI.StandardMapEntropy.Circle) = z.2) (hx' : x ∈ Charts.unitInterval)
    (hp' : p ∈ Ioc (0:ℝ) 1) (hw : window k s x) (hl : R ≤ |v k z (-1)|)
    (hr : 12 ≤ |v k z 1|) (hg : |gap k z| ≤ 2 * (C * E k s p)) : z ∈ image k s R C := by
  obtain ⟨h₀,h₁,h₂⟩ := real_defect hx hp k
  refine ⟨(x,p),⟨hx',hp',hw,?_,?_,?_⟩,Prod.ext hx hp⟩
  · change R ≤ |V k p|; rw [h₁]; exact hl
  · change 12 ≤ |V k (phi k x-p)|; rw [h₂]; exact hr
  change |defect k p x| ≤ _
  rw [defect,h₀,h₁,h₂]
  exact hg

theorem gap_bound (hk : 1550 ≤ K k) (hs : Sign s) (hz : z ∈ large k)
    (hx : (x : OAI.StandardMapEntropy.Circle) = z.1) (hw : window k s x)
    (hp : (p : OAI.StandardMapEntropy.Circle) = z.2)
    (ha : (a : OAI.StandardMapEntropy.Circle) = (rev k z).2) :
    |gap k z| ≤ E k s p + E k s a := by
  obtain ⟨⟨f,hf⟩,hl,hr⟩ := hz
  have h₀ := center_precise hf
  have h₁ := field_error hk hs hf (.inr rfl) hl hx hw (hp.trans (prev _ _).symm)
  have h₂ := field_error hk hs hf (.inl rfl) hr hx hw (ha.trans (rev_snd _ _))
  have he : gap k z = (torusPotential k z.1-f (-1)-f 1) +
      ((f (-1)-1/v k z (-1))+(f 1-1/v k z 1)) := by unfold gap; abel
  rw [he]
  apply ((abs_add_le _ _).trans (add_le_add h₀ (abs_add_le _ _))).trans
  linarith only [h₁,h₂]

def bothAbove (k R : ℝ) := {z ∈ R5 k | R ≤ |v k z (-1)| ∧ R ≤ |v k z 1|}

theorem large_cover (hk : 1550 ≤ K k) (hR : 12 ≤ R) :
    bothAbove k R ⊆ both k (image k 1 R 1 ∪ image k (-1) R 1) := by
  intro z hz
  have hz' : z ∈ large k := ⟨hz.1,hR.trans hz.2.1,hR.trans hz.2.2⟩
  obtain ⟨s,x,hs,hx,hw,he⟩ := center_chart hk hz'
  let p := AddCircle.equivIoc (1:ℝ) 0 z.2
  let a := AddCircle.equivIoc (1:ℝ) 0 (rev k z).2
  have hp : (p.val : OAI.StandardMapEntropy.Circle) = z.2 := AddCircle.coe_equivIoc
  have ha : (a.val : OAI.StandardMapEntropy.Circle) = (rev k z).2 := AddCircle.coe_equivIoc
  have hp' : p.val ∈ Ioc (0:ℝ) 1 := by simpa using p.property
  have ha' : a.val ∈ Ioc (0:ℝ) 1 := by simpa using a.property
  have hg := gap_bound hk hs hz' he hw hp ha
  have h : image k s R 1 ⊆ image k 1 R 1 ∪ image k (-1) R 1 := by
    rcases hs with rfl|rfl
    · exact subset_union_left
    exact subset_union_right
  rcases le_total (E k s a.val) (E k s p.val) with hl|hl
  · exact .inl (h (mem_image he hp hx hp' hw hz.2.1 hz'.2.2 (by linarith only [hg,hl])))
  refine .inr (h (mem_image (z := rev k z) he ha hx ha' hw ?_ ?_ ?_))
  · rw [rev_v,neg_neg]; exact hz.2.2
  · rw [rev_v]; exact hz'.2.1
  rw [gap_rev]
  linarith only [hg,hl]

end StandardMapModerateThreshold.Large

/-!
## Area of a single oriented tube
-/

namespace StandardMapModerateThreshold.Large

open Real Set MeasureTheory intervalIntegral OAI.StandardMapEntropy Low Charts

variable {k x a b p s : ℝ}

open scoped ENNReal
open Metric

variable {R c : ℝ}

def support (k R : ℝ) := Ioc (0:ℝ) 1 ∩ {p | R ≤ A k p}

theorem support_measurable (k R : ℝ) : MeasurableSet (support k R) :=
  measurableSet_Ioc.inter (isClosed_le continuous_const (cont_A _)).measurableSet

def height (k s c p : ℝ) := ((6.1104*c)/Γ k) * density k (lift k 1 s 0) p

theorem height_nonneg (hc : 0 ≤ c) (hk : 0 < K k) (s p : ℝ) : 0 ≤ height k s c p :=
  mul_nonneg (div_nonneg (by positivity) (Γ_pos hk).le) (density_nonneg _ _ _)

theorem height_integrable (k s R c : ℝ) : IntegrableOn (height k s c) (support k R) := by
  have hc : Continuous (height k s c) := continuous_const.mul (density_cont _ _)
  exact (hc.integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set
    (inter_subset_left.trans Ioc_subset_Icc_self)

theorem tube_width (hk : 1550 ≤ K k) (hs : Sign s)
    (hx : (x,p) ∈ tube k s R c) (ha : (a,p) ∈ tube k s R c) : |x-a| ≤ height k s c p := by
  obtain ⟨_,_,hx,_,hl,hx'⟩ := hx
  obtain ⟨_,_,ha,_,hr,ha'⟩ := ha
  have hd := width hk hs hx ha hl hr hx' ha'
  change Γ k * |x-a| ≤ 4.02 * (c * E k s p) at hd
  rw [height,div_mul_eq_mul_div,le_div_iff₀ (Γ_pos (by linarith : 0 < K k))]
  unfold E at hd
  linarith only [hd]

theorem tube_section (hk : 1550 ≤ K k) (hs : Sign s) (p : ℝ) :
    volume ((fun x => (x,p)) ⁻¹' tube k s R c) ≤
      ENNReal.ofReal ((support k R).indicator (height k s c) p) := by
  by_cases h : p ∈ support k R
  · rw [indicator_of_mem h]
    apply (Real.volume_le_diam _).trans
    rw [ediam_le_iff]
    intro x hx a ha
    rw [edist_dist,Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (tube_width hk hs hx ha)
  have he : (fun x => (x,p)) ⁻¹' tube k s R c = ∅ := eq_empty_iff_forall_notMem.mpr
    fun _ hx => h ⟨hx.2.1,hx.2.2.2.1⟩
  rw [he,measure_empty]
  exact bot_le

theorem tube_volume (hc : 0 ≤ c) (hk : 1550 ≤ K k) (hs : Sign s) :
    volume (tube k s R c) ≤ ENNReal.ofReal (∫ p in support k R, height k s c p) := by
  have hm := support_measurable k R
  have hi := (height_integrable k s R c).integrable_indicator hm
  have hn : 0 ≤ᵐ[volume] (support k R).indicator (height k s c) := Filter.Eventually.of_forall
    (indicator_nonneg (fun p _ => height_nonneg hc (by linarith : 0 < K k) s p))
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm (tube_measurable k s R c),
    ← MeasureTheory.integral_indicator hm,ofReal_integral_eq_lintegral_ofReal hi hn]
  exact lintegral_mono (tube_section (R := R) hk hs)

theorem image_area (hc : 0 ≤ c) (hk : 1550 ≤ K k) (hs : Sign s) :
    area.real (image k s R c) ≤ ∫ p in support k R, height k s c p := by
  have h : tube k s R c ⊆ cell 0 := by
    rintro z ⟨hx,hp,_⟩
    exact ⟨hx,by simpa using hp⟩
  rw [Measure.real,image,project_measure_cell (tube_measurable k s R c) h]
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top (tube_volume (R := R) hc hk hs)).trans_eq
  exact ENNReal.toReal_ofReal (setIntegral_nonneg (support_measurable k R)
    (fun p _ => height_nonneg hc (by linarith : 0 < K k) s p))

def amount (c : ℝ) (S : Set Torus) := c * OAI.StandardMapEntropy.area.real S

theorem image_price (hc : 0 ≤ c) (hk : 1550 ≤ K k) (hs : Sign s) {C : ℝ}
    (hd : charge k (lift k 1 s 0) (support k R) ≤ C) :
    2*π*amount (scale k * K k) (image k s R c) ≤ (6.1104*c)*C := by
  have hi := image_area (R := R) hc hk hs
  change OAI.StandardMapEntropy.area.real (image k s R c) ≤ ∫ p in support k R, height k s c p at hi
  unfold height at hi
  rw [MeasureTheory.integral_const_mul] at hi
  have hg : 0 < Γ k := Γ_pos (by linarith only [hk])
  rw [div_mul_eq_mul_div,le_div_iff₀ hg] at hi
  have hp := scale_pos hk
  have hh := mul_le_mul_of_nonneg_left hi hp.le
  change scale k * (∫ p in support k R, density k (lift k 1 s 0) p) ≤ _ at hd
  have he : 2*π*amount (scale k * K k) (image k s R c) = scale k * (OAI.StandardMapEntropy.area.real (image k s R c) * Γ k) := by
    unfold amount Γ
    ring
  linarith only [he,hh,mul_le_mul_of_nonneg_left hd hc]

theorem amount_mono {S T : Set Torus} {c : ℝ} (hc : 0 ≤ c) (h : S ⊆ T) :
    amount c S ≤ amount c T :=
  mul_le_mul_of_nonneg_left (measureReal_mono h) hc

theorem amount_union {c : ℝ} (hc : 0 ≤ c) (S T : Set Torus) :
    amount c (S ∪ T) ≤ amount c S + amount c T := by
  unfold amount
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (measureReal_union_le _ _) hc

theorem amount_both {c : ℝ} (hc : 0 ≤ c) (k : ℝ) (T : Set Torus) :
    amount c (both k T) ≤ 2 * amount c T := by
  rw [two_mul]
  apply (amount_union hc _ _).trans (add_le_add_right _ _)
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
    ((rev_preserving k).measure_preimage_le T)) hc

theorem both_bound (hk : 1550 ≤ K k) (hc₀ : 0 ≤ c) {T : Set Torus}
    (ht : T ⊆ both k (image k 1 R c ∪ image k (-1) R c)) {C D : ℝ}
    (h : ∀ s, Sign s → charge k (lift k 1 s 0) (support k R) ≤ C)
    (hD : 0 ≤ D) (hC : 4*6.1104*c*C ≤ 2*3.1415*D) :
    amount (scale k * K k) T ≤ D := by
  have hc := mul_nonneg (scale_pos hk).le (by linarith only [hk] : 0 ≤ K k)
  apply (amount_mono hc ht).trans ((amount_both hc _ _).trans _)
  apply (mul_le_mul_of_nonneg_left (amount_union hc _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*π)
  linarith only [hC, image_price hc₀ hk Sign.one (h 1 Sign.one),
    image_price hc₀ hk Sign.negOne (h _ Sign.negOne),mul_le_mul_of_nonneg_right pi_gt_d4.le hD,hD]

theorem both_price (hk : 1550 ≤ K k) (hR : 12 ≤ R) {C D : ℝ}
    (h : ∀ s, Sign s → charge k (lift k 1 s 0) (support k R) ≤ C)
    (hD : 0 ≤ D) (hC : 4*6.1104*C ≤ 2*3.1415*D) :
    amount (scale k * K k) (bothAbove k R) ≤ D :=
  both_bound hk zero_le_one (large_cover hk hR) h hD (by linarith only [hC])

theorem large_near (hk : 1550 ≤ K k) (hj : Near k) :
    amount (scale k * K k) (large k) ≤ 0.0991 := by
  refine both_price hk (le_refl 12) (C := 0.02546) ?_ (by norm_num) (by norm_num)
  intro s hs
  have hd := density_bound hk hj hs
  rw [setIntegral_indicator (isClosed_le continuous_const (cont_A k)).measurableSet] at hd
  exact hd

end StandardMapModerateThreshold.Large
