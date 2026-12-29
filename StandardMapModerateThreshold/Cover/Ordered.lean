module

public import StandardMapModerateThreshold.Decay.Tail

/-!
# Selection up to a relative tolerance
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Cover

open Real MeasureTheory Set Filter Flow Decay
open scoped Topology ENNReal

variable {f g w : ℝ → ℝ} {a b c m R s x y : ℝ}

/-- The assigned scales need neither compact graphs nor measurable choices. -/
theorem choose_width {E : Set ℝ} (hne : E.Nonempty) (hm : 0 < m)
    (hw : ∀ z ∈ E, w z ∈ Icc m R) :
    ∃ z ∈ E, z - sInf E ≤ w z ∧
      ∀ y ∈ E, y-sInf E ≤ w z → w y ≤ 1.0001 * w z := by
  let A := {z ∈ E | z-sInf E ≤ w z}
  have ha : A.Nonempty := by
    obtain ⟨z,hz,hz'⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf E) hm)
    exact ⟨z,hz,by linarith only [hz',(hw z hz).1]⟩
  have hb : BddAbove (w '' A) := ⟨R,by
    rintro _ ⟨z,hz,rfl⟩; exact (hw z hz.1).2⟩
  have ha' := ha.image w
  let W := sSup (w '' A)
  have hp : 0 < W := by
    obtain ⟨z,hz⟩ := ha
    exact (hm.trans_le (hw _ hz.1).1).trans_le (le_csSup hb (mem_image_of_mem w hz))
  have h' : W/1.0001 < W := by
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 1.0001)]
    linarith only [hp]
  obtain ⟨_,⟨z,hz,rfl⟩,ht⟩ := exists_lt_of_lt_csSup ha' h'
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 1.0001),mul_comm] at ht
  refine ⟨z,hz.1,hz.2,fun y hy hy' => ?_⟩
  by_contra! h
  have hm : y ∈ A := ⟨hy,by linarith only [h,hy',hp,ht]⟩
  exact h.not_ge ((le_csSup hb (mem_image_of_mem w hm)).trans ht.le)

theorem strip (h : Pay g) (hcg : c ≤ R) (hc : 0 ≤ c)
    {E : Set ℝ} (he : E.Nonempty) (hg : ∀ z ∈ E, ∀ t ∈ Ico z (z+R), 1 ≤ g t)
    (hl : BddBelow E) :
    c ≤ ∫ t in Ico (sInf E) (sInf E+c), g t := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ico.symm]
  have hh : c = ∫ _t in Ioo (sInf E) (sInf E+c), (1:ℝ) := by
    rw [setIntegral_const,volume_real_Ioo,add_sub_cancel_left,max_eq_left hc,smul_eq_mul,mul_one]
  apply le_trans hh.le
  refine setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne)
    (h.int_on measure_Ioo_lt_top.ne) measurableSet_Ioo (fun t ht => ?_)
  obtain ⟨z,hz,hz'⟩ := exists_lt_of_csInf_lt he ht.1
  exact hg z hz t ⟨hz'.le,by linarith only [ht.2,csInf_le hl hz,hcg]⟩

def Major (f g : ℝ → ℝ) (a b R : ℝ) :=
  ∀ z ∈ Ico a b, 0 < f z → ∀ t ∈ Ico z (z+R), 1 ≤ g t

def sweepTest (f w : ℝ → ℝ) (a b m R : ℝ) :=
  ∀ z ∈ Ico a b, 1 < f z → w z ∈ Icc m R ∧
    ∀ u, a ≤ u → u ≤ z → z-u ≤ w z →
      (∀ y ∈ Ico u (min b (u+w z)), 1 < f y → w y ≤ 1.0001*w z) →
      (∫ y in Ico u (min b (u+w z)), f y) ≤ w z

theorem ordinary (hf : Pay f) (hg : Pay g) (hR : 0 < R) (hn : Major f g a b R)
    (h : ∀ z ∈ Ico a b, f z ≤ 1) :
    (∫ t in Ico a b, f t) ≤ ∫ t in Ico a b, g t := by
  apply setIntegral_mono_on (hf.int_on measure_Ico_lt_top.ne)
    (hg.int_on measure_Ico_lt_top.ne) measurableSet_Ico
  intro t ht
  rcases (hf.nn t).eq_or_lt with he|he
  · exact he.ge.trans (hg.nn _)
  exact (h _ ht).trans (hn t ht he t ⟨le_rfl,lt_add_of_pos_right _ hR⟩)

theorem sweep (hf : Pay f) (hg : Pay g) (hm : 0 < m) (hR : 0 < R)
    (hn : Major f g a b R) (ht : sweepTest f w a b m R) :
    (∫ t in Ico a b, f t) ≤ ∫ t in Ico a (b+R), g t := by
  obtain ⟨n,h⟩ := exists_nat_gt ((b-a)/m)
  have h' := (div_lt_iff₀ hm).mp h
  clear h
  induction n generalizing a with
  | zero =>
    rw [Nat.cast_zero,zero_mul,sub_neg] at h'
    rw [Ico_eq_empty_of_le h'.le,setIntegral_empty]
    exact integral_nonneg hg.nn
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at h'
    let E := {x ∈ Ico a b | 1 < f x}
    by_cases hE : E.Nonempty
    case neg =>
      apply (ordinary hf hg hR hn (fun x hx => le_of_not_gt (fun h => hE ⟨x,hx,h⟩))).trans
      exact setIntegral_mono_set (hg.int_on measure_Ico_lt_top.ne)
        (Eventually.of_forall hg.nn) (Eventually.of_forall (Ico_subset_Ico_right
          (le_add_of_nonneg_right hR.le)))
    have hl : BddBelow E := ⟨a,fun _ hx => hx.1.1⟩
    let s := sInf E
    have ha : a ≤ s := le_csInf hE fun _ hx => hx.1.1
    obtain ⟨z,hz,hz',hw⟩ := choose_width (w := w) (R := R) hE hm (fun _ hx => (ht _ hx.1 hx.2).1)
    have hs : s ≤ z := csInf_le hl hz
    have hb : s ≤ b := hs.trans hz.1.2.le
    obtain ⟨⟨hd,he⟩,ht'⟩ := ht z hz.1 hz.2
    have hp := hm.trans_le hd
    have hleft : (∫ t in Ico a s, f t) ≤ ∫ t in Ico a s, g t := by
      apply ordinary hf hg hR (fun x hx => hn x (Ico_subset_Ico_right hb hx))
      intro x hx
      exact le_of_not_gt fun he =>
        hx.2.not_ge (csInf_le hl (show x ∈ E from ⟨Ico_subset_Ico_right hb hx,he⟩))
    have hmid := ht' s ha hs hz' fun y hy hy' =>
      hw y ⟨⟨ha.trans hy.1,hy.2.trans_le (min_le_left _ _)⟩,hy'⟩
        (sub_le_iff_le_add'.mpr (hy.2.trans_le (min_le_right _ _)).le)
    have hm' : w z ≤ ∫ t in Ico s (s+w z), g t :=
      strip hg he hp.le hE (fun y hy => hn _ hy.1 (zero_lt_one.trans hy.2)) hl
    rw [split_integral ha hb (hf.int_on measure_Ico_lt_top.ne),
      split_integral ha (by linarith only [hb,hR] : s ≤ b+R) (hg.int_on measure_Ico_lt_top.ne),
      split_integral (le_add_of_nonneg_right hp.le) (add_le_add hb he)
        (hg.int_on measure_Ico_lt_top.ne)]
    apply add_le_add hleft
    rcases le_or_gt b (s+w z) with hlast|hnext
    · rw [min_eq_left hlast] at hmid
      exact le_add_of_le_of_nonneg (hmid.trans hm') (integral_nonneg hg.nn)
    rw [min_eq_right hnext.le] at hmid
    rw [split_integral (le_add_of_nonneg_right hp.le) hnext.le
      (hf.int_on measure_Ico_lt_top.ne)]
    have hsub : a ≤ s+w z := ha.trans (le_add_of_nonneg_right hp.le)
    refine add_le_add (hmid.trans hm') (ih (a := s+w z) ?_ ?_ ?_)
    · exact fun y hy => hn _ (Ico_subset_Ico_left hsub hy)
    · intro y hy hy'
      obtain ⟨h₁,h₂⟩ := ht y (Ico_subset_Ico_left hsub hy) hy'
      exact ⟨h₁,fun u hu => h₂ u (hsub.trans hu)⟩
    linarith only [h',hd,ha]

end StandardMapModerateThreshold.Cover

/-!
## Integration over ordered scales with varying depth
-/

namespace StandardMapModerateThreshold.Cover

open Real MeasureTheory Set Filter Flow Decay
open scoped Topology ENNReal

variable {f g w : ℝ → ℝ} {a b m R q s x y r δ : ℝ}
variable {V : ℕ → ℝ → ℝ} {n l : ℕ} {z : ℝ}

/-- A majorant on a test interval for the forward neighborhood of
the retained points. The right endpoint has a separate error allowance. -/
def Shield (f : ℝ → ℝ) (s u w δ q : ℝ) :=
  ∃ J : ℝ → ℝ, Pay J ∧ (∫ t in Ico s (s+w), J t) ≤ (q-δ)*w ∧
    ∀ x ∈ Ico s u, 0 < f x → ∀ t ∈ Ico s (s+w), |t-x| ≤ δ*w → 1 ≤ J t

theorem Shield.expand (h : Shield f s b r δ q) (hr : 0 < r) (hd : 0 < δ) (hb : b ≤ s+r) :
    ∃ g : ℝ → ℝ, Pay g ∧ Major f g s b (δ*r) ∧
      (∫ t in Ico s (b+δ*r), g t) ≤ q*r := by
  obtain ⟨J,hj,hc,ht⟩ := h
  let g := (Iio (s+r)).piecewise J (fun _ => (1:ℝ))
  have hg : Pay g := paid_piece hj (pay_const zero_le_one) measurableSet_Iio
  refine ⟨g,hg,?_,?_⟩
  · intro x hx hf t hy
    by_cases hm : t ∈ Iio (s+r)
    · rw [show g t = J t from piecewise_eq_of_mem _ _ _ hm]
      apply ht x hx hf t ⟨hx.1.trans hy.1,hm⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
      exact sub_le_iff_le_add'.mpr hy.2.le
    exact (show g t = 1 from piecewise_eq_of_notMem _ _ _ hm).ge
  have h₁ : (∫ t in Ico s (s+r), g t) = ∫ t in Ico s (s+r), J t :=
    setIntegral_congr_fun measurableSet_Ico fun _ hx =>
      piecewise_eq_of_mem _ _ _ (show _ ∈ Iio (s+r) from hx.2)
  have h₂ : (∫ t in Ico (s+r) (s+r+δ*r), g t) = δ*r := by
    rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ => (1:ℝ))
      (fun t hx => piecewise_eq_of_notMem _ _ _ (show t ∉ Iio (s+r) from hx.1.not_gt)),
      setIntegral_const,volume_real_Ico,add_sub_cancel_left,max_eq_left (by positivity),
      smul_eq_mul,mul_one]
  apply le_trans (setIntegral_mono_set (hg.int_on measure_Ico_lt_top.ne)
    (Eventually.of_forall hg.nn) (Eventually.of_forall (Ico_subset_Ico_right
      (add_le_add_left hb (δ*r)))))
  rw [split_integral (le_add_of_nonneg_right hr.le) (le_add_of_nonneg_right (by positivity : 0 ≤ δ*r))
    (hg.int_on measure_Ico_lt_top.ne),h₁,h₂]
  linarith only [hc]

def balance (f : ℝ → ℝ) (q : ℝ) (l : ℕ) (z : ℝ) := q^l*f z

/-- The desired integral need not involve the maximal depth. Any
measurable payment with enough successful tests at each point suffices. -/
structure Ordered (f : ℝ → ℝ) (a b m δ q : ℝ) (V : ℕ → ℝ → ℝ) (n : ℕ) : Prop where
  pay : Pay f
  rate : 0 < q
  saving : q ≤ 1
  gap : 0 < δ
  minimum : 0 < m
  depth : ∀ z ∈ Ico a b, balance f q n z ≤ 1
  floor : ∀ l < n, ∀ z ∈ Ico a b, 1 < balance f q l z → m ≤ V l z
  step : ∀ l, l+1 < n → ∀ z ∈ Ico a b, 1 < balance f q (l+1) z →
    1.0001 * V (l+1) z ≤ δ*V l z
  test : ∀ l < n, ∀ z ∈ Ico a b, 1 < balance f q l z →
    ∀ s u, a ≤ s → u ≤ b → z ∈ Icc s u → z-s ≤ V l z → u ≤ s+V l z →
    (∀ y ∈ Ico s u, 1 < balance f q l y → V l y ≤ 1.0001*V l z) →
    Shield f s u (V l z) δ q

theorem pay_balance (h : Pay f) (hq : 0 < q) (l : ℕ) : Pay (balance f q l) :=
  (pay_const (pow_pos hq l).le).mul h

theorem pos_of_balance (h : Pay f) {l : ℕ}
    (he : 0 < balance f q l z) : 0 < f z := by
  rcases (h.nn z).eq_or_lt with hh|hh
  · rw [balance,← hh,mul_zero] at he
    exact (lt_irrefl _ he).elim
  exact hh

theorem Ordered.integrate (h : Ordered f a b m δ q V n) (hl : l ≤ n)
    (hx : a ≤ x) (hy : y ≤ b) (hr : 0 < R) (hg : Pay g) (hm : Major f g x y R)
    (hw : ∀ z ∈ Ico x y, 1 < balance f q l z → V l z ≤ R) :
    (∫ t in Ico x y, balance f q l t) ≤ ∫ t in Ico x (y+R), g t := by
  induction hl using Nat.decreasingInduction generalizing x y R g with
  | self =>
    refine sweep (w := fun _ => 0) (pay_balance h.pay h.rate n) hg h.minimum hr
      (fun z hz hh => hm z hz (pos_of_balance h.pay hh)) ?_
    intro z hz hh
    exact (hh.not_ge (h.depth z (Ico_subset_Ico hx hy hz))).elim
  | of_succ l hl ih =>
    refine sweep (w := V l) (pay_balance h.pay h.rate l) hg h.minimum hr
      (fun z hz hh => hm z hz (pos_of_balance h.pay hh)) ?_
    intro z hz hh
    have h₀ := Ico_subset_Ico hx hy hz
    have hv := h.floor _ hl _ h₀ hh
    have hp := h.minimum.trans_le hv
    refine ⟨⟨hv,hw z hz hh⟩,fun s hs hz' h₁ h₂ => ?_⟩
    let u := min y (s+V l z)
    have hu : u ≤ y := min_le_left _ _
    have hu' : u ≤ s+V l z := min_le_right _ _
    have ht := h.test _ hl _ h₀ hh s u (hx.trans hs) (hu.trans hy)
      ⟨hz',le_min hz.2.le (sub_le_iff_le_add'.mp h₁)⟩ h₁ hu' h₂
    obtain ⟨G,hg',hm',he⟩ := ht.expand hp h.gap hu'
    have hw' (t) (ht : t ∈ Ico s u) (ht' : 1 < balance f q (l+1) t) :
        V (l+1) t ≤ δ*V l z := by
      have hmt := Ico_subset_Ico (hx.trans hs) (hu.trans hy) ht
      have hv' : l+1 < n := lt_of_le_of_ne hl fun hln =>
        ht'.not_ge (hln.symm ▸ h.depth t hmt)
      have hk : balance f q (l+1) t ≤ balance f q l t :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h.rate.le h.saving (Nat.le_succ _)) (h.pay.nn _)
      have hc := h₂ t ht (ht'.trans_le hk)
      have he' := h.step l hv' t hmt ht'
      linarith only [he',mul_le_mul_of_nonneg_left hc h.gap.le]
    have hbound := (ih (hx.trans hs) (hu.trans hy) (mul_pos h.gap hp) hg' hm' hw').trans he
    rw [show balance f q (l+1) = fun t => q*balance f q l t by
      ext t; rw [balance,balance,pow_succ',mul_assoc],integral_const_mul] at hbound
    exact (mul_le_mul_iff_right₀ h.rate).mp hbound

theorem Ordered.bound (h : Ordered f a b m δ q V n) (hab : a ≤ b) (hr : 0 < R)
    (hw : ∀ z ∈ Ico a b, 1 < f z → V 0 z ≤ R) :
    (∫ t in Ico a b, f t) ≤ b-a+R := by
  have ht := h.integrate (Nat.zero_le n) (le_refl a) (le_refl b) hr
    (pay_const zero_le_one) (fun _ _ _ _ _ => le_rfl) (by simpa [balance] using hw)
  rw [setIntegral_const,volume_real_Ico,max_eq_left (by linarith only [hab,hr]),
    smul_eq_mul,mul_one,show balance f q 0 = f by ext t; simp [balance]] at ht
  linarith only [ht]

end StandardMapModerateThreshold.Cover
