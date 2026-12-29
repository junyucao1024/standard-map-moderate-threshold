module

public import StandardMapModerateThreshold.Decay.Choices
public import StandardMapModerateThreshold.Flow.Layers

/-!
# Excess over a threshold in the prefix recursion
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Decay

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Set Flow

variable {p : ℝ → Rule} {s : Finset ℕ} {i : ℕ} {a b c d C D : ℝ} {Z : ℝ → ℝ}

def cut (Z : ℝ → ℝ) (t x : ℝ) := max 0 (Z x-t)

def addStep (Z : ℝ → ℝ) (d x : ℝ) := max 0 (d+Z x)

theorem add_pay (h : Pay Z) (d : ℝ) : Pay (addStep Z d) := by
  obtain ⟨b,_,hb⟩ := h.bd
  exact ⟨measurable_const.sup (measurable_const.add h.meas),fun _ => le_max_left _ _,
    max 0 (d+b),le_max_left _ _,fun x => max_le_max le_rfl (add_le_add_right (hb x) d)⟩

theorem cut_pay (h : Pay Z) (d : ℝ) : Pay (cut Z d) := by
  rw [show cut Z d = addStep Z (-d) by ext x; rw [cut,addStep,sub_eq_neg_add]]
  exact add_pay h _

theorem paid_piece {Y : ℝ → ℝ} (hz : Pay Z) (hy : Pay Y)
    {U : Set ℝ} [DecidablePred (· ∈ U)] (hu : MeasurableSet U) : Pay (U.piecewise Z Y) := by
  obtain ⟨b,hb,hb'⟩ := hz.bd
  obtain ⟨c,_,hc'⟩ := hy.bd
  refine ⟨hz.meas.piecewise hu hy.meas,fun x => ?_,max b c,hb.trans (le_max_left _ _),fun x => ?_⟩
  · by_cases hx : x ∈ U
    · rw [piecewise_eq_of_mem _ _ _ hx]; exact hz.nn _
    rw [piecewise_eq_of_notMem _ _ _ hx]; exact hy.nn _
  by_cases hx : x ∈ U
  · rw [piecewise_eq_of_mem _ _ _ hx]; exact (hb' _).trans (le_max_left _ _)
  rw [piecewise_eq_of_notMem _ _ _ hx]; exact (hc' _).trans (le_max_right _ _)

theorem split_integral (hab : a ≤ b) (hbc : b ≤ c) (h : IntegrableOn Z (Ico a c)) :
    (∫ x in Ico a c, Z x) = (∫ x in Ico a b, Z x) + ∫ x in Ico b c, Z x := by
  rw [← Ico_union_Ico_eq_Ico hab hbc] at h ⊢
  exact setIntegral_union (Set.disjoint_left.mpr fun _ hx hy => hx.2.not_ge hy.1)
    measurableSet_Ico (h.mono_set subset_union_left) (h.mono_set subset_union_right)

/-- The pair (t,r) in a schedule gives the bound C*r on the integrated
excess above t. Only the pair (0,1) is needed at the end of the recursion. -/
def Tail (tests : ℝ → ℝ → Prop) (Z : ℝ → ℝ) (a b C : ℝ) :=
  ∀ ⦃t r : ℝ⦄, tests t r → (∫ x in Ico a b, cut Z t x) ≤ C*r

theorem Tail.mean {tests : ℝ → ℝ → Prop} (h : Tail tests Z a b C) (hz : Pay Z)
    (h₀ : tests 0 1) : (∫ x in Ico a b, Z x) ≤ C := by
  simpa only [cut,sub_zero,max_eq_right (hz.nn _),mul_one] using h h₀

theorem cut_addStep (Z : ℝ → ℝ) (d t : ℝ) (hh : 0 ≤ t) :
    cut (addStep Z d) t = cut Z (t-d) := by
  ext x
  rw [cut,cut,addStep,← max_sub_sub_right,← max_assoc,max_eq_left (by linarith only [hh] :
    0-t ≤ 0),show d+Z x-t = Z x-(t-d) by abel]

structure Schedule where
  tests : ℝ → ℝ → Prop
  origin : tests 0 1
  nn : ∀ {t r}, tests t r → 0 ≤ t ∧ 0 ≤ r
  bid : ℝ → ℝ → Prop
  step : ∀ {Z a b y}, Pay Z → a ≤ b → Tail tests Z a b (b-a) → (∃ w, bid w y) →
    ∃ d, (∀ w, bid w y → w ≤ d) ∧ Tail tests (addStep Z d) a b ((b-a)*y)

def continuousTests (t r : ℝ) := 0 ≤ t ∧ r = exp (-t)

theorem start_test : continuousTests 0 1 := ⟨le_rfl,by norm_num⟩

theorem Tail.all (h : Tail continuousTests Z a b (b-a)) (hz : Pay Z) (hab : a ≤ b) (t : ℝ) :
    (∫ x in Ico a b, cut Z t x) ≤ (b-a)*exp (-t) := by
  rcases le_total 0 t with ht|ht
  · exact h ⟨ht,rfl⟩
  have he : cut Z t = fun x => Z x - t := by
    ext x; exact max_eq_right (sub_nonneg.mpr (ht.trans (hz.nn x)))
  rw [he,integral_sub (hz.int_on measure_Ico_lt_top.ne) (integrableOn_const measure_Ico_lt_top.ne),
    setIntegral_const,volume_real_Ico,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul]
  linarith only [h.mean hz start_test,mul_le_mul_of_nonneg_left (add_one_le_exp (-t)) (sub_nonneg.mpr hab)]

def continuousSchedule : Schedule where
  tests := continuousTests
  origin := start_test
  nn := by rintro t r ⟨h,rfl⟩; exact ⟨h,(exp_pos _).le⟩
  bid w y := exp w ≤ y
  step := by
    rintro Z a b y hz hab ht ⟨w,hw⟩
    have hy := (exp_pos _).trans_le hw
    refine ⟨log y,fun u hu => (le_log_iff_exp_le hy).mpr hu,?_⟩
    rintro t r ⟨hh,rfl⟩
    rw [cut_addStep _ _ _ hh,mul_assoc,← exp_log hy,log_exp,← exp_add,
      show log y + -t = -(t-log y) by abel]
    exact ht.all hz hab _

variable {M₀ : Schedule}

/-- A measurable reserve controls all prefixes, regardless of which prefix
or boundary solution is ultimately used. -/
def Cash (M₀ : Schedule) (p : ℝ → Rule) (s : Finset ℕ) (a b C : ℝ) :=
  ∃ Z, Pay Z ∧ (∀ x ∈ Ico a b, Reserve (p x) s (Z x)) ∧ Tail M₀.tests Z a b C

theorem Cash.empty (p : ℝ → Rule) (hab : a ≤ b) : Cash M₀ p ∅ a b (b-a) := by
  refine ⟨fun _ => 0,pay_const le_rfl,fun x _ => Reserve.empty _,?_⟩
  intro t r hh
  have ht' : max 0 (0-t) = 0 := max_eq_left (sub_nonpos.mpr (M₀.nn hh).1)
  simpa only [cut,ht',integral_zero] using (mul_nonneg (sub_nonneg.mpr hab) (M₀.nn hh).2)

theorem Cash.mono (h : Cash M₀ p s a b C) (hle : C ≤ D) : Cash M₀ p s a b D := by
  obtain ⟨Z,hz,hr,ht⟩ := h
  refine ⟨Z,hz,hr,?_⟩
  intro t r hh
  exact (ht hh).trans (mul_le_mul_of_nonneg_right hle (M₀.nn hh).2)

theorem Cash.step (h : Cash M₀ p s a b (b-a)) (hab : a ≤ b) (hi : ∀ j ∈ s, i < j)
    {y : ℝ} (hy : ∃ w, M₀.bid w y)
    (hp : ∀ x ∈ Ico a b, ∃ w, p x i w ∧ M₀.bid w y) :
    Cash M₀ p (insert i s) a b ((b-a)*y) := by
  obtain ⟨Z,hz,hr,ht⟩ := h
  obtain ⟨d,hu,hv⟩ := M₀.step hz hab ht hy
  refine ⟨addStep Z d,add_pay hz d,?_,hv⟩
  intro x hx
  obtain ⟨u,hp',hle⟩ := hp x hx
  exact ((hr x hx).step hi hp').mono (max_le_max le_rfl (add_le_add_left (hu u hle) _))

theorem Cash.append (h : Cash M₀ p s a b C) (h' : Cash M₀ p s b c D) (hab : a ≤ b) (hbc : b ≤ c) :
    Cash M₀ p s a c (C+D) := by
  obtain ⟨Z,hz,hr,ht⟩ := h
  obtain ⟨Y,hy,hr',ht'⟩ := h'
  let V := (Iio b).piecewise Z Y
  have hv : Pay V := paid_piece hz hy measurableSet_Iio
  have h₁ (x) (hx : x ∈ Ico a b) : V x = Z x :=
    piecewise_eq_of_mem _ _ _ (show x ∈ Iio b from hx.2)
  have h₂ (x) (hx : x ∈ Ico b c) : V x = Y x :=
    piecewise_eq_of_notMem _ _ _ (show x ∉ Iio b from hx.1.not_gt)
  refine ⟨V,hv,?_,?_⟩
  · intro x hx
    rw [← Ico_union_Ico_eq_Ico hab hbc] at hx
    rcases hx with hx|hx
    · rw [h₁ x hx]; exact hr x hx
    rw [h₂ x hx]; exact hr' x hx
  intro t r hh
  rw [split_integral hab hbc ((cut_pay hv t).int_on measure_Ico_lt_top.ne),add_mul]
  apply add_le_add
  · exact le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ico (g := cut Z t)
      fun x hx => by rw [cut,cut,h₁ x hx])) (ht hh)
  exact le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ico (g := cut Y t)
    fun x hx => by rw [cut,cut,h₂ x hx])) (ht' hh)

end StandardMapModerateThreshold.Decay
