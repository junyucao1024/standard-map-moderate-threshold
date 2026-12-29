module

public import StandardMapModerateThreshold.ArcStep.Denominator

/-!
# Paying one residual on an entire monotone branch
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.ArcStep

open Real Fine Flow Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y s t a r B w d C E u : ℝ} {S T : Set ℝ} {g h : ℝ → ℝ} {F G : Point → ℝ}

def price (s : ℝ) := 1+0.001667*s

def Owes (k s : ℝ) (F G : Point → ℝ) (r : ℝ) :=
  ∀ S, Window S → ∀ g, State k s S g →
    (∫ x in S, F (x,g x)) ≤ (∫ x in S, G (x,g x)) + r

theorem Owes.local_cost (ho : Owes k s F G r) (hf : Pay F) (hG : Pay G)
    (hg : State k s S g) : Local (F-G) g S r := by
  intro T ht wt
  have hs := hg.sub ht
  have hi := graph_int wt hs.toGraph hf
  have hj := graph_int wt hs.toGraph hG
  simp only [Pi.sub_apply,integral_sub hi hj]
  exact sub_le_iff_le_add'.mpr (ho _ wt _ hs)

theorem constant_bound (h : ∀ S, Window S → ∀ g, State k s S g →
    (∫ x in S, F (x,g x)) ≤ C * volume.real S + r) :
    Owes k s F (fun _ => C) r := by
  intro T wt h' hh'
  rw [setIntegral_const,smul_eq_mul,mul_comm (volume.real T)]
  exact h T wt _ hh'

theorem uncapped (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : w ≤ a*d) (hh : a*d ≤ s*w) :
    w*(x-s*y) ≤ a * (d*(x-y)) := by
  linarith only [mul_le_mul_of_nonneg_right hl hx,mul_le_mul_of_nonneg_right hh hy]

theorem capped (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ C) (hb : x-y ≤ C)
    (hl : w ≤ a*d) (hh : a*d ≤ s*w) (hw : 0 ≤ w) (hs : 1 ≤ s) (hd : u ≤ d) (hd₀ : 0 ≤ d)
    (ht : 0 ≤ t) :
    w*(x-s*y)-C*max 0 (w-t*u) ≤ min a t * (d*(x-y)) := by
  rcases le_total a t with h|h
  · rw [min_eq_left h]
    exact (sub_le_self _ (mul_nonneg hc (le_max_left _ _))).trans (uncapped hx hy hl hh)
  rw [min_eq_right h]
  by_cases he : w ≤ t*d
  · have hh' := (mul_le_mul_of_nonneg_right h hd₀).trans hh
    exact (sub_le_self _ (mul_nonneg hc (le_max_left _ _))).trans (uncapped hx hy he hh')
  have h₁ : (w-t*d)*(x-y) ≤ (w-t*u)*C :=
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (le_of_not_ge he))).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_left hd ht) _) hc)
  linarith only [h₁,mul_le_mul_of_nonneg_left (le_max_right 0 (w-t*u)) hc,
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hy hs) hw]

variable {P : Set ℝ} {W : ℝ → ℝ}

theorem send_price (hk : 1550 ≤ K k) (ws : Window S) (hg : State k s S g)
    (hs : s ≤ 0.21) (hm : Fine.Mono k S) (ht : Ticket P a B W) (ha : 5 ≤ a)
    (hr : ∀ x ∈ S, rad k (unit k) x ∈ P) (hv : 1/(a-s) ≤ t)
    (hf : Pay F) (hG : Pay G) (ho : Owes k t F G r)
    (hi : IntegrableOn h S)
    (he : ∀ x ∈ S, h x ≤ W (rad k (unit k) x) *
      (F (advance k g x,x)-price s*G (advance k g x,x))) :
    (∫ x in S, h x) ≤ B/(a-s)*r := by
  have hsa : s < a := by linarith only [ha,hs]
  have hl (x : ℝ) (hx : x ∈ S) := (ht.low _ (hr _ hx)).trans (rad_le (unit_large hk) k x)
  obtain ⟨h₁,h₂⟩ := hg.direct ws hk hs ha hl hv
  have hc := ratios hk ws hg hs hm ht hsa hr
  apply transport ws hg.toGraph h₁ (F := F-G) _
    (ho.local_cost hf hG h₂) hc.meas hc.ord
      (div_nonneg ht.cap (sub_nonneg.mpr hsa.le)) hc.bdd hi
  · exact fun x hx => (he _ hx).trans
      (uncapped (hf.nn _) (hG.nn _) (hc.low _ hx) (hc.high _ hx))
  exact Integrable.sub (graph_int h₁.image h₂.toGraph hf) (graph_int h₁.image h₂.toGraph hG)

theorem send_cap (hk : 1550 ≤ K k) (ws : Window S) (hg : State k s S g)
    (hs : s ≤ 0.21) (hm : Fine.Mono k S) (ht : Ticket P a B W) (ha : 5 ≤ a)
    (hr : ∀ x ∈ S, rad k (unit k) x ∈ P) (hv : 1/(a-s) ≤ t)
    (hf : Pay F) (hG : Pay G) (ho : Owes k t F G r)
    (hE : 0 ≤ E) (hC : 0 ≤ C) (hd : ∀ u, F u-G u ≤ C) (hi : IntegrableOn h S)
    (he : ∀ x ∈ S, h x ≤ W (rad k (unit k) x) *
      (F (advance k g x,x)-price s*G (advance k g x,x)) -
      C*max 0 (W (rad k (unit k) x)-E*(rad k (unit k) x-s))) :
    (∫ x in S, h x) ≤ E*r := by
  have hsa : s < a := by linarith only [ha,hs]
  have hl (x : ℝ) (hx : x ∈ S) := (ht.low _ (hr _ hx)).trans (rad_le (unit_large hk) k x)
  obtain ⟨h₁,h₂⟩ := hg.direct ws hk hs ha hl hv
  have hc := ratios hk ws hg hs hm ht hsa hr
  let m := fun x => min (densityRatio k s g W x) E
  have hm : MonotoneOn m S ∨ AntitoneOn m S := hc.ord.imp
    (fun h _ hx _ hy e => min_le_min (h hx hy e) le_rfl)
    (fun h _ hx _ hy e => min_le_min (h hx hy e) le_rfl)
  have h₃ (x : ℝ) (hx : x ∈ S) : m x ∈ Icc 0 E :=
    ⟨le_min (hc.bdd _ hx).1 hE,min_le_right _ _⟩
  have hj : IntegrableOn (fun y => (F-G) (y,inv k S g y)) (advance k g '' S) :=
    Integrable.sub (graph_int h₁.image h₂.toGraph hf) (graph_int h₁.image h₂.toGraph hG)
  apply transport ws hg.toGraph h₁ hj (ho.local_cost hf hG h₂)
    (hc.meas.min measurable_const) hm hE h₃ hi
  intro x hx
  have hp : 1 ≤ price s :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hg.slope _ hx)))
  exact (he _ hx).trans (capped (hf.nn _) (hG.nn _) hC (hd _) (hc.low _ hx)
    (hc.high _ hx) (ht.price _ (hr _ hx)).1 hp
    ((sub_le_sub_right (rad_le (unit_large hk) k x) _).trans (lower hg.toGraph k hx))
    (h₁.regular _ hx).le hE)

end StandardMapModerateThreshold.ArcStep

/-!
## The image length of a weak branch
-/

namespace StandardMapModerateThreshold.ArcStep

open Real Fine Flow Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y s a b r w u : ℝ} {S : Set ℝ} {g h : ℝ → ℝ} {G : Point → ℝ}

def level (k : ℝ) (x : ℝ) : ℝ := Flow.rad k (unit k) x

theorem level_cont (k : ℝ) : Continuous (level k) := rad_cont _ _
theorem level_le (hk : 1550 ≤ K k) (x : ℝ) : level k x ≤ A k x := rad_le (unit_large hk) _ _
theorem from_level (hk : 1550 ≤ K k) (x : ℝ) : level k x * unit k = A k x :=
  div_mul_cancel₀ _ (unit_pos hk).ne'

theorem image_volume (w : Window S) (hg : Graph s S g) (hi : InjOn (advance k g) S) :
    volume.real (advance k g '' S) = ∫ x in S, U k g x := by
  have he := integral_image_eq_integral_abs_deriv_smul w.op.measurableSet
    (fun x hx => (hg.step k x hx).hasDerivAt.hasDerivWithinAt (s := S)) hi (fun _ => (1:ℝ))
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using! he

theorem image_int (w : Window S) (hg : Graph s S g) (hi : InjOn (advance k g) S) :
    IntegrableOn (U k g) S := by
  have he := (integrableOn_image_iff_integrableOn_abs_deriv_smul w.op.measurableSet
    (fun x hx => (hg.step k x hx).hasDerivAt.hasDerivWithinAt (s := S)) hi (fun _ => (1:ℝ))).mp
      (integrableOn_const (hg.image_bdd w k).measure_lt_top.ne)
  simpa only [smul_eq_mul,mul_one] using! he

theorem weak_width (hk : 1550 ≤ K k) (w : Window S) (hg : Graph 0.02 S g)
    (h : ∀ x ∈ S, level k x ∈ Ioc 0.02 5.65) :
    Window (advance k g '' S) ∧ volume.real (advance k g '' S) ≤ 0.00167*unit k := by
  have hh (x : ℝ) (hx : x ∈ S) := (h x hx).1.trans_le (level_le hk x)
  have hd (x : ℝ) (hx : x ∈ S) :
      HasStrictDerivAt (advance k g) (deriv (advance k g) x) x := by
    rw [(hg.step k _ hx).hasDerivAt.deriv]
    exact hg.step k _ hx
  have hn (x : ℝ) (hx : x ∈ S) : deriv (advance k g) x ≠ 0 := by
    rw [(hg.step k _ hx).hasDerivAt.deriv]
    exact abs_pos.mp ((sub_pos.mpr (hh x hx)).trans_le (lower hg k hx))
  have hi := nonzero_inj w hd hn
  refine ⟨image_window w hd hn (hg.image_bdd w k),?_⟩
  rw [image_volume w hg hi]
  let G (u : ℝ) := (u+0.02)*unit k
  have hj : IntegrableOn G (Ioc 0 5.65) :=
    (show Continuous G by unfold G; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  apply ((density hk).branch w measurableSet_Ioc
    (Ioc_subset_Ioc le_rfl (by norm_num : (5.65:ℝ) ≤ 62)) (image_int w hg hi) hj
    (fun u hu => mul_nonneg (by linarith only [hu.1]) (unit_pos hk).le)
    (fun x hx => ⟨lt_trans (by norm_num) (h _ hx).1,(h _ hx).2⟩) ?_).trans
  · have h₁ : IntegrableOn (fun x => x) (Ioc (0:ℝ) 5.65) :=
      (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    unfold G
    rw [integral_mul_const,integral_add h₁ (integrableOn_const measure_Ioc_lt_top.ne),
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 5.65),integral_id,setIntegral_const,
      volume_real_Ioc,sub_zero,max_eq_left (by norm_num : (0:ℝ) ≤ 5.65),smul_eq_mul]
    linarith only [unit_pos hk]
  intro x hx
  apply (upper hg k hx).trans
  change _ ≤ (level k x+0.02)*unit k
  rw [add_mul,from_level hk]
  linarith only [unit_large hk]

theorem weak_variation (hk : 1550 ≤ K k) (w : Window S) (hg : Graph 0.02 S g)
    (h : ∀ x ∈ S, level k x ∈ Ioc 0.02 5.65) (hx : x ∈ S) (hy : y ∈ S) :
    |level k (advance k g x)-level k (advance k g y)| ≤ 16.4*unit k := by
  obtain ⟨hw,hl⟩ := weak_width hk w hg h
  apply (modulus_lip hk _ _).trans
  have hh := (Seam.width hw (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)).trans hl
  linarith only [hh,unit_pos hk]

theorem weak_short (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (w : Window S)
    (hg : Graph 0.02 S g) (h : ∀ x ∈ S, level k x ∈ Ioc 0.02 5.65) :
    volume.real (advance k g '' S) ≤ 0.0108 := by
  apply (weak_width hk w hg h).2.trans
  unfold unit
  rw [M_eq]
  linarith only [hu]

theorem active_product (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 54 ≤ b)
    (h : 36 ≤ a*(b+16.4*r)) : 27.6 ≤ a*r*b := by
  have hm : b+16.4*r ≤ (70.4/54)*(r*b) := by
    linarith only [hb,hr,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr)]
  linarith only [h,mul_le_mul_of_nonneg_left hm ha]

end StandardMapModerateThreshold.ArcStep

/-!
## One high branch suffices on the short image of a weak branch
-/

namespace StandardMapModerateThreshold.ArcStep

open Real Fine Flow Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z a b L B w u : ℝ} {S T : Set ℝ} {f g h : ℝ → ℝ}

/-- The fine grid only has two sides at a zero. Two active sides would
need an interval longer than the image of a weak letter. -/
theorem short_quarters (hk : 1550 ≤ K k) (w : Window S) (hw : volume.real S ≤ 0.0108)
    (hi : IntegrableOn f S)
    (hs : Quarters k S f B)
    (ht : ∀ T ⊆ S, Window T → Fine.Mono k T → (∀ x ∈ T, 1440 ≤ level k x) →
      (∫ x in T, f x) ≤ B/2)
    (hz : ∀ x ∈ S, level k x < 54 → f x ≤ 0) : (∫ x in S, f x) ≤ B := by
  obtain ⟨a,b,hab,rfl⟩ := w.as_interval
  rw [volume_real_Ioo,max_eq_left (sub_nonneg.mpr hab)] at hw
  obtain ⟨z,hc⟩ := cut_exists hk
  obtain ⟨i,ha,hb⟩ := bracket hc (by linarith only [hw] : b-a ≤ 0.125)
  let x := edge z (i+1)
  have hl : Fine.Mono k (Icc (edge z i) x) := hc.mono hk i
  have hr : Fine.Mono k (Icc x (edge z (i+1+1))) := hc.mono hk (i+1)
  rcases le_or_gt x a with h|h
  · exact hs _ Subset.rfl w (hr.sub (Ioo_subset_Icc_self.trans (Icc_subset_Icc h hb)))
  rcases le_or_gt b x with h'|h'
  · exact hs _ Subset.rfl w (hl.sub (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha h')))
  have h₁ := Ioo_subset_Ioo (le_refl a) h'.le
  have h₂ := Ioo_subset_Ioo h.le (le_refl b)
  have hL := hl.sub (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha le_rfl))
  have hR := hr.sub (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hb))
  rw [Fine.split hi h.le h'.le]
  rcases dichotomy hc hk (i+1) with h₀|he
  · have hu : x-a ≤ 0.0054 ∨ b-x ≤ 0.0054 := by
      rcases le_total (x-a) (b-x) with hv|hv
      · exact .inl (by linarith only [hv,hw])
      exact .inr (by linarith only [hv,hw])
    have hn (y : ℝ) (hy : y ∈ Ioo a b) (hv : |y-x| ≤ 0.0054) : f y ≤ 0 := by
      apply hz _ hy
      change level k x = 0 at h₀
      have hh : |level k y - level k x| ≤ 9800*|y-x| := modulus_lip hk y x
      linarith only [hv,h₀,(abs_le.mp hh).2]
    rcases hu with hu|hu
    · apply (add_le_add (show (∫ y in Ioo a x, f y) ≤ 0 from ?_)
        (hs _ h₂ (window_Ioo _ _) hR)).trans_eq (zero_add _)
      apply setIntegral_nonpos measurableSet_Ioo
      intro y hy
      exact hn _ (h₁ hy) (abs_le.mpr
        ⟨by linarith only [hy.1,hu],by linarith only [hy.2]⟩)
    apply (add_le_add (hs _ h₁ (window_Ioo _ _) hL)
      (show (∫ y in Ioo x b, f y) ≤ 0 from ?_)).trans_eq (add_zero _)
    apply setIntegral_nonpos measurableSet_Ioo
    intro y hy
    exact hn _ (h₂ hy) (abs_le.mpr
      ⟨by linarith only [hy.1],by linarith only [hy.2,hu]⟩)
  have hu (y : ℝ) (hy : y ∈ Ioo a b) : 1440 ≤ level k y := by
    change 1548 ≤ level k x at he
    have hd : |x-y| ≤ 0.0108 := abs_le.mpr
      ⟨by linarith only [hy.2,h,hw],by linarith only [hy.1,h',hw]⟩
    have hh : |level k x - level k y| ≤ 9800*|x-y| := modulus_lip hk x y
    linarith only [hd,he,(abs_le.mp hh).2]
  linarith only [ht _ h₁ (window_Ioo _ _) hL (fun y hy => hu _ (h₁ hy)),
    ht _ h₂ (window_Ioo _ _) hR (fun y hy => hu _ (h₂ hy))]

def Admits (k L : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  L < level k (advance k g x) ∧ 36 ≤ level k x * level k (g x) ∧
  36 ≤ level k x * level k (advance k g x)

structure Thin (k : ℝ) (S : Set ℝ) (g : ℝ → ℝ) : Prop where
  w : Window S
  state : State k 0.02 S g
  mono : Fine.Mono k S
  scale : ∀ x ∈ S, level k x ∈ Ioc 0.05 5.65

theorem Thin.level_pos (h : Thin k S g) (x : ℝ) (hx : x ∈ S) :
    level k x ∈ Ioc 0.02 5.65 :=
  ⟨lt_trans (by norm_num) (h.scale _ hx).1,(h.scale _ hx).2⟩

theorem Thin.floor (h : Thin k S g) (hk : 1550 ≤ K k)
    (hx : x ∈ S) (ha : Admits k L g x) : 0.97 * A k x ≤ U k g x := by
  have hp : 0 < level k x := lt_trans (by norm_num) (h.scale _ hx).1
  have hq : 0 < level k (g x) := pos_of_mul_pos_right
    (lt_of_lt_of_le (by norm_num) ha.2.1) hp.le
  have hv := ha.2.1.trans (mul_le_mul (level_le hk x) (level_le hk (g x)) hq.le
    (hp.le.trans (level_le hk x)))
  have ht : |deriv g x| ≤ 0.03*A k x := by
    apply le_of_mul_le_mul_right _ (hq.trans_le (level_le hk _))
    linarith only [hv,h.state.tie _ hx]
  apply le_trans _ (abs_sub_abs_le_abs_sub (V k x) (deriv g x))
  change _ ≤ A k x - |deriv g x|
  linarith only [ht]

/-- On a narrow branch the loss from moving the second point is
proportional to the first modulus. Retain that dependence for small rows. -/
def jointFloor (x : ℝ) := max 26.7 (34.7-16*x)

theorem jointFloor_le {a u b : ℝ} (hu : 1 ≤ u) (ha : 0 ≤ a) (hb : 54 ≤ b)
    (h : 36 ≤ a*(b+16.4*u)) : jointFloor a ≤ 0.97*(a*u)*b := by
  have ht := active_product hu ha hb h
  have hp := ha.trans (le_mul_of_one_le_right ha hu)
  apply max_le (by linarith only [ht])
  rcases le_total (a*u) 0.67 with hl|hl
  · have hv := mul_le_mul_of_nonneg_right h (by linarith only [hu] : 0 ≤ u)
    have he := mul_le_mul_of_nonneg_right (show a*u+a ≤ 1.34 by
      linarith only [hl,le_mul_of_one_le_right ha hu]) (sub_nonneg.mpr hu)
    linarith only [hv,he,hu,ha]
  linarith only [ha,mul_le_mul hl hb (by norm_num) hp]

theorem Thin.cross (h : Thin k S g) (hk : 1550 ≤ K k) (hL : 54 ≤ L)
    (hx : x ∈ S) (hy : y ∈ S) (ha : Admits k L g x) (hb : Admits k L g y) :
    jointFloor (level k x) ≤ U k g x * level k (advance k g y) := by
  have hp : 0 ≤ level k x := le_trans (by norm_num) (h.scale _ hx).1.le
  have hq := hL.trans hb.1.le
  have ht := (abs_le.mp (weak_variation hk h.w h.state.toGraph h.level_pos hx hy)).2
  have he := ha.2.2.trans (mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.mp ht) hp)
  have hu := jointFloor_le (unit_large hk) hp hq he
  rw [from_level hk] at hu
  linarith only [hu,mul_le_mul_of_nonneg_right (h.floor hk hx ha)
    (by linarith only [hq] : 0 ≤ level k (advance k g y))]

theorem Thin.cutoff (h : Thin k S g) (hk : 1550 ≤ K k) (hL : 54 ≤ L) :
    ∃ b ∈ Icc (54:ℝ) 700, ∀ x ∈ S, Admits k L g x →
      jointFloor (level k x)/b ≤ U k g x ∧ b ≤ level k (advance k g x) := by
  let D := insert (700:ℝ) ((level k ∘ advance k g) '' {x | x ∈ S ∧ Admits k L g x})
  have hlo : ∀ b ∈ D, 54 ≤ b := by
    rintro b (rfl|⟨x,⟨_,hx⟩,rfl⟩)
    · norm_num
    exact hL.trans hx.1.le
  have hn : D.Nonempty := ⟨700,mem_insert _ _⟩
  have hb : BddBelow D := ⟨54,hlo⟩
  have hs := le_csInf hn hlo
  refine ⟨sInf D,⟨hs,csInf_le hb (mem_insert _ _)⟩,fun x hx ha =>
    ⟨?_,csInf_le hb (.inr ⟨x,⟨hx,ha⟩,rfl⟩)⟩⟩
  have ht : 0.0485 ≤ U k g x := by
    linarith only [h.floor hk hx ha,(h.scale _ hx).1,level_le hk x]
  have hp : 0 < U k g x := by linarith only [ht]
  rw [div_le_iff₀ (by linarith only [hs] : 0 < sInf D),← div_le_iff₀' hp]
  apply le_csInf hn
  rintro b (rfl|⟨y,⟨hy,ha'⟩,rfl⟩)
  · rw [div_le_iff₀ hp]
    exact max_le (by linarith only [ht]) (by linarith only [ht,(h.scale x hx).1])
  exact (div_le_iff₀' hp).mpr (h.cross hk hL hx hy ha ha')

theorem Thin.narrow (h : Thin k S g) (hk : 1550 ≤ K k) (hL : 54 ≤ L) :
    ∃ b ∈ Icc (54:ℝ) 700, ∃ T ⊆ S, Window T ∧ (∀ x ∈ T, jointFloor (level k x)/b ≤ U k g x) ∧
      (∀ᵐ x ∂volume.restrict S, Admits k L g x → x ∈ T ∧ b ≤ level k (advance k g x)) := by
  obtain ⟨b,hb,he⟩ := h.cutoff hk hL
  have h₀ : 0 < b := by linarith only [hb.1]
  let D := fun x => U k g x - jointFloor (level k x)/b
  have hd (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) (hxy : A k x ≤ A k y) : D x ≤ D y := by
    apply sub_le_sub (monotone hk h.w h.state
      (fun x hx => (h.level_pos _ hx).1.trans_le (level_le hk _))
      (fun x hx => (h.scale _ hx).2.trans (by norm_num)) hx hy hxy)
    have hl : level k x ≤ level k y := div_le_div_of_nonneg_right hxy (unit_pos hk).le
    apply div_le_div_of_nonneg_right _ h₀.le
    exact max_le_max le_rfl (by linarith only [hl])
  have hm : MonotoneOn D S ∨ AntitoneOn D S :=
    h.mono.imp (fun h _ hx _ hy hxy => hd _ _ hx hy (h hx hy hxy))
      (fun h _ hx _ hy hxy => hd _ _ hy hx (h hx hy hxy))
  obtain ⟨T,ht,wt,ha⟩ := core (h.w.lift (ordConnected_Ici (a := 0)) hm)
    (h.w.bdd.subset inter_subset_left)
  refine ⟨b,hb,T,ht.trans inter_subset_left,wt,fun x hx => sub_nonneg.mp (ht hx).2,?_⟩
  filter_upwards [ae_restrict_mem h.w.op.measurableSet,ae_restrict_of_ae ha] with x hx h'
  intro hv
  exact ⟨h'.mp ⟨hx,sub_nonneg.mpr (he _ hx hv).1⟩,(he _ hx hv).2⟩

end StandardMapModerateThreshold.ArcStep
