module

public import StandardMapModerateThreshold.Determinant.Level
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Open intervals and transport of sloped graphs
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal

variable {S T : Set ℝ} {k s t a b : ℝ} {g f : ℝ → ℝ}

structure Window (S : Set ℝ) : Prop where
  op : IsOpen S
  conn : S.OrdConnected
  bdd : Bornology.IsBounded S

theorem window_Ioo (a b : ℝ) : Window (Ioo a b) :=
  ⟨isOpen_Ioo,inferInstance,Metric.isBounded_Ioo a b⟩

theorem Window.inter (h : Window S) (h' : Window T) : Window (S ∩ T) :=
  ⟨h.op.inter h'.op,h.conn.inter h'.conn,h.bdd.subset inter_subset_left⟩

theorem Window.vol (h : Window S) : volume S ≠ ∞ := h.bdd.measure_lt_top.ne

theorem Window.as_interval (h : Window S) : ∃ a b, a ≤ b ∧ S = Ioo a b := by
  rcases S.eq_empty_or_nonempty with he|hn
  · exact ⟨0,0,le_rfl,by rw [he,Ioo_self]⟩
  obtain ⟨hl,hu⟩ := isBounded_iff_bddBelow_bddAbove.mp h.bdd
  refine ⟨sInf S,sSup S,csInf_le_csSup hn hl hu,Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨u,v,hx',hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.op.mem_nhds hx)
    obtain ⟨y,hy,hxy⟩ := exists_between hx'.1
    obtain ⟨z,hxz,hz⟩ := exists_between hx'.2
    exact ⟨(csInf_le hl (hs ⟨hy,hxy.trans hx'.2⟩)).trans_lt hxy,
      hxz.trans_le (le_csSup hu (hs ⟨hx'.1.trans hxz,hz⟩))⟩
  intro x hx
  obtain ⟨y,hy,hyx⟩ := exists_lt_of_csInf_lt hn hx.1
  obtain ⟨z,hz,hxz⟩ := exists_lt_of_lt_csSup hn hx.2
  exact h.conn.out hy hz ⟨hyx.le,hxz.le⟩

structure Graph (s : ℝ) (S : Set ℝ) (g : ℝ → ℝ) : Prop where
  diff : ∀ x ∈ S, HasStrictDerivAt g (deriv g x) x
  slope : ∀ x ∈ S, |deriv g x| ≤ s
  bdd : Bornology.IsBounded (g '' S)

theorem Graph.sub (h : Graph s S g) (hst : T ⊆ S) : Graph s T g :=
  ⟨fun x hx => h.diff x (hst hx),fun x hx => h.slope x (hst hx),h.bdd.subset (image_mono hst)⟩

theorem Graph.cont (h : Graph s S g) : ContinuousOn g S :=
  fun x hx => (h.diff x hx).hasDerivAt.continuousAt.continuousWithinAt

theorem graph_const (hs : 0 ≤ s) (c : ℝ) (S : Set ℝ) : Graph s S (fun _ => c) := by
  refine ⟨fun x _ => ?_,fun x _ => by simpa using hs,?_⟩
  · simpa using (hasStrictDerivAt_const x c)
  exact (Bornology.isBounded_singleton (x := c)).subset (by rintro _ ⟨x,_,rfl⟩; rfl)

def advance (k : ℝ) (g : ℝ → ℝ) (x : ℝ) := phi k x - g x

theorem Graph.step (h : Graph s S g) (k : ℝ) (x : ℝ) (hx : x ∈ S) :
    HasStrictDerivAt (advance k g) (V k x - deriv g x) x := by
  have hp : ContDiff ℝ 1 (phi k) := by unfold phi; fun_prop
  exact (hp.contDiffAt.hasStrictDerivAt (hasDerivAt_phi k x) one_ne_zero).sub (h.diff x hx)

theorem Graph.image_bdd (h : Graph s S g) (w : Window S) (k : ℝ) :
    Bornology.IsBounded (advance k g '' S) := by
  obtain ⟨hl,hu⟩ := isBounded_iff_bddBelow_bddAbove.mp w.bdd
  apply (((isCompact_Icc (a := sInf S) (b := sSup S)).image (cont_phi k)).isBounded.sub h.bdd).subset
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,mem_image_of_mem _ ⟨csInf_le hl hx,le_csSup hu hx⟩,_,mem_image_of_mem _ hx,rfl⟩

theorem image_window (w : Window S) (hd : ∀ x ∈ S, HasStrictDerivAt f (deriv f x) x)
    (hn : ∀ x ∈ S, deriv f x ≠ 0) (hb : Bornology.IsBounded (f '' S)) :
    Window (f '' S) := by
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,(w.conn.isPreconnected.image f fun x hx =>
    (hd x hx).hasDerivAt.continuousAt.continuousWithinAt).ordConnected,hb⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [← (hd x hx).map_nhds_eq (hn x hx)]
  exact mem_map.mpr (mem_of_superset (w.op.mem_nhds hx) (subset_preimage_image _ _))

theorem inverse_graph (w : Window S) (hd : ∀ x ∈ S, HasStrictDerivAt f (deriv f x) x)
    (hin : InjOn f S) (ht : 0 < t) (hb : ∀ x ∈ S, t ≤ |deriv f x|) :
    Graph (1/t) (f '' S) (Function.invFunOn f S) := by
  let j := Function.invFunOn f S
  have hj : LeftInvOn j f S := hin.leftInvOn_invFunOn
  have hdj (x : ℝ) (hx : x ∈ S) : HasStrictDerivAt j (deriv f x)⁻¹ (f x) := by
    have hd' := hd x hx
    have hn := abs_pos.mp (ht.trans_le (hb x hx))
    have hm := hd'.map_nhds_eq hn
    have hc : ContinuousAt j (f x) := by
      change map j (𝓝 (f x)) ≤ 𝓝 (j (f x))
      rw [hj hx]
      rw [← hm,map_map]
      have he : j ∘ f =ᶠ[𝓝 x] id := (w.op.eventually_mem hx).mono fun z hz => hj hz
      rw [map_congr he,map_id]
    apply HasStrictDerivAt.of_local_left_inverse hc (by rwa [hj hx]) hn
    rw [← hm,eventually_map]
    exact (w.op.eventually_mem hx).mono fun z hz => congrArg f (hj hz)
  refine ⟨?_,?_,w.bdd.subset ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [(hdj x hx).hasDerivAt.deriv]; exact hdj x hx
  · rintro _ ⟨x,hx,rfl⟩
    rw [(hdj x hx).hasDerivAt.deriv,abs_inv,← one_div]
    exact one_div_le_one_div_of_le ht (hb x hx)
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rwa [show Function.invFunOn f S (f x) = x from hj hx]

theorem nonzero_inj (w : Window S) (hd : ∀ x ∈ S, HasStrictDerivAt f (deriv f x) x)
    (hn : ∀ x ∈ S, deriv f x ≠ 0) : InjOn f S := by
  have h {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) (he : f x = f y) : False := by
    obtain ⟨z,hz,he'⟩ := exists_hasDerivAt_eq_slope f (deriv f) hxy
      (fun u hu => (hd _ (w.conn.out hx hy hu)).hasDerivAt.continuousAt.continuousWithinAt)
      (fun u hu => (hd _ (w.conn.out hx hy (Ioo_subset_Icc_self hu))).hasDerivAt)
    apply hn z (w.conn.out hx hy (Ioo_subset_Icc_self hz))
    rw [he',he,sub_self,zero_div]
  intro x hx y hy he
  exact le_antisymm (not_lt.mp (fun ht => h hy hx ht he.symm))
    (not_lt.mp (fun ht => h hx hy ht he))

theorem Graph.forward (h : Graph s S g) (w : Window S)
    (hsa : s < a) (ha : ∀ x ∈ S, a ≤ A k x) :
    let f := advance k g
    Window (f '' S) ∧ InjOn f S ∧ Graph (1/(a-s)) (f '' S) (Function.invFunOn f S) := by
  let f := advance k g
  have hd (x : ℝ) (hx : x ∈ S) : HasStrictDerivAt f (deriv f x) x := by
    have he : HasStrictDerivAt f (V k x - deriv g x) x := h.step k x hx
    rw [he.hasDerivAt.deriv]
    exact he
  have hl (x : ℝ) (hx : x ∈ S) : a-s ≤ |deriv f x| := by
    unfold f
    rw [(h.step k x hx).hasDerivAt.deriv]
    exact (sub_le_sub (ha x hx) (h.slope x hx)).trans (abs_sub_abs_le_abs_sub _ _)
  have hn (x : ℝ) (hx : x ∈ S) := abs_pos.mp ((sub_pos.mpr hsa).trans_le (hl x hx))
  have hi := nonzero_inj w hd hn
  exact ⟨image_window w hd hn (h.image_bdd w k),hi,inverse_graph w hd hi (sub_pos.mpr hsa) hl⟩

theorem Graph.mono (h : Graph s S g) (hs : s ≤ t) : Graph t S g :=
  ⟨h.diff,fun x hx => (h.slope x hx).trans hs,h.bdd⟩

end StandardMapModerateThreshold.Flow

/-!
## Layer integration for a signed error on all subintervals
-/

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal

variable {S T : Set ℝ} {B R C s : ℝ} {w f g : ℝ → ℝ}

theorem core (hc : S.OrdConnected) (hb : Bornology.IsBounded S) :
    ∃ T ⊆ S, Window T ∧ S =ᵐ[volume] T := by
  rcases S.eq_empty_or_nonempty with rfl|hn
  · exact ⟨∅,Subset.rfl,⟨isOpen_empty,hc,hb⟩,by rfl⟩
  obtain ⟨hl,hu⟩ := isBounded_iff_bddBelow_bddAbove.mp hb
  have hs : Ioo (sInf S) (sSup S) ⊆ S := by
    intro x hx
    obtain ⟨y,hy,hyx⟩ := exists_lt_of_csInf_lt hn hx.1
    obtain ⟨z,hz,hxz⟩ := exists_lt_of_lt_csSup hn hx.2
    exact hc.out hy hz ⟨hyx.le,hxz.le⟩
  refine ⟨_,hs,window_Ioo _ _,(ae_eq_of_subset_of_measure_ge hs ?_
    measurableSet_Ioo.nullMeasurableSet hb.measure_lt_top.ne).symm⟩
  have ht : S ⊆ Icc (sInf S) (sSup S) := fun _ hx => ⟨csInf_le hl hx,le_csSup hu hx⟩
  apply (measure_mono ht).trans
  rw [Real.volume_Ioo,Real.volume_Icc]

theorem Window.lift (h : Window S) {T : Set ℝ} (ho : T.OrdConnected)
    (hm : MonotoneOn g S ∨ AntitoneOn g S) :
    (S ∩ g ⁻¹' T).OrdConnected := by
  apply ordConnected_iff.mpr
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ _ z hz
  have hs := h.conn.out hx hy hz
  refine ⟨hs,?_⟩
  rcases hm with hm|hm
  · exact ho.out hx' hy' ⟨hm hx hs hz.1,hm hs hy hz.2⟩
  exact ho.out hy' hx' ⟨hm hs hy hz.2,hm hx hs hz.1⟩

theorem layers (h : Window S) (hf : IntegrableOn f S)
    (hm : Measurable w) (ho : MonotoneOn w S ∨ AntitoneOn w S)
    (hb : 0 ≤ B) (hw : ∀ x ∈ S, w x ∈ Icc 0 B)
    (he : ∀ T ⊆ S, Window T → (∫ x in T, f x) ≤ R) :
    (∫ x in S, w x * f x) ≤ B * R := by
  let H : ℝ → ℝ → ℝ := fun x t => if t < w x then f x else 0
  have hi : Integrable (Function.uncurry H)
      ((volume.restrict S).prod (volume.restrict (Ioo 0 B))) := by
    have ht : MeasurableSet {p : ℝ × ℝ | p.2 < w p.1} :=
      measurableSet_lt measurable_snd (hm.comp measurable_fst)
    convert (Integrable.comp_fst hf (volume.restrict (Ioo 0 B))).indicator ht using 1
    ext ⟨x,t⟩
    simp [H,indicator]
  calc
    _ = ∫ x in S, ∫ t in Ioo 0 B, H x t := by
      apply setIntegral_congr_fun h.op.measurableSet
      intro x hx
      obtain ⟨hl,hu⟩ := hw x hx
      have heq : H x = (Iio (w x)).indicator (fun _ => f x) := by
        ext t; simp [indicator,H]
      have hs : Ioo 0 B ∩ Iio (w x) = Ioo 0 (w x) := by
        ext t
        exact ⟨fun ht => ⟨ht.1.1,ht.2⟩,fun ht => ⟨⟨ht.1,ht.2.trans_le hu⟩,ht.2⟩⟩
      change w x * f x = ∫ t in Ioo 0 B, H x t
      rw [heq,setIntegral_indicator measurableSet_Iio,hs,setIntegral_const,volume_real_Ioo,
        sub_zero,max_eq_left hl,smul_eq_mul]
    _ = ∫ t in Ioo 0 B, ∫ x in S, H x t := integral_integral_swap hi
    _ ≤ ∫ _t in Ioo (0:ℝ) B, R := by
      apply setIntegral_mono_on hi.integral_prod_right (integrableOn_const measure_Ioo_lt_top.ne)
        measurableSet_Ioo
      intro t _
      have ha : (fun x => H x t) = (w ⁻¹' (Ioi t)).indicator f := by
        ext x; simp [H,indicator]
      change (∫ x in S, H x t) ≤ R
      rw [ha,setIntegral_indicator (hm measurableSet_Ioi)]
      obtain ⟨T,ht,hw',he'⟩ := core (h.lift (T := Ioi t) inferInstance ho)
        (h.bdd.subset inter_subset_left)
      rw [setIntegral_congr_set he']
      exact he _ (ht.trans inter_subset_left) hw'
    _ = B * R := by
      rw [setIntegral_const,volume_real_Ioo,sub_zero,max_eq_left hb,smul_eq_mul]

structure Pay {X : Type} [MeasurableSpace X] (F : X → ℝ) : Prop where
  meas : Measurable F
  nn : ∀ x, 0 ≤ F x
  bd : ∃ b, 0 ≤ b ∧ ∀ x, F x ≤ b

section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {F G : X → ℝ}

theorem pay_const (h : 0 ≤ C) : Pay (fun _ : X => C) :=
  ⟨measurable_const,fun _ => h,C,h,fun _ => le_rfl⟩

theorem Pay.add (hf : Pay F) (hg : Pay G) : Pay (fun x => F x + G x) := by
  obtain ⟨b,hb,hf'⟩ := hf.bd
  obtain ⟨c,hc,hg'⟩ := hg.bd
  exact ⟨hf.meas.add hg.meas,fun x => add_nonneg (hf.nn x) (hg.nn x),b+c,add_nonneg hb hc,
    fun x => add_le_add (hf' x) (hg' x)⟩

theorem Pay.mul (hf : Pay F) (hg : Pay G) : Pay (fun x => F x * G x) := by
  obtain ⟨b,hb,hf'⟩ := hf.bd
  obtain ⟨c,hc,hg'⟩ := hg.bd
  exact ⟨hf.meas.mul hg.meas,fun x => mul_nonneg (hf.nn x) (hg.nn x),b*c,mul_nonneg hb hc,
    fun x => mul_le_mul (hf' x) (hg' x) (hg.nn x) hb⟩

theorem Pay.comp (hf : Pay F) {p : Y → X} (hp : Measurable p) : Pay (F ∘ p) := by
  obtain ⟨b,hb,hf'⟩ := hf.bd
  exact ⟨hf.meas.comp hp,fun x => hf.nn _,b,hb,fun x => hf' _⟩

theorem Pay.ind (hf : Pay F) {U : Set X} (hu : MeasurableSet U) : Pay (U.indicator F) := by
  obtain ⟨b,hb,hf'⟩ := hf.bd
  refine ⟨hf.meas.indicator hu,indicator_nonneg (fun x _ => hf.nn x),b,hb,fun x => ?_⟩
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]; apply hf'
  rwa [indicator_of_notMem hx]

theorem Pay.int {μ : Measure Y} [IsFiniteMeasure μ] (hf : Pay F) {p : Y → X}
    (hp : AEMeasurable p μ) : Integrable (fun x => F (p x)) μ := by
  obtain ⟨b,hb,hf'⟩ := hf.bd
  apply (integrable_const b).mono' (hf.meas.comp_aemeasurable hp).aestronglyMeasurable
  exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg (hf.nn _)]; exact hf' _

theorem Pay.int_on (hf : Pay F) {μ : Measure X} {S : Set X} (hs : μ S ≠ ∞) :
    IntegrableOn F S μ := by
  let := isFiniteMeasure_restrict.mpr hs
  exact hf.int (μ := μ.restrict S) aemeasurable_id

end

abbrev Point := ℝ × ℝ

variable {F : Point → ℝ}

def Bound (s : ℝ) (F : Point → ℝ) (C R : ℝ) :=
  ∀ S, Window S → ∀ g, Graph s S g → (∫ x in S, F (x,g x)) ≤ C * volume.real S + R

theorem graph_int (h : Window S) (hg : Graph s S g) (hf : Pay F) :
    IntegrableOn (fun x => F (x,g x)) S := by
  let := isFiniteMeasure_restrict.mpr h.vol
  exact hf.int (μ := volume.restrict S)
    (aemeasurable_id.prodMk (hg.cont.aemeasurable h.op.measurableSet))

theorem advance_int (h : Window S) (hg : Graph s S g) (k : ℝ) (hf : Pay F) :
    IntegrableOn (fun x => F (advance k g x,x)) S := by
  let := isFiniteMeasure_restrict.mpr h.vol
  exact hf.int (μ := volume.restrict S)
    ((((cont_phi k).continuousOn.sub hg.cont).aemeasurable h.op.measurableSet).prodMk aemeasurable_id)

end StandardMapModerateThreshold.Flow
