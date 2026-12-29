module

public import StandardMapModerateThreshold.ArcStep.One

/-!
# Taking the second step after a weak branch
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.ArcStep

open Real Fine Flow Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z s t a b r B w C u : ℝ} {S T : Set ℝ} {f g h : ℝ → ℝ} {F : Point → ℝ}

def midSlope (b : ℝ) := b*10/267
def midCurve (b : ℝ) := 6.4*(midSlope b)^3

theorem slope_small (hb : 54 ≤ b) : 50 ≤ b-midSlope b := by
  unfold midSlope; linarith only [hb]

theorem cross_curve (hb : 54 ≤ b) : 6.284+midCurve b ≤ 0.08*(b-midSlope b)^3 := by
  have h₁ := pow_le_pow_left₀ (by norm_num) hb 3
  unfold midCurve midSlope
  linarith only [h₁]

theorem first (hg : State k 0.02 S g) (w : Window S) (hk : 1550 ≤ K k)
    (hb : 54 ≤ b) (hr : ∀ x ∈ S, 26.7/b ≤ U k g x) :
    Next k (midSlope b) (midCurve b) S g := by
  have hp : 0 < b := by linarith only [hb]
  apply hg.next w (by linarith only [hk]) (by positivity) hr
  · rw [one_div,inv_div,midSlope]; exact le_of_eq (by ring)
  · unfold midCurve midSlope; positivity
  unfold midCurve midSlope
  rw [mul_assoc,← mul_pow,show b*10/267*(26.7/b) = 1 by field_simp; norm_num]
  norm_num

theorem second_step (hg : Curve k (midSlope b) (midCurve b) S g) (w : Window S)
    (hk : 1550 ≤ K k) (hb : 54 ≤ b) (hr : ∀ x ∈ S, b ≤ A k x) :
    Next k 0.02 0.08 S g ∧ State k 0.02 (advance k g '' S) (inv k S g) := by
  have hs := slope_small hb
  have hl (x : ℝ) (hx : x ∈ S) : b-midSlope b ≤ U k g x :=
    (sub_le_sub_right (hr _ hx) _).trans (lower hg.toGraph _ hx)
  have hp : 0 < b-midSlope b := by linarith only [hs]
  have hn := hg.next w (by linarith only [hk]) hp hl (t := 0.02)
    ((div_le_iff₀ hp).mpr (by linarith only [hs])) (by norm_num) (cross_curve hb)
  refine ⟨hn,hn.output fun x hx => ?_⟩
  have he := lower hg.toGraph k hx
  unfold midSlope at he
  linarith only [he,hr x hx,hb]

variable {P : Set ℝ} {W : ℝ → ℝ}

theorem high_port (hk : 1550 ≤ K k) (w : Window S)
    (hg : Curve k (midSlope b) (midCurve b) S g) (hb : 54 ≤ b)
    (ha : b ≤ a) (hm : Fine.Mono k S)
    (ht : Ticket P a B W) (hr : ∀ x ∈ S, level k x ∈ P)
    (hf : Pay F) (hc : 0 ≤ C) (ho : Owes k 0.02 F (fun _ => C) r) :
    (∫ x in S, send k (unit k) P W F (x,g x)) ≤
      1.078*B*C * volume.real S + B/(a-midSlope b)*r := by
  let s := midSlope b
  have hs : 0 ≤ s := by unfold s midSlope; linarith only [hb]
  have ha' : s < a := by unfold s; linarith only [ha,slope_small hb]
  have hl (x : ℝ) (hx : x ∈ S) := (ht.low _ (hr _ hx)).trans (level_le hk x)
  obtain ⟨h₁,h₂⟩ := second_step hg w hk hb (fun x hx => ha.trans (hl _ hx))
  let m (x : ℝ) := W (level k x)/(A k x-s)
  have hp (x : ℝ) (hx : x ∈ S) := sub_pos.mpr (ha'.trans_le (hl x hx))
  have hu (x : ℝ) (hx : x ∈ S) : m x ∈ Icc 0 (B/(a-s)) :=
    ⟨div_nonneg (ht.price _ (hr x hx)).1 (hp x hx).le,
      div_le_div₀ ht.cap (ht.price _ (hr x hx)).2 (sub_pos.mpr ha') (sub_le_sub_right (hl _ hx) _)⟩
  have hm' : Measurable m :=
    (ht.meas.comp (level_cont k).measurable).div ((cont_A k).measurable.sub measurable_const)
  have h₃ (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) (he : A k x ≤ A k y) : m y ≤ m x :=
    div_le_div₀ (ht.price _ (hr x hx)).1
      (ht.anti (hr x hx) (hr y hy) (div_le_div_of_nonneg_right he (unit_pos hk).le))
      (hp x hx) (sub_le_sub_right he _)
  have hor : MonotoneOn m S ∨ AntitoneOn m S :=
    hm.symm.imp (fun h x hx y hy he => h₃ y x hy hx (h hx hy he))
      (fun h x hx y hy he => h₃ x y hx hy (h hx hy he))
  have hi := graph_int w hg.toGraph (ht.pay hf k (unit k))
  have hj := Integrable.sub hi (integrableOn_const (C := 1.078*B*C) w.vol)
  suffices h : (∫ x in S, send k (unit k) P W F (x,g x)-1.078*B*C) ≤ B/(a-s)*r by
    rw [integral_sub hi (integrableOn_const w.vol),setIntegral_const,smul_eq_mul,
      mul_comm (volume.real S)] at h
    exact sub_le_iff_le_add'.mp h
  let H := fun _ : Point => C
  have hv : Pay H := pay_const hc
  have h₄ : IntegrableOn (fun y => (F-H) (y,inv k S g y)) (advance k g '' S) :=
    Integrable.sub (graph_int h₁.image h₂.toGraph hf) (integrableOn_const h₁.image.vol)
  apply transport w hg.toGraph h₁ h₄ (ho.local_cost hf hv h₂) hm' hor
    (div_nonneg ht.cap (sub_nonneg.mpr ha'.le)) hu hj
  intro x hx
  have h₅ : W (level k x) ≤ m x * U k g x := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (lower hg.toGraph k hx) (hu _ hx).1)
    exact le_of_eq (div_mul_cancel₀ _ (hp x hx).ne').symm
  have h₆ : m x * U k g x ≤ 1.078*B := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (ht.price _ (hr x hx)).2
      (by norm_num : (0:ℝ) ≤ 1.078))
    rw [show 1.078 * W (level k x) = m x * (1.078*(A k x-s)) by
      rw [mul_left_comm (m x),show m x * (A k x-s) = _ from div_mul_cancel₀ _ (hp x hx).ne']]
    apply mul_le_mul_of_nonneg_left _ (hu x hx).1
    have h := upper hg.toGraph k hx
    unfold s midSlope at *
    linarith only [h,ha,hl x hx,hb]
  change P.indicator W (level k x) * F (advance k g x,x) - _ ≤
    m x * (U k g x*(F (advance k g x,x)-C))
  rw [indicator_of_mem (hr x hx),mul_sub,mul_sub,← mul_assoc,← mul_assoc (m x)]
  exact sub_le_sub (mul_le_mul_of_nonneg_right h₅ (hf.nn _))
    (mul_le_mul_of_nonneg_right h₆ hc)

theorem restrict_piece (hk : 1550 ≤ K k) (w : Window S) (hm : Fine.Mono k S)
    (hP : P.OrdConnected) (hi : IntegrableOn f S)
    (hz : ∀ x ∈ S, level k x ∉ P → f x ≤ 0)
    (he : ∀ T ⊆ S, Window T → (∀ x ∈ T, level k x ∈ P) → (∫ x in T, f x) ≤ r) :
    (∫ x in S, f x) ≤ r := by
  have hn : MonotoneOn (level k) S ∨ AntitoneOn (level k) S :=
    hm.imp (fun h _ hx _ hy hxy => div_le_div_of_nonneg_right (h hx hy hxy) (unit_pos hk).le)
      (fun h _ hx _ hy hxy => div_le_div_of_nonneg_right (h hx hy hxy) (unit_pos hk).le)
  obtain ⟨T,ht,wt,ha⟩ := core (w.lift hP hn) (w.bdd.subset inter_subset_left)
  have hu := he T (ht.trans inter_subset_left) wt (fun x hx => (ht hx).2)
  have hM := hP.measurableSet.preimage (level_cont k).measurable
  apply le_trans _ hu
  rw [← setIntegral_congr_set ha,← setIntegral_indicator hM]
  apply setIntegral_mono_on hi (Integrable.indicator hi hM) w.op.measurableSet
  intro x hx
  by_cases hp : level k x ∈ P
  · exact le_of_eq (indicator_of_mem (show x ∈ level k ⁻¹' P from hp) f).symm
  rw [indicator_of_notMem (show x ∉ level k ⁻¹' P from hp)]
  exact hz _ hx hp

theorem improve (ht : Ticket P b B W) (h : ∀ x ∈ S, level k x ∈ P)
    (ha : ∀ x ∈ S, a ≤ level k x) (hk : 1550 ≤ K k)
    (ws : Window S) (hg : Curve k (midSlope b) (midCurve b) S g) (hb : 54 ≤ b)
    (hab : b ≤ a) (hm : Fine.Mono k S) (hf : Pay F) (hc : 0 ≤ C)
    (ho : Owes k 0.02 F (fun _ => C) r) :
    (∫ x in S, send k (unit k) P W F (x,g x)) ≤
      1.078*B*C * volume.real S + B/(a-midSlope b)*r := by
  have ht' : Ticket (P ∩ Ici a) a B W :=
    ⟨ht.span.inter ordConnected_Ici,fun _ hu => hu.2,ht.cap,ht.meas,
      ht.anti.mono inter_subset_left,fun u hu => ht.price _ hu.1⟩
  have hv (x : ℝ) (hx : x ∈ S) : level k x ∈ P ∩ Ici a := ⟨h x hx,ha x hx⟩
  apply le_trans _ (high_port hk ws hg hb hab hm ht' hv hf hc ho)
  apply le_of_eq
  apply setIntegral_congr_fun ws.op.measurableSet
  intro x hx
  dsimp only [send]
  rw [indicator_of_mem (show rad k (unit k) x ∈ P from h _ hx),
    indicator_of_mem (show rad k (unit k) x ∈ P ∩ Ici a from hv _ hx)]

open scoped Classical

/-- The local bound can also pay an immediate settlement outside the
branch. On that set the integrand minus its constant allowance vanishes. -/
def fill (k : ℝ) (P : Set ℝ) (D : ℝ) (H : Point → ℝ) (z : Point) :=
  if level k z.1 ∈ P then H z else D

theorem fill_pay {D : ℝ} (hm : MeasurableSet P) (hd : 0 ≤ D) (hf : Pay F) :
    Pay (fill k P D F) := by
  obtain ⟨b,hb,he⟩ := hf.bd
  exact ⟨Measurable.ite (((level_cont k).comp (continuous_fst (Y := ℝ))).measurable hm)
    hf.meas measurable_const,fun z => by unfold fill; split; exact hf.nn _; exact hd,
    max b D,le_max_of_le_left hb,fun z => by
      unfold fill; split; exact le_max_of_le_left (he _); exact le_max_right _ _⟩

theorem middle (hk : 1550 ≤ K k) (ws : Window S)
    (hg : Curve k (midSlope b) (midCurve b) S g)
    (hs : volume.real S ≤ 0.0108) (hb : b ∈ Icc (54:ℝ) 700)
    (ht : Ticket P b B W) (hf : Pay F) (hc : 0 ≤ C) (hr : 0 ≤ r)
    (ho : Owes k 0.02 F (fun _ => C) r) :
    (∫ x in S, fill k P (1.078*B*C) (send k (unit k) P W F) (x,g x)) ≤
      1.078*B*C * volume.real S + B/(b-midSlope b)*r := by
  let f (x : ℝ) := fill k P (1.078*B*C) (send k (unit k) P W F) (x,g x)-1.078*B*C
  have hp := ht.cap
  have hi := graph_int ws hg.toGraph
    (fill_pay (k:=k) ht.span.measurableSet (by positivity : 0 ≤ 1.078*B*C) (ht.pay hf k (unit k)))
  have hj : IntegrableOn f S := Integrable.sub hi (integrableOn_const ws.vol)
  have hn (x : ℝ) (_ : x ∈ S) (hx : level k x ∉ P) : f x ≤ 0 := by
    simp only [f,fill,ite_eq_right hx,sub_self,le_refl]
  have hq (T : Set ℝ) (hts : T ⊆ S) (wt : Window T) (hm : Fine.Mono k T)
      (a : ℝ) (ha : b ≤ a) (hv : ∀ x ∈ T, level k x ∈ P → a ≤ level k x) :
      (∫ x in T, f x) ≤ B/(a-midSlope b)*r := by
    apply restrict_piece hk wt hm ht.span (hj.mono_set hts) (fun x hx => hn _ (hts hx))
    intro U hu wu hz
    have hu' := hu.trans hts
    have he := improve ht hz (fun x hx => hv _ (hu hx) (hz x hx)) hk wu
      (hg.sub hu') hb.1 ha (hm.sub hu) hf hc ho
    unfold f
    rw [integral_sub (hi.mono_set hu') (integrableOn_const wu.vol),setIntegral_const,
      smul_eq_mul,mul_comm (volume.real U)]
    apply sub_le_iff_le_add'.mpr
    refine le_trans (le_of_eq (setIntegral_congr_fun wu.op.measurableSet ?_)) he
    intro x hx
    exact ite_eq_left (hz x hx)
  rw [← sub_le_iff_le_add']
  have eq : (∫ x in S, f x) = (∫ x in S, fill k P (1.078*B*C) (send k (unit k) P W F) (x,g x)) -
      1.078*B*C * volume.real S := by
    unfold f
    rw [integral_sub hi (integrableOn_const ws.vol),setIntegral_const,smul_eq_mul,mul_comm (volume.real S)]
  rw [← eq]
  apply short_quarters hk ws hs hj
  · exact fun T ht' w hm => hq T ht' w hm _ le_rfl (fun _ _ hx => ht.low _ hx)
  · intro T ht' w hm hv
    apply (hq _ ht' w hm 1440 (by linarith only [hb.2]) fun x hx _ => hv x hx).trans
    have hpos : 0 < b-midSlope b := by linarith only [slope_small hb.1]
    rw [← mul_div_right_comm,← mul_div_right_comm,div_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    unfold midSlope
    linarith only [hb.1,hb.2]
  exact fun x hx h₁ => hn _ hx (fun hy => h₁.not_ge (hb.1.trans (ht.low _ hy)))

end StandardMapModerateThreshold.ArcStep

/-!
## The two-step estimate with one height charge
-/

namespace StandardMapModerateThreshold.ArcStep

open Real Fine Flow Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y a b r L B w p q d C u v : ℝ} {S T : Set ℝ} {f g h : ℝ → ℝ} {F : Point → ℝ}

def pass (k L : ℝ) : Set Point :=
  {p | L < level k (phi k p.1-p.2) ∧ 36 ≤ level k p.1 * level k p.2 ∧
    36 ≤ level k p.1 * level k (phi k p.1-p.2)}

theorem pass_meas (k L : ℝ) : MeasurableSet (pass k L) := by
  have h : Continuous (fun p : Point => level k (phi k p.1-p.2)) :=
    (level_cont _).comp (((cont_phi _).comp continuous_fst).sub continuous_snd)
  have he := (level_cont k).comp (continuous_fst (X := ℝ) (Y := ℝ))
  have hg := (level_cont k).comp (continuous_snd (X := ℝ) (Y := ℝ))
  exact (measurableSet_lt measurable_const h.measurable).inter
    ((measurableSet_le measurable_const (he.mul hg).measurable).inter
      (measurableSet_le measurable_const (he.mul h).measurable))

variable {P : Set ℝ} {W : ℝ → ℝ}

def weak (k L : ℝ) (P : Set ℝ) (W : ℝ → ℝ) (F : Point → ℝ) :=
  (pass k L).indicator (send k (unit k) P W (send k (unit k) (Ioi L) W F))

theorem weak_pay (ht : Ticket P w v W) (hh : Ticket (Ioi L) L B W) (hf : Pay F) (k : ℝ) :
    Pay (weak k L P W F) := (ht.pay (hh.pay hf _ _) _ _).ind (pass_meas _ _)

theorem weak_cost (hb : b ∈ Icc (54:ℝ) 700) :
    v/(26.7/b)*(B/(b-midSlope b)*r) = (v*B/25.7)*r := by
  have hp : b ≠ 0 := by linarith only [hb.1]
  unfold midSlope
  have ht : b-b*10/267 ≠ 0 := by linarith only [hb.1]
  field_simp
  ring

def more (k b L B C : ℝ) (W : ℝ → ℝ) (F : Point → ℝ) :=
  fill k (Ioi L ∩ Ici b) (1.078*B*C) (send k (unit k) (Ioi L ∩ Ici b) W F)

theorem tightened (hh : Ticket (Ioi L) L B W) (b : ℝ) :
    Ticket (Ioi L ∩ Ici b) b B W :=
  ⟨hh.span.inter ordConnected_Ici,fun _ hv => hv.2,hh.cap,hh.meas,
    hh.anti.mono inter_subset_left,fun _ hv => hh.price _ hv.1⟩

theorem Thin.smaller (h : Thin k S g) (hv : T ⊆ S) (wt : Window T) : Thin k T g :=
  ⟨wt,h.state.sub hv,h.mono.sub hv,fun _ hx => h.scale _ (hv hx)⟩

theorem more_pay (hh : Ticket (Ioi L) L B W) (hc : 0 ≤ C) (hf : Pay F) :
    Pay (more k b L B C W F) := by
  have := hh.cap
  exact fill_pay (measurableSet_Ioi.inter measurableSet_Ici)
    (by positivity) ((tightened hh b).pay hf k (unit k))

theorem Thin.next (h : Thin k S g) (hk : 1550 ≤ K k) (hu : K k ≤ 10000)
    (hb : b ∈ Icc (54:ℝ) 700)
    (hlt : ∀ x ∈ S, 26.7/b ≤ U k g x)
    (hh : Ticket (Ioi L) L B W) (hf : Pay F) (hc : 0 ≤ C) (hr : 0 ≤ r)
    (ho : Owes k 0.02 F (fun _ => C) r) :
    Local (more k b L B C W F - (fun _ => 1.078*B*C)) (inv k S g)
      (advance k g '' S) (B/(b-midSlope b)*r) := by
  have h₁ := first h.state h.w hk hb.1 hlt
  intro T ht wt
  have h₂ := h₁.curv.sub ht
  have hw := (measureReal_mono ht h₁.image.vol).trans
    (weak_short hk hu h.w h.state.toGraph h.level_pos)
  have hi := graph_int wt h₂.toGraph (more_pay (b:=b) (k:=k) hh hc hf)
  have hm := middle hk wt h₂ hw hb (tightened hh b) hf hc hr ho
  simp only [Pi.sub_apply]
  rw [integral_sub hi (integrableOn_const wt.vol),setIntegral_const,smul_eq_mul,mul_comm (volume.real T)]
  exact sub_le_iff_le_add'.mpr hm

def amount (B C : ℝ) := price 0.02*(1.078*B*C)

structure WeakCap (P : Set ℝ) (W : ℝ → ℝ) (a : ℝ) : Prop where
  nn : 0 ≤ a
  bound : ∀ x ∈ P, 26.7 * W x ≤ a * jointFloor x

theorem Ticket.weakCap (h : Ticket P w a W) : WeakCap P W a := by
  refine ⟨h.cap,fun x hx => ?_⟩
  unfold jointFloor
  linarith only [mul_le_mul_of_nonneg_left (le_max_left (26.7:ℝ) (34.7-16*x)) h.cap,
    (h.price _ hx).2]

private theorem ratio_fee (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 < d) (hf : 26.7*v ≤ a*u)
    (he : u/b ≤ d) : v/d ≤ a/(26.7/b) := by
  rw [div_le_div_iff₀ hd (by positivity),← mul_div_assoc,div_le_iff₀ hb]
  linarith only [hf,mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mp he) ha]

theorem Thin.tail (h : Thin k S g) (hk : 1550 ≤ K k) (hu : K k ≤ 10000)
    (hb : b ∈ Icc (54:ℝ) 700) (hjt : ∀ x ∈ S, jointFloor (level k x)/b ≤ U k g x)
    (ht : Ticket P w v W) (hc₁ : WeakCap P W a) (hw : 0.02 < w) (hp : ∀ x ∈ S, level k x ∈ P)
    (hh : Ticket (Ioi L) L B W) (hf : Pay F) (hc : 0 ≤ C) (hr : 0 ≤ r)
    (ho : Owes k 0.02 F (fun _ => C) r)
    (hi : IntegrableOn f S)
    (he : ∀ x ∈ S, f x ≤ W (level k x) *
      (more k b L B C W F (advance k g x,x)-amount B C)) :
    (∫ x in S, f x) ≤ (a*B/25.7)*r := by
  have hlt (x : ℝ) (hx : x ∈ S) : 26.7/b ≤ U k g x :=
    (div_le_div_of_nonneg_right (le_max_left _ _)
      (by linarith only [hb.1] : 0 ≤ b)).trans (hjt x hx)
  have h₁ := first h.state h.w hk hb.1 hlt
  have h₂ := ratios hk h.w h.state (by norm_num) h.mono ht hw hp
  have hb' : 0 < b := by linarith only [hb.1]
  have hm (x : ℝ) (hx : x ∈ S) : densityRatio k 0.02 g W x ∈ Icc 0 (a/(26.7/b)) := by
    have hs : U k g x ≤ 1200*unit k := by
      have hv : A k x ≤ 5.65*unit k := (div_le_iff₀ (unit_pos hk)).mp (h.scale _ hx).2
      linarith only [hv,unit_large hk,upper h.state.toGraph k hx]
    refine ⟨(h₂.bdd x hx).1,?_⟩
    unfold densityRatio denom
    rw [min_eq_left (le_max_of_le_left hs)]
    exact ratio_fee hc₁.nn hb' (lt_of_lt_of_le (by positivity) (hlt _ hx))
      (hc₁.bound _ (hp _ hx)) (hjt _ hx)
  have hl := h.next hk hu hb hlt hh hf hc hr ho
  have hv := hc₁.nn
  have hg : IntegrableOn (fun y => (more k b L B C W F - (fun _ : Point => 1.078*B*C))
      (y,inv k S g y)) (advance k g '' S) :=
    Integrable.sub (graph_int h₁.image h₁.curv.toGraph (more_pay (b:=b) (k:=k) hh hc hf))
      (integrableOn_const h₁.image.vol)
  rw [← weak_cost (b := b) hb]
  apply transport h.w h.state.toGraph h₁ hg hl h₂.meas h₂.ord (by positivity) hm hi
  have hv := hh.cap
  exact fun x hx => (he _ hx).trans (uncapped ((more_pay (b:=b) (k:=k) hh hc hf).nn _)
    (by positivity : 0 ≤ 1.078*B*C) (h₂.low _ hx) (h₂.high _ hx))

theorem restricted_bound (_w : Window S) (wt : Window T) (ht : T ⊆ S)
    (hi : IntegrableOn f S) (hj : IntegrableOn h T)
    (he : ∀ᵐ x ∂volume.restrict S, f x ≤ T.indicator h x) :
    (∫ x in S, f x) ≤ ∫ x in T, h x := by
  have hm : S ∩ T = T := inter_eq_self_of_subset_right ht
  have hi' : IntegrableOn (T.indicator h) S := by
    rwa [integrableOn_indicator_iff wt.op.measurableSet.nullMeasurableSet,inter_comm,hm]
  apply (integral_mono_ae hi hi' he).trans_eq
  rw [setIntegral_indicator wt.op.measurableSet,hm]

theorem Thin.weak_settle (h : Thin k S g) (hk : 1550 ≤ K k) (hu : K k ≤ 10000)
    (hL : 54 ≤ L) (ht : Ticket P w v W) (hc₁ : WeakCap P W a) (hw : 0.02 < w) (hp : ∀ x ∈ S, level k x ∈ P)
    (hh : Ticket (Ioi L) L B W) (hf : Pay F) (hc : 0 ≤ C) (hr : 0 ≤ r)
    (ho : Owes k 0.02 F (fun _ => C) r)
    (hi : IntegrableOn f S)
    (he : ∀ x ∈ S, f x ≤
      (if L < level k (advance k g x) then weak k L P W F (x,g x)
       else W (level k x)*(1.078*B*C)) - amount B C * W (level k x)) :
    (∫ x in S, f x) ≤ (a*B/25.7)*r := by
  obtain ⟨b,hb,T,hts,wt,hlo,ha⟩ := h.narrow hk hL
  let e (x : ℝ) := send k (unit k) P W (more k b L B C W F) (x,g x) -
    amount B C * baseCost k (unit k) P W x
  have hv : Pay (more k b L B C W F) := more_pay hh hc hf
  have hs := h.smaller hts wt
  have hi' : IntegrableOn e T :=
    Integrable.sub (graph_int wt hs.state.toGraph (ht.pay hv _ _))
      (Integrable.const_mul ((ht.base_pay k (unit k)).int_on wt.vol) _)
  apply le_trans _ (hs.tail hk hu hb hlo ht hc₁ hw (fun x hx => hp _ (hts hx)) hh hf hc hr ho hi' ?_)
  · apply restricted_bound h.w wt hts hi hi'
    filter_upwards [ha,ae_restrict_mem h.w.op.measurableSet] with x hx hx'
    have hp' : rad k (unit k) x ∈ P := hp x hx'
    apply (he x hx').trans
    have wp : 0 ≤ W (level k x) := (ht.price _ hp').1
    have he' : 0 ≤ send k (unit k) P W (more k b L B C W F) (x,g x) :=
      (ht.pay hv _ _).nn _
    rcases lt_or_ge L (level k (advance k g x)) with hL'|hL'
    · rw [ite_eq_left hL']
      by_cases hp₀ : (x,g x) ∈ pass k L
      · obtain ⟨ht',hv'⟩ := hx hp₀
        have him : level k (advance k g x) ∈ Ioi L ∩ Ici b := ⟨hL',hv'⟩
        rw [indicator_of_mem ht',weak,indicator_of_mem hp₀]
        change _ ≤ send k (unit k) P W (more k b L B C W F) (x,g x) -
          amount B C * baseCost k (unit k) P W x
        refine sub_le_sub ?_ (by rw [baseCost,indicator_of_mem hp']; exact le_rfl)
        have hh' : rad k (unit k) (phi k x-g x) ∈ Ioi L := hL'
        have hw' : rad k (unit k) (phi k x-g x) ∈ Ioi L ∩ Ici b := him
        unfold advance at him
        dsimp only [send,more,fill]
        rw [ite_eq_left him,indicator_of_mem hh',indicator_of_mem hw']
      rw [weak,indicator_of_notMem hp₀]
      by_cases hm : x ∈ T
      · rw [indicator_of_mem hm]
        unfold e baseCost
        rw [indicator_of_mem hp']
        exact sub_le_sub_right he' _
      rw [indicator_of_notMem hm]
      exact sub_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num [price])
        (mul_nonneg (mul_nonneg (by norm_num) hh.cap) hc)) wp)
    rw [ite_eq_right hL'.not_gt]
    by_cases hm : x ∈ T
    · have hu : level k (phi k x-g x) ∉ Ioi L ∩ Ici b := fun q => hL'.not_gt q.1
      rw [indicator_of_mem hm]
      unfold e baseCost
      dsimp only [send,more,fill]
      rw [ite_eq_right hu,indicator_of_mem hp']
      exact le_rfl
    rw [indicator_of_notMem hm]
    have hb := hh.cap
    unfold amount price
    exact sub_nonpos.mpr (by linarith only [mul_nonneg wp (mul_nonneg hb hc)])
  intro x hx
  have hp' : rad k (unit k) x ∈ P := hp _ (hts hx)
  dsimp only [e,send,baseCost,level,advance]
  rw [indicator_of_mem hp',mul_sub,mul_comm (amount B C)]

theorem Thin.weak_send (h : Thin k S g) (hk : 1550 ≤ K k) (hu : K k ≤ 10000)
    (hL : 54 ≤ L) (ht : Ticket P w v W) (hc₁ : WeakCap P W a) (hw : 0.02 < w) (hp : ∀ x ∈ S, level k x ∈ P)
    (hh : Ticket (Ioi L) L B W) (hf : Pay F) (hc : 0 ≤ C) (hr : 0 ≤ r)
    (ho : Owes k 0.02 F (fun _ => C) r)
    (hi : IntegrableOn f S)
    (he : ∀ x ∈ S, f x ≤ weak k L P W F (x,g x) - amount B C * W (level k x)) :
    (∫ x in S, f x) ≤ (a*B/25.7)*r := by
  refine h.weak_settle hk hu hL ht hc₁ hw hp hh hf hc hr ho hi fun x hx => ?_
  refine (he x hx).trans (sub_le_sub_right ?_ _)
  split
  · exact le_rfl
  rename_i nh
  rw [weak,indicator_of_notMem (show (x,g x) ∉ pass k L from fun q => nh q.1)]
  have := hh.cap
  exact mul_nonneg (ht.price _ (hp x hx)).1 (by positivity)

end StandardMapModerateThreshold.ArcStep
