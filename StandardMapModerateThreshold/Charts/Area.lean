module

public import StandardMapModerateThreshold.Charts.Nearest
public import StandardMapModerateThreshold.Charts.Reverse

/-!
# Area of a signed quarter chart

Work on a fixed half-open fundamental square. Its projection is injective
even along the edges. The two independent affine changes of variable each
contribute one factor of the inverse scale.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Charts

open MeasureTheory Set Real OAI.StandardMapEntropy
open scoped ENNReal

abbrev Plane := ℝ × ℝ

def unitInterval := Ioc (-(1/2:ℝ)) (-(1/2)+1)
def cell (t : ℝ) := unitInterval ×ˢ Ioc t (t+1)
def square := cell (-(1/2))

def project : Plane → Torus :=
  Prod.map (fun x : ℝ => (x : OAI.StandardMapEntropy.Circle))
    (fun x : ℝ => (x : OAI.StandardMapEntropy.Circle))

theorem injective_project {t : ℝ} : InjOn project (cell t) := by
  intro x hx y hy e
  exact Prod.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ioc hx.1 hy.1).mp (congrArg Prod.fst e))
    ((AddCircle.coe_eq_coe_iff_of_mem_Ioc hx.2 hy.2).mp (congrArg Prod.snd e))

theorem project_measure_cell {t : ℝ} {S : Set Plane} (hm : MeasurableSet S) (hs : S ⊆ cell t) :
    area (project '' S) = volume S := by
  have hc : Continuous project := (AddCircle.continuous_mk' (1:ℝ)).prodMap
    (AddCircle.continuous_mk' _)
  have hi := hm.image_of_continuousOn_injOn hc.continuousOn (injective_project.mono hs)
  have he : project ⁻¹' (project '' S) ∩ cell t = S := by
    refine Subset.antisymm ?_ (subset_inter (subset_preimage_image _ _) hs)
    rintro p ⟨⟨q,hq,he⟩,hp⟩
    rwa [← injective_project (hs hq) hp he]
  have hp := AddCircle.measurePreserving_mk (1:ℝ) (-(1/2))
  have h : MeasurePreserving project (volume.restrict (cell t)) area := by
    simpa only [cell,unitInterval,Measure.prod_restrict] using! hp.prod (AddCircle.measurePreserving_mk (1:ℝ) t)
  rw [← h.measure_preimage hi.nullMeasurableSet,
    Measure.restrict_apply' (show MeasurableSet (cell t) from measurableSet_Ioc.prod measurableSet_Ioc),he]

theorem project_measure {S : Set Plane} (hm : MeasurableSet S) (hs : S ⊆ square) :
    area (project '' S) = volume S :=
  project_measure_cell (t := -(1/2)) hm hs

variable {k u s r x a : ℝ} {S : Set Plane}

theorem sign_preserving (hu : Sign u) : MeasurePreserving (fun t => u*t) volume volume := by
  rcases hu with rfl|rfl
  · simpa using! (MeasurePreserving.id (volume : Measure ℝ))
  simp only [neg_one_mul]
  exact ⟨measurable_neg,Measure.map_neg_eq_self _⟩

theorem continuous_coord (k u s : ℝ) : Continuous (coord k u s) := by
  unfold coord
  fun_prop

theorem coord_map (hk : 0 < K k) (hu : Sign u) (hs : Sign s) :
    Measure.map (coord k u s) volume = ENNReal.ofReal (Γ k)⁻¹ • volume := by
  have hg := Γ_pos hk
  have h₁ := (measurePreserving_add_left (volume : Measure ℝ) (-(1/4))).comp
    (sign_preserving hs)
  have h₂ := (sign_preserving hu).comp (Measure.measurePreserving_sub_left volume 2)
  have he : coord k u s = ((fun t => u*t) ∘ (fun t => 2-t)) ∘
      ((fun t => Γ k*t) ∘ ((fun t => -(1/4)+t) ∘ (fun t => s*t))) := by
    ext t
    simp [coord,sub_eq_add_neg,add_comm]
  have hm : Measurable (fun t => Γ k*t) := measurable_const.mul measurable_id
  rw [he,← Measure.map_map h₂.measurable (hm.comp h₁.measurable),
    ← Measure.map_map hm h₁.measurable,h₁.map_eq,Real.map_volume_mul_left hg.ne',
    abs_of_pos (inv_pos.mpr hg),Measure.map_smul _ h₂.measurable.aemeasurable,h₂.map_eq]

def chart (k u s r : ℝ) := Prod.map (coord k u s) (coord k u r)

def patch (k u s r : ℝ) (S : Set Plane) : Set Torus :=
  project '' (chart k u s r ⁻¹' S ∩ square)

theorem chart_measure (hk : 0 < K k) (hu : Sign u) (hs : Sign s) (hr : Sign r)
    (hm : MeasurableSet S) :
    volume (chart k u s r ⁻¹' S) =
      ENNReal.ofReal (Γ k)⁻¹ * (ENNReal.ofReal (Γ k)⁻¹ * volume S) := by
  have hc := (continuous_coord k u s).measurable
  have hd := (continuous_coord k u r).measurable
  change (volume.prod volume) (Prod.map _ _ ⁻¹' S) = _
  rw [← Measure.map_apply (hc.prodMap hd) hm,← Measure.map_prod_map _ _ hc hd,
    coord_map hk hu hs,coord_map hk hu hr,Measure.prod_smul_right,Measure.prod_smul_left]
  rfl

theorem patch_measure (hk : 0 < K k) (hu : Sign u) (hs : Sign s) (hr : Sign r)
    (hm : MeasurableSet S) (hf : volume S ≠ ∞) :
    Γ k^2 * area.real (patch k u s r S) ≤ volume.real S := by
  have hg := Γ_pos hk
  have hc : Measurable (chart k u s r) := ((continuous_coord k u s).prodMap
    (continuous_coord k u r)).measurable
  have he : area (patch k u s r S) ≤ _ := (project_measure
    ((hm.preimage hc).inter (measurableSet_Ioc.prod measurableSet_Ioc))
    inter_subset_right).le.trans (measure_mono inter_subset_left)
  rw [chart_measure hk hu hs hr hm] at he
  have h := ENNReal.toReal_mono (by finiteness) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg (Γ k))).trans
  rw [← mul_assoc,← mul_assoc,sq,mul_assoc _ (Γ k) _,mul_inv_cancel₀ hg.ne',
    mul_one,mul_inv_cancel₀ hg.ne',one_mul]
  exact le_rfl

theorem lift_mem (hk : 1550 ≤ K k) (hu : Sign u) (hs : Sign s) (hx : |x| ≤ 600) :
    lift k u s x ∈ unitInterval := by
  have hg : 9000 ≤ Γ k := by unfold Γ; nlinarith only [pi_gt_d4,hk]
  have hd : |(2-u*x)/Γ k| ≤ 0.1 := by
    rw [abs_div,abs_of_pos (by linarith : 0 < Γ k),div_le_iff₀ (by linarith : 0 < Γ k)]
    apply (abs_sub _ _).trans
    rw [abs_mul,hu.abs]
    norm_num
    linarith
  have hb : |lift k u s x| ≤ 0.35 := by
    rw [lift,abs_mul,hs.abs,one_mul]
    exact (abs_add_le _ _).trans (by norm_num; linarith)
  rw [abs_le] at hb
  exact ⟨by linarith,by linarith⟩

theorem mem_patch (hk : 1550 ≤ K k) (hu : Sign u) (hs : Sign s) (hr : Sign r)
    (hx : |x| ≤ 600) (ha : |a| ≤ 600) (h : (x,a) ∈ S) :
    loc k u s r x a ∈ patch k u s r S := by
  have hp : 0 < K k := by linarith
  refine ⟨(lift k u s x,lift k u r a),⟨?_,lift_mem hk hu hs hx,lift_mem hk hu hr ha⟩,rfl⟩
  change (coord k u s (lift k u s x),coord k u r (lift k u r a)) ∈ S
  rwa [coord_lift hu hs hp,coord_lift hu hr hp]

end StandardMapModerateThreshold.Charts
