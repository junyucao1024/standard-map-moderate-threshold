module

public import StandardMapModerateThreshold.Flow.Ends
public import StandardMapModerateThreshold.Flow.LogMean

/-!
# Endpoint schedules for the two logarithmic weights
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal

variable {p : Row} {m T t a b x y c : ℝ}

theorem root_le {u : ℝ} (hy : 0 ≤ y) (hu : u ≤ y^2) : √u ≤ y :=
  (Real.sqrt_le_iff).mpr ⟨hy,hu⟩

theorem le_root {u : ℝ} (hu : x^2 ≤ u) : x ≤ √u :=
  le_trans (le_abs_self _) ((Real.sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt hu))

theorem end_price (hm : 0 ≤ m) (ht : t/2 < 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hl : b ≤ p.l)
    (hu : x ≤ √(boost m T t a)) (hv : √(boost m T t b) ≤ y)
    (hd : 0 ≤ p.d) (hc : p.d*((b*y - a*x)/(1-t/2)) ≤ c) :
    p.EndsAt (boost m T t) a b c := by
  have he : (fun u => √(boost m T t u)) = boost (√m) T (t/2) :=
    funext (sqrt_boost hm T t)
  refine ⟨ha,hl,?_,?_⟩
  · rw [he]
    exact boost_integrable ha hb ht _
  rw [he,boost_integral ha hab hb ht,← sqrt_boost hm,← sqrt_boost hm]
  apply le_trans _ hc
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left hv (ha.trans hab)) (mul_le_mul_of_nonneg_left hu ha))
      (sub_nonneg.mpr ht.le)) hd

theorem scheduleA : rowA.Schedule GA 350 0.0000686 0.000682 1.001 := by
  refine ⟨?_,?_,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num [rowA],by norm_num [rowA]⟩
  · apply end_price (x := 0) (y := 1.375) (by norm_num) (by norm_num [τ])
      le_rfl shapeA.wpos.le (by norm_num [rowA]) (shapeA.wj.trans shapeA.jl) (sqrt_nonneg _)
    · exact root_le (by norm_num) (boxA2.2.trans (by norm_num))
    · norm_num [rowA]
    norm_num [rowA,τ]
  apply end_price (x := 1.374) (y := 1.253) (by norm_num) (by norm_num [τ])
    shapeA.wpos.le shapeA.wj (by norm_num [rowA]) shapeA.jl
  · exact le_root (le_trans (by norm_num) boxA2.1)
  · exact root_le (by norm_num) (boxA1.2.trans (by norm_num))
  · norm_num [rowA]
  norm_num [rowA,τ]

theorem scheduleB : rowB.Schedule GB 550 0.0000665 0.0006596 1.001 := by
  refine ⟨?_,?_,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num [rowB],by norm_num [rowB]⟩
  · apply end_price (x := 0) (y := 1.332) (by norm_num) (by norm_num [τ])
      le_rfl shapeB.wpos.le (by norm_num [rowB]) (shapeB.wj.trans shapeB.jl) (sqrt_nonneg _)
    · exact root_le (by norm_num) (boxB2.2.trans (by norm_num))
    · norm_num [rowB]
    norm_num [rowB,τ]
  apply end_price (x := 1.331) (y := 1.213) (by norm_num) (by norm_num [τ])
    shapeB.wpos.le shapeB.wj (by norm_num [rowB]) shapeB.jl
  · exact le_root (le_trans (by norm_num) boxB2.1)
  · exact root_le (by norm_num) (boxB1.2.trans (by norm_num))
  · norm_num [rowB]
  norm_num [rowB,τ]

end StandardMapModerateThreshold.Flow

/-!
## Expected payment of the three kinds of excursions
-/

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal

local notation "μ₀" => OAI.StandardMapEntropy.area

structure Quote (f : Torus → ℝ) (c : ℝ) : Prop where
  int : Integrable f μ₀
  le : (∫ z, f z ∂μ₀) ≤ c

variable {f g : Torus → ℝ} {a b : ℝ}

theorem Quote.add (hf : Quote f a) (hg : Quote g b) :
    Quote (fun z => f z + g z) (a+b) :=
  ⟨hf.int.add hg.int,by rw [integral_add hf.int hg.int]; exact add_le_add hf.le hg.le⟩

theorem Quote.mul (hf : Quote f a) (hb : 0 ≤ b) : Quote (fun z => b * f z) (b*a) :=
  ⟨hf.int.const_mul b,by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hf.le hb⟩

theorem Quote.reverse (hf : Quote f a) (k : ℝ) : Quote (fun z => f (Charts.rev k z)) a := by
  have hr : MeasurePreserving (Charts.rev k) μ₀ μ₀ := Charts.rev_preserving k
  refine ⟨hr.integrable_comp_of_integrable hf.int,?_⟩
  have he : AEStronglyMeasurable f (Measure.map (Charts.rev k) μ₀) := by
    rw [hr.map_eq]; exact hf.int.aestronglyMeasurable
  rw [← integral_map hr.measurable.aemeasurable he,hr.map_eq]
  exact hf.le

theorem Major.quote {H : ℕ → Torus → ℝ} (h : Major H a) : Quote (envelope H) a :=
  ⟨h.dominates.int,h.dominates.price⟩

namespace Row

variable {p : Row} {k r P x y e : ℝ} {G : ℝ → ℝ}

def gapPart (p : Row) (k r : ℝ) (G : ℝ → ℝ) (i j : Bool) :=
  p.charged k r G i (p.pick k r G i) (p.finalHalf k r G j)

def endPart (p : Row) (k r : ℝ) (G : ℝ → ℝ) (i : Bool) :=
  p.charged k r G i (p.pick k r G i) (p.finalFree k r G)

def restPart (p : Row) (k r : ℝ) (G : ℝ → ℝ) := p.emptyCost k r G (p.finalFree k r G)

def gapFee (p : Row) (P x y : ℝ) (i j : Bool) :=
  (if i then x else y) * (((if j then x+y else x)*P)*p.beginCost i)

def endFee (p : Row) (P x y e : ℝ) (i : Bool) :=
  (if i then x else y) * ((e*P)*p.beginCost i)

def restFee (p : Row) (P e : ℝ) := (e*P)*p.beginCost true

theorem Market.gaps (hm : p.Market k r G) (hb : p.Budget) (hs : p.Schedule G P x y e)
    (i j : Bool) : Major (p.gapPart k r G i j) (p.gapFee P x y i j) :=
  hm.charge_price hb (hm.finishes hb hs j) (hm.picked hs i) i

theorem Market.ends (hm : p.Market k r G) (hb : p.Budget) (hs : p.Schedule G P x y e)
    (i : Bool) : Major (p.endPart k r G i) (p.endFee P x y e i) :=
  hm.charge_price hb (hm.unmarked hb hs) (hm.picked hs i) i

theorem Market.rests (hm : p.Market k r G) (hb : p.Budget) (hs : p.Schedule G P x y e) :
    Major (p.restPart k r G) (p.restFee P e) :=
  hm.empty_price hb (hm.unmarked hb hs)

def η : ℝ := 0.000004

theorem eta_nn : 0 ≤ η := by norm_num [η]

def ends (p : Row) (k r : ℝ) (G : ℝ → ℝ) (z : Torus) :=
  η*(envelope (p.endPart k r G true) z + envelope (p.endPart k r G false) z)

def forward (p : Row) (k r : ℝ) (G : ℝ → ℝ) (z : Torus) :=
  envelope (p.gapPart k r G true false) z +
    envelope (p.gapPart k r G false true) z + p.ends k r G z

def backward (p : Row) (k r : ℝ) (G : ℝ → ℝ) (z : Torus) :=
  envelope (p.gapPart k r G false false) z + p.ends k r G z

def free (p : Row) (k r : ℝ) (G : ℝ → ℝ) (z : Torus) :=
  η^2 * envelope (p.restPart k r G) z

def day (p : Row) (k r : ℝ) (G : ℝ → ℝ) (z : Torus) :=
  (1/1.87) * (p.forward k r G z + p.backward k r G (Charts.rev k z) + p.free k r G z)

def bothFee (p : Row) (P x y e : ℝ) := η * (p.endFee P x y e true+p.endFee P x y e false)

def daily (p : Row) (P x y e : ℝ) :=
  (1/1.87) * (p.gapFee P x y true false+p.gapFee P x y false true+p.bothFee P x y e+
    (p.gapFee P x y false false+p.bothFee P x y e)+η^2*p.restFee P e)

theorem Market.quote (hm : p.Market k r G) (hb : p.Budget) (hs : p.Schedule G P x y e) :
    Quote (p.day k r G) (p.daily P x y e) := by
  have ht := (((hm.ends hb hs true).quote).add (hm.ends hb hs false).quote).mul eta_nn
  have hf := (((hm.gaps hb hs true false).quote).add (hm.gaps hb hs false true).quote).add ht
  have hr := (((hm.gaps hb hs false false).quote).add ht).reverse k
  exact ((hf.add hr).add ((hm.rests hb hs).quote.mul (sq_nonneg η))).mul (by norm_num)

theorem ends_nn (p : Row) (k r : ℝ) (G : ℝ → ℝ) (z : Torus) : 0 ≤ p.ends k r G z :=
  mul_nonneg eta_nn (add_nonneg (envelope_nn _ _) (envelope_nn _ _))

theorem forward_nn (p : Row) (k r : ℝ) (G : ℝ → ℝ) (z : Torus) : 0 ≤ p.forward k r G z :=
  add_nonneg (add_nonneg (envelope_nn _ _) (envelope_nn _ _)) (ends_nn _ _ _ _ _)

theorem backward_nn (p : Row) (k r : ℝ) (G : ℝ → ℝ) (z : Torus) : 0 ≤ p.backward k r G z :=
  add_nonneg (envelope_nn _ _) (ends_nn _ _ _ _ _)

theorem free_nn (p : Row) (k r : ℝ) (G : ℝ → ℝ) (z : Torus) : 0 ≤ p.free k r G z :=
  mul_nonneg (sq_nonneg _) (envelope_nn _ _)

theorem day_nn (p : Row) (k r : ℝ) (G : ℝ → ℝ) (z : Torus) : 0 ≤ p.day k r G z :=
  mul_nonneg (by norm_num) (add_nonneg (add_nonneg (forward_nn _ _ _ _ _)
    (backward_nn _ _ _ _ _)) (free_nn _ _ _ _ _))

theorem billA : 10^8 * rowA.daily 350 0.0000686 0.000682 1.001 ≤ 450 := by
  norm_num [daily,bothFee,gapFee,endFee,restFee,η,beginCost,secondary,direct,shifted,
    edgeCost,δ₀,rowA]

theorem billB : 10^8 * rowB.daily 550 0.0000665 0.0006596 1.001 ≤ 435 := by
  norm_num [daily,bothFee,gapFee,endFee,restFee,η,beginCost,secondary,direct,shifted,
    edgeCost,δ₀,rowB]

end Row

end StandardMapModerateThreshold.Flow
