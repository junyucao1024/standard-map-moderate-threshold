module

public import StandardMapModerateThreshold.Prism.Area
public import StandardMapModerateThreshold.Later.Events

/-!
# Distribution of adjacent entries and a global density bound
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Spill

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open Motion hiding slope
open scoped Topology ENNReal

variable {k x y z t a b r s : ℝ} {i n : ℕ} {hk : 1550 ≤ K k}
variable {p : Plane}

open Prism
open Relay (unit unit_pos unit_one)
open Later (below)

local notation "μ₀" => OAI.StandardMapEntropy.area
variable {f g : ℝ → ℝ}

theorem depth_cont (k : ℝ) (n : ℕ) : Continuous (fun p => depth k p n) :=
  (vals_cont k n).abs.div_const _

theorem depth_eq (k : ℝ) (n : ℕ) (p : Point) :
    depth k p n = level k (unit k) (liftProjection p) n := by
  rw [depth,← tape_lift]; rfl

theorem depth_add (k : ℝ) (n : ℕ) (x y : ℝ) (a b : ℤ) :
    depth k (x+a,y+b) n = depth k (x,y) n := by
  rw [depth_eq,depth_eq]
  congr 1
  simp [liftProjection]

def avg (k : ℝ) (f : ℝ → ℝ) := ∫ x in Ioo 0 1, f (rad k (unit k) x)

theorem adjacent (k : ℝ) (i : ℕ) (hf : Pay f) (hg : Pay g) :
    (∫ z, f (depth k (lift z) i) * g (depth k (lift z) (i+1)) ∂μ₀) =
      avg k f * avg k g := by
  let r := unit k
  let H := fun p : Point => f (rad k r p.2) * g (rad k r p.1)
  have hp : Pay H :=
    (hf.comp ((rad_cont k r).measurable.comp measurable_snd)).mul
      (hg.comp ((rad_cont k r).measurable.comp measurable_fst))
  have hc : Cyclic H := by
    intro x y a b
    simp only [H,rad_period]
  have he (z : Torus) : f (depth k (lift z) i) * g (depth k (lift z) (i+1)) =
      H (lift (torusIter k (i+1) z)) := by
    change _ = f (rad k r (node k z (i+1)).2) * g (rad k r (node k z (i+1)).1)
    rw [depth_eq,depth_eq,lift_proj,node_first,node_second,Nat.cast_add,Nat.cast_one]
  simp_rw [he]
  rw [integral_torusIter k _ (fun z => H (lift z)),transfer_integral hp hc]
  simp only [H,integral_const_mul,integral_mul_const]
  rfl

theorem one_date (k : ℝ) (i : ℕ) (hf : Pay f) :
    (∫ z, f (depth k (lift z) i) ∂μ₀) = avg k f := by
  simpa [avg] using adjacent k i hf (pay_const zero_le_one)

theorem avg_below (hk : 1550 ≤ K k) (hs : 0 ≤ s) (ht : s ≤ 210) :
    avg k (below s) ≤ 0.000415 * s := by
  have hl : 1550 ≤ K k := by linarith only [hk]
  have hr := zero_lt_one.trans_le (unit_one hk)
  have h : Ticket (Ioc 0 s) 0 1 (fun _ => 1) :=
    ⟨inferInstance,fun _ hx => hx.1.le,zero_le_one,measurable_const,
      fun _ _ _ _ _ => le_rfl,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩
  have he := h.low_mass (Relay.fine_density hk) hl le_rfl ht (window_Ioo _ _) (cost_period hl)
  rw [setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hs,smul_eq_mul,mul_one,
    span_period,mul_one] at he
  refine le_trans (le_of_eq ?_) he
  apply setIntegral_congr_ae measurableSet_Ioo
  filter_upwards [rad_pos hl hr] with x hx _
  simp [below,baseCost,indicator,hx]

theorem density (hk : 1550 ≤ K k) : Density k (unit k) 0.000475 770 := by
  apply density_test (c := 0.499) (t := 0.866) (by linarith only [hk])
    (unit_pos hk) (by norm_num) (by norm_num)
  · rw [unit,M_eq]; linarith only [hk]
  · norm_num
  rw [unit,M_eq]; linarith only [hk]

def value (k : ℝ) (i : ℕ) (p : Point) := (depth k p i,depth k p (i+1))

def dist (k : ℝ) (p : Point) := (rad k (unit k) p.1,rad k (unit k) p.2)

theorem dist_cont (k : ℝ) : Continuous (dist k) := by
  exact ((rad_cont _ _).comp continuous_fst).prodMk ((rad_cont _ _).comp continuous_snd)

theorem value_cont (k : ℝ) (i : ℕ) : Continuous (value k i) :=
  (depth_cont k i).prodMk (depth_cont k _)

theorem product (k : ℝ) (i : ℕ) {F : Point → ℝ} (hf : Pay F) :
    (∫ z, F (value k i (lift z)) ∂μ₀) =
      ∫ x in Ioo 0 1, ∫ y in Ioo 0 1, F (dist k (x,y)) := by
  let H := fun p : Point => F (dist k p.swap)
  have hp : Pay H := hf.comp ((dist_cont k).measurable.comp measurable_swap)
  have hc : Cyclic H := by
    intro x y a b
    simp only [H,dist,Prod.swap_prod_mk,rad_period]
  have he (z : Torus) : F (value k i (lift z)) = H (lift (torusIter k (i+1) z)) := by
    change _ = F (rad k (unit k) (node k z (i+1)).2,rad k (unit k) (node k z (i+1)).1)
    rw [value,depth_eq,depth_eq,lift_proj,node_first,node_second,Nat.cast_add,Nat.cast_one]
  simp_rw [he]
  rw [integral_torusIter k _ (fun z => H (lift z)),transfer_integral hp hc]
  rfl

end StandardMapModerateThreshold.Spill

/-!
## An analytic bound for each half of the hyperbolic region
-/

namespace StandardMapModerateThreshold.Spill

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open Motion hiding slope
open scoped Topology ENNReal

variable {k x y z t u a b r s D J : ℝ} {i : ℕ} {hk : 1550 ≤ K k}
variable {d : ℝ}
variable {p : Plane}

open Prism
open Relay (unit)

local notation "μ₀" => OAI.StandardMapEntropy.area

/-- Restrict the second coordinate to a tail. The reflected region
will only be used outside the square already covered by the first. -/
def tile (a b d : ℝ) (p : Point) :=
  {u : Point | u.1 ∈ Ioc a b ∧ u.2 ∈ Ioc d (5.43/u.1)}.indicator (fun _ => (1:ℝ)) p

theorem tile_pay (a b d : ℝ) : Pay (tile a b d) :=
  (pay_const zero_le_one).ind ((measurable_fst measurableSet_Ioc).inter
    ((measurable_snd measurableSet_Ioi).inter
      (measurableSet_le measurable_snd (measurable_const.div measurable_fst))))

def envelope (D d x : ℝ) := D*(5.43*x⁻¹-d)

theorem inside (hk : 1550 ≤ K k) (hd : 0 ≤ d)
    (hD : Density k (unit k) D J) (hr : 5.43 ≤ a*J) (ha : 0 < a)
    (hb : b ≤ 2.34) (hd' : d ≤ 2.32) (hx : rad k (unit k) x ∈ Ioc a b) :
    (∫ y in Ioo 0 1, tile a b d (dist k (x,y))) ≤ envelope D d (rad k (unit k) x) := by
  let r := rad k (unit k) x
  have hp : 0 < r := ha.trans hx.1
  have ht : 5.43/r ≤ J := by
    rw [div_le_iff₀' hp]
    exact hr.trans (mul_le_mul_of_nonneg_right hx.1.le
      (nonneg_of_mul_nonneg_right (by linarith only [hr] : 0 ≤ a*J) ha))
  have hh : d ≤ 5.43/r := by
    apply hd'.trans
    rw [le_div_iff₀ hp]
    linarith only [show r ≤ 2.34 from hx.2.trans hb]
  have h : Ticket (Ioc d (5.43/r)) d 1 (fun _ => 1) :=
    ⟨inferInstance,fun _ hz => hz.1.le,zero_le_one,measurable_const,
      fun _ _ _ _ _ => le_rfl,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩
  have he := h.low_mass hD hk hd ht (window_Ioo _ _) (cost_period hk)
  rw [setIntegral_const,volume_real_Ioc,max_eq_left (sub_nonneg.mpr hh),smul_eq_mul,mul_one,
    span_period,mul_one] at he
  simpa only [tile,dist,baseCost,indicator,mem_ofPred_eq,hx,true_and,envelope,r,div_eq_mul_inv] using! he

theorem envelope_int (D d : ℝ) (ha : 0 < a) (b : ℝ) :
    IntegrableOn (envelope D d) (Ioc a b) := by
  exact (ContinuousOn.integrableOn_Icc (f := envelope D d) (a := a) (b := b)
    (continuousOn_const.mul ((continuousOn_const.mul (continuousOn_id.inv₀
      (fun x (hx : x ∈ Icc a b) => (ha.trans_le hx.1).ne'))).sub continuousOn_const))).mono_set Ioc_subset_Icc_self

theorem tile_bound (hk : 1550 ≤ K k) (hd : d ∈ Icc (0:ℝ) 2.32)
    (hD : Density k (unit k) D J) (h₀ : 0 ≤ D)
    (hr : 5.43 ≤ a*J) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2.34)
    (hl : log (b/a) ≤ t) :
    (∫ x in Ioo 0 1, ∫ y in Ioo 0 1, tile a b d (dist k (x,y))) ≤
      0.000415*(D*(5.43*t-(b-a)*d)) := by
  have hi := Shadow.rectangle (f := fun x y => tile a b d (dist k (x,y)))
    (S := Ioo 0 1) (T := Ioo 0 1) ((tile_pay _ _ _).comp (dist_cont k).measurable)
    measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
  have ht := (Relay.fine_density hk).on_range hk (window_Ioo 0 1) (cost_period hk) ha.le
    (hb.trans (by norm_num : (2.34:ℝ) ≤ 210)) hi.integral_prod_left (envelope_int D d ha b)
    (fun x hx => by
      unfold envelope
      apply mul_nonneg h₀
      rw [← div_eq_mul_inv,sub_nonneg]
      exact hd.2.trans ((le_div_iff₀ (ha.trans hx.1)).mpr (by linarith only [hx.2,hb])))
    (fun x _ hx => inside hk hd.1 hD hr ha hb hd.2 hx)
    (fun x _ _ h => by
      have he (y : ℝ) : tile a b d (dist k (x,y)) = 0 := by
        unfold tile
        apply indicator_of_notMem; exact fun hz => h hz.1
      simp [he])
  rw [span_period,mul_one,← intervalIntegral.integral_of_le hab] at ht
  have he : IntervalIntegrable (fun x => (5.43:ℝ)*x⁻¹) volume a b :=
    (ContinuousOn.intervalIntegrable (u := fun x : ℝ => x⁻¹)
      (continuousOn_id.inv₀ (fun y (hy : y ∈ Set.uIcc a b) => by
        rw [uIcc_of_le hab] at hy
        exact (ha.trans_le hy.1).ne'))).const_mul _
  unfold envelope at ht
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub he intervalIntegrable_const,
    intervalIntegral.integral_const_mul,integral_inv_of_pos ha (ha.trans_le hab),
    intervalIntegral.integral_const,smul_eq_mul] at ht
  apply ht.trans
  gcongr

def corner (d : ℝ) (p : Point) :=
  tile 0.0084 0.0336 d p + tile 0.0336 2.34 d p

theorem corner_pay (d : ℝ) : Pay (corner d) :=
  (tile_pay _ _ _).add (tile_pay _ _ _)

theorem corner_full (hx : x ∈ Ioc (0.0084:ℝ) 2.34) (hd : d < y) (hy : x*y ≤ 5.43) :
    1 ≤ corner d (x,y) := by
  have hh : 0 < x := lt_trans (by norm_num) hx.1
  have he : y ∈ Ioc d (5.43/x) := ⟨hd,(le_div_iff₀' hh).mpr hy⟩
  rcases le_or_gt x 0.0336 with h|h
  · apply le_add_of_le_of_nonneg _ ((tile_pay _ _ _).nn _)
    exact (indicator_of_mem (a := (x,y)) (s := {u : Point | u.1 ∈ Ioc (0.0084:ℝ) 0.0336 ∧
      u.2 ∈ Ioc d (5.43/u.1)}) ⟨⟨hx.1,h⟩,he⟩ (fun _ => (1:ℝ))).ge
  apply le_add_of_nonneg_of_le ((tile_pay _ _ _).nn _)
  exact (indicator_of_mem (a := (x,y)) (s := {u : Point | u.1 ∈ Ioc (0.0336:ℝ) 2.34 ∧
    u.2 ∈ Ioc d (5.43/u.1)}) ⟨⟨h,hx.2⟩,he⟩ (fun _ => (1:ℝ))).ge

private theorem lower_log : log (0.0336/0.0084) ≤ 1.39 := by
  rw [show (0.0336:ℝ)/0.0084 = 2^2 by norm_num,log_pow]
  push_cast
  linarith only [log_two_lt_d9]

private theorem upper_log : log (2.34/0.0336) ≤ 4.25 := by
  rw [log_le_iff_le_exp (by norm_num),show (4.25:ℝ) = ↑(4:ℕ)*1+0.25 by norm_num,
    exp_add,exp_natCast_mul]
  exact le_trans (by norm_num) (mul_le_mul (pow_le_pow_left₀ (by norm_num)
    exp_one_gt_d9.le 4) (quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.25))
      (by norm_num) (by positivity))

def bill (d : ℝ) :=
  0.000415*(0.000475*(5.43*1.39-(0.0336-0.0084)*d))+
  0.000415*(0.000415*(5.43*4.25-(2.34-0.0336)*d))

theorem corner_bound (hk : 1550 ≤ K k) (hd : d ∈ Icc (0:ℝ) 2.32) :
    (∫ x in Ioo 0 1, ∫ y in Ioo 0 1, corner d (dist k (x,y))) ≤ bill d := by
  have hi (a b : ℝ) := Shadow.rectangle (f := fun x y => tile a b d (dist k (x,y)))
    (S := Ioo 0 1) (T := Ioo 0 1) ((tile_pay _ _ _).comp (dist_cont k).measurable)
    measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
  have hx (x a b : ℝ) : IntegrableOn (fun y => tile a b d (dist k (x,y))) (Ioo 0 1) :=
    ((tile_pay a b d).comp ((dist_cont k).measurable.comp
      (measurable_const.prodMk measurable_id'))).int_on measure_Ioo_lt_top.ne
  unfold corner
  simp_rw [integral_add (hx _ 0.0084 0.0336) (hx _ 0.0336 2.34)]
  erw [integral_add (hi 0.0084 0.0336).integral_prod_left (hi 0.0336 2.34).integral_prod_left]
  exact add_le_add (tile_bound hk hd (density hk) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) lower_log) (tile_bound hk hd (Relay.fine_density hk)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) upper_log)

theorem corner_pair (hk : 1550 ≤ K k) (i : ℕ) :
    (∫ z, corner 0 (value k i (lift z)) + corner 2.32 (value k i (lift z)).swap ∂μ₀) ≤ 0.0000100 := by
  have hp : Pay (fun p => corner 0 (value k i p)) :=
    (corner_pay _).comp (value_cont k i).measurable
  have hq : Pay (fun p : Point => corner 2.32 p.swap) := (corner_pay _).comp measurable_swap
  have hi := Shadow.rectangle (f := fun x y => corner 2.32 (dist k (x,y)))
    (S := Ioo 0 1) (T := Ioo 0 1) ((corner_pay _).comp (dist_cont k).measurable)
    measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
  have ht : Pay (fun p => corner 2.32 (value k i p).swap) := hq.comp (value_cont k i).measurable
  rw [integral_add (hp.int (μ := μ₀) lift_meas.aemeasurable)
    (ht.int (μ := μ₀) lift_meas.aemeasurable),product k i (corner_pay 0)]
  refine (add_le_add (corner_bound hk (left_mem_Icc.mpr (by norm_num)))
    ((product k i hq).le.trans ?_)).trans (by norm_num [bill] : bill 0+bill 2.32 ≤ 0.0000100)
  exact (integral_integral_swap hi).symm.le.trans (corner_bound hk (right_mem_Icc.mpr (by norm_num)))

end StandardMapModerateThreshold.Spill

/-!
## Measurability and robustness of the first failing pair
-/

namespace StandardMapModerateThreshold.Spill

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open Motion hiding slope tol target
open scoped Topology ENNReal

variable {k x y z u a b : ℝ} {i n : ℕ} {hk : 1550 ≤ K k}
variable {p w : Plane}

open Prism
open Relay (unit_pos unit_one)
open Later (below paid_below one_of_le)
local notation "μ₀" => OAI.StandardMapEntropy.area

theorem measurable_pass (k : ℝ) (n : ℕ) : MeasurableSet {p | Pass k p n} := by
  have ho (i : ℕ) := depth_cont k i
  have hh (i : ℕ) (x : ℝ) : IsOpen {p | x < depth k p i} :=
    isOpen_lt continuous_const (ho i)
  have hp (i : ℕ) : IsOpen {p | 5.4 < depth k p i * depth k p (i+1)} :=
    isOpen_lt continuous_const ((ho i).mul (ho _))
  rw [show {p | Pass k p n} =
    {p : Plane | 8 ≤ n} ∩ (⋂ i : ℕ, ⋂ (_ : i < 9), ⋂ (_ : i < n), {p | cutoff i < depth k p i}) ∩
    (⋂ i : ℕ, ⋂ (_ : i < n), {p | 0.008 < depth k p i}) ∩
    (⋂ i : ℕ, ⋂ (_ : i+1 < n), {p | 5.4 < depth k p i * depth k p (i+1)}) by
    ext p
    simp only [mem_inter_iff,mem_iInter,mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨⟨h.long,h.start⟩,h.safe⟩,h.pairs⟩,
      fun ⟨⟨⟨hl,hs⟩,ht⟩,hp⟩ => ⟨hl,hs,ht,hp⟩⟩]
  repeat' apply MeasurableSet.inter
  · exact MeasurableSet.const _
  all_goals repeat' apply MeasurableSet.iInter; intro
  all_goals first | exact (hh _ _).measurableSet | exact (hp _).measurableSet

theorem keep (h : Along k p w n) : depth k w n = depth k p n := by
  simp only [depth,vals,h.2]

theorem nearby (hk : 1550 ≤ K k) (hp : Pass k p n) (h : Along k p w n) :
    |depth k w (n+1)-depth k p (n+1)| ≤ 0.00001 := by
  have hn := hp.long
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have ht : tol i ≤ 0.000000002 := by
    rcases (show 7 ≤ i by omega).eq_or_lt with he|he
    · rw [← he]; norm_num [tol]
    exact (tol_tail he).trans (by norm_num)
  have hu : |vals k w (i+1+1)-vals k p (i+1+1)| ≤ 0.00001 := by
    refine (Prism.change hk (phases k p _) (phases k w _)).trans ?_
    rw [Shadow.phases_succ k w _,Shadow.phases_succ k p _,h.2,sub_sub_sub_cancel_left,
      Shadow.prev_succ,Shadow.prev_succ,abs_sub_comm]
    linarith only [h.1 i (by omega),ht]
  unfold depth
  rw [← sub_div,abs_div,abs_of_pos (unit_pos hk)]
  exact (div_le_self (abs_nonneg _) (unit_one hk)).trans ((abs_abs_sub_abs_le_abs_sub _ _).trans hu)

def single (k : ℝ) (n : ℕ) (f : ℝ → ℝ) :=
  {p | Pass k p n}.indicator (fun p => f (depth k p n))

theorem single_trace (hk : 1550 ≤ K k) (n : ℕ) {g : ℝ → ℝ} (hg : Pay g)
    (hu : avg k g ≤ u) : Zoom.Trace 0.2 (single k n g) (1.05*u) (1.054*u) := by
  have ht : Transfer k n (single k n g) (fun p => g (depth k p n)) := by
    have hp := hg.comp (depth_cont k n).measurable
    refine ⟨hp.ind (measurable_pass _ _),hp,?_,?_,?_⟩
    · intro x y a b; simp only [depth_add]
    · intro p he
      by_contra hn
      rw [single,indicator_of_notMem hn] at he
      exact lt_irrefl _ he
    intro p w _ hw
    rw [keep hw]
    exact indicator_le_self' (fun _ _ => hg.nn _) _
  exact ht.trace hk ((one_date _ n hg).trans_le hu)

def fault (x y : ℝ) :=
  x ≤ 0.0085 ∨ 0.0085 < x ∧ 0.0085 < y ∧ x*y ≤ 5.42

def cost (x y : ℝ) := below 0.0085 x + (corner 0 (x,y) + corner 2.32 (y,x))

theorem cost_full (h : fault x y) (hu : |z-y| ≤ 0.00001) : 1 ≤ cost x z := by
  have hn := (corner_pay 0).nn (x,z)
  have hn' := (corner_pay 2.32).nn (z,x)
  unfold cost
  rcases h with hx|⟨hx,hy,hf⟩
  · rw [one_of_le hx]; exact le_add_of_nonneg_right (add_nonneg hn hn')
  have hp : 0 < x := by linarith only [hx]
  have hd : x ≤ 760 := by linarith only [hf,mul_le_mul_of_nonneg_left hy.le hp.le]
  have hz : 0.0084 < z := by linarith only [hy,(abs_le.mp hu).1]
  have ht : x*z ≤ 5.43 := by
    linarith only [hf,hd,mul_le_mul_of_nonneg_left (abs_le.mp hu).2 hp.le]
  apply le_add_of_nonneg_of_le ((paid_below _).nn _)
  rcases le_or_gt x 2.34 with h'|h'
  · exact le_add_of_le_of_nonneg (corner_full ⟨by linarith only [hx],h'⟩
      (by linarith only [hz]) ht) hn'
  have hl : z ≤ 2.34 := by
    linarith only [ht,mul_le_mul_of_nonneg_right h'.le
      (by linarith only [hz] : 0 ≤ z)]
  exact le_add_of_nonneg_of_le hn (corner_full ⟨hz,hl⟩ (by linarith only [h'])
    ((mul_comm z x).le.trans ht))

end StandardMapModerateThreshold.Spill
