module

public import StandardMapModerateThreshold.Shadow.Area
public import StandardMapModerateThreshold.Flow.Itinerary

/-!
# Independent adjacent depths at any fixed date
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Later

open Shadow Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z s : ℝ} {p q : Plane} {i n : ℕ} {hk : 10000 ≤ K k}

local notation "μ₀" => OAI.StandardMapEntropy.area

variable {f g : ℝ → ℝ}

theorem depth_cont (k : ℝ) (n : ℕ) : Continuous (fun p => depth k p n) :=
  (vals_cont k n).abs.div_const _

theorem depth_eq (k : ℝ) (n : ℕ) (p : Point) :
    depth k p n = level k (highScale k) (liftProjection p) n := by
  rw [depth,← tape_lift]; rfl

theorem depth_add (k : ℝ) (n : ℕ) (x y : ℝ) (a b : ℤ) :
    depth k (x+a,y+b) n = depth k (x,y) n := by
  rw [depth_eq,depth_eq]
  congr 1
  simp [liftProjection]

def avg (k : ℝ) (f : ℝ → ℝ) := ∫ x in Ioo 0 1, f (rad k (highScale k) x)

theorem adjacent (k : ℝ) (i : ℕ) (hf : Pay f) (hg : Pay g) :
    (∫ z, f (depth k (lift z) i) * g (depth k (lift z) (i+1)) ∂μ₀) =
      avg k f * avg k g := by
  let r := highScale k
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

def below (q : ℝ) := (Iic q).indicator (fun _ => (1:ℝ))

theorem paid_below (q : ℝ) : Pay (below q) := (pay_const zero_le_one).ind measurableSet_Iic

theorem avg_below (hk : 10000 ≤ K k) (hs : 0 ≤ s) (ht : s ≤ 400) :
    avg k (below s) ≤ 0.000064 * s := by
  have hl : 1550 ≤ K k := by linarith only [hk]
  have hr := zero_lt_one.trans_le (scale_high hk)
  have h : Ticket (Ioc 0 s) 0 1 (fun _ => 1) :=
    ⟨inferInstance,fun _ hx => hx.1.le,zero_le_one,measurable_const,
      fun _ _ _ _ _ => le_rfl,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩
  have he := h.low_mass (fine_density hk) hl le_rfl ht (window_Ioo _ _) (cost_period hl)
  rw [setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hs,smul_eq_mul,mul_one,
    span_period,mul_one] at he
  refine le_trans (le_of_eq ?_) he
  apply setIntegral_congr_ae measurableSet_Ioo
  filter_upwards [rad_pos hl hr] with x hx _
  simp [below,baseCost,indicator,hx]

end StandardMapModerateThreshold.Later

/-!
## Transport of singleton and adjacent failures
-/

namespace StandardMapModerateThreshold.Later

open Shadow Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z s t u : ℝ} {p w : Plane} {i j n : ℕ} {hk : 10000 ≤ K k}

local notation "μ₀" => OAI.StandardMapEntropy.area

theorem measurable_pass (k : ℝ) (n : ℕ) : MeasurableSet {p | Pass k p n} := by
  have ho (i : ℕ) := depth_cont k i
  have hh (i : ℕ) (x : ℝ) : IsOpen {p | x < depth k p i} :=
    isOpen_lt continuous_const (ho i)
  have hp (i : ℕ) : IsOpen {p | min (depth k p i) (depth k p (i+1)) ≤ 12 →
      90 < max (depth k p i) (depth k p (i+1))} := by
    simp only [imp_iff_not_or,not_le,ofPred_or]
    exact (isOpen_lt continuous_const ((ho i).min (ho _))).union
      (isOpen_lt continuous_const ((ho i).max (ho _)))
  rw [show {p | Pass k p n} =
    {p : Plane | 8 ≤ n} ∩ (⋂ i : ℕ, ⋂ (_ : i < 9), ⋂ (_ : i < n), {p | cutoff i < depth k p i}) ∩
    (⋂ i : ℕ, ⋂ (_ : i < n), {p | 0.56 < depth k p i}) ∩
    (⋂ i : ℕ, ⋂ (_ : i+1 < n), {p | min (depth k p i) (depth k p (i+1)) ≤ 12 →
      90 < max (depth k p i) (depth k p (i+1))}) ∩
    (⋂ i : ℕ, ⋂ (_ : i+1 = n), {p | 12 < depth k p i}) by
    ext p
    simp only [mem_inter_iff,mem_iInter,mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨⟨⟨h.long,h.start⟩,h.safe⟩,h.pairs⟩,h.endpt⟩,
      fun ⟨⟨⟨⟨hl,hs⟩,ht⟩,hp⟩,he⟩ => ⟨hl,hs,ht,hp,he⟩⟩]
  repeat' apply MeasurableSet.inter
  · exact MeasurableSet.const _
  all_goals repeat' apply MeasurableSet.iInter; intro
  all_goals first | exact (hh _ _).measurableSet | exact (hp _).measurableSet

theorem keep (h : Along k p w n) : depth k w n = depth k p n := by
  simp only [depth,vals,h.2]

theorem nearby (hk : 10000 ≤ K k) (hp : Pass k p n) (h : Along k p w n) :
    depth k w (n+1) ≤ depth k p (n+1) + 0.00001 := by
  have hn := hp.long
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have ht : Shadow.tol i ≤ 0.00000000003 := by
    rcases (show 7 ≤ i by omega).eq_or_lt with he|he
    · rw [← he]; norm_num [Shadow.tol]
    exact tol_tail he
  have hu : |vals k w (i+1+1)-vals k p (i+1+1)| ≤ 0.00001 := by
    refine (change hk (phases k p _) (phases k w _)).trans ?_
    rw [phases_succ k w _,phases_succ k p _,h.2,sub_sub_sub_cancel_left,Shadow.prev_succ,Shadow.prev_succ,abs_sub_comm]
    linarith only [h.1 i (by omega),ht]
  unfold depth
  rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ (scale_pos hk)]
  linarith only [hu,abs_sub_abs_le_abs_sub (vals k w (i+1+1)) (vals k p (i+1+1)),scale_high hk]

def fault (x y : ℝ) := x ≤ 0.5611 ∨ x ≤ 12.0011 ∧ y ≤ 90.0011 ∨ x ≤ 90.0011 ∧ y ≤ 12.0011

def cost (x y : ℝ) := below 0.5611 x + below 12.01 x * below 90.01 y +
  below 90.01 x * below 12.01 y

theorem one_of_le (h : x ≤ s) : below s x = 1 := indicator_of_mem (mem_Iic.mpr h) _

theorem cost_full (h : fault x y) (hu : z ≤ y+0.00001) : 1 ≤ cost x z := by
  unfold cost
  have hn (r a : ℝ) : 0 ≤ below r a := (paid_below r).nn a
  rcases h with hx|⟨hx,hy⟩|⟨hx,hy⟩
  · rw [one_of_le hx]
    exact (le_add_of_nonneg_right (mul_nonneg (hn _ _) (hn _ _))).trans
      (le_add_of_nonneg_right (mul_nonneg (hn _ _) (hn _ _)))
  · rw [one_of_le (show x ≤ 12.01 by linarith only [hx]),
      one_of_le (show z ≤ 90.01 by linarith only [hu,hy]),one_mul]
    exact (le_add_of_nonneg_left (hn _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg (hn _ _) (hn _ _)))
  rw [one_of_le (show x ≤ 90.01 by linarith only [hx]),
    one_of_le (show z ≤ 12.01 by linarith only [hu,hy]),one_mul]
  exact le_add_of_nonneg_left (add_nonneg (hn _ _) (mul_nonneg (hn _ _) (hn _ _)))

def charge (k : ℝ) (i : ℕ) (p : Point) := cost (depth k p i) (depth k p (i+1))
def event (k : ℝ) (i : ℕ) :=
  {p | Pass k p i ∧ fault (depth k p i) (depth k p (i+1))}.indicator (fun _ => (1:ℝ))

theorem paid_charge (k : ℝ) (i : ℕ) : Pay (charge k i) :=
  let h (i : ℕ) (s : ℝ) := (paid_below s).comp (depth_cont k i).measurable
  ((h i _).add ((h i _).mul (h (i+1) _))).add ((h i _).mul (h (i+1) _))

theorem transport (hk : 10000 ≤ K k) (i : ℕ) : Transfer k i (event k i) (charge k i) := by
  have hp (p : Point) (h : 0 < event k i p) :
      Pass k p i ∧ fault (depth k p i) (depth k p (i+1)) :=
    of_not_not fun hn => (lt_irrefl (0:ℝ)) (h.trans_le (indicator_of_notMem hn _).le)
  refine ⟨?_,paid_charge k i,?_,fun p h => (hp p h).1,?_⟩
  · have hm (j : ℕ) (a : ℝ) : MeasurableSet {p | depth k p j ≤ a} :=
      measurableSet_le (depth_cont k j).measurable measurable_const
    exact (pay_const zero_le_one).ind ((measurable_pass k i).inter ((hm i _).union
      (((hm i _).inter (hm (i+1) _)).union ((hm i _).inter (hm (i+1) _)))))
  · intro x y a b; simp only [charge,depth_add]
  intro p w he hw
  obtain ⟨ht,hf⟩ := hp p he
  rw [event,indicator_of_mem (show Pass k p i ∧ _ from ⟨ht,hf⟩),charge,keep hw]
  exact cost_full hf (nearby hk ht hw)

theorem avg_nn (k : ℝ) {g : ℝ → ℝ} (hg : Pay g) : 0 ≤ avg k g :=
  integral_nonneg fun _ => hg.nn _

theorem adjacent_bill (hk : 10000 ≤ K k) (i : ℕ) (hs : 0 ≤ s) (hs' : s ≤ 400)
    (ht : 0 ≤ t) (ht' : t ≤ 400) :
    (∫ z, below s (depth k (lift z) i) * below t (depth k (lift z) (i+1)) ∂μ₀) ≤
      0.000064*s*(0.000064*t) := by
  rw [adjacent _ _ (paid_below _) (paid_below _)]
  exact mul_le_mul (avg_below hk hs hs') (avg_below hk ht ht')
    (avg_nn k (paid_below _)) (by positivity)

theorem charge_bill (hk : 10000 ≤ K k) (i : ℕ) :
    (∫ z, charge k i (lift z) ∂μ₀) ≤ 0.0000448 := by
  have h (j : ℕ) (s : ℝ) : Pay (fun p => below s (depth k p j)) := (paid_below s).comp (depth_cont k j).measurable
  have hf := h i 0.5611
  have hg := (h i 12.01).mul (h (i+1) 90.01)
  have ht := (h i 90.01).mul (h (i+1) 12.01)
  unfold charge cost
  rw [integral_add ((hf.add hg).int (μ := μ₀) lift_meas.aemeasurable) (ht.int (μ := μ₀) lift_meas.aemeasurable),
    integral_add (hf.int (μ := μ₀) lift_meas.aemeasurable) (hg.int (μ := μ₀) lift_meas.aemeasurable),
    one_date _ _ (paid_below _)]
  exact (add_le_add (add_le_add (avg_below hk (by norm_num) (by norm_num))
    (adjacent_bill hk i (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
    (adjacent_bill hk i (by norm_num) (by norm_num) (by norm_num) (by norm_num))).trans (by norm_num)

theorem event_trace (hk : 10000 ≤ K k) (i : ℕ) :
    Zoom.Trace 0.017 (event k i) (1.03*0.0000448) (1.04*0.0000448) :=
  (transport hk i).trace hk (charge_bill hk i)

def single (k : ℝ) (n : ℕ) (f : ℝ → ℝ) :=
  {p | Pass k p n}.indicator (fun p => f (depth k p n))

theorem single_trace (hk : 10000 ≤ K k) (n : ℕ) {g : ℝ → ℝ} (hg : Pay g)
    (hu : avg k g ≤ u) : Zoom.Trace 0.017 (single k n g) (1.03*u) (1.04*u) := by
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

end StandardMapModerateThreshold.Later
