module

public import StandardMapModerateThreshold.Flow.Envelope

/-!
# Positive truncated sums for both starting rules
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal

namespace Row

variable {p : Row} {k r a B C U : ℝ} {G : ℝ → ℝ} {P : Set ℝ} {F : Point → ℝ}
variable {Y T Z : Point → ℝ} {D : ℕ → Point → ℝ}

theorem send_mono (ht : Ticket P a B G) (h : F ≤ Y) (k r : ℝ) :
    send k r P G F ≤ send k r P G Y :=
  fun _ => mul_le_mul_of_nonneg_left (h _) (ht.raw.nn _)

theorem Weights.update_mono (hw : p.Weights G) {T' F' Y' Z' : Point → ℝ}
    (ht : T ≤ T') (hf : F ≤ F') (hy : Y ≤ Y') (hz : Z ≤ Z') (h : Bool) (k r : ℝ) :
    p.update k r G h T F Y Z ≤ p.update k r G h T' F' Y' Z' := by
  intro x
  apply add_le_add (add_le_add (add_le_add (ht x) (send_mono hw.high hf k r x))
    (send_mono hw.mid hy k r x))
  cases h
  · exact le_rfl
  exact send_mono hw.low hz k r x

theorem Weights.series_le (hw : p.Weights G) (hy : Pay Y) (he : T ≤ Y)
    {n m : ℕ} (hm : n ≤ m) (h : Bool) (k r : ℝ) :
    p.series k r G T n h ≤ p.series k r G Y m h := by
  induction n generalizing m h with
  | zero => exact (hw.series_pay hy k r m h).nn
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have h₁ := ih (m := m) (by omega) true
      exact hw.update_mono he h₁ (ih (by omega) false)
        (send_mono hw.high h₁ k r) h k r

theorem Weights.start_mono (hw : p.Weights G) {T' F' Y' : Point → ℝ}
    (ht : T ≤ T') (hf : F ≤ F') (hy : Y ≤ Y') (k r : ℝ) :
    p.start2 k r G T F Y ≤ p.start2 k r G T' F' Y' := by
  intro x
  apply add_le_add (add_le_add (ht x) (send_mono hw.mid hy k r x))
  exact indicator_le_indicator (send_mono hw.high hf k r x)

theorem start_cyclic (p : Row) (k r : ℝ) (G : ℝ → ℝ)
    (ht : Cyclic T) (hf : Cyclic F) (hy : Cyclic Y) :
    Cyclic (p.start2 k r G T F Y) := by
  intro x y m n
  have he : (x+m,y+n) ∈ p.past k r ↔ (x,y) ∈ p.past k r := by
    change rad k r (phi k (y+n)-(x+m)) ≤ p.l ↔ rad k r (phi k y-x) ≤ p.l
    rw [phi_period,show phi k y + 2*n - (x+m) = phi k y-x+↑(2*n-m) by push_cast;ring,rad_period]
  have hd : Cyclic (p.liftD k r G Y) := hy.step _ _ _ _
  have hh : Cyclic (p.liftH k r G F) := hf.step _ _ _ _
  by_cases hx : (x,y) ∈ p.past k r
  · rw [start2,start2,ht x y m n,hd x y m n,indicator_of_mem (he.mpr hx),indicator_of_mem hx,
      hh x y m n]
  rw [start2,start2,ht x y m n,hd x y m n,indicator_of_notMem (he.not.mpr hx),indicator_of_notMem hx]

def launch (p : Row) (k r : ℝ) (G : ℝ → ℝ) (T : Point → ℝ) (n : ℕ) (h : Bool) :=
  if h then p.series k r G T (n+1) true else p.start2 k r G T
      (p.series k r G T n true) (p.series k r G T n false)

theorem Weights.launch_pay (hw : p.Weights G) (ht : Pay T) (k r : ℝ) (n : ℕ) (h : Bool) :
    Pay (p.launch k r G T n h) := by
  cases h
  · exact hw.start_pay ht (hw.series_pay ht k r n true) (hw.series_pay ht k r n false) k r
  exact hw.series_pay ht k r (n+1) true

theorem launch_cyclic (ht : Cyclic T) (p : Row) (k r : ℝ) (G : ℝ → ℝ) (n : ℕ) (h : Bool) :
    Cyclic (p.launch k r G T n h) := by
  cases h
  · exact start_cyclic _ _ _ _ ht (series_cyclic ht p k r G n true) (series_cyclic ht p k r G n false)
  exact series_cyclic ht p k r G (n+1) true

theorem Weights.launch_inc (hw : p.Weights G) (hD : ∀ n, Pay (D n)) (hinc : Monotone D)
    (k r : ℝ) (h : Bool) : Monotone (fun n => p.launch k r G (D n) n h) := by
  intro n m hnm
  have ht := hinc hnm
  cases h
  · exact hw.start_mono ht (hw.series_le (hD m) ht hnm true k r)
      (hw.series_le (hD m) ht hnm false k r) k r
  exact hw.series_le (hD m) ht (Nat.succ_le_succ hnm) true k r

def beginCost (p : Row) (h : Bool) := if h then p.q+p.ω+p.rh else p.secondary

structure Terminal (p : Row) (U : ℝ) (D : ℕ → Point → ℝ) : Prop where
  nn : 0 ≤ U
  pay : ∀ n, Pay (D n)
  cyc : ∀ n, Cyclic (D n)
  inc : Monotone D
  stop : ∀ n, p.Stop U (D n)
  uniform : ∀ n x, (∫ y in Ioo 0 1, D n (y,x)) ≤ U*p.entry

theorem Market.launch_le (hm : p.Market k r G) (hb : p.Budget) (hd : p.Terminal U D)
    (n : ℕ) (h : Bool) (x : ℝ) :
    (∫ y in Ioo 0 1, p.launch k r G (D n) n h (y,x)) ≤ U*p.beginCost h := by
  have hh := hd.pay n
  cases h
  · exact hm.first_two hb hd.nn hh (hm.series_pay hh k r n true) (hm.series_pay hh k r n false)
      (series_cyclic (hd.cyc n) p k r G n true)
      (hm.sum hb hd.nn hh (hd.stop n) n true) (hm.sum hb hd.nn hh (hd.stop n) n false)
      x (hd.uniform n x)
  exact hm.sum_period hb hd.nn hh (hd.stop n) (n+1) x

theorem Budget.start_nn (hb : p.Budget) (hh : p.Weights G) (hd : 0 ≤ p.d) (h : Bool) :
    0 ≤ p.beginCost h := by
  have hp : 0 ≤ p.id := (setIntegral_nonneg hh.mid.span.measurableSet
    (fun u hu => (hh.mid.price u hu).1)).trans hh.mid_price
  have hJ := hb.jpos
  have hL := hb.lpos
  have hB := hh.high.cap
  have hV := hh.mid.cap
  have hE := hb.entry0
  have hD := hb.rd0
  have hH := hb.rh0
  cases h
  · change 0 ≤ p.secondary
    unfold secondary direct shifted edgeCost δ₀
    simp only [sub_zero]
    positivity
  exact add_nonneg (add_nonneg hb.qpos hb.om0) hb.rh0

structure Marker (c : ℝ) (A : ℕ → ℝ → ℝ) : Prop where
  pay : ∀ n, Pay (A n)
  cyc : ∀ n x (m : ℤ), A n (x+m) = A n x
  inc : Monotone A
  price : ∀ n, (∫ x in Ioo 0 1, A n x) ≤ c

def charged (p : Row) (k r : ℝ) (G : ℝ → ℝ) (h : Bool) (A : ℕ → ℝ → ℝ)
    (D : ℕ → Point → ℝ) (n : ℕ) (z : Torus) :=
  pairPay (A n) (p.launch k r G (D n) n h) (lift (torusIter k 1 z))

def emptyCost (p : Row) (k r : ℝ) (G : ℝ → ℝ) (D : ℕ → Point → ℝ) (n : ℕ) (z : Torus) :=
  p.launch k r G (D n) n true (lift z)

theorem Market.charge_price (hm : p.Market k r G) (hb : p.Budget) (hd : p.Terminal U D)
    {A : ℕ → ℝ → ℝ} (ha : Marker C A) (h : Bool) :
    Major (p.charged k r G h A D) (C*(U*p.beginCost h)) := by
  apply Major.shift (H := fun n z => pairPay (A n) (p.launch k r G (D n) n h) (lift z))
  have hf (n : ℕ) := hm.launch_pay (hd.pay n) k r n h
  refine ⟨fun n => (paired (ha.pay n) (hf n)).comp lift_meas,?_,?_⟩
  · intro n m hnm z
    exact mul_le_mul (ha.inc hnm _) (hm.launch_inc hd.pay hd.inc k r h hnm _)
      ((hf n).nn _) ((ha.pay m).nn _)
  intro n
  exact pair_price (ha.pay n) (ha.cyc n) (hf n) (launch_cyclic (hd.cyc n) p k r G n h)
    (mul_nonneg hd.nn (hb.start_nn hm.toWeights hm.density.pos.le h)) (ha.price n)
    (hm.launch_le hb hd n h)

theorem Market.empty_price (hm : p.Market k r G) (hb : p.Budget) (hd : p.Terminal U D) :
    Major (p.emptyCost k r G D) (U*p.beginCost true) :=
  ⟨fun n => (hm.launch_pay (hd.pay n) k r n true).comp lift_meas,
    fun _ _ hnm _ => hm.launch_inc hd.pay hd.inc k r true hnm _,
    fun n => alone_price (hm.launch_pay (hd.pay n) k r n true)
      (launch_cyclic (hd.cyc n) p k r G n true) (hm.launch_le hb hd n true)⟩

end Row

end StandardMapModerateThreshold.Flow

/-!
## Terminal weights at marks and at arbitrary stopping dates
-/

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal

namespace Row

variable {p : Row} {k r a b C R U : ℝ} {G : ℝ → ℝ} {S P : Set ℝ}
variable {d : ℝ} {f : ℕ → ℝ → ℝ}

def read (f : ℕ → ℝ → ℝ) (n : ℕ) (z : Point) := f n z.1

structure EndPrice (k c : ℝ) (f : ℕ → ℝ → ℝ) : Prop where
  pay : ∀ n, Pay (f n)
  cyc : ∀ n x (m : ℤ), f n (x+m) = f n x
  inc : Monotone f
  price : ∀ n S, Window S → ∀ δ, 0 ≤ δ → Cost k S δ → (∫ x in S, f n x) ≤ c*span S δ

theorem EndPrice.marker (h : EndPrice k C f) (hk : 1550 ≤ K k) : Marker C f := by
  refine ⟨h.pay,h.cyc,h.inc,fun n => ?_⟩
  have he := h.price n _ (window_Ioo 0 1) 0 le_rfl (cost_period hk)
  rwa [span_period,mul_one] at he

theorem EndPrice.terminal (h : EndPrice k C f) (hk : 1550 ≤ K k)
    (hu : 0 ≤ U) (he : C ≤ U*p.entry) : p.Terminal U (read f) := by
  refine ⟨hu,fun n => (h.pay n).comp measurable_fst,fun n x y m _ => h.cyc n x m,
    fun _ _ hnm z => h.inc hnm z.1,?_,fun n _ => ((h.marker hk).price n).trans he⟩
  intro n S hs _ _
  exact (h.price n _ hs δ₀ delta_nn (cost hk hs le_rfl)).trans
    ((mul_le_mul_of_nonneg_right he (span_nn _ delta_nn)).trans_eq (mul_assoc _ _ _))

def half (k r : ℝ) (G : ℝ → ℝ) (a b : ℝ) (n : ℕ) (x : ℝ) :=
  (Ioc a b).indicator (fun u => min (n:ℝ) (√(G u))) (rad k r x)

structure EndsAt (p : Row) (G : ℝ → ℝ) (a b c : ℝ) : Prop where
  lower : 0 ≤ a
  upper : b ≤ p.l
  int : IntegrableOn (fun u => √(G u)) (Ioc a b)
  price : p.d * (∫ u in Ioc a b, √(G u)) ≤ c

theorem Market.half_price (hm : p.Market k r G) (h : p.EndsAt G a b C) :
    EndPrice k C (half k r G a b) := by
  have hp (n : ℕ) : Pay (half k r G a b n) := by
    have hh : Pay (fun u => min (n:ℝ) (√(G u))) :=
      ⟨measurable_const.min hm.high.meas.sqrt,fun _ => le_min (Nat.cast_nonneg _) (sqrt_nonneg _),
        n,Nat.cast_nonneg _,fun _ => min_le_left _ _⟩
    exact (hh.ind measurableSet_Ioc).comp (rad_cont k r).measurable
  refine ⟨hp,fun _ x m => by rw [half,half,rad_period],?_,?_⟩
  · intro n m hnm x
    exact indicator_le_indicator (min_le_min (Nat.cast_le.mpr hnm) le_rfl)
  intro n S hw δ hδ hc
  have he := hm.density.on_range hm.large hw hc h.lower h.upper ((hp n).int_on hw.vol) h.int
    (fun _ _ => sqrt_nonneg _) (by
      intro x _ hx; rw [half,indicator_of_mem hx]; exact min_le_right _ _) (by
      intro x _ _ hx; rw [half,indicator_of_notMem hx])
  exact he.trans (mul_le_mul_of_nonneg_right h.price (span_nn S hδ))

def ending (p : Row) (k r : ℝ) (G : ℝ → ℝ) (_n : ℕ) (x : ℝ) :=
  1 + baseCost k r p.Wd G x

theorem Market.ending_price (hm : p.Market k r G) (hb : p.Budget)
    (he : 1+p.d*p.iw ≤ C) : EndPrice k C (p.ending k r G) := by
  have hh := hm.low.base_pay k r
  refine ⟨fun _ => (pay_const zero_le_one).add hh,fun _ x m => ?_,fun _ _ _ => le_rfl,?_⟩
  · rw [ending,ending,baseCost,baseCost,rad_period]
  intro n S hw δ hδ hc
  have hd := hm.low.low_mass hm.density hm.large hb.wpos.le hb.jl hw hc
  unfold ending
  rw [integral_add (integrableOn_const hw.vol) (hh.int_on hw.vol),setIntegral_const,smul_eq_mul,
    mul_one]
  have hv := span_nn S hδ
  apply le_trans _ (mul_le_mul_of_nonneg_right he hv)
  rw [add_mul,one_mul]
  exact add_le_add (le_add_of_nonneg_right hδ)
    (hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm.low_price hm.density.pos.le) hv))

theorem EndsAt.join (h : p.EndsAt G a b C) (h' : p.EndsAt G b d R)
    (hab : a ≤ b) (hbd : b ≤ d) : p.EndsAt G a d (C+R) := by
  refine ⟨h.lower,h'.upper,?_,?_⟩
  · rw [← Ioc_union_Ioc_eq_Ioc hab hbd]
    exact h.int.union h'.int
  rw [← Ioc_union_Ioc_eq_Ioc hab hbd,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc h.int h'.int,mul_add]
  exact add_le_add h.price h'.price

def pick (p : Row) (k r : ℝ) (G : ℝ → ℝ) (h : Bool) :=
  if h then half k r G 0 p.w else half k r G p.w p.j

def finalHalf (p : Row) (k r : ℝ) (G : ℝ → ℝ) (all : Bool) :=
  read (half k r G 0 (if all then p.j else p.w))

def finalFree (p : Row) (k r : ℝ) (G : ℝ → ℝ) := read (p.ending k r G)

structure Schedule (p : Row) (G : ℝ → ℝ) (P x y f : ℝ) : Prop where
  first : p.EndsAt G 0 p.w x
  second : p.EndsAt G p.w p.j y
  fx : 0 ≤ x
  fy : 0 ≤ y
  ff : 0 ≤ f
  fp : 0 ≤ P
  entry : P * p.entry = 1
  free : 1+p.d*p.iw ≤ f

variable {M x y e : ℝ}

theorem Market.picked (hm : p.Market k r G) (hs : p.Schedule G M x y e) (h : Bool) :
    Marker (if h then x else y) (p.pick k r G h) := by
  cases h
  · exact (hm.half_price hs.second).marker hm.large
  exact (hm.half_price hs.first).marker hm.large

theorem Market.finishes (hm : p.Market k r G) (hb : p.Budget)
    (hs : p.Schedule G M x y e) (all : Bool) :
    p.Terminal ((if all then x+y else x)*M) (p.finalHalf k r G all) := by
  have hp : EndPrice k (if all then x+y else x)
      (half k r G 0 (if all then p.j else p.w)) := by
    cases all
    · exact hm.half_price hs.first
    exact hm.half_price (hs.first.join hs.second hb.wpos.le hb.wj)
  refine hp.terminal hm.large (mul_nonneg ?_ hs.fp) (by rw [mul_assoc,hs.entry,mul_one])
  cases all
  · exact hs.fx
  exact add_nonneg hs.fx hs.fy

theorem Market.unmarked (hm : p.Market k r G) (hb : p.Budget)
    (hs : p.Schedule G M x y e) : p.Terminal (e*M) (p.finalFree k r G) :=
  (hm.ending_price hb hs.free).terminal hm.large (mul_nonneg hs.ff hs.fp)
    (by rw [mul_assoc,hs.entry,mul_one])

end Row

end StandardMapModerateThreshold.Flow
