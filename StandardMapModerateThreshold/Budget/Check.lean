module

public import StandardMapModerateThreshold.Ledger.Iteration

/-!
# Ordinary density and a common primitive for capped powers
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Budget

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z t a L B w q d u : ℝ} {S : Set ℝ} {f h : ℝ → ℝ}
variable {m H δ : ℝ}

theorem angled (hk : 1550 ≤ K k) : Density k (unit k) 0.000418 259 := by
  apply density_test (c := 0.169) (t := 0.9855) (by linarith only [hk])
    (unit_pos hk) (by norm_num) (by norm_num)
  · linarith only [(unit_compare hk).1,unit_large hk]
  · norm_num
  linarith only [(unit_compare hk).1,unit_large hk]

theorem broad (hk : 1550 ≤ K k) : Density k (unit k) 0.00049 826 := by
  apply density_test (c := 0.535) (t := 0.844) (by linarith only [hk])
    (unit_pos hk) (by norm_num) (by norm_num)
  · linarith only [(unit_compare hk).1,unit_large hk]
  · norm_num
  linarith only [(unit_compare hk).1,unit_large hk]

def roof (L : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (max L x)

theorem roof_pay (hm : 0 ≤ m) (hH : 0 ≤ H) (ht : 0 ≤ t) (hl : 0 < L) :
    Pay (roof L (boost m H t)) :=
  ⟨(boost_meas _ _ _).comp (measurable_const.max measurable_id),
    fun _ => hm.trans (boost_min hm ht _ _),boost m H t L,hm.trans (boost_min hm ht _ _),
    fun _ => boost_anti hm hH ht hl (le_max_left _ _)⟩

theorem roof_integral (hm : 0 ≤ m) (ht : t ∈ Ico (0:ℝ) 1) (hl : 0 < L)
    (ha : L ≤ a) (hh : a ≤ H) :
    (∫ u in Ioc 0 a, roof L (boost m H t) u - boost m H t a) =
      (a * boost m H t a - L * boost m H t L) * t / (1-t) := by
  let W := boost m H t
  have hi : IntegrableOn (roof L W) (Ioc 0 a) := (roof_pay hm (hl.le.trans (ha.trans hh)) ht.1 hl).int_on
    measure_Ioc_lt_top.ne
  have h₁ : EqOn (roof L W) (fun _ => W L) (Ioc 0 L) := by
    intro u hu; rw [roof,max_eq_left hu.2]
  have h₂ : EqOn (roof L W) W (Ioc L a) := by intro u hu; rw [roof,max_eq_right hu.1.le]
  have he : (∫ u in Ioc 0 a, roof L W u) =
      L * W L + (a * W a-L*W L)/(1-t) := by
    rw [← Ioc_union_Ioc_eq_Ioc hl.le ha,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc (hi.mono_set (Ioc_subset_Ioc le_rfl ha))
      (hi.mono_set (Ioc_subset_Ioc hl.le le_rfl)),
      setIntegral_congr_fun measurableSet_Ioc h₁,setIntegral_congr_fun measurableSet_Ioc h₂,
      setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hl.le,smul_eq_mul]
    exact congrArg (_ + ·) (boost_integral hl.le ha hh ht.2 m)
  rw [integral_sub hi (integrableOn_const measure_Ioc_lt_top.ne),he,
    setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left (hl.le.trans ha),smul_eq_mul]
  have hp := (sub_pos.mpr ht.2).ne'
  unfold W
  generalize boost m H t a = y
  generalize boost m H t L = z
  field_simp
  ring

def uplift (q : ℝ) (f : ℝ → ℝ) (x : ℝ) := max 0 (f x-q)

theorem uplift_pay (h : Pay f) (hq : 0 ≤ q) : Pay (uplift q f) := by
  obtain ⟨B,hB,hb⟩ := h.bd
  exact ⟨measurable_const.max (h.meas.sub measurable_const),
    fun _ => le_max_left _ _,B,hB,fun x => max_le hB ((sub_le_self _ hq).trans (hb x))⟩

def height (k L : ℝ) (W : ℝ → ℝ) (x : ℝ) := roof L W (level k x)

theorem high_pay (hm : 0 ≤ m) (hH : 0 ≤ H) (ht : 0 ≤ t) (hl : 0 < L) (k : ℝ) :
    Pay (height k L (boost m H t)) :=
  (roof_pay hm hH ht hl).comp (level_cont k).measurable

theorem cap_charge (hm : 0 ≤ m) (ht : t ∈ Ico (0:ℝ) 1) (hl : 0 < L)
    (ha : L ≤ a) (hh : a ≤ H) (hk : 1550 ≤ K k) (hd : Density k (unit k) d a)
    (hs : Window S) (hc : Cost k S δ) (hq : boost m H t a ≤ q) :
    (∫ x in S, uplift q (height k L (boost m H t)) x) ≤
      d * ((a * boost m H t a - L * boost m H t L) * t / (1-t)) * span S δ := by
  have hp := hl.le.trans (ha.trans hh)
  have hu := (hm.trans (boost_min hm ht.1 H a)).trans hq
  have hi := (uplift_pay (high_pay hm hp ht.1 hl k) hu).int_on hs.vol
  rw [← roof_integral hm ht hl ha hh]
  apply hd.on_range hk hs hc le_rfl le_rfl hi
    (Integrable.sub ((roof_pay hm hp ht.1 hl).int_on measure_Ioc_lt_top.ne)
      (integrableOn_const measure_Ioc_lt_top.ne))
  · exact fun u hu => sub_nonneg.mpr (boost_anti hm hp ht.1
      (hl.trans_le (le_max_left _ _)) (max_le ha hu.2))
  · intro x _ hx
    exact max_le (sub_nonneg.mpr (boost_anti hm hp ht.1
      (hl.trans_le (le_max_left _ _)) (max_le ha hx.2))) (sub_le_sub_left hq _)
  intro x _ he hz
  have hy := (lt_of_not_ge fun hv => hz ⟨he,hv⟩).le
  exact max_le le_rfl (sub_nonpos.mpr
    ((boost_anti hm hp ht.1 (hl.trans_le ha) (hy.trans (le_max_right _ _))).trans hq))

theorem clip_price (hm : 0 ≤ m) (ht : t ∈ Ico (0:ℝ) 1) (hl : 0 < L)
    (ha : L ≤ H) (hk : 1550 ≤ K k) (hd : Density k (unit k) d H)
    (hs : Window S) (htop : d*((H*m-L*boost m H t L)*t/(1-t)) ≤ q-m)
    (hw : (q-m)*0.502 ≤ w) :
    (∫ x in S, height k L (boost m H t) x) ≤ volume.real S*q+w := by
  have he := boost_high (hl.trans_le ha) le_rfl m t
  have hh := cap_charge hm ht hl ha le_rfl hk hd hs (cost hk hs le_rfl) he.le
  have hi := (high_pay hm (hl.le.trans ha) ht.1 hl k).int_on hs.vol
  have hu := uplift_pay (high_pay hm (hl.le.trans ha) ht.1 hl k) hm
  have hr := setIntegral_mono_on (Integrable.sub hi (integrableOn_const hs.vol))
    (hu.int_on hs.vol) hs.op.measurableSet (fun x _ => le_max_right _ _)
  rw [he] at hh
  simp only [Pi.sub_apply] at hr
  rw [integral_sub hi (integrableOn_const hs.vol),setIntegral_const,smul_eq_mul] at hr
  have hd' := hr.trans (hh.trans (mul_le_mul_of_nonneg_right htop (span_nn S (by norm_num))))
  unfold span at hd'
  linarith only [hd',hw]

end StandardMapModerateThreshold.Budget

/-!
## A signed half-period estimate for a pair of translated weights
-/

namespace StandardMapModerateThreshold.Budget

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z t a b r L B q d u v : ℝ} {S : Set ℝ} {f h : ℝ → ℝ}

open intervalIntegral

private theorem blocks (hf : Pay f) (hp : Function.Periodic f t) (ht : 0 < t)
    (hu : (∫ x in (0:ℝ)..t, f x) ≤ t*q) (hb : a ≤ b)
    (he : ∀ x y, x ≤ y → y ≤ x+t → (∫ u in x..y, f u) ≤ (y-x)*q+r) :
    (∫ x in a..b, f x) ≤ (b-a)*q+r := by
  have hh (n : ℕ) : (∫ x in a..a+n*t, f x) ≤ n*t*q := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,← integral_add_adjacent_intervals
        (hf.interval _ _) (hf.interval _ _),hp.intervalIntegral_add_eq (a+n*t) 0,
        zero_add,add_mul]
      exact add_le_add ih hu
  let n := ⌊(b-a)/t⌋₊
  have h₁ : n*t ≤ b-a := (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hb) ht.le))
  have h₂ : b-a < (n+1:ℝ)*t := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  rw [← integral_add_adjacent_intervals (hf.interval a (a+n*t)) (hf.interval _ b)]
  refine (add_le_add (hh n) (he _ _ (by linarith only [h₁]) (by linarith only [h₂]))).trans ?_
  exact le_of_eq (by ring)

def twin (f : ℝ → ℝ) (x : ℝ) := f x + f (x+0.5)

theorem twin_pay (h : Pay f) : Pay (twin f) :=
  h.add (h.comp (measurable_id.add_const (0.5:ℝ)))

theorem twin_period (hp : Function.Periodic f 1) : Function.Periodic (twin f) 0.5 := by
  intro x
  rw [twin,twin,add_assoc x,show (0.5:ℝ)+0.5 = 1 by norm_num,hp x,add_comm]

theorem twin_int (h : Pay f) :
    (∫ x in (0:ℝ)..0.5, twin f x) = (∫ x in Ioo 0 1, f x) := by
  have hh : Pay (fun x => f (x+0.5)) := h.comp (measurable_id.add_const (0.5:ℝ))
  unfold twin
  rw [integral_add (h.interval _ _) (hh.interval _ _),integral_comp_add_right,
    zero_add,show (0.5:ℝ)+0.5 = 1 by norm_num,integral_add_adjacent_intervals
    (h.interval _ _) (h.interval _ _),oo_eq zero_le_one]

theorem periodic (hf : Pay f) (hp : Function.Periodic f 1)
    (hq : 0 ≤ q) (hu : (∫ x in Ioo 0 1, f x) ≤ q)
    (hh : (∫ x in Ioo 0 1, uplift q f x) ≤ r)
    (hd : 0 ≤ d) (he : ∀ x, f x ≤ f (x+0.5)+d)
    (ws : Window S) :
    (∫ x in S, f x) ≤ volume.real S*q + (r+d)/2 := by
  have hj := uplift_pay hf hq
  have hper : Function.Periodic (uplift q f) 1 := by
    intro x; simp only [uplift,hp x]
  have ht := twin_pay hf
  have hv := twin_pay hj
  have h (a b : ℝ) (hab : a ≤ b) :
      (∫ x in a..b, twin f x) ≤ (b-a)*(2*q)+r := by
    refine blocks ht (twin_period hp) (by norm_num) ?_ hab ?_
    · rw [twin_int hf]; linarith only [hu]
    intro c e hc hd
    have hv' : (∫ x in c..e, twin (uplift q f) x) ≤ r := by
      refine (integral_mono_interval le_rfl hc hd
        (Eventually.of_forall hv.nn) (hv.interval _ _)).trans ?_
      rw [(twin_period hper).intervalIntegral_add_eq c 0,zero_add,twin_int hj]
      exact hh
    have ha : (∫ x in c..e, twin f x - 2*q) ≤ r := by
      refine le_trans (integral_mono_on hc ((ht.interval _ _).sub intervalIntegrable_const)
        (hv.interval _ _) ?_) hv'
      intro x _
      unfold twin uplift
      linarith only [le_max_right (0:ℝ) (f x-q),le_max_right 0 (f (x+0.5)-q)]
    rw [integral_sub (ht.interval _ _) intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul] at ha
    exact sub_le_iff_le_add'.mp ha
  obtain ⟨a,b,hab,rfl⟩ := ws.as_interval
  rw [volume_real_Ioo,max_eq_left (sub_nonneg.mpr hab),oo_eq hab]
  rw [oo_eq zero_le_one] at hu
  apply blocks hf hp (by norm_num) (by rwa [one_mul]) hab
  intro x y hx hy
  have hz := integral_mono_on hx ((hf.interval x y).add (hf.interval x y))
    ((ht.interval x y).add (intervalIntegrable_const (c := d)))
    (fun z _ => show f z + f z ≤ twin f z + d by unfold twin; linarith only [he z])
  rw [integral_add (hf.interval _ _) (hf.interval _ _),
    integral_add (ht.interval _ _) intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul] at hz
  linarith only [hz,h x y hx,mul_le_mul_of_nonneg_right (by linarith only [hy] :
    y-x ≤ 1) hd]

variable {m H : ℝ}

theorem scale_bound (hk : 1550 ≤ K k) (x : ℝ) : level k x ≤ 1554 := by
  apply (div_le_iff₀ (unit_pos hk)).mpr
  rw [unit,show 1554 * (M k / 1554) = M k by ring,M_eq]
  have hi : |K k * cos (2*π*x)| ≤ K k := by
    rw [abs_mul,abs_of_pos (by linarith only [hk] : 0 < K k)]
    exact mul_le_of_le_one_right (by linarith only [hk]) (abs_cos_le_one _)
  change |2+K k * cos (2*π*x)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hi).1,(abs_le.mp hi).2]

theorem gain (hm : 0 ≤ m) (hu : 0 < u) (hv : 0 < v) (h₁ : u ≤ H) (h₂ : v ≤ H) (t : ℝ) :
    boost m H t u * ((log u-log v)*t+1) ≤ boost m H t v := by
  have he := hu.trans_le h₁
  rw [boost_low hu h₁,boost_low hv h₂,rpow_def_of_pos (div_pos he hu),
    rpow_def_of_pos (div_pos he hv),log_div he.ne' hu.ne',log_div he.ne' hv.ne',mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hm
  refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans ?_
  rw [← exp_add,show (log H-log u)*t+(log u-log v)*t=(log H-log v)*t by ring]

theorem half_drift (hk : 1550 ≤ K k) (x : ℝ) :
    level k (x+0.5) ≤ level k x + 4 := by
  have he : V k (x+0.5) = 4-V k x := by
    unfold V potential
    rw [show 2*π*(x+0.5) = 2*π*x+π by ring,cos_add_pi]
    ring
  have hh : A k (x+0.5) ≤ A k x + 4 := by
    rw [A,he,A,add_comm]
    simpa using abs_sub (4:ℝ) (V k x)
  apply (div_le_iff₀ (unit_pos hk)).mpr
  rw [level,rad,add_mul,div_mul_cancel₀ _ (unit_pos hk).ne']
  linarith only [hh,unit_large hk]

theorem height_drift (hk : 1550 ≤ K k) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hl : 0 < L) (hu : L ≤ 1554) (hb : boost m 1554 t L ≤ B) (x : ℝ) :
    height k L (boost m 1554 t) x ≤ height k L (boost m 1554 t) (x+0.5)+B*(4/L*t) := by
  let u := max L (level k x)
  let v := max L (level k (x+0.5))
  have hu' : L ≤ u := le_max_left _ _
  have hv' : L ≤ v := le_max_left _ _
  have hu₁ := hl.trans_le hu'
  have hv₁ := hl.trans_le hv'
  have he := gain hm hu₁ hv₁ (max_le hu (scale_bound hk x))
    (max_le hu (scale_bound hk (x+0.5))) t
  have hd : v ≤ u+4 := max_le (by linarith only [hu']) (by
    exact (half_drift hk x).trans (add_le_add_left (le_max_right _ _) _))
  have hs : log v-log u ≤ 4/L := by
    rw [← log_div hv₁.ne' hu₁.ne']
    refine (log_le_sub_one_of_pos (div_pos hv₁ hu₁)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hu₁,add_mul,one_mul]
    linarith only [hd,(div_le_iff₀ hl).mp (le_rfl : (4:ℝ)/L ≤ 4/L),
      mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 4/L)]
  have hc := (boost_anti hm (by norm_num) ht hl hu').trans hb
  have hp := hm.trans (boost_min hm ht 1554 u)
  have hj := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs ht) hp
  have hr := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4/L*t)
  change boost m 1554 t u ≤ boost m 1554 t v + _
  linarith only [he,hj,hr]

end StandardMapModerateThreshold.Budget

/-!
## A secant bound with the cap included in the primitive
-/

namespace StandardMapModerateThreshold.Budget

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x t a L B w q C u : ℝ} {S : Set ℝ} {f h : ℝ → ℝ}
variable {m : ℝ}

def rem (m t L C : ℝ) (u : ℝ) :=
  roof L (boost m 1554 t) u - boost m 1554 t 777 - C*(log 777 - log (max L u))

theorem log_primitive (hl : 0 < L) (ha : L ≤ a) :
    IntegrableOn (fun u => log a - log (max L u)) (Ioc 0 a) ∧
    (∫ u in Ioc 0 a, log a - log (max L u)) = a-L := by
  let f (u : ℝ) := log a - log (max L u)
  have h₁ : EqOn f (fun _ => log a - log L) (Ioc 0 L) := by
    intro u hu; unfold f; rw [max_eq_left hu.2]
  have h₂ : EqOn f (fun u => log a - log u) (Ioc L a) := by
    intro u hu; unfold f; rw [max_eq_right hu.1.le]
  have i₁ : IntegrableOn f (Ioc 0 L) :=
    (integrableOn_const measure_Ioc_lt_top.ne).congr_fun h₁.symm measurableSet_Ioc
  have hi : IntegrableOn log (Ioc L a) := intervalIntegral.intervalIntegrable_log'.1
  have i₂ : IntegrableOn f (Ioc L a) :=
    IntegrableOn.congr_fun (Integrable.sub (integrableOn_const measure_Ioc_lt_top.ne) hi)
      h₂.symm measurableSet_Ioc
  rw [← Ioc_union_Ioc_eq_Ioc hl.le ha]
  refine ⟨i₁.union i₂,?_⟩
  change (∫ u in Ioc 0 L ∪ Ioc L a, f u) = _
  rw [setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc i₁ i₂,
    setIntegral_congr_fun measurableSet_Ioc h₁,setIntegral_congr_fun measurableSet_Ioc h₂,
    integral_sub (integrableOn_const measure_Ioc_lt_top.ne) hi,
    setIntegral_const,setIntegral_const,volume_real_Ioc,volume_real_Ioc,
    sub_zero,max_eq_left hl.le,max_eq_left (sub_nonneg.mpr ha),smul_eq_mul,smul_eq_mul,
    ← intervalIntegral.integral_of_le ha (f := log),integral_log]
  ring

theorem rem_primitive (hm : 0 ≤ m) (ht : t ∈ Ico (0:ℝ) 1) (hl : 0 < L)
    (ha : L ≤ 777) (C : ℝ) :
    IntegrableOn (rem m t L C) (Ioc 0 777) ∧
    (∫ u in Ioc 0 777, rem m t L C u) =
      (777*boost m 1554 t 777-L*boost m 1554 t L)*t/(1-t)-C*(777-L) := by
  obtain ⟨hi,he⟩ := log_primitive hl ha
  have hj : IntegrableOn (fun u => roof L (boost m 1554 t) u - boost m 1554 t 777) (Ioc 0 777) :=
    Integrable.sub ((roof_pay hm (by norm_num) ht.1 hl).int_on measure_Ioc_lt_top.ne)
      (integrableOn_const measure_Ioc_lt_top.ne)
  refine ⟨Integrable.sub hj (Integrable.const_mul hi _),?_⟩
  unfold rem
  rw [integral_sub hj (Integrable.const_mul hi _),integral_const_mul,he,
    roof_integral hm ht hl ha (by norm_num)]

theorem rem_nn (hm : 0 ≤ m) (hl : 0 < L) (ha : L ≤ 777) (hu : u ∈ Ioc 0 777)
    (hc : C ≤ boost m 1554 t 777 * t) : 0 ≤ rem m t L C u := by
  have hh := max_le ha hu.2
  have hp := hl.trans_le (le_max_left L u)
  have he := gain hm (by norm_num : (0:ℝ) < 777) hp (by norm_num : (777:ℝ) ≤ 1554)
    (hh.trans (by norm_num)) t
  have hv := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (log_le_log hp hh))
  unfold rem roof
  linarith only [he,hv]

theorem line (hm : 0 ≤ m) (ht : 0 < t) (hc : boost m 1554 t 777 ≤ m+C*log 2)
    (hu : 777 ≤ u) (hv : u ≤ 1554) :
    boost m 1554 t u ≤ m+C*log (1554/u) := by
  have h₁ : 0 < u := by linarith only [hu]
  rw [boost_low h₁ hv,rpow_def_of_pos (by positivity : (0:ℝ) < 1554/u)]
  rw [boost_low (by norm_num) (by norm_num),show (1554:ℝ)/777 = 2 by norm_num,
    rpow_def_of_pos (by norm_num)] at hc
  have hz := log_pos (by norm_num : (1:ℝ) < 2)
  have hl := log_nonneg ((one_le_div h₁).mpr hv)
  rcases hl.eq_or_lt with he|he
  · rw [← he,zero_mul,exp_zero,mul_one,mul_zero,add_zero]
  have hy : log (1554/u) ≤ log 2 := log_le_log (by positivity)
    ((div_le_iff₀ h₁).mpr (by linarith only [hu]))
  have hs := convexOn_exp.secant_mono (mem_univ 0) (mem_univ (log (1554/u)*t))
    (mem_univ (log 2*t)) (mul_pos he ht).ne' (mul_pos hz ht).ne'
    (mul_le_mul_of_nonneg_right hy ht.le)
  rw [exp_zero,sub_zero,sub_zero,div_le_div_iff₀ (mul_pos he ht) (mul_pos hz ht)] at hs
  apply le_of_mul_le_mul_right _ hz
  have hh := le_of_mul_le_mul_right (by simpa only [mul_assoc] using hs :
    ((exp (log (1554/u)*t)-1)*log 2)*t ≤
      ((exp (log 2*t)-1)*log (1554/u))*t) ht
  linarith only [mul_le_mul_of_nonneg_left hh hm,mul_le_mul_of_nonneg_right hc he.le]

theorem deficit_level (hk : 1550 ≤ K k) (hx : 0 < level k x) :
    deficit k x = log (1554 / level k x) := by
  have hr := unit_pos hk
  have ha : 0 < A k x := by simpa using (lt_div_iff₀ hr).mp hx
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  unfold deficit
  rw [← log_div hm.ne' ha.ne',level,rad,unit]
  congr 1
  field_simp

theorem rem_sub (L : ℝ)
    (hC : 0 ≤ C) (hc : boost m 1554 t 777 ≤ m+C*log 2) (hu : u ∈ Ioc 0 777) :
    roof L (boost m 1554 t) u - (m + C*log (1554/u)) ≤ rem m t L C u := by
  have he := log_le_log hu.1 (le_max_right L u)
  have he' : log 2 = log 1554 - log 777 := by
    rw [← log_div (by norm_num) (by norm_num)]; norm_num
  rw [he'] at hc
  rw [log_div (by norm_num) hu.1.ne',rem]
  linarith only [hc,mul_le_mul_of_nonneg_left he hC]

theorem avg (hm : 0 ≤ m) (ht : t ∈ Ioo (0:ℝ) 1) (hl : 0 < L)
    (ha : L ≤ 777) (hk : 1550 ≤ K k) (hC : 0 ≤ C)
    (hc : boost m 1554 t 777 ≤ m+C*log 2) (hc' : C ≤ boost m 1554 t 777*t)
    (he : m+C*0.6958+0.00049*((777*boost m 1554 t 777-L*boost m 1554 t L)*t/(1-t)
       -C*(777-L)) ≤ q) :
    (∫ x in Ioo 0 1, height k L (boost m 1554 t) x) ≤ q := by
  let S := Ioo (0:ℝ) 1
  have hs : Window S := window_Ioo _ _
  have hj := (high_pay (H := 1554) hm (by norm_num) ht.1.le hl k).int_on hs.vol
  obtain ⟨hi,hv⟩ := deficit_le (c := 0.6958) hk (by
    rw [div_le_iff₀ (by linarith only [hk] : 0 < K k),M_eq]
    linarith only [hk])
  have hu : IntegrableOn (fun x => m+C*deficit k x) S :=
    Integrable.add (integrableOn_const hs.vol) (Integrable.const_mul hi _)
  have hf : IntegrableOn (fun x => height k L (boost m 1554 t) x - (m+C*deficit k x)) S :=
    Integrable.sub hj hu
  obtain ⟨hr,heq⟩ := rem_primitive hm ⟨ht.1.le,ht.2⟩ hl ha C
  have hd : Density k (unit k) 0.00049 777 :=
    Row.density_mono (broad hk) (by norm_num)
  have hx (x : ℝ) (_ : x ∈ S) (hy : level k x ∈ Ioc 0 777) :
      height k L (boost m 1554 t) x - (m+C*deficit k x) ≤ rem m t L C (level k x) := by
    rw [deficit_level hk hy.1]
    exact rem_sub L hC hc hy
  have hz (x : ℝ) (_ : x ∈ S) (hy : 0 < level k x) (hb : level k x ∉ Ioc 0 777) :
      height k L (boost m 1554 t) x - (m+C*deficit k x) ≤ 0 := by
    have hz := (lt_of_not_ge fun h => hb ⟨hy,h⟩).le
    rw [deficit_level hk hy,height,roof,max_eq_right (ha.trans hz)]
    exact sub_nonpos.mpr (line hm ht.1 hc hz (scale_bound hk x))
  have hq := hd.on_range hk hs (cost_period hk) le_rfl le_rfl hf hr
    (fun _ hu => rem_nn hm hl ha hu hc') hx hz
  unfold S at hq
  rw [integral_sub hj hu,integral_add (integrableOn_const hs.vol) (Integrable.const_mul hi _),
    integral_const_mul,setIntegral_const,smul_eq_mul,volume_real_Ioo,
    sub_zero,max_eq_left zero_le_one,one_mul,heq,span_period,mul_one] at hq
  linarith only [he,hq,mul_le_mul_of_nonneg_left hv hC]

theorem long_price (hm : 0 ≤ m) (ht : t ∈ Ioo (0:ℝ) 1) (hl : 0 < L)
    (ha : L ≤ 777) (hk : 1550 ≤ K k) (hC : 0 ≤ C)
    (hc : boost m 1554 t 777 ≤ m+C*log 2) (hc' : C ≤ boost m 1554 t 777*t)
    (he : m+C*0.6958+0.00049*((777*boost m 1554 t 777-L*boost m 1554 t L)*t/(1-t)
       -C*(777-L)) ≤ q) (hq : boost m 1554 t 777 ≤ q) (hB : boost m 1554 t L ≤ B)
    (hw : (0.00049*((777*boost m 1554 t 777-L*boost m 1554 t L)*t/(1-t))+
       B*(4/L*t))/2 ≤ w) (ws : Window S) :
    (∫ x in S, height k L (boost m 1554 t) x) ≤ volume.real S*q+w := by
  have hp : Function.Periodic (height k L (boost m 1554 t)) 1 := by
    intro x
    simpa [height,level] using congrArg (roof L (boost m 1554 t)) (rad_period k (unit k) x 1)
  have hd : Density k (unit k) 0.00049 777 := Row.density_mono (broad hk) (by norm_num)
  have hi := cap_charge hm ⟨ht.1.le,ht.2⟩ hl ha (by norm_num : (777:ℝ) ≤ 1554) hk hd
    (window_Ioo _ _) (cost_period hk) hq
  rw [span_period,mul_one] at hi
  have hq' := (hm.trans (boost_min hm ht.1.le _ _)).trans hq
  have hB' := (hm.trans (boost_min hm ht.1.le _ _)).trans hB
  have hu := avg hm ht hl ha hk hC hc hc' he
  have hh := height_drift hk hm ht.1.le hl (ha.trans (by norm_num)) hB
  exact (periodic (high_pay hm (by norm_num) ht.1.le hl k) hp hq' hu hi
    (by have := ht.1; positivity) hh ws).trans (add_le_add_right hw _)

end StandardMapModerateThreshold.Budget

/-!
## Integer power boxes and a single verification rule for both tilts
-/

namespace StandardMapModerateThreshold.Budget

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y t a b B w q d u : ℝ} {S : Set ℝ} {f h : ℝ → ℝ}

open Ledger
variable {p : Policy} {m H : ℝ}

theorem box (M A B X Y N D : ℕ) {l h : ℝ} (hB : 0 < B) (hD : 0 < D)
    (hu : 0 < u) (hv : u ≤ H) (ht : t * (D:ℝ) = N)
    (hm : m = (M:ℝ)/10^6) (ha : H/u = (A:ℝ)/B)
    (hx : l = (X:ℝ)/10^6) (hy : h = (Y:ℝ)/10^6)
    (hl : X^D * B^N ≤ M^D * A^N) (hr : M^D * A^N ≤ Y^D * B^N) :
    boost m H t u ∈ Icc l h := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  have hp : 0 ≤ (A:ℝ)/B := by positivity
  have hl' : (X:ℝ)^D * B^N ≤ (M:ℝ)^D * (A:ℝ)^N := by exact_mod_cast hl
  have hr' : (M:ℝ)^D * (A:ℝ)^N ≤ (Y:ℝ)^D * B^N := by exact_mod_cast hr
  have he : (((A:ℝ)/B)^t)^D = (A:ℝ)^N/B^N := by
    rw [← rpow_mul_natCast hp,← div_pow,ht,rpow_natCast]
  rw [boost_low hu hv,hm,ha,hx,hy,mem_Icc]
  constructor
  · apply le_of_pow_le_pow_left₀ hD.ne' (by positivity)
    rw [mul_pow,he,div_pow,div_pow,div_mul_div_comm]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by rw [← mul_assoc,mul_right_comm]; exact mul_le_mul_of_nonneg_right hl' (by positivity))
  apply le_of_pow_le_pow_left₀ hD.ne' (by positivity)
  rw [mul_pow,he,div_pow,div_pow,div_mul_div_comm]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    (by rw [← mul_assoc _ _ ((B:ℝ)^N),mul_right_comm ((Y:ℝ)^D)]
        exact mul_le_mul_of_nonneg_right hr' (by positivity))

theorem rebate (hx : 0 ≤ x) (hm : 0 ≤ m)
    (hc : 1 ≤ m*(1+x+x^2/2+x^3/6)) : exp (-x) ≤ m := by
  rw [exp_neg,inv_le_iff_one_le_mul₀' (exp_pos _),mul_comm]
  have he : 1+x+x^2/2+x^3/6 ≤ exp x := by
    simpa [Finset.sum_range_succ,Nat.factorial] using sum_le_exp_of_nonneg hx 4
  exact hc.trans (mul_le_mul_of_nonneg_left he hm)

/-- Three evaluations suffice to bound the density ratio, since the
first modulus controls both its numerator and its denominator. -/
theorem weakThree (hm : 0 ≤ m) (hH : 0 ≤ H) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (h₁ : boost m H t 0.05 ≤ a) (h₂ : boost m H t 0.18 ≤ b)
    (h₃ : boost m H t 0.35 ≤ d) (h₄ : 26.7*a ≤ d*31.82)
    (h₅ : 26.7*b ≤ d*29.1) :
    WeakCap (Ioc 0.05 5.65) (boost m H t) d := by
  refine ⟨hd,fun x hx => ?_⟩
  have he (u : ℝ) (hu : 0 < u) (hv : u ≤ x) := boost_anti hm hH ht hu hv
  unfold jointFloor
  have hl := mul_le_mul_of_nonneg_left (le_max_right (26.7:ℝ) (34.7-16*x)) hd
  rcases le_total x 0.18 with h|h
  · linarith only [he 0.05 (by norm_num) hx.1.le,h₁,h₄,hl,mul_le_mul_of_nonneg_left h hd]
  rcases le_total x 0.35 with h'|h'
  · linarith only [he 0.18 (by norm_num) h,h₂,h₅,hl,mul_le_mul_of_nonneg_left h' hd]
  linarith only [he 0.35 (by norm_num) h',h₃,
    mul_le_mul_of_nonneg_left (le_max_left (26.7:ℝ) (34.7-16*x)) hd]

theorem rule (hp : p.Valid) (ht : t ∈ Ico (0:ℝ) 1) (hL : p.l ≤ H) (hk : 1550 ≤ K k)
    (hu : K k ≤ 10000) (hw : boost p.f H t p.w ∈ Icc a p.A)
    (hj : boost p.f H t p.j ∈ Icc b p.V) (hl : boost p.f H t p.l ∈ Icc p.m p.B)
    (hc : boost p.f H t p.c ∈ Icc x y)
    (hd : WeakCap p.Wd (boost p.f H t) p.weakA)
    (h₁ : p.lo*(p.c-0.21) ≤ x) (h₂ : y ≤ p.hi*(p.c-0.21))
    (iw : p.j*p.V-p.w*a ≤ p.IW*(1-t)) (id : p.l*p.B-p.j*b ≤ p.ID*(1-t))
    (ic : p.c*y-p.j*b ≤ p.IC*(1-t))
    (avg : ∀ S, Window S →
      (∫ x in S, height k p.l (boost p.f H t) x) ≤ volume.real S*p.q+p.ω) :
    p.Rule k (boost p.f H t) := by
  have hH : 0 ≤ H := le_trans (by norm_num) (hp.l₁.trans hL)
  have h₀ : 0 < p.w := lt_of_lt_of_le (by norm_num) hp.w₁
  have hⱼ := h₀.trans_le hp.w₂
  refine ⟨hp,hk,hu,boost_ticket hp.pos hH ht.1 ordConnected_Ioi (fun _ h => le_of_lt h)
    (hⱼ.trans_le hp.jl) hl.2,boost_ticket hp.pos hH ht.1 ordConnected_Ioi (fun _ h => le_of_lt h)
    hⱼ hj.2,boost_ticket hp.pos hH ht.1 ordConnected_Ioc (fun _ h => h.1.le) h₀ hw.2,
    boost_min hp.pos ht.1 H,hl.2,hl.1,?_,h₁.trans hc.1,hc.2.trans h₂,?_,?_,?_,avg,hd⟩
  · exact fun _ he => hl.1.trans (boost_anti hp.pos hH ht.1 (h₀.trans he.1) he.2)
  · exact boost_area h₀.le hp.w₂ (hp.jl.trans hL) ht.2 hj.2 hw.1 iw
  · exact boost_area hⱼ.le hp.jl hL ht.2 hl.2 hj.1 id
  exact boost_area hⱼ.le hp.jc.le (hp.cl.trans hL) ht.2 hc.2 hj.1 ic

end StandardMapModerateThreshold.Budget
