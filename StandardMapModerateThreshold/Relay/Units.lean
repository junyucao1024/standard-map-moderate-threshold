module

public import StandardMapModerateThreshold.Lens.Extent
public import StandardMapModerateThreshold.Zoom.Scan
public import StandardMapModerateThreshold.Cover.Arranged

/-!
# Moduli and widths for a variable stopping date
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Relay

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z t u a b D : ℝ} {j n m : ℕ} {hk : 1550 ≤ K k}
variable {S : Set ℝ}

def unit (k : ℝ) := M k/1554
theorem unit_one (hk : 1550 ≤ K k) : 1 ≤ unit k := by
  rw [unit,M_eq]; linarith only [hk]

theorem unit_pos (hk : 1550 ≤ K k) : 0 < unit k := zero_lt_one.trans_le (unit_one hk)

def val (k : ℝ) (p : Point) := rad k (unit k) p.1
def value (k : ℝ) (c : ℕ → ℝ) (j : ℕ) := |c j| / unit k

theorem read (k x y : ℝ) (j : ℕ) :
    val k (Zoom.state k x y j) = value k (Zoom.coeff k x y) j := by
  rw [value,Zoom.coeff_eq]; rfl

theorem fine_density (hk : 1550 ≤ K k) :
    Density k (unit k) 0.000415 210 := by
  apply density_test (c := 0.137) (t := 0.9905) (by linarith only [hk])
    (zero_lt_one.trans_le (unit_one hk)) (by norm_num) (by norm_num)
  · rw [unit,M_eq]; linarith only [hk]
  · norm_num
  rw [unit,M_eq]; linarith only [hk]

theorem wide_density (hk : 1550 ≤ K k) :
    Density k (unit k) 0.000422 300 := by
  apply density_test (c := 0.195) (t := 0.98) (by linarith only [hk])
    (zero_lt_one.trans_le (unit_one hk)) (by norm_num) (by norm_num)
  · rw [unit,M_eq]; linarith only [hk]
  · norm_num
  rw [unit,M_eq]; linarith only [hk]

theorem ticket (a b : ℝ) : Ticket (Ioc a b) a 1 (fun _ => 1) :=
  ⟨inferInstance,fun _ hx => hx.1.le,zero_le_one,measurable_const,
    fun _ _ _ _ _ => le_rfl,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩

variable {q : ℝ}

theorem short_cost (hk : 1550 ≤ K k) (hw : Window S) (hv : volume.real S ≤ 0.247) :
    Cost k S (0.5-volume.real S) := by
  intro f D hd hi hq
  obtain ⟨z,hz⟩ := cut_exists hk
  obtain ⟨u,v,huv,rfl⟩ := hw.as_interval
  obtain ⟨m,n,hm,hn,hl⟩ := hz.count huv
  have hn' : (n:ℝ) ≤ 2 := by
    rw [volume_real_Ioo,max_eq_left (sub_nonneg.mpr huv)] at hv
    have : (n:ℝ) < 3 := by linarith only [hl,hv]
    exact_mod_cast Nat.le_of_lt_succ (show n < 3 by exact_mod_cast this)
  apply (hz.total hk hw hi hq m n (Ioo_subset_Ioo hm hn)).trans
  unfold Flow.span
  linarith only [mul_le_mul_of_nonneg_right hn' hd]

theorem wide_cost (hk : 1550 ≤ K k) (hw : Window S) (hv : volume.real S ≤ 0.461) :
    Cost k S (0.75-volume.real S) := by
  intro f D hd hi hq
  obtain ⟨z,hz⟩ := cut_exists hk
  obtain ⟨u,v,huv,rfl⟩ := hw.as_interval
  obtain ⟨m,n,hm,hn,hl⟩ := hz.count huv
  have hn' : (n:ℝ) ≤ 3 := by
    rw [volume_real_Ioo,max_eq_left (sub_nonneg.mpr huv)] at hv
    have : (n:ℝ) < 4 := by linarith only [hl,hv]
    exact_mod_cast Nat.le_of_lt_succ (show n < 4 by exact_mod_cast this)
  apply (hz.total hk hw hi hq m n (Ioo_subset_Ioo hm hn)).trans
  unfold Flow.span
  linarith only [mul_le_mul_of_nonneg_right hn' hd]

variable {δ : ℝ}

theorem gate_range (hk : 1550 ≤ K k) (hq : 0 ≤ q) (hq' : q ≤ 210)
    {S : Set ℝ} (hw : Window S) (hc : Cost k S δ) :
    (∫ x in S, Flow.gate k (unit k) (Iic q) x) ≤ 0.000415*q * Flow.span S δ := by
  have hl : 1550 ≤ K k := by linarith only [hk]
  have hr := zero_lt_one.trans_le (unit_one hk)
  have ht : Ticket (Ioc 0 q) 0 1 (fun _ => 1) :=
    ⟨inferInstance,fun _ hx => hx.1.le,zero_le_one,measurable_const,
      fun _ _ _ _ _ => le_rfl,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩
  have he := ht.low_mass (fine_density hk) hl le_rfl hq' hw hc
  rw [setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hq,smul_eq_mul,mul_one] at he
  apply le_trans (le_of_eq _) he
  apply setIntegral_congr_ae hw.op.measurableSet
  filter_upwards [rad_pos hl hr] with x hx _
  simp [Flow.gate,baseCost,indicator,hx]

theorem gate_bound (hk : 1550 ≤ K k) (hq : 0 ≤ q) (hq' : q ≤ 210)
    {S : Set ℝ} (hw : Window S) :
    (∫ x in S, Flow.gate k (unit k) (Iic q) x) ≤ 0.000415*q * Flow.span S 0.502 :=
  gate_range hk hq hq' hw (cost hk hw le_rfl)

theorem segment (hk : 1550 ≤ K k) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 210)
    (hw : Window S) (hc : Cost k S δ) :
    (∫ x in S, Flow.gate k (unit k) (Ioc a b) x) ≤
      0.000415*(b-a)*Flow.span S δ := by
  have he := (ticket a b).low_mass (fine_density hk) hk ha hb hw hc
  rw [setIntegral_const,volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul,mul_one] at he
  exact he

end StandardMapModerateThreshold.Relay
