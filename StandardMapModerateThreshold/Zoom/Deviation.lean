module

public import StandardMapModerateThreshold.Zoom.Phase

/-!
# A geometric envelope ending at a record
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Zoom

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Decay
open scoped Topology ENNReal

variable {k x y t : ℝ} {i j n : ℕ} {hk : 10000 ≤ K k}

def tr (hk : 10000 ≤ K k) (x t : ℝ) := orbitTrack hk (slice t x)
def weight (k x t : ℝ) (n : ℕ) := clip (base k) (coeff k x t) n
def speedAt (k x t : ℝ) (i : ℕ) := scale (coeff k x t) i
def envelope (k x t : ℝ) (j i : ℕ) :=
  pw (base k) (0.56 * (acc (weight k x t) i - acc (weight k x t) j))
def wall (k x t : ℝ) (i : ℕ) := max (M k/5) (|coeff k x t i| + 2)

theorem gain (hk : 10000 ≤ K k) (x t : ℝ) (i : ℕ) :
    0.825 ≤ weight k x t i := (reading_rows hk _).lo _

theorem wall_eq (hk : 10000 ≤ K k) (x t : ℝ) (i : ℕ) :
    pw (base k) (weight k x t i) = wall k x t i := by
  rw [weight,(regime hk).pw_clip,exp_base hk]; rfl

theorem wall_pos (k x t : ℝ) (i : ℕ) : 0 < wall k x t i :=
  lt_max_of_lt_right (by positivity)

theorem wall_base (k x t : ℝ) (i : ℕ) : M k ≤ 5*wall k x t i := by
  linarith only [show M k/5 ≤ wall k x t i from le_max_left _ _]

theorem wall_coeff (k x t : ℝ) (i : ℕ) : |coeff k x t i|+1 ≤ wall k x t i :=
  le_max_of_le_right (by linarith only)

theorem speedAt_pos (k x t : ℝ) (i : ℕ) : 0 < speedAt k x t i := scale_pos _ _

theorem tr_speed (hk : 10000 ≤ K k) (x t : ℝ) (i : ℕ) :
    pw (base k) ((tr hk x t).f i) = speedAt k x t i := pw_tau (regime hk) _ _

theorem env_pos (k x t : ℝ) (j i : ℕ) : 0 < envelope k x t j i := pw_pos _ _

@[simp] theorem env_last (k x t : ℝ) (j : ℕ) : envelope k x t j j = 1 := by
  rw [envelope,sub_self,mul_zero,pw_zero]

theorem env_small (hk : 10000 ≤ K k) (x t : ℝ) (hi : i < j) :
    envelope k x t j i ≤ 0.0142 := by
  have hh := (reading_rows hk (slice t x)).toWeights.gap hi.le
  have ht : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from hi)
  change acc (weight k x t) i + _ ≤ acc (weight k x t) j at hh
  have hu := (regime hk).pow_cert (x := -0.462) (y := 0.0142) 231 500 71 5000
    (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)
  exact ((regime hk).mono (by linarith only [hh,ht] :
    0.56 * (acc (weight k x t) i - acc (weight k x t) j) ≤ -0.462)).trans hu

theorem env_decay (hk : 10000 ≤ K k) (x t : ℝ) (j i : ℕ) :
    wall k x t i*(envelope k x t j i)^2 ≤ 0.404*(envelope k x t j (i+1))^2 := by
  rw [← wall_eq hk,envelope,envelope,pw_sq,pw_sq,acc_succ,← pw_add]
  have hu := (regime hk).pow_cert (x := -0.099) (y := 0.404) 99 1000 101 250
    (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (pw_pos _ _).le)
  rw [← pw_add]
  exact (regime hk).mono (by linarith only [gain hk x t i])

theorem record_bound (h : (tr hk x t).Record 0.56 j) (hi : i ≤ j) :
    speedAt k x t i ≤ speedAt k x t j * envelope k x t j i := by
  rw [← tr_speed hk,← tr_speed hk,envelope,← pw_add]
  have ht := h i hi
  unfold Track.discount at ht
  change (tr hk x t).f i - 0.56*acc (weight k x t) i ≤
    (tr hk x t).f j - 0.56*acc (weight k x t) j at ht
  exact (regime hk).mono (by linarith only [ht])

end StandardMapModerateThreshold.Zoom

/-!
## A shared inequality for the position and tangent errors
-/

namespace StandardMapModerateThreshold.Zoom

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Decay
open scoped Topology ENNReal

variable {k x y t : ℝ} {i j : ℕ} {hk : 10000 ≤ K k}

private theorem improved {A B D y v β : ℝ} (hb : 0 ≤ B) (ha : 0 ≤ A)
    (hv : |v| ≤ A*B) (hy : |y-v| ≤ β*(A*D)*B^2)
    (hh : β*D*B ≤ 0.014) : |y| ≤ 1.014*A*B := by
  have hh' := abs_sub_abs_le_abs_sub y v
  linarith only [hh',hy,hv,mul_le_mul_of_nonneg_left hh (mul_nonneg ha hb)]

/-- The same scalar inequality propagates both remainders, including
the lagged coordinate of each pair. -/
private theorem update {A B C D β γ W M X Y Z T v w : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hw : |w|+1 ≤ W) (hM : M ≤ 5*W) (hm : 0 ≤ M)
    (hc : W*B^2 ≤ 0.404*C^2)
    (hcost : 0.404 * (β+5*γ*1.014^2) ≤ β)
    (hx : |X| ≤ β*(A*D)*B^2) (hy : |Y| ≤ β*(A*D)*B^2)
    (hz : |Z| ≤ 1.014*A*B) (ht : |T| ≤ 1.014*D*B)
    (hv : |v| ≤ γ*M*|T| *|Z|) :
    |w*X-Y+v| ≤ β*(A*D)*C^2 ∧ |X| ≤ β*(A*D)*C^2 := by
  let E := β*(A*D)*B^2
  have he : 0 ≤ E := by unfold E; positivity
  have hl : |w*X-Y| ≤ W*E := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_right hw he)
    rw [add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) hy
  have h' : |v| ≤ γ*(5*W)*(1.014*D*B)*(1.014*A*B) := by
    apply hv.trans
    have : 0 ≤ 5*W := hm.trans hM
    gcongr
  have hc' : W*E + |v| ≤ β*(A*D)*C^2 := by
    calc
      _ ≤ W*E + γ*(5*W)*(1.014*D*B)*(1.014*A*B) := add_le_add_right h' _
      _ = (β+5*γ*1.014^2)*(A*D)*(W*B^2) := by unfold E; ring
      _ ≤ (β+5*γ*1.014^2)*(A*D)*(0.404*C^2) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (0.404*(β+5*γ*1.014^2))*(A*D)*C^2 := by ring
      _ ≤ _ := by gcongr
  refine ⟨((abs_add_le _ _).trans (add_le_add_left hl _)).trans hc',?_⟩
  exact hx.trans ((le_mul_of_one_le_left he (by linarith only [hw,abs_nonneg w] : 1 ≤ W)).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans hc'))

def dx (k x t y : ℝ) (i : ℕ) := qn k x y i - qn k x t i - speed (coeff k x t) i*(y-t)
def dy (k x t y : ℝ) (i : ℕ) := last k x y i - last k x t i - old (coeff k x t) i*(y-t)
def dv (k x t y : ℝ) (i : ℕ) := speed (coeff k x y) i - speed (coeff k x t) i
def dw (k x t y : ℝ) (i : ℕ) := old (coeff k x y) i - old (coeff k x t) i

def size (k x t y : ℝ) (j : ℕ) := speedAt k x t j * |y-t|

structure Deviates (k x t y : ℝ) (j i : ℕ) : Prop where
  X : |dx k x t y i| ≤ 11.25*(size k x t y j*size k x t y j)*(envelope k x t j i)^2
  Y : |dy k x t y i| ≤ 11.25*(size k x t y j*size k x t y j)*(envelope k x t j i)^2
  V : |dv k x t y i| ≤ 22.5*(speedAt k x t j*size k x t y j)*(envelope k x t j i)^2
  W : |dw k x t y i| ≤ 22.5*(speedAt k x t j*size k x t y j)*(envelope k x t j i)^2

theorem size_nn (k x t y : ℝ) (j : ℕ) : 0 ≤ size k x t y j :=
  mul_nonneg (speedAt_pos _ _ _ _).le (abs_nonneg _)

theorem improved_both (h : (tr hk x t).Record 0.56 j) (hi : i < j)
    (hs : size k x t y j ≤ 0.04) (hd : Deviates k x t y j i) :
    |qn k x y i-qn k x t i| ≤ 1.014*size k x t y j*envelope k x t j i ∧
    |speed (coeff k x y) i| ≤ 1.014*speedAt k x t j*envelope k x t j i := by
  have he := env_pos k x t j i
  have hn := size_nn k x t y j
  have hh := mul_le_mul hs (env_small hk x t hi) he.le (by norm_num)
  have hf := (show |speed (coeff k x t) i| ≤ speedAt k x t i from
    le_max_left _ _).trans (record_bound h hi.le)
  refine ⟨improved he.le hn ?_ hd.X ?_,
    improved he.le (speedAt_pos _ _ _ _).le hf hd.V ?_⟩
  · rw [abs_mul,size,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hf (abs_nonneg _)
  · linarith only [hh]
  linarith only [hh]

private theorem update_x (h : (tr hk x t).Record 0.56 j) (hi : i < j)
    (hs : size k x t y j ≤ 0.04) (hd : Deviates k x t y j i) :
    |dx k x t y (i+1)| ≤ 11.25*(size k x t y j*size k x t y j)*(envelope k x t j (i+1))^2 ∧
    |dy k x t y (i+1)| ≤ 11.25*(size k x t y j*size k x t y j)*(envelope k x t j (i+1))^2 := by
  let v := phi k (qn k x y i)-phi k (qn k x t i) -
    coeff k x t i*(qn k x y i-qn k x t i)
  have he : dx k x t y (i+1) = coeff k x t i*dx k x t y i - dy k x t y i + v := by
    unfold dx dy v
    rw [speed_succ,qn_succ,qn_succ]
    ring
  rw [he]
  have hu := (improved_both h hi hs hd).1
  have hn := size_nn k x t y j
  apply update hn (env_pos _ _ _ _ _).le hn (by norm_num)
    (show (0:ℝ) ≤ 3.142 by norm_num) (wall_coeff _ _ _ _) (wall_base _ _ _ _)
    (by rw [M_eq]; linarith only [hk]) (env_decay hk x t j i)
    (by norm_num) hd.X hd.Y hu hu
  unfold v
  rw [coeff_eq,mul_assoc (3.142*M k),← sq]
  exact remainder hk _ _

private theorem update_v (h : (tr hk x t).Record 0.56 j) (hi : i < j)
    (hs : size k x t y j ≤ 0.04) (hd : Deviates k x t y j i) :
    |dv k x t y (i+1)| ≤ 22.5*(speedAt k x t j*size k x t y j)*(envelope k x t j (i+1))^2 ∧
    |dw k x t y (i+1)| ≤ 22.5*(speedAt k x t j*size k x t y j)*(envelope k x t j (i+1))^2 := by
  let v := (coeff k x y i - coeff k x t i)*speed (coeff k x y) i
  have he : dv k x t y (i+1) = coeff k x t i*dv k x t y i - dw k x t y i + v := by
    unfold dv dw v
    rw [speed_succ,speed_succ]; ring
  rw [he]
  obtain ⟨hu,hv⟩ := improved_both h hi hs hd
  apply update (speedAt_pos _ _ _ _).le (env_pos _ _ _ _ _).le (size_nn _ _ _ _ _)
    (by norm_num) (show (0:ℝ) ≤ 6.284 by norm_num) (wall_coeff _ _ _ _) (wall_base _ _ _ _)
    (by rw [M_eq]; linarith only [hk]) (env_decay hk x t j i) (by norm_num) hd.V hd.W hv hu
  unfold v
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [coeff_eq,coeff_eq]
  exact second hk _ _

theorem deviates (h : (tr hk x t).Record 0.56 j) (hi : i ≤ j)
    (hs : size k x t y j ≤ 0.04) : Deviates k x t y j i := by
  induction i with
  | zero =>
    have := speedAt_pos k x t j
    have := size_nn k x t y j
    constructor <;> simp only [dx,dy,dv,dw,qn_zero,last_zero,speed_zero,old_zero,
      sub_self,zero_mul,one_mul,abs_zero] <;> positivity
  | succ i ih =>
    have hi' : i < j := hi
    obtain ⟨hx,hy⟩ := update_x h hi' hs (ih hi'.le)
    obtain ⟨hv,hw⟩ := update_v h hi' hs (ih hi'.le)
    exact ⟨hx,hy,hv,hw⟩

theorem speed_record (h : (tr hk x t).Record 0.56 j) (hj : 0 < j) :
    |speed (coeff k x t) j| = speedAt k x t j := by
  rcases j with _|i
  · exact (lt_irrefl _ hj).elim
  have hp : speedAt k x t i < speedAt k x t (i+1) := by
    apply lt_of_le_of_lt (record_bound h (Nat.le_succ i))
    exact mul_lt_of_lt_one_right (speedAt_pos _ _ _ _)
      ((env_small hk x t (Nat.lt_succ_self i)).trans_lt (by norm_num))
  have hl : |old (coeff k x t) (i+1)| < speedAt k x t (i+1) :=
    (show |speed (coeff k x t) i| ≤ speedAt k x t i from le_max_left _ _).trans_lt hp
  rcases max_choice |speed (coeff k x t) (i+1)| |old (coeff k x t) (i+1)| with hd|hd
  · exact hd.symm
  exact (hl.ne hd.symm).elim

end StandardMapModerateThreshold.Zoom
