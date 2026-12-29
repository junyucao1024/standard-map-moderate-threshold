module

public import StandardMapModerateThreshold.Slope.Seed
public import StandardMapModerateThreshold.Zoom.Deviation
open StandardMapModerateThreshold.Zoom (speedAt)

/-!
# Geometric decay before a record
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Lens

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Glide Slope
open scoped Topology ENNReal

variable {k x t L : ℝ} {i j n : ℕ} {hk : 1550 ≤ K k}

open Steer (base_rule base_exp)
open Decay (slice)
open Zoom (coeff)

theorem small_power (h : Base L) : pw L (-0.382) ≤ 0.061 :=
  h.cert 8 21 61 1000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem decay_power (h : Base L) : pw L (-0.009) ≤ 0.937 :=
  h.cert 1 112 937 1000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem step_power (h : Base L) : pw L (-0.373) ≤ 0.065 :=
  h.cert 16 43 13 200 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem env_power (h : Base L) : pw L (-0.369) ≤ 0.067 :=
  h.cert 7 19 67 1000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

def tr (hk : 1550 ≤ K k) (x t : ℝ) := orbitTrack hk (slice t x)
def weight (k x t : ℝ) (n : ℕ) := clipped (base k) (coeff k x t) n
def envelope (k x t : ℝ) (j i : ℕ) :=
  pw (base k) (0.511 * (acc (weight k x t) i - acc (weight k x t) j))
def wall (k x t : ℝ) (i : ℕ) := max (M k/6) (|coeff k x t i| + 2)

theorem gain (hk : 1550 ≤ K k) (x t : ℝ) (i : ℕ) :
    0.756 ≤ weight k x t i := (orbit_rows hk _).lo _

theorem wall_eq (hk : 1550 ≤ K k) (x t : ℝ) (i : ℕ) :
    pw (base k) (weight k x t i) = wall k x t i := by
  rw [weight,pw_clipped (base_rule hk),base_exp hk]; rfl

theorem wall_pos (k x t : ℝ) (i : ℕ) : 0 < wall k x t i :=
  lt_max_of_lt_right (by positivity)

theorem wall_base (k x t : ℝ) (i : ℕ) : M k ≤ 6*wall k x t i := by
  linarith only [show M k/6 ≤ wall k x t i from le_max_left _ _]

theorem wall_coeff (k x t : ℝ) (i : ℕ) : |coeff k x t i|+1 ≤ wall k x t i :=
  le_max_of_le_right (by linarith only)

theorem tr_speed (hk : 1550 ≤ K k) (x t : ℝ) (i : ℕ) :
    pw (base k) ((tr hk x t).f i) = speedAt k x t i := pw_tau (base_rule hk) _ _

theorem env_pos (k x t : ℝ) (j i : ℕ) : 0 < envelope k x t j i := pw_pos _ _

@[simp] theorem env_last (k x t : ℝ) (j : ℕ) : envelope k x t j j = 1 := by
  rw [envelope,sub_self,mul_zero,pw_zero]

theorem env_small (hk : 1550 ≤ K k) (x t : ℝ) (hi : i < j) :
    envelope k x t j i ≤ 0.061 := by
  have hh := (tr hk x t).B_mono (show i+1 ≤ j from hi)
  have h' : acc (weight k x t) i - acc (weight k x t) j ≤ -0.756 := by
    change (tr hk x t).B i - (tr hk x t).B j ≤ _
    linarith only [hh,(tr hk x t).lo i]
  exact ((base_rule hk).mono (by linarith only [h'] :
    0.511 * (acc (weight k x t) i - acc (weight k x t) j) ≤ -0.382)).trans
      (small_power (base_rule hk))

theorem env_decay (hk : 1550 ≤ K k) (x t : ℝ) (j i : ℕ) :
    wall k x t i*(envelope k x t j i)^2 ≤ 0.937*(envelope k x t j (i+1))^2 := by
  rw [← wall_eq hk,envelope,envelope,pw_sq,pw_sq,acc_succ,← pw_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (decay_power (base_rule hk)) (pw_pos _ _).le)
  rw [← pw_add]
  exact (base_rule hk).mono (by linarith only [gain hk x t i])

theorem env_step (hk : 1550 ≤ K k) (x t : ℝ) (j i : ℕ) :
    envelope k x t j (i+1) ≤ 0.067*(wall k x t i*envelope k x t j i) := by
  rw [← wall_eq hk,envelope,envelope,acc_succ,← pw_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (env_power (base_rule hk)) (pw_pos _ _).le)
  rw [← pw_add]
  exact (base_rule hk).mono (by linarith only [gain hk x t i])

theorem record_bound (h : (tr hk x t).Record 0.511 j) (hi : i ≤ j) :
    speedAt k x t i ≤ speedAt k x t j * envelope k x t j i := by
  rw [← tr_speed hk,← tr_speed hk,envelope,← pw_add]
  have ht := h i hi
  unfold Track.discount at ht
  change (tr hk x t).f i - 0.511*acc (weight k x t) i ≤
    (tr hk x t).f j - 0.511*acc (weight k x t) j at ht
  exact (base_rule hk).mono (by linarith only [ht])

end StandardMapModerateThreshold.Lens

/-!
## A stronger bound for the current tangent at steep steps
-/

namespace StandardMapModerateThreshold.Lens

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Glide Slope
open scoped Topology ENNReal

variable {k x y t r : ℝ} {i j : ℕ} {hk : 1550 ≤ K k}

open Decay (speed speed_succ old)
open Zoom (speedAt coeff)

theorem second (hk : 1550 ≤ K k) (x t : ℝ) :
    |potential k t-potential k x| ≤ 6.284 * M k * |t-x| := by
  have hh : 1550 ≤ K k := by linarith only [hk]
  exact (potential_lipschitz k x t (kick_pos hh).le).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [pi_lt_d4] : 2*π ≤ 6.284) (by change 0 ≤ M k; rw [M_eq]; linarith only [hk]))
      (abs_nonneg _))

theorem remainder (hk : 1550 ≤ K k) (x y : ℝ) :
    |phi k y-phi k x-potential k x*(y-x)| ≤ 3.142 * M k * |y-x|^2 := by
  let f (t : ℝ) := phi k (x+t*(y-x))-phi k x-potential k x*(t*(y-x))
  let g (t : ℝ) := (potential k (x+t*(y-x))-potential k x)*(y-x)
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have hm := (hasDerivAt_id' t).mul_const (y-x)
    have h := ((hasDerivAt_phi k _).comp t (hm.const_add x)).sub_const (phi k x)
    simpa only [f,g,sub_mul,one_mul,Function.comp_def] using! h.sub (hm.const_mul (potential k x))
  have hc : Continuous g := by unfold g potential; fun_prop
  have hf : (∫ t in (0:ℝ)..1, g t) = phi k y-phi k x-potential k x*(y-x) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f)
      (fun t _ => hd t) (hc.intervalIntegrable _ _)]
    simp [f]
  rw [← hf,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t => 6.284*M k*|y-x|^2*t)
    zero_le_one ?_ (by exact (continuous_const.mul continuous_id).intervalIntegrable _ _)).trans ?_
  · filter_upwards with t ht
    unfold g
    rw [Real.norm_eq_abs,abs_mul]
    apply (mul_le_mul_of_nonneg_right (second hk _ _) (abs_nonneg _)).trans
    rw [add_sub_cancel_left,abs_mul,abs_of_pos ht.1]
    apply le_of_eq; ring
  rw [intervalIntegral.integral_const_mul,integral_id]
  apply le_of_eq; ring

private theorem choose_limit {s W U c : ℝ} (hw : 259 ≤ W)
    (hc : |c|+1 ≤ W) (hu : 0 ≤ U) (hs : |s| ≤ U)
    (hc' : |c| * |s| ≤ 0.071*W*U) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ |s| ≤ q*U ∧
      (|c|+1)*46 + 37.704*(q+0.064)^2*W ≤ 49*W := by
  have hp : 0 < W := by linarith only [hw]
  rcases le_or_gt |c| (0.13*W) with ht|ht
  · refine ⟨1,zero_le_one,le_rfl,by simpa using hs,?_⟩
    linarith only [ht,hw]
  have aux {d r : ℝ} (hd : d*W < |c|) (hd' : 0 < d) (hr : (0.071:ℝ) ≤ d*r) :
      |s| ≤ r*U := by
    apply le_of_mul_le_mul_left _ (mul_pos hd' hp)
    linarith only [hc',mul_le_mul_of_nonneg_right hd.le (abs_nonneg s),
      mul_le_mul_of_nonneg_right hr (mul_nonneg hp.le hu)]
  rcases le_or_gt |c| (0.65*W) with he|he
  · refine ⟨0.547,by norm_num,by norm_num,aux ht (by norm_num) (by norm_num),?_⟩
    linarith only [he,hw]
  refine ⟨0.110,by norm_num,by norm_num,aux he (by norm_num) (by norm_num),?_⟩
  linarith only [hc,hw]

def Control (k x t A : ℝ) (j i : ℕ) :=
  ∀ m ≤ i, speedAt k x t m ≤ A*envelope k x t j m

variable {A : ℝ}

theorem margin (hk : 1550 ≤ K k) (ha : 0 < A) (h : Control k x t A j (i+1)) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧
      |speed (coeff k x t) i| ≤ q*(A*envelope k x t j i) ∧
      (|coeff k x t i|+1)*46 + 37.704*(q+0.064)^2*wall k x t i ≤ 49*wall k x t i := by
  have hw : 259 ≤ wall k x t i := by
    have he := wall_base k x t i
    rw [M_eq] at he
    linarith only [hk,he]
  have hu := ha
  have hh := env_pos k x t j i
  have ht := h i i.le_succ
  refine choose_limit hw (wall_coeff _ _ _ _) (mul_nonneg hu.le hh.le)
    ((le_max_left _ _).trans ht) ?_
  have hf : |speed (coeff k x t) (i+1)| ≤ A*envelope k x t j (i+1) :=
    (le_max_left _ _).trans (h _ le_rfl)
  have ho : |old (coeff k x t) i| ≤ A*envelope k x t j i :=
    (le_max_right _ _).trans ht
  rw [← abs_mul,← sub_add_cancel (coeff k x t i * speed (coeff k x t) i)
    (old (coeff k x t) i),← speed_succ]
  apply (abs_add_le _ _).trans
  linarith only [hf,ho,mul_nonneg hu.le hh.le,mul_le_mul_of_nonneg_left (env_step hk x t j i) hu.le,
    mul_le_mul_of_nonneg_right hw (mul_nonneg hu.le hh.le)]

end StandardMapModerateThreshold.Lens

/-!
## One error estimate for phase and tangent
-/

namespace StandardMapModerateThreshold.Lens

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Glide Slope
open scoped Topology ENNReal

variable {k x y t : ℝ} {i j : ℕ} {hk : 1550 ≤ K k}

open Decay (speed speed_zero speed_succ old old_zero)
open Zoom (speedAt speedAt_pos qn coeff qn_zero last_zero qn_succ coeff_eq)
open Zoom (dx dy dv dw size size_nn)

theorem improved {A B D y v β q : ℝ} (hb : 0 ≤ B) (ha : 0 ≤ A)
    (hv : |v| ≤ q*(A*B)) (hy : |y-v| ≤ β*(A*D)*B^2)
    (hh : β*D*B ≤ 0.064) : |y| ≤ (q+0.064)*(A*B) := by
  linarith only [abs_sub_abs_le_abs_sub y v,hy,hv,
    mul_le_mul_of_nonneg_left hh (mul_nonneg ha hb)]

theorem update {A B C D β β' γ W M X Y Z T v w q : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    (hM : M ≤ 6*W) (hm : 0 ≤ M)
    (hc : W*B^2 ≤ 0.937*C^2)
    (hcost : (|w|+1)*β + 6*γ*q^2*W ≤ 1.066*β'*W)
    (hx : |X| ≤ β*(A*D)*B^2) (hy : |Y| ≤ β*(A*D)*B^2)
    (hz : |Z| ≤ q*(A*B)) (ht : |T| ≤ q*(D*B))
    (hv : |v| ≤ γ*M*|T| *|Z|) :
    |w*X-Y+v| ≤ β'*(A*D)*C^2 ∧ |X| ≤ β'*(A*D)*C^2 := by
  let E := β*(A*D)*B^2
  have he : 0 ≤ E := by unfold E; positivity
  have hl : |w*X-Y| ≤ (|w|+1)*E := by
    apply (abs_sub _ _).trans
    rw [abs_mul,add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) hy
  have h' : |v| ≤ γ*(6*W)*(q*(D*B))*(q*(A*B)) := by
    apply hv.trans
    have : 0 ≤ 6*W := hm.trans hM
    gcongr
  have hc' : (|w|+1)*E + |v| ≤ β'*(A*D)*C^2 := by
    calc
      _ ≤ (|w|+1)*E + γ*(6*W)*(q*(D*B))*(q*(A*B)) := add_le_add_right h' _
      _ = ((|w|+1)*β + 6*γ*q^2*W)*(A*D)*B^2 := by unfold E; ring
      _ ≤ (1.066*β'*W)*(A*D)*B^2 := by gcongr
      _ = 1.066*β'*(A*D)*(W*B^2) := by ring
      _ ≤ 1.066*β'*(A*D)*(0.937*C^2) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ ≤ _ := by linarith only [show 0 ≤ β'*(A*D)*C^2 by positivity]
  refine ⟨((abs_add_le _ _).trans (add_le_add_left hl _)).trans hc',?_⟩
  exact hx.trans ((le_mul_of_one_le_left he (le_add_of_nonneg_left (abs_nonneg w))).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans hc'))

variable {A : ℝ}

structure Deviates (k x t y A : ℝ) (j i : ℕ) : Prop where
  X : |dx k x t y i| ≤ 23*((A*|y-t|)*(A*|y-t|))*(envelope k x t j i)^2
  Y : |dy k x t y i| ≤ 23*((A*|y-t|)*(A*|y-t|))*(envelope k x t j i)^2
  V : |dv k x t y i| ≤ 46*(A*(A*|y-t|))*(envelope k x t j i)^2
  W : |dw k x t y i| ≤ 46*(A*(A*|y-t|))*(envelope k x t j i)^2

theorem sharper (hk : 1550 ≤ K k) (ha : 0 < A) (h : Control k x t A j (i+1)) (hi : i < j)
    (hs : (A*|y-t|) ≤ 0.0222) (hd : Deviates k x t y A j i) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1.064 ∧
      (|coeff k x t i|+1)*46 + 37.704*q^2*wall k x t i ≤ 49*wall k x t i ∧
      |qn k x y i-qn k x t i| ≤ q*((A*|y-t|)*envelope k x t j i) ∧
      |speed (coeff k x y) i| ≤ q*(A*envelope k x t j i) := by
  have he := env_pos k x t j i
  have hn := mul_nonneg ha.le (abs_nonneg (y-t))
  have hh := mul_le_mul hs (env_small hk x t hi) he.le (by norm_num)
  obtain ⟨q,hq,hq',hf,hc⟩ := margin hk ha h
  refine ⟨_,by linarith only [hq],by linarith only [hq'],hc,improved he.le hn ?_ hd.X ?_,
    improved he.le ha.le hf hd.V ?_⟩
  · rw [abs_mul,mul_right_comm A,← mul_assoc q]
    exact mul_le_mul_of_nonneg_right hf (abs_nonneg _)
  · linarith only [hh]
  linarith only [hh]

private theorem update_x (hk : 1550 ≤ K k) (ha : 0 < A) (h : Control k x t A j (i+1)) (hi : i < j)
    (hs : (A*|y-t|) ≤ 0.0222) (hd : Deviates k x t y A j i) :
    |dx k x t y (i+1)| ≤ 23*((A*|y-t|)*(A*|y-t|))*(envelope k x t j (i+1))^2 ∧
    |dy k x t y (i+1)| ≤ 23*((A*|y-t|)*(A*|y-t|))*(envelope k x t j (i+1))^2 := by
  let v := phi k (qn k x y i)-phi k (qn k x t i) -
    coeff k x t i*(qn k x y i-qn k x t i)
  have he : dx k x t y (i+1) = coeff k x t i*dx k x t y i - dy k x t y i + v := by
    unfold dx dy v
    rw [speed_succ,qn_succ,qn_succ]
    ring
  rw [he]
  obtain ⟨q,hq,_,hc,hu,_⟩ := sharper hk ha h hi hs hd
  have hn := mul_nonneg ha.le (abs_nonneg (y-t))
  apply update (β := 23) hn (env_pos _ _ _ _ _).le hn (by norm_num)
    (by norm_num) (show (0:ℝ) ≤ 3.142 by norm_num) hq (wall_base _ _ _ _)
    (by rw [M_eq]; linarith only [hk]) (env_decay hk x t j i)
    (by linarith only [hc,wall_pos k x t i]) hd.X hd.Y hu hu
  unfold v
  rw [coeff_eq,mul_assoc (3.142*M k),← sq]
  exact remainder hk _ _

private theorem update_v (hk : 1550 ≤ K k) (ha : 0 < A) (h : Control k x t A j (i+1)) (hi : i < j)
    (hs : (A*|y-t|) ≤ 0.0222) (hd : Deviates k x t y A j i) :
    |dv k x t y (i+1)| ≤ 46*(A*(A*|y-t|))*(envelope k x t j (i+1))^2 ∧
    |dw k x t y (i+1)| ≤ 46*(A*(A*|y-t|))*(envelope k x t j (i+1))^2 := by
  let v := (coeff k x y i - coeff k x t i)*speed (coeff k x y) i
  have he : dv k x t y (i+1) = coeff k x t i*dv k x t y i - dw k x t y i + v := by
    unfold dv dw v
    rw [speed_succ,speed_succ]; ring
  rw [he]
  obtain ⟨q,hq,_,hc,hu,hv⟩ := sharper hk ha h hi hs hd
  apply update (β := 46) ha.le (env_pos _ _ _ _ _).le (mul_nonneg ha.le (abs_nonneg (y-t)))
    (by norm_num) (by norm_num) (show (0:ℝ) ≤ 6.284 by norm_num) hq (wall_base _ _ _ _)
    (by rw [M_eq]; linarith only [hk]) (env_decay hk x t j i) (by linarith only [hc,wall_pos k x t i]) hd.V hd.W hv hu
  unfold v
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [coeff_eq,coeff_eq]
  exact second hk _ _

theorem controlled (hk : 1550 ≤ K k) (ha : 0 < A) (h : Control k x t A j i) (hi : i ≤ j)
    (hs : (A*|y-t|) ≤ 0.0222) : Deviates k x t y A j i := by
  induction i with
  | zero =>
    have := mul_nonneg ha.le (abs_nonneg (y-t))
    constructor <;> simp only [dx,dy,dv,dw,qn_zero,last_zero,speed_zero,old_zero,
      sub_self,zero_mul,one_mul,abs_zero] <;> positivity
  | succ i ih =>
    have hi' : i < j := hi
    have hd := ih (fun m hm => h m (hm.trans i.le_succ)) hi'.le
    obtain ⟨hx,hy⟩ := update_x hk ha h hi' hs hd
    obtain ⟨hv,hw⟩ := update_v hk ha h hi' hs hd
    exact ⟨hx,hy,hv,hw⟩

theorem deviates (h : (tr hk x t).Record 0.511 j) (hi : i ≤ j)
    (hs : size k x t y j ≤ 0.0222) : Deviates k x t y (speedAt k x t j) j i :=
  controlled hk (speedAt_pos _ _ _ _) (fun _ hm => record_bound h (hm.trans hi)) hi hs

theorem improved_both (h : (tr hk x t).Record 0.511 j) (hi : i < j)
    (hs : size k x t y j ≤ 0.0222) (hd : Deviates k x t y (speedAt k x t j) j i) :
    |qn k x y i-qn k x t i| ≤ 1.064*size k x t y j*envelope k x t j i ∧
    |speed (coeff k x y) i| ≤ 1.064*speedAt k x t j*envelope k x t j i := by
  obtain ⟨q,_,hl,_,hu,hv⟩ := sharper hk (speedAt_pos _ _ _ _) (fun m hm => record_bound h (hm.trans hi)) hi hs hd
  rw [mul_assoc,mul_assoc 1.064]
  have := env_pos k x t j i
  have := speedAt_pos k x t j
  have := size_nn k x t y j
  unfold size at *
  exact ⟨hu.trans (by gcongr),hv.trans (by gcongr)⟩

theorem speed_record (h : (tr hk x t).Record 0.511 j) (hj : 0 < j) :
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

end StandardMapModerateThreshold.Lens
