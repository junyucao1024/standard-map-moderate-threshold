module

public import StandardMapModerateThreshold.Steer.Area

/-!
# First-order control away from the first row
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (base vals phases slope)

variable {k s t x : ℝ} {w : ℕ → ℝ} {i n m : ℕ}
variable {d : ℤ → ℤ → ℝ}

open Motion (response Plane)

variable {z : Plane}

open Motion (line)

variable {v : ℝ}

def tangent (k : ℝ) (z : Plane) (t : ℝ) (n i : ℕ) :=
  line (vals k z) (slope (vals k z) t n) i

theorem Branch.tangent_bound (h : Branch k z t n) (hi : i < n) :
    |tangent k z t n i| ≤ width (base k) (lengths k z n) i :=
  h.line_bound h.toRetained hi

theorem Branch.affine (h : Branch k z t n) (hs : |s| ≤ 0.575) (hi : i < n) :
    |ξ k z t n s i - tangent k z t n i*s| ≤
      width (base k) (lengths k z n) i * (0.243*s^2) := by
  let X := fixed k (base k) (vals k z) (lengths k z n) (phases k z) t s n
  have he := h.weighted hi (a:=Ico 1 n) (fun _ hj => mem_range.mpr (mem_Ico.mp hj).2)
    (h.toBase.cost h.toPace n) (by positivity) (h.load (phases k z) X)
  have hz : data k z t n s 0 = 0 := by simp [data,force,loads]
  have hd : ξ k z t n s i = response (vals k z) (slope (vals k z) t n)
      n s (data k z t n s) i := h.displ_eq _ hs hi
  rw [hd,response,tangent,sub_right_comm,sub_self,zero_sub,abs_neg,omit_zero hz]
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (width_pos _ _ _).le
  have hr := pow_le_pow_left₀ (norm_nonneg X) (h.radius (phases k z) hs) 2
  rw [mul_pow,sq_abs] at hr
  linarith only [hr,sq_nonneg s]

private theorem linear_aux {x v d m w f : ℝ}
    (hm : 0 ≤ m) (hw : 0 ≤ w) (hs : w ≤ 0.000310) (hf : |f| ≤ 6.284*m)
    (hd : |d| ≤ w*(1.14*|s|)) (he : |d-x*s| ≤ w*(0.243*s^2))
    (hv : |v-f*d| ≤ 20*m*|d|^2) :
    |v-f*x*s| ≤ 1.536*m*w*s^2 := by
  rw [show v-f*x*s = v-f*d+f*(d-x*s) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  apply (add_le_add (hv.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hd 2) (by positivity)))
    (mul_le_mul hf he (abs_nonneg _) (by positivity))).trans
  rw [mul_pow,mul_pow,sq_abs]
  have hb := mul_le_mul_of_nonneg_left hs (show 0 ≤ m*w*s^2 by positivity)
  linarith only [hb,show 0 ≤ m*w*s^2 by positivity]

theorem Branch.potential_linear (h : Branch k z t n) (hs : |s| ≤ 0.575) (hi : i ∈ Ico 1 n) :
    |(vals k (moved k z t n s) i - vals k z i) -
      phiSecond k (phases k z i) * tangent k z t n i*s| ≤
      1.536*exp (base k)*width (base k) (lengths k z n) i*s^2 := by
  obtain ⟨hp,hq⟩ := mem_Ico.mp hi
  rw [vals,vals,h.move hs hq]
  apply linear_aux (exp_pos _).le (width_pos _ _ _).le
    ((h.decreasing h.toPace hp).trans (h.second h.toPace))
    _ (h.displ_bound (phases k z) hs i) (h.affine hs hq)
  · rw [← h.base_eq]
    exact Motion.potential_error h.kick _ _
  rw [← h.base_eq]; exact Motion.second_bound h.kick _

end StandardMapModerateThreshold.Steer

/-!
## Linear term of the determinant ratio and a summable error
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (pw_pos acc base vals phases slope Retained)

variable {k s t x : ℝ} {c b w : ℕ → ℝ} {i p n m : ℕ}

open Motion (Plane B)

variable {z : Plane}

open Motion (line F F_le)

variable {y u v : ℝ}

def coef (k : ℝ) (z : Plane) (t : ℝ) (n i : ℕ) :=
  phiSecond k (phases k z i)*tangent k z t n i*(F (vals k z) i).re*tangent k z t n i

def trace (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) :=
  ∑ i ∈ Ico 1 n, coef k z t n i

def correction (c b : ℕ → ℝ) (t : ℝ) (n i : ℕ) :=
  (b i-c i)*(F (centerOnly c b) i).re*line c (slope c t n) i

theorem correction_eq (ht : Retained c t n) (hn : 0 < n) (b : ℕ → ℝ) :
    B (centerOnly c b) t n / B c t n = 1 + ∑ i ∈ Ico 1 n, correction c b t n i := by
  rw [Motion.B_change _ ht.ne]
  apply congrArg (1+·)
  have he : ∑ i ∈ range n, (centerOnly c b i-c i)*(F (centerOnly c b) i).re*
      line c (slope c t n) i = ∑ i ∈ Ico 1 n, (centerOnly c b i-c i)*
        (F (centerOnly c b) i).re*line c (slope c t n) i := by
    rw [sum_Ico_eq_sub _ hn,sum_range_one,center_zero,sub_self,zero_mul,zero_mul,sub_zero]
  rw [he]
  apply sum_congr rfl
  intro i hi
  have hx : centerOnly c b i = b i := ite_eq_right (Nat.ne_of_gt (mem_Ico.mp hi).1)
  rw [hx,correction]

theorem Branch.coef_le (h : Branch k z t n) (hi : i < n) :
    |coef k z t n i| ≤ 6.284 * mass (base k) (lengths k z n) i := by
  have hp := Motion.second_bound h.kick (phases k z i)
  rw [h.base_eq] at hp
  have hw := width_pos (base k) (lengths k z n) i
  have ha := pw_pos (base k) (acc (lengths k z n) i)
  have hf := (Complex.abs_re_le_norm _).trans ((F_le (vals k z) i).trans (h.bound i))
  rw [coef,abs_mul,abs_mul,abs_mul]
  apply (mul_le_mul (mul_le_mul (mul_le_mul hp (h.tangent_bound hi) (abs_nonneg _)
    (by positivity)) hf (abs_nonneg _) (by positivity)) (h.tangent_bound hi)
    (abs_nonneg _) (by positivity)).trans_eq
  unfold mass
  ring

theorem Branch.trace_bound (h : Branch k z t n) :
    |trace k z t n| ≤ 0.374 := by
  have he := sum_le_sum (s:=Ico 1 n) (fun i hi => h.coef_le (mem_Ico.mp hi).2)
  rw [← mul_sum] at he
  exact (abs_sum_le_sum_abs _ _).trans (he.trans (by
    linarith only [h.toBase.cost h.toPace n]))

private theorem change_term {m w p x y u v l : ℝ}
    (hm : 0 ≤ m) (hw : 0 ≤ w) (hp : 0 ≤ p)
    (hx : |x| ≤ 6.284*m*(w*(1.14*|s|)))
    (he : |x-y*s| ≤ 1.536*m*w*s^2) (hf : |u-v| ≤ p*(0.02811*|s|))
    (hv : |v| ≤ p) (hl : |l| ≤ w) :
    |x*u*l-y*v*l*s| ≤ 1.738*s^2*(m*p*w^2) := by
  rw [show x*u*l-y*v*l*s = (x*(u-v)+(x-y*s)*v)*l by ring,abs_mul]
  apply (mul_le_mul ((abs_add_le ..).trans (add_le_add
    ((abs_mul ..).le.trans (mul_le_mul hx hf (abs_nonneg _) (by positivity)))
    ((abs_mul ..).le.trans (mul_le_mul he hv (abs_nonneg _) (by positivity))))) hl
    (abs_nonneg _) (by positivity)).trans
  rw [← sq_abs s]
  linarith only [show 0 ≤ m*p*w^2*|s|^2 by positivity]

theorem Branch.term_error (h : Branch k z t n) (hs : |s| ≤ radius k z) (hi : i ∈ Ico 1 n) :
    |correction (vals k z) (vals k (moved k z t n s)) t n i-coef k z t n i*s| ≤
      1.738*s^2*mass (base k) (lengths k z n) i := by
  obtain ⟨hp,hq⟩ := mem_Ico.mp hi
  have he := h.edited hs
  have hu := he.fixed_head.close (center_zero ..) hq.le
  have hv := (Complex.abs_re_le_norm _).trans hu
  rw [Complex.sub_re] at hv
  exact change_term (exp_pos _).le (width_pos _ _ _).le (pw_pos _ _).le
    (he.diff i hp hq) (h.potential_linear (hs.trans (radius_le _ _)) hi) hv
    ((Complex.abs_re_le_norm _).trans ((F_le _ _).trans (h.bound i))) (h.tangent_bound hq)

theorem Branch.ratio_linear (h : Branch k z t n) (hs : |s| ≤ radius k z) :
    |ratio k z t n s - (1 + trace k z t n*s)| ≤ 0.1035*s^2 := by
  rw [ratio,correction_eq h.toRetained (by have := h.long; omega),trace,add_sub_add_left_eq_sub,
    sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s:=Ico 1 n) (fun _ hi => h.term_error hs hi)).trans
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (h.toBase.cost h.toPace n) (sq_nonneg s),
    sq_nonneg s]

def curvature (a : ℝ) := 0.117-0.75*a^2
def polynomial (a s : ℝ) := 1-a*s-curvature a*s^2

theorem polynomial_pos {a : ℝ} (ha : |a| ≤ 0.374) (hs : |s| ≤ 0.575) :
    0 ≤ polynomial a s := by
  have ht := mul_le_mul ha hs (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at ht
  have hv := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hv
  unfold polynomial curvature
  linarith only [le_abs_self (a*s),ht,hv,sq_nonneg (a*s)]

private theorem inverse_bound {t u : ℝ} (ht : t ≤ 0.216) (hu : u ∈ Set.Icc (0:ℝ) 0.0343) :
    (1+t+u)*(1-t-0.117/0.1035*u+0.75*t^2) ≤ 1 := by
  have hq : (1+t+u)*(0.75*t^2-0.0135/0.1035*u) ≤ (t+u)^2 := by
    rcases le_total 0 t with h|h
    · have he := mul_le_mul_of_nonneg_right (show 1+t+u ≤ 1.2503 by linarith only [ht,hu.2])
        (sq_nonneg t)
      linarith only [he,sq_nonneg t,hu.1,mul_nonneg h hu.1,sq_nonneg u]
    have he : 1+t+u ≤ 1.0343 := by linarith only [h,hu.2]
    by_cases ha : 0 ≤ 0.75*t^2-0.0135/0.1035*u
    · linarith only [mul_le_mul_of_nonneg_right he ha,
        sq_nonneg (0.224275*t+u),mul_nonneg hu.1 (sub_nonneg.mpr hu.2),hu.1]
    have hz : 0 ≤ 1+t+u := by
      linarith only [ha,hu.1,hu.2,sq_nonneg (t+1)]
    exact (mul_nonpos_of_nonneg_of_nonpos hz (le_of_not_ge ha)).trans (sq_nonneg _)
  linarith only [hq]

theorem Branch.ratio_product (h : Branch k z t n) (hs : |s| ≤ radius k z) :
    ratio k z t n s * polynomial (trace k z t n) s ≤ 1 := by
  have hs' := hs.trans (radius_le _ _)
  have he : ratio k z t n s ≤ 1+trace k z t n*s+0.1035*s^2 :=
    by linarith only [(abs_le.mp (h.ratio_linear hs)).2]
  have ht := mul_le_mul h.trace_bound hs' (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at ht
  have hv := pow_le_pow_left₀ (abs_nonneg _) hs' 2
  rw [sq_abs] at hv
  have hb := inverse_bound (t:=trace k z t n*s) (u:=0.1035*s^2)
    (by linarith only [le_abs_self (trace k z t n*s),ht])
    ⟨by positivity,by linarith only [hv]⟩
  apply (mul_le_mul_of_nonneg_right he (polynomial_pos h.trace_bound hs')).trans
  unfold polynomial curvature
  linarith only [hb]

end StandardMapModerateThreshold.Steer

/-!
## A local cubic remainder for the initial kick
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (pw spanSize base vals phases)

variable {k s t x r : ℝ} {b : ℕ → ℝ} {i n : ℕ}
variable {d : ℤ → ℤ → ℝ}

open Motion (rem Plane)

variable {z : Plane}

open Motion (kernel deltaV)

variable {y u : ℝ}

private theorem ratio_mvt {f g : ℝ → ℝ} (hd : ∀ z, HasDerivAt f (g z) z)
    (h₀ : f 0 = 0) (hy : y ≠ 0) (i : ℕ) :
    ∃ z : ℝ, z ≠ 0 ∧ |z| ≤ |y| ∧ y^(i+1) * g z = f y * ((i+1:ℕ)*z^i) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  have hh (a b : ℝ) (hab : a < b) := exists_ratio_hasDerivAt_eq_ratio_slope f g hab
    hc.continuousOn (fun z _ => hd z) (fun z => z^(i+1)) (fun z => (i+1:ℕ)*z^i)
      (by fun_prop) (by intro z _; simpa using! (hasDerivAt_id' z).pow (i+1))
  rcases lt_or_gt_of_ne hy with hy|hy
  · obtain ⟨z,hz,he⟩ := hh y 0 hy
    refine ⟨z,hz.2.ne,?_,by simpa [h₀] using he⟩
    rw [abs_of_neg hz.2,abs_of_neg hy]; exact neg_le_neg hz.1.le
  obtain ⟨z,hz,he⟩ := hh 0 y hy
  refine ⟨z,hz.1.ne',?_,by simpa [h₀] using he⟩
  rw [abs_of_pos hz.1,abs_of_pos hy]; exact hz.2.le

private theorem cubic_eq {f g h r : ℝ → ℝ}
    (hf : ∀ z, HasDerivAt f (g z) z) (hg : ∀ z, HasDerivAt g (h z) z)
    (hh : ∀ z, HasDerivAt h (r z) z) (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (hh₀ : h 0 = 0) (y : ℝ) : ∃ z : ℝ, |z| ≤ |y| ∧ 6*f y = y^3*r z := by
  by_cases hy : y = 0
  · exact ⟨0,by simp [hy,hf₀]⟩
  obtain ⟨a,ha,ha',h₁⟩ := ratio_mvt hf hf₀ hy 2
  obtain ⟨b,hb,hb',h₂⟩ := ratio_mvt hg hg₀ ha 1
  obtain ⟨z,_,hz,h₃⟩ := ratio_mvt hh hh₀ hb 0
  norm_num at h₁ h₂ h₃
  refine ⟨z,hz.trans (hb'.trans ha'),?_⟩
  apply mul_right_cancel₀ (show a^2*b ≠ 0 by positivity)
  rw [← h₃] at h₂
  linear_combination -2*b*h₁ - y^3*h₂

theorem cubic (k x y : ℝ) : ∃ z : ℝ, |z| ≤ |y| ∧
    6*(rem k x y-phiSecond k x*y^2/2) = y^3*phiThird k (x+z) := by
  let f := fun r => rem k x r-phiSecond k x*r^2/2
  have hf (z : ℝ) : HasDerivAt f (deltaV k x z) z := by
    have h := (rem_deriv k x z).sub
      ((((hasDerivAt_id' z).pow 2).const_mul (phiSecond k x)).div_const 2)
    convert h using 1
    simp [deltaV]
    ring
  have hg (z : ℝ) : HasDerivAt (deltaV k x) (phiSecond k (x+z)-phiSecond k x) z := by
    have h := ((hasDerivAt_potential k _).comp z ((hasDerivAt_id' z).const_add x)).sub_const
      (potential k x)
    simpa using! h.sub ((hasDerivAt_id' z).const_mul (phiSecond k x))
  have hh (z : ℝ) : HasDerivAt (fun r => phiSecond k (x+r)-phiSecond k x)
      (phiThird k (x+z)) z := by
    simpa using! ((hasDerivAt_phiSecond k _).comp z
      ((hasDerivAt_id' z).const_add x)).sub_const (phiSecond k x)
  exact cubic_eq hf hg hh (by simp [f,rem]) (by simp [deltaV]) (by simp) _

theorem Branch.first_step (h : Branch k z t n) (hs : |s| ≤ 0.575) :
    potential k z.1 * ξ k z t n s 0 - s = ξ k z t n s 1 := by
  have hl := h.long
  have hf := h.move hs (by omega : 1 < n)
  change phi k (graph k z t n s) - (z.2+along k z t n s) =
    phi k z.1 - z.2 + ξ k z t n s 1 at hf
  rw [graph,along_eq,rem] at hf
  linarith only [hf]

theorem Branch.init_abs (h : Branch k z t n)
    (hf : 0.588168 ≤ spanSize (base k) (vals k z) 1) (hs : |s| ≤ 0.575) :
    |ξ k z t n s 0| ≤ 0.01331*|s| := by
  have hp : pivot (base k) (vals k z) ≤ 0.0133 := by
    rw [pivot,lead,min_eq_left hf]
    have hh : pw (base k) (-0.588168) ≤ 0.01328 :=
      h.cert 217 369 83 6250 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)
    linarith only [hh]
  refine (h.init hs).trans ((mul_le_mul_of_nonneg_right hp
    (by positivity : 0 ≤ 1.000102 * |s|)).trans ?_)
  linarith only [abs_nonneg s]

theorem Branch.init_sq (h : Branch k z t n)
    (hf : 0.588168 ≤ spanSize (base k) (vals k z) 1) (hs : |s| ≤ 0.575) :
    growthBase k * |ξ k z t n s 0|^2 ≤ 0.27436*|s|^2 := by
  rw [h.base_eq]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (h.init hs) 2)
    (exp_pos _).le).trans
  rw [mul_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (h.pivot_full hf) (sq_nonneg |s|),sq_nonneg |s|]

theorem Branch.next (h : Branch k z t n) (hs : |s| ≤ 0.575) :
    |potential k z.1 * ξ k z t n s 0 - s| ≤ 0.000354*|s| := by
  rw [h.first_step hs]
  apply (h.displ_bound (phases k z) hs 1).trans
  apply (mul_le_mul_of_nonneg_right (h.second h.toPace)
    (by positivity : 0 ≤ 1.14*|s|)).trans
  linarith only [abs_nonneg s]

theorem Branch.local_deriv (h : Branch k z t n)
    (hf : 0.588168 ≤ spanSize (base k) (vals k z) 1) (hs : |s| ≤ 0.575)
    (hu : |u| ≤ |ξ k z t n s 0|) :
    |(potential k (z.1+u)-2)*ξ k z t n s 0| ≤ 2.02*|s| := by
  have hm : 0 ≤ growthBase k := le_trans (by norm_num) (growthBase_ge_four k h.kick)
  have hh := (Motion.step_bound h.kick z.1 u).trans (mul_le_mul_of_nonneg_left hu
    (by positivity))
  have ht := mul_le_mul_of_nonneg_right hh (abs_nonneg (ξ k z t n s 0))
  rw [← abs_mul,mul_assoc,← sq] at ht
  have h₁ := h.init_abs hf hs
  have h₂ := h.init_sq hf hs
  have he' := h.next hs
  generalize ξ k z t n s 0 = d at ht h₁ h₂ he' ⊢
  have he : |potential k z.1*d-s| ≤ 0.000354*|s| := by
    exact he'
  rw [show (potential k (z.1+u)-2)*d = (potential k (z.1+u)-potential k z.1)*d+
    (potential k z.1*d-s)+s-2*d by ring]
  apply (abs_sub ..).trans
  apply (add_le_add (abs_add_le ..) le_rfl).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl := mul_le_mul_of_nonneg_left hs (abs_nonneg s)
  rw [← sq] at hl
  linarith only [ht,he,abs_add_le ((potential k (z.1+u)-potential k z.1)*d)
    (potential k z.1*d-s),hl,h₁,h₂,abs_nonneg s]

theorem Branch.local_cubic (h : Branch k z t n)
    (hf : 0.588168 ≤ spanSize (base k) (vals k z) 1) (hs : |s| ≤ 0.575) :
    |rem k z.1 (ξ k z t n s 0) - phiSecond k z.1*(ξ k z t n s 0)^2/2| ≤
      0.00236*|s|^3 := by
  obtain ⟨u,hu,he⟩ := cubic k z.1 (ξ k z t n s 0)
  have hv := h.local_deriv hf hs hu
  have hd := h.init_abs hf hs
  have hp : (2*π)^2 ≤ 39.5 := by
    have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 2*π) (show 2*π ≤ 6.284 by
      linarith only [pi_lt_d4]) 2
    exact ht.trans (by norm_num)
  have hq : phiThird k (z.1+u) = -(2*π)^2*(potential k (z.1+u)-2) := by
    rw [phiThird,potential,add_sub_cancel_left]
    ring
  rw [hq] at he
  generalize ξ k z t n s 0 = d at he hv hd ⊢
  rw [show d^3*(-(2*π)^2*(potential k (z.1+u)-2)) =
    -(2*π)^2*((potential k (z.1+u)-2)*d)*d^2 by ring] at he
  have ha := congrArg abs he
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 6),abs_mul,abs_mul,abs_neg,
    abs_of_nonneg (sq_nonneg (2*π)),abs_pow] at ha
  have hh := mul_le_mul (mul_le_mul hp hv (abs_nonneg _) (by norm_num))
    (pow_le_pow_left₀ (abs_nonneg _) hd 2) (sq_nonneg _) (by positivity)
  linarith only [ha,hh,show 0 ≤ |s|^3 by positivity]

end StandardMapModerateThreshold.Steer

/-!
## The quadratic model for the moving cut
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (spanSize base vals slope)

variable {k s t : ℝ} {c b : ℕ → ℝ} {n : ℕ}

open Motion (rem Plane)

variable {z : Plane}
variable {u v : ℝ}

def amplitude (k : ℝ) (z : Plane) (t : ℝ) (n : ℕ) :=
  (2*π)^2*k/2 * slope (vals k z) t n ^ 2

def wave (z : Plane) := sine (liftProjection z).1

theorem Branch.amp (h : Branch k z t n)
    (hf : 0.588168 ≤ spanSize (base k) (vals k z) 1) : amplitude k z t n ∈ Set.Icc (0:ℝ) 0.862 := by
  have hk := h.kick
  refine ⟨by unfold amplitude; positivity,?_⟩
  have hv := Motion.second_constant hk
  rw [h.base_eq] at hv
  have hs := pow_le_pow_left₀ (abs_nonneg _) (h.slope_bound h.toRetained) 2
  rw [sq_abs] at hs
  apply (mul_le_mul (div_le_div_of_nonneg_right hv (by norm_num : (0:ℝ) ≤ 2)) hs
    (sq_nonneg _) (by positivity)).trans
  linarith only [(h.pivot_full hf)]

theorem wave_eq (z : Plane) : wave z = sin (2*π*z.1) := sine_coe z.1
theorem wave_bound (z : Plane) : |wave z| ≤ 1 := by rw [wave_eq]; exact abs_sin_le_one _

theorem Branch.quad_error (h : Branch k z t n)
    (hf : 0.588168 ≤ spanSize (base k) (vals k z) 1) (hs : |s| ≤ 0.575) :
    |phiSecond k z.1*(ξ k z t n s 0)^2/2 + wave z * amplitude k z t n * s^2| ≤
      0.000132*|s|^3 := by
  have he : wave z * amplitude k z t n * s^2 =
      -phiSecond k z.1*(slope (vals k z) t n*s)^2/2 := by
    rw [wave_eq,amplitude,phiSecond]; ring
  have hm := Motion.second_bound h.kick z.1
  rw [h.base_eq] at hm
  have hv := h.init hs
  have hg : |slope (vals k z) t n*s| ≤ pivot (base k) (vals k z)*|s| :=
    (abs_mul ..).le.trans (mul_le_mul_of_nonneg_right (h.slope_bound h.toRetained)
      (abs_nonneg _))
  have hd : |ξ k z t n s 0 - slope (vals k z) t n*s| ≤ pivot (base k) (vals k z)*(7.6e-05*s^2) :=
    h.linear _ hs
  rw [he]
  generalize ξ k z t n s 0 = u at hv hd ⊢
  generalize slope (vals k z) t n*s = v at hd hg ⊢
  rw [show phiSecond k z.1*u^2/2 + -phiSecond k z.1*v^2/2 =
      phiSecond k z.1/2 * ((u-v)*(u+v)) by ring,abs_mul,abs_div,abs_of_pos (by norm_num :
      (0:ℝ)<2),abs_mul]
  have hp := pivot_pos (base k) (vals k z)
  apply (mul_le_mul (div_le_div_of_nonneg_right hm (by norm_num))
    (mul_le_mul hd ((abs_add_le ..).trans (add_le_add hv hg)) (abs_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans
  rw [← sq_abs s]
  linarith only [mul_le_mul_of_nonneg_right (h.pivot_full hf) (show 0 ≤ |s|^3 by positivity),
    show 0 ≤ |s|^3 by positivity]

theorem Branch.bend (h : Branch k z t n)
    (hf : 0.588168 ≤ spanSize (base k) (vals k z) 1) (hs : |s| ≤ 0.575) :
    |along k z t n s-s + wave z*amplitude k z t n*s^2| ≤ 0.00250*|s|^3 := by
  rw [along_eq,add_sub_cancel_left]
  have hv := h.local_cubic hf hs
  have he := h.quad_error hf hs
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hv).1,(abs_le.mp hv).2,(abs_le.mp he).1,
    (abs_le.mp he).2,show 0 ≤ |s|^3 by positivity]

theorem Branch.wave_change (h : Branch k z t n)
    (hf : 0.588168 ≤ spanSize (base k) (vals k z) 1) (hs : |s| ≤ 0.575) :
    |wave (moved k z t n s) - wave z| ≤ 0.0041 := by
  have hk : 246 ≤ k := by
    have hh : 1554 ≤ growthBase k := h.size.trans_eq h.base_eq.symm
    unfold growthBase at hh
    linarith only [hh,mul_le_mul_of_nonneg_right pi_lt_d4.le h.kick]
  have he : k*(wave (moved k z t n s)-wave z) = along k z t n s-s +
      (potential k z.1 * ξ k z t n s 0-s) + s - 2*ξ k z t n s 0 := by
    rw [wave_eq,wave_eq,along_eq,rem,phi,phi]
    change k * (sin (2*π*(z.1+ξ k z t n s 0))-_)=_
    ring
  have hu := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hu
  apply le_of_mul_le_mul_left _ (show 0 < k by linarith only [hk])
  have hv := congrArg abs he
  rw [abs_mul,abs_of_nonneg h.kick] at hv
  rw [hv]
  apply abs_le.mpr
  have ha : |along k z t n s-s| ≤ 0.863*s^2 := by
    linarith only [h.along_estimate hs,mul_le_mul_of_nonneg_right
      (h.pivot_full hf) (sq_nonneg s),sq_nonneg s]
  obtain ⟨h₁,h₂⟩ := abs_le.mp ha
  obtain ⟨h₃,h₄⟩ := abs_le.mp (h.next hs)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (h.init_abs hf hs)
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hu,hk,hs,(abs_le.mp hs).1,(abs_le.mp hs).2]

def proxy (a b c s : ℝ) := s + b*(a - c*s^2)

theorem Branch.in_zone (h : Branch k z t n)
    (hf : 0.588168 ≤ spanSize (base k) (vals k z) 1) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 0.062) (hs : |s| ≤ 0.575)
    (hp : |proxy a (wave z) (amplitude k z t n) s| ≤ 0.4915) :
    along k z t n s ∈ zone k t n a z := by
  have hs' : |s| ≤ radius k z := by rw [radius,h.full_reach hf]; exact hs
  refine ⟨h.enter hs',?_⟩
  change |along k z t n s + a * wave (dest k z t n (along k z t n s))| < _
  rw [h.dest_eq (h.enter hs'),h.back hs']
  have hh := mul_le_mul_of_nonneg_left (h.wave_change hf hs) ha.1
  rw [← abs_of_nonneg ha.1,← abs_mul,abs_of_nonneg ha.1] at hh
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh
  obtain ⟨h₃,h₄⟩ := abs_le.mp (h.bend hf hs)
  have he := pow_le_pow_left₀ (abs_nonneg _) hs 3
  unfold proxy at hp
  exact abs_lt.mpr ⟨by linarith only [ha.2,h₁,h₃,he,(abs_le.mp hp).1],
    by linarith only [ha.2,h₂,h₄,he,(abs_le.mp hp).2]⟩

end StandardMapModerateThreshold.Steer
