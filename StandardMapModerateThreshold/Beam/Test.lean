module

public import StandardMapModerateThreshold.Beam.Polynomial

public import StandardMapModerateThreshold.Expansion.EndData
/-!
# Boundary solution two sites after a selected date
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y t a b r B : ℝ} {j m : ℕ} {hk : 1550 ≤ K k}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Zoom (coeff)
open Expansion (prev)

variable {h : ℕ} {v : ℝ} {Z : ℂ}

open Decay (speed)
open Expansion (root)
open Decay (old old_succ determinant speed_succ)
open Expansion (line_formula deviation)
open Trial (Wide)
open Match (tilt fall)
open Motion (line line_succ lag_succ)

variable {c : ℕ → ℝ}

structure End (c : ℕ → ℝ) (m : ℕ) (r : ℝ) : Prop where
  speed_ne : speed c m ≠ 0
  line_ne : line c r m ≠ 0
  lo : 0.0084 < |c m|
  prev : |old c m / speed c m| ≤ 0.247*|c m|
  next : |line c r (m+1) / line c r m| ≤ 0.25*|c m|
  beyond : |line c r (m+1) / line c r m| ≤ 1.6/|c (m+1)|
  more : 0.0084 < |c (m+1)|

theorem ends (hk : 1550 ≤ K k) (hw : Wide k c j) (ht : Slope.tip c j r)
    (hh : h < 2208) (hi : tilt c j 0.2) : End c (j+h) r := by
  have hf := forward hk hw hi (show h < 2212 by omega)
  have hb := Rhythm.tight_back hk hw ht (show h+1 ≤ 2208 by omega)
  have hv := nonzero hf
  have ha := lag_ne hb
  rw [← Nat.add_assoc,lag_succ] at ha
  have hs : |line c r (j+h+1)/line c r (j+h)| ≤ 1.35/|c (j+h+1)| := by
    rw [abs_div,div_le_iff₀ (abs_pos.mpr ha)]
    rw [fall,← Nat.add_assoc,lag_succ] at hb
    exact hb
  refine ⟨abs_pos.mp hv,ha,(hw.rows _ (by omega)).trans_le (raw hk _ _),?_,hs.trans ?_,hs.trans (div_le_div_of_nonneg_right (by norm_num) (abs_nonneg _)),?_⟩
  · rw [abs_div,div_le_iff₀ hv]; exact hf
  · rw [Nat.add_assoc,div_le_iff₀ (row_pos hk hw (by omega))]
    linarith only [pair hk hw (show h < 2211 by omega)]
  rw [Nat.add_assoc]
  exact (hw.rows _ (by omega)).trans_le (raw hk _ _)

theorem End.identity (h : End c m r) :
    (c m + deviation c m r) * (speed c m * line c r m) = 1 := by
  rw [deviation,line_succ]
  have hp := h.speed_ne
  have hq := h.line_ne
  field_simp
  linear_combination determinant c r m

theorem End.relative (h : End c m r) : |deviation c m r| ≤ 0.497*|c m| := by
  rw [deviation]
  apply (abs_sub _ _).trans
  rw [abs_neg]
  linarith only [h.prev,h.next]

theorem End.lower (h : End c m r) : 0.0042 ≤ |c m + deviation c m r| := by
  have hh := abs_sub_abs_le_abs_sub (c m) (-deviation c m r)
  rw [abs_neg,sub_neg_eq_add] at hh
  linarith only [hh,h.lo,h.relative]

theorem jump (c : ℕ → ℝ) (r : ℝ) (m : ℕ) :
    speed c (m+1+1)*line c r m - speed c m*line c r (m+1+1) = c (m+1) := by
  have h := determinant c r (m+1)
  rw [lag_succ,old_succ] at h
  rw [speed_succ _ (m+1),line_succ _ (m+1) _,old_succ,lag_succ]
  linear_combination c (m+1)*h

private theorem extract {u v p q r a d c : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hp : p = (r-a)*u) (he : d*(v*q) = 1) (hj : v*p-u*q = c) :
    r-a = c/(u*v) + 1/(d*v^2) := by
  have hd := left_ne_zero_of_mul_eq_one he
  rw [hp] at hj
  field_simp
  linear_combination d*v*hj + u*he

theorem End.extract (h : End (coeff k x y) (m+1+1) r) (hs : speed (coeff k x y) m ≠ 0) :
    r - root k x y m =
      coeff k x y (m+1) / (speed (coeff k x y) m*speed (coeff k x y) (m+1+1)) +
        1 / ((coeff k x y (m+1+1)+deviation (coeff k x y) (m+1+1) r) *
          speed (coeff k x y) (m+1+1)^2) :=
  Beam.extract hs h.speed_ne (line_formula k x y r m hs) h.identity (jump _ _ _)

namespace Arm

variable (u : Arm k B)
def regular (t r : ℝ) := End (u.tapeAt t) (u.m+1+1) r
def term (t r : ℝ) :=
  (u.tapeAt t (u.m+1+1)+deviation (u.tapeAt t) (u.m+1+1) r)/K k

theorem term_min (h : u.regular t r) : 0.0042/K k ≤ |u.term t r| := by
  rw [term,abs_div,abs_of_pos u.kp]
  exact div_le_div_of_nonneg_right (End.lower h) u.kp.le

theorem head_bounds (ht : |t| ≤ 18.02) :
    0.74*u.ρ ≤ |u.head t| ∧ |u.head t| ≤ 4*u.ρ := by
  have hh := u.head_range (Z:=(t:ℂ)) (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith only [ht])
  rwa [head_real,Complex.norm_real,Real.norm_eq_abs] at hh

theorem head_ne (ht : |t| ≤ 18.02) : u.head t ≠ 0 :=
  abs_pos.mp ((mul_pos (by norm_num) u.posρ).trans_le (u.head_bounds ht).1)

theorem speed_ne (ht : |t| ≤ 18.02) : speed (u.tapeAt t) u.m ≠ 0 := by
  intro he
  apply u.head_ne ht
  rw [head,prevRate,he,mul_zero,zero_div,mul_zero]

private theorem normalize {K M b B V S c d r a : ℝ} (hk : 0 < K) (hm : 0 < M)
    (hb : 0 < B) (hv : V ≠ 0) (hs : S ≠ 0) (hd : d ≠ 0) (h : |b| = 1)
    (he : r-a = c/(S*V)+1/(d*V^2)) :
    K*B^2*r-K*B^2*a =
      K*M*(c/K)/(M*(b*S/B)*(b*V/(K*B)))+
      1 / (K^2*(b*V/(K*B))^2*(d/K)) := by
  have h₁ : M*(b*S/B)*(b*V/(K*B)) = M*(S/B)*(V/(K*B)) := by
    rw [show M*(b*S/B)*(b*V/(K*B)) = b^2*(M*(S/B)*(V/(K*B))) by ring,
      ← sq_abs,h,one_pow,one_mul]
  rw [h₁,div_pow,mul_pow b,← sq_abs b,h,one_pow,one_mul,← mul_sub,he]
  field_simp

theorem row_eq (ht : |t| ≤ 18.02) (h : u.regular t r) :
    K k*B^2*r-u.early t = K k*M k*u.cu t/u.joint t +
      1/(K k^2*u.flux t^2*u.term t r) := by
  have hd := left_ne_zero_of_mul_eq_one (End.identity h)
  exact normalize u.kp (sizeP u.hi) u.bp (End.speed_ne h) (u.speed_ne ht)
    hd u.slopeSign_abs (End.extract h (u.speed_ne ht))

theorem cu_cap (t : ℝ) : |u.cu t| ≤ 1.002 := by
  have he : |u.tapeAt t (u.m+1)| ≤ K k + 2 :=
    v_le (kick_pos u.hi).le _ _
  rw [cu,abs_div,abs_of_pos u.kp,div_le_iff₀ u.kp]
  linarith only [he,u.hi]

theorem flux_eq (t : ℝ) : u.flux t = u.cu t * u.rate t - u.prevRate t/K k := by
  have he := u.flux_formula t
  rw [flux_real,cu_real,rate_real,head_real,head] at he
  have hm := sizeP u.hi
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_div,← Complex.ofReal_sub,
    Complex.ofReal_inj,mul_div_mul_left _ _ hm.ne'] at he
  exact he

theorem prev_bound (ht : |t| ≤ 18.02) : |u.prevRate t| ≤ 0.0026*u.ρ := by
  have hp := mul_le_mul_of_nonneg_right (size_min u.hi) (abs_nonneg (u.prevRate t))
  have he := (u.head_bounds ht).2
  rw [head,abs_mul,abs_of_pos (sizeP u.hi)] at he
  linarith only [hp,he,u.posρ]

theorem flux_bound (ht : |t| ≤ 18.02) : |u.flux t| ≤ 2.12*u.ρ := by
  rw [flux_eq]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (u.rate_pos ht),abs_div,abs_of_pos u.kp]
  have he := mul_le_mul (u.cu_cap t) (u.rate_range ht).2 (u.rate_pos ht).le (by norm_num)
  have hf := div_le_div_of_nonneg_left (abs_nonneg (u.prevRate t)) (by norm_num : (0:ℝ) < 2)
    (le_trans (by norm_num) u.hi)
  linarith only [he,hf,u.prev_bound ht,u.posρ]

theorem joint_bound (ht : |t| ≤ 18.02) : |u.joint t| ≤ 26 := by
  have hh := u.head_cap (Z:=(t:ℂ)) (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith only [ht])
  rw [head_real,Complex.norm_real,Real.norm_eq_abs] at hh
  rw [joint,abs_mul]
  exact (mul_le_mul hh
    ((u.flux_bound ht).trans (by linarith only [u.maxρ] : 2.12*u.ρ ≤ 6.36))
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

end Arm
end StandardMapModerateThreshold.Beam

/-!
## Controlling the detector at matched boundary conditions
-/

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x z t a b r s B : ℝ} {n : ℕ} {hk : 1550 ≤ K k}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt

variable {h l : ℕ} {v : ℝ}

namespace Arm

variable (u : Arm k B)

theorem small_lower (hK : K k ≤ 10000) : 0.017 ≤ u.ρ := by
  have hm : ratioLimit k ≤ 58 := by
    have he := ratioLimit_sq u.hi
    rw [M_eq] at he
    nlinarith only [hK,he]
  linarith only [mul_le_mul_of_nonneg_left hm u.posρ.le,u.minρ,u.posρ]

def Guard (t : ℝ) := 0.00001 ≤ |u.flux t|

theorem Guard.ne {w : Arm k B} (h : w.Guard t) : w.flux t ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<0.00001) h)

theorem joint_lo (hK : K k ≤ 10000) (ht : |t| ≤ 18.02) (hg : u.Guard t) :
    6e-8 ≤ |u.joint t| := by
  rw [joint,abs_mul]
  have he : 0.006 ≤ |u.head t| := by linarith only [(u.head_bounds ht).1,u.small_lower hK]
  exact le_trans (by norm_num) (mul_le_mul he (show 0.00001 ≤ |u.flux t| from hg)
    (by norm_num) (abs_nonneg _))

theorem term_ne (he : u.regular t r) : u.term t r ≠ 0 :=
  abs_pos.mp ((div_pos (by norm_num) u.kp).trans_le (u.term_min he))

theorem row_bound (hK : K k ≤ 10000) (ht : |t| ≤ 18.02) (hg : u.Guard t)
    (he : u.regular t r) : |K k*B^2*r-u.early t| ≤ 5e17 := by
  rw [u.row_eq ht he]
  apply (abs_add_le _ _).trans
  have hm : M k ≤ 10004 := by rw [M_eq]; linarith only [hK]
  have hf : 1e-10 ≤ |u.flux t|^2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (show 0.00001 ≤ |u.flux t| from hg) 2)
  have hs : 4e-7 ≤ |u.term t r| := by
    apply le_trans _ (u.term_min he)
    rw [le_div_iff₀ u.kp]; linarith only [hK]
  have hh := u.joint_lo hK ht hg
  have hp := u.kp
  rw [abs_div,abs_div,abs_mul,abs_mul,abs_of_pos hp,abs_of_pos (sizeP u.hi),
    abs_one,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos hp]
  apply (add_le_add (b := (2e15 : ℝ)) (d := (1e11 : ℝ)) _ _).trans (by norm_num)
  · rw [div_le_iff₀ (by linarith only [hh] : 0 < |u.joint t|)]
    have hw := mul_le_mul (mul_le_mul hK hm (sizeP u.hi).le (by norm_num))
      (u.cu_cap t) (abs_nonneg _) (by norm_num)
    linarith only [hh,hw]
  · have hl := mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by norm_num) u.hi 2) hf
      (by norm_num) (sq_nonneg _)) hs (by norm_num) (by positivity)
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hl)]
    linarith only [hl]

end Arm

variable (u v : Arm k B)

def Hit (a t : ℝ) := ∃ r s, r+s=a ∧ u.regular t r ∧ v.regular t s

theorem initial_eq (ht : |t| ≤ 18.02) (hr : u.regular t r) (hs : v.regular t s) :
    initial u v (r+s) t =
      (K k*M k*u.cu t/u.joint t + 1/(K k^2*u.flux t^2*u.term t r)) +
      (K k*M k*v.cu t/v.joint t + 1/(K k^2*v.flux t^2*v.term t s)) := by
  rw [← u.row_eq ht hr,← v.row_eq ht hs,initial,mul_add]
  abel

theorem tight_detector (hK : K k ≤ 10000) (hx : Centered x) (a : ℝ) {d : ℝ} (hd : |d| ≤ 64)
    (hn : exponent u v + 98 ≤ 0.89*n) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 100+n ∧ ∀ t ∈ patch x, u.Guard t → v.Guard t →
      Hit u v a t → |P.eval t - signal u v a d t| ≤ 1e-19 := by
  obtain ⟨P,hP,h⟩ := detector u v hK hx a hd hn
  refine ⟨P,hP,fun t ht hu hv he => h t ht ?_ ?_⟩
  · obtain ⟨r,s,rfl,hr,hs⟩ := he
    have hi := hx.bound ht
    rw [initial_eq u v hi hr hs,← u.row_eq hi hr,← v.row_eq hi hs]
    exact (abs_add_le _ _).trans ((add_le_add (u.row_bound hK hi hu hr)
      (v.row_bound hK hi hv hs)).trans (by norm_num))
  · rw [weight,abs_mul]
    exact (mul_le_mul (u.joint_bound (hx.bound ht)) (v.joint_bound (hx.bound ht))
      (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem hit_detector (hK : K k ≤ 10000) (hx : Centered x) (a : ℝ) {d : ℝ} (hd : |d| ≤ 64)
    (hn : exponent u v + 98 ≤ 0.89*n) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 100+n ∧ ∀ t ∈ patch x, u.Guard t → v.Guard t →
      Hit u v a t → |P.eval t - signal u v a d t| ≤ 2e-19 := by
  obtain ⟨P,hP,h⟩ := tight_detector u v hK hx a hd hn
  exact ⟨P,hP,fun t ht hu hv he => (h t ht hu hv he).trans (by norm_num)⟩

private theorem combine {k l X Y h g z w p q d : ℝ} (hk : 0 < k)
    (hh : h ≠ 0) (hg : g ≠ 0) (hx : X ≠ 0) (hy : Y ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    (k*l*z/(h*X)+1/(k^2*X^2*p)+(k*l*w/(g*Y)+1/(k^2*Y^2*q)))*((h*X)*(g*Y))+
      (d/k^3*(h*g)-k*l*(z*(g*Y)+w*(h*X))) =
        ((h*X)*(g*Y))/k^2 * (1/(X^2*p) + 1/(Y^2*q) + d/(k*X*Y)) := by
  field_simp
  ring

theorem signal_eq (ht : |t| ≤ 18.02) (hu : u.Guard t) (hv : v.Guard t)
    (hr : u.regular t r) (hs : v.regular t s) (d : ℝ) :
    signal u v (r+s) d t = weight u v t / K k^2 *
      (1/(u.flux t^2*u.term t r) + 1/(v.flux t^2*v.term t s) + d/(K k*u.flux t*v.flux t)) := by
  rw [signal,initial_eq u v ht hr hs,weight,free,Arm.joint,Arm.joint]
  exact combine u.kp (u.head_ne ht) (v.head_ne ht) hu.ne hv.ne
    (u.term_ne hr) (v.term_ne hs)

end StandardMapModerateThreshold.Beam
