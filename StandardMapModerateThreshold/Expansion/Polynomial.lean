module

public import StandardMapModerateThreshold.Expansion.Arm

/-!
# Derivatives in the common coordinate
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z t : ℝ} {i m h : ℕ}

namespace Arm

variable {B : ℝ} (u : Arm k B) {Z : ℂ}

theorem rate_norm (z : ℂ) : ‖u.rateZ z‖ = ‖vel (u.tapeZ z) (u.m+1)‖/B := by
  rw [rateZ,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos u.bp,u.slopeSign_abs,one_mul]

theorem rate_dist (z : ℂ) : ‖u.rateZ z - (u.ρ:ℂ)‖ =
    ‖vel (u.tapeZ z) (u.m+1) - vel (tapeC k u.x (u.y:ℂ)) (u.m+1)‖ / B := by
  rw [← rate_zero,← rate_real,rateZ,rateZ,Complex.ofReal_zero,tapeZ,tapeZ,arg_zero,← sub_div,← mul_sub,
    norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos u.bp,u.slopeSign_abs,one_mul]

theorem phase_deriv (h : ℝ) : HasStrictDerivAt u.phase (u.rate h) h := by
  have ha : HasStrictDerivAt u.realArg (u.side/B) h := by
    simpa only [realArg,mul_one] using!
      (((hasStrictDerivAt_id (𝕜 := ℝ) h).const_mul u.side).div_const B).const_add u.y
  convert (((Zoom.derivs k u.x (u.realArg h) (u.m+1)).1.comp h ha).const_mul u.orientation)
    using 1 <;> try rfl
  rw [rate,tapeAt,← u.orient_side]
  ring

theorem arg_deriv (z : ℂ) : HasDerivAt u.arg ((u.side:ℂ)/B) z := by
  simpa only [arg,mul_one] using!
    (((hasDerivAt_id' z).const_mul (u.side:ℂ)).div_const (B:ℂ)).const_add (u.y:ℂ)

theorem phaseZ_deriv (z : ℂ) : HasDerivAt u.phaseZ (u.rateZ z) z := by
  convert (((pos_deriv k u.x (u.arg z) (u.m+1)).1.comp z (u.arg_deriv z)).const_mul
    (u.orientation:ℂ)) using 1 <;> try rfl
  rw [rateZ,tapeZ,← u.orient_side,Complex.ofReal_mul]
  ring

theorem vel_diff (i : ℕ) :
    Differentiable ℂ (fun z => vel (u.tapeZ z) i) :=
  (seq_diff (C := u.tapeZ) (fun i => (tapeC_diff k u.x i).comp
    (fun z => (u.arg_deriv z).differentiableAt)) 1 0 i).1

theorem rateZ_diff : Differentiable ℂ u.rateZ :=
  ((u.vel_diff (u.m+1)).const_mul _).div_const _

theorem rate_cont : Continuous u.rate := by
  have ht : u.rate = fun t : ℝ => (u.rateZ t).re := by ext1; simp
  rw [ht]
  exact Complex.continuous_re.comp (u.rateZ_diff.continuous.comp Complex.continuous_ofReal)

theorem small_rate (hZ : u.ρ * ‖Z‖ ≤ 0.01001*M k) :
    ‖u.rateZ Z - (u.ρ:ℂ)‖ ≤ 34.2 * u.ρ^2 / M k * ‖Z‖ := by
  rw [← u.convert_norm] at hZ
  have hv := fast_real u.entry hZ
  rw [rate_dist]
  apply (div_le_div_of_nonneg_right hv u.bp.le).trans
  rw [norm_arg,ρ,V]
  apply le_of_eq
  ring

theorem rate_wide (hZ : u.ρ * ‖Z‖ ≤ 0.30*M k) :
    ‖u.rateZ Z‖ ≤ 3600 * u.ρ := by
  rw [← u.convert_norm] at hZ
  rw [rate_norm,ρ,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (fast_wide u.entry hZ) u.bp.le

theorem rate_lower (hZ : u.ρ * ‖Z‖ ≤ 0.025*M k) :
    0.08 * u.ρ ≤ ‖u.rateZ Z‖ := by
  rw [← u.convert_norm] at hZ
  rw [rate_norm,ρ,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (poles u.entry hZ).2 u.bp.le

theorem real_rate (hh : |t| ≤ 1.001 * turns k) :
    |u.rate t - u.ρ| ≤ 34.2 * u.ρ^2 / M k * |t| := by
  have hZ : u.ρ * ‖(t:ℂ)‖ ≤ 0.01001 * M k := by
    apply (mul_le_of_le_one_left (norm_nonneg _) u.maxρ).trans
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [turns_factor u.hi,hh]
  have ht := u.small_rate hZ
  rw [rate_real,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs] at ht
  exact ht

theorem real_coarse (hh : |t| ≤ 1.001 * turns k) :
    |u.rate t - u.ρ| ≤ 0.343*u.ρ^2 := by
  apply (u.real_rate hh).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (sizeP u.hi)]
  linarith only [mul_le_mul_of_nonneg_left (show |t| ≤ 0.01001*M k by
    linarith only [hh,turns_factor u.hi]) (sq_nonneg u.ρ),
    mul_nonneg (sizeP u.hi).le (sq_nonneg u.ρ)]

theorem speed_range (hh : |t| ≤ 1.001 * turns k) :
    u.rate t ∈ Icc (0.65*u.ρ) (1.35*u.ρ) := by
  have hs := abs_le.mp (u.real_coarse hh)
  have hm : u.ρ^2 ≤ u.ρ := by rw [sq]; exact mul_le_of_le_one_right u.posρ.le u.maxρ
  exact ⟨by linarith only [hs.1,hm,u.posρ],by linarith only [hs.2,hm,u.posρ]⟩

theorem rate_pos (hh : |t| ≤ 1.001 * turns k) :
    0 < u.rate t := (mul_pos (by norm_num) u.posρ).trans_le (u.speed_range hh).1

theorem S_limit : u.S/B * (M k) ≤ 2.25 * u.ρ := by
  rw [ρ,← mul_div_assoc,div_mul_eq_mul_div,mul_comm u.S]
  exact div_le_div_of_nonneg_right u.entry.fast u.bp.le

theorem S_step (hh : |t| ≤ 1.001*turns k) :
    u.S * |u.realArg t-u.y| ≤ 0.023 := by
  rw [real_size,← div_mul_eq_mul_div]
  have ht := mul_le_mul_of_nonneg_left (show |t| ≤ 0.01001*M k by
    linarith only [hh,turns_factor u.hi]) (div_pos u.sp u.bp).le
  linarith only [ht,u.S_limit,u.maxρ]

end Arm

end StandardMapModerateThreshold.Expansion

/-!
## Chebyshev estimates after scaling to a window of square-root length
-/

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x s t a b r : ℝ} {n : ℕ} {hk : 10000 ≤ K k}

def patch (k x : ℝ) := {t : ℝ | |t-x| ≤ turns k / 2}
def Centered (k x : ℝ) := |x| ≤ 0.501*turns k

theorem Centered.bound (hx : Centered k x) (ht : t ∈ patch k x) :
    |t| ≤ 1.001 * turns k := by
  unfold Centered at hx
  change |t-x| ≤ _ at ht
  linarith only [hx,ht,abs_sub_abs_le_abs_sub t x]

theorem center_shift {Z : ℂ} (hk : 10000 ≤ K k) (hx : Centered k x)
    (hr : 0 < r) (ha : r ≤ 1)
    (hz : ‖Z-(x:ℂ)‖ ≤ a*M k/r) : r*‖Z‖ ≤ (a+0.00501)*M k := by
  have hh := mul_le_mul_of_nonneg_left (norm_sub_norm_le Z (x:ℂ)) hr.le
  rw [Complex.norm_real,Real.norm_eq_abs] at hh
  have ht := (le_div_iff₀' hr).mp hz
  unfold Centered at hx
  linarith only [hh,ht,turns_factor hk,hx,mul_le_of_le_one_left (abs_nonneg x) ha]

variable {T p g : ℝ}

private theorem factors (hT : 100 ≤ T) (hr : 0 < r) (hr' : r ≤ 1)
    (hp : 0.01 ≤ p) (ha : p + 0.0001/p ≤ 4*a) (hg : 0 < g) (hg' : 0.005 < a)
    (hg'' : 2.01*a ≤ g*(a-0.005)) :
    1 ≤ p*T/r ∧ T/2 < a*T^2/r ∧
    T/2*(p*T/r+(p*T/r)⁻¹) ≤ 2*(a*T^2/r) ∧
    2.01 ≤ g*(1-T/2/(a*T^2/r)) := by
  have ht : 0 < T := by linarith only [hT]
  have ha' : 0 < a := by linarith only [hg']
  have hp' : 0 < p := by linarith only [hp]
  have hs : r ≤ 0.01*T := by linarith only [hT,hr']
  have hh := mul_lt_mul_of_pos_right hg' ht
  refine ⟨(one_le_div hr).mpr (hs.trans (mul_le_mul_of_nonneg_right hp ht.le)),?_,?_,?_⟩
  · rw [lt_div_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_left hs ht.le,mul_lt_mul_of_pos_right hh ht]
  · rw [inv_div]
    have he : r^2 ≤ 0.0001*T^2 := by linarith only [pow_le_pow_left₀ hr.le hs 2]
    have hj : p*p + 0.0001 ≤ 4*a*p := by
      rw [← le_sub_iff_add_le',div_le_iff₀ hp'] at ha
      linarith only [ha]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg T),he]
  · have hd : T/2/(a*T^2/r) ≤ 0.005/a := by
      field_simp
      linarith only [hs]
    apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_left hd 1) hg.le)
    field_simp
    linarith only [hg'']

variable {F : ℂ → ℂ}

theorem Disk.window (D : Disk F x (a*M k/r) b) (hk : 10000 ≤ K k) (hr : 0 < r) (hr' : r ≤ 1)
    (hp : 0.01 ≤ p) (ha : p + 0.0001/p ≤ 4*a) (hg : 0 < g) (hg' : 0.005 < a)
    (hg'' : 2.01*a ≤ g*(a-0.005)) (n : ℕ)
    (he : b*g/(p*turns k/r)^n ≤ s) :
    Approx (n-1) (fun t => (F (t:ℂ)).re) (patch k x) s := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := factors (turns_min hk) hr hr' hp ha hg hg' hg''
  rw [turns_sq hk] at h₂ h₃ h₄
  obtain ⟨P,hP,hf⟩ := D.chebyshev (half_pos (turns_pos hk)) h₂ h₁ h₃ n
  refine ⟨P,hP,fun t ht => (hf t ht).trans (le_trans ?_ he)⟩
  have hm := sub_pos.mpr ((div_lt_one D.rad).mpr h₂)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (zero_le_one.trans h₁) _)
  rw [div_mul_eq_mul_div,div_le_iff₀ hm,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₄ D.nn

private theorem short_error (hT : 100 ≤ T) (hr : 0 < r) (hr' : r ≤ 1) (hg : 0 ≤ g) :
    g*(T^2)^2/r^2*2.72/(0.078*T/r)^18 ≤ 0.00024*g/T^2 := by
  have ht : 0 < T := by linarith only [hT]
  have ht' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 12
  have he : r^16 ≤ 1 := pow_le_one₀ hr.le hr'
  field_simp
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hg
  linarith only [he,ht']

private theorem long_error (hT : 100 ≤ T) (hr : 0 < r) (hr' : r ≤ 1) :
    3600*r*2.06/(1.17*T/r)^6 ≤ 0.003*r/(T^2*T) := by
  have ht : 0 < T := by linarith only [hT]
  have ht' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 3
  have he : r^6 ≤ 1 := pow_le_one₀ hr.le hr'
  field_simp
  linarith only [he,ht']

theorem Disk.short (D : Disk F x (0.0199*M k/r) (g*(M k)^2/r^2))
    (hk : 10000 ≤ K k) (hr : 0 < r) (hr' : r ≤ 1) (hg : 0 ≤ g) :
    Approx 17 (fun t => (F (t:ℂ)).re) (patch k x) (0.00024*g/M k) := by
  have hh := short_error (turns_min hk) hr hr' hg
  rw [turns_sq hk] at hh
  exact D.window hk hr hr' (p := 0.078) (g := 2.72) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) 18 hh

theorem Disk.long (D : Disk F x (0.294*M k/r) (3600*r))
    (hk : 10000 ≤ K k) (hr : 0 < r) (hr' : r ≤ 1) :
    Approx 5 (fun t => (F (t:ℂ)).re) (patch k x) (0.003*r/(M k*turns k)) := by
  have hh := long_error (turns_min hk) hr hr'
  rw [turns_sq hk] at hh
  exact D.window hk hr hr' (p := 1.17) (g := 2.06) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) 6 hh

end StandardMapModerateThreshold.Expansion

/-!
## Approximating the terminal boundary correction
-/

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z t : ℝ} {m h : ℕ} {hk : 10000 ≤ K k}

namespace Arm

variable {B : ℝ} (u : Arm k B) {Z : ℂ}

def lastZ (z : ℂ) :=
  ((K k * B^2 : ℝ) : ℂ) / (vel (u.tapeZ z) (u.m+1) * vel (u.tapeZ z) u.m)

theorem in_small (hx : Centered k x) (hz : ‖Z-(x:ℂ)‖ ≤ 0.0199*M k/u.ρ) :
    u.V * ‖u.arg Z-(u.y:ℂ)‖ ≤ 0.025*M k := by
  rw [u.convert_norm]
  apply (center_shift u.hi hx u.posρ u.maxρ hz).trans
  exact mul_le_mul_of_nonneg_right (by norm_num) (sizeP u.hi).le

theorem terminal_diff (hx : Centered k x) (hz : ‖Z-(x:ℂ)‖ ≤ 0.0199*M k/u.ρ) :
    DifferentiableAt ℂ u.lastZ Z := by
  have hn := no_poles u.entry (u.in_small hx hz)
  exact (differentiableAt_const _).div
    ((u.vel_diff _ Z).mul (u.vel_diff _ Z)) (mul_ne_zero hn.2 hn.1)

private theorem scale_estimate {M K U V S D : ℝ} (hp : 0 < S) (hv : 0 < V) (hk : 0 < K)
    (hb : 0 < B) (hm : K ≤ M) (hr : V ≤ M*S)
    (hu : 0.982*S ≤ U) (hd : 0.08*V ≤ D) :
    K*B^2/(D*U) ≤ 13*M^2/(V/B)^2 := by
  have hm' := hk.trans_le hm
  calc
    _ ≤ M*B^2/((0.08*V)*(0.982*S)) :=
      div_le_div₀ (by positivity) (by gcongr) (by positivity)
        (mul_le_mul hd hu (by positivity) ((by positivity : 0 < 0.08*V).le.trans hd))
    _ ≤ _ := by
      field_simp
      linarith only [hr,hv]

theorem terminal_norm (hx : Centered k x) (hz : ‖Z-(x:ℂ)‖ ≤ 0.0199*M k/u.ρ) :
    ‖u.lastZ Z‖ ≤ 13*(M k)^2/u.ρ^2 := by
  have hl := poles u.entry (u.in_small hx hz)
  have hk : 0 < K k := by linarith only [u.hi]
  rw [lastZ,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact scale_estimate u.sp u.vp hk u.bp (by rw [M_eq]; linarith only)
    u.entry.lo hl.1 hl.2

theorem terminal_approx (hx : Centered k x) :
    Approx 17 (fun t => (u.lastZ t).re) (patch k x) (0.00312/M k) := by
  have hr := u.posρ
  have hm := sizeP u.hi
  have h : Disk u.lastZ x (0.0199*M k/u.ρ) (13*(M k)^2/u.ρ^2) :=
    ⟨by positivity,by positivity,fun _ => u.terminal_diff hx,fun _ => u.terminal_norm hx⟩
  simpa only [show (0.00024:ℝ)*13 = 0.00312 by norm_num] using
    h.short u.hi hr u.maxρ (by norm_num)

theorem rate_approx (hx : Centered k x) :
    Approx 5 u.rate (patch k x) (0.003*u.ρ/(M k*turns k)) := by
  have hr := u.posρ
  have hm := sizeP u.hi
  have h : Disk u.rateZ x (0.294*M k/u.ρ) (3600*u.ρ) := by
    refine ⟨by positivity,by positivity,fun z _ => u.rateZ_diff z,?_⟩
    intro z hz
    apply u.rate_wide
    exact (center_shift u.hi hx hr u.maxρ hz).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hm.le)
  simpa only [rate_real,Complex.ofReal_re] using h.long u.hi hr u.maxρ

def boundary (t : ℝ) := K k * B^2 * root k u.x (u.realArg t) (u.m+1)
def early (t : ℝ) := K k * B^2 * root k u.x (u.realArg t) u.m

theorem boundary_eq (hx : Centered k x) (ht : t ∈ patch k x) :
    u.boundary t = u.early t + (u.lastZ t).re := by
  have hh := hx.bound ht
  have h : u.V * ‖u.arg t - (u.y:ℂ)‖ ≤ 0.025*M k := by
    rw [convert_norm,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_of_le_one_left (abs_nonneg _) u.maxρ).trans
    linarith only [hh,turns_factor u.hi,sizeP u.hi]
  have hn := no_poles u.entry h
  have he := start_next hn.1 hn.2
  rw [arg_real] at he
  rw [boundary,early,root,root,he,Complex.add_re,mul_add,lastZ,tapeZ,arg_real]
  congr 1
  rw [← mul_one_div ((K k*B^2:ℝ):ℂ),Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

open Polynomial

theorem early_approx (hx : Centered k x) :
    Approx 17 u.early (patch k x) (0.000003/M k) := by
  have hp := u.bp
  have ht := turns_pos u.hi
  have hm := sizeP u.hi
  have hk : 0 < K k := by linarith only [u.hi]
  let w := 1.001 * turns k / B
  have hw : 0 < w := by unfold w; positivity
  have hs : u.S*w ≤ 0.023 := by
    have he := u.S_step (t := 1.001*turns k) (by rw [abs_of_pos (by positivity)])
    rw [real_size,abs_of_pos (by positivity),mul_div_assoc] at he
    exact he
  let R := Polynomial.C u.y + Polynomial.C (u.side/B)*X
  have hd : R.natDegree ≤ 1 := natDegree_add_le_of_degree_le (by simp)
    ((natDegree_C_mul_le _ _).trans natDegree_X.le)
  let Q := firstPoly k u.x u.y u.m
  refine ⟨Polynomial.C (K k*B^2) * Q.comp R, (natDegree_C_mul_le _ _).trans
    (natDegree_comp_le.trans ((Nat.mul_le_mul (first_degree _ _ _ _) hd).trans (by decide))),?_⟩
  intro t ht'
  have he : R.eval t = u.realArg t := by
    rw [realArg]; simp [R,div_mul_eq_mul_div]
  have ha : |u.realArg t - u.y| ≤ w := by
    rw [realArg,add_sub_cancel_left,abs_div,abs_mul,u.unit,one_mul,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hx.bound ht') hp.le
  have hc := first_error u.entry hw hs ha
  rw [eval_mul,eval_C,eval_comp,he,early,← mul_sub,abs_mul,abs_of_pos (by positivity)]
  apply (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ K k*B^2)).trans
  have ht' := turns_sq u.hi
  unfold w
  field_simp
  rw [ht']
  have hr : K k ≤ M k := by rw [M_eq]; linarith only
  linarith only [mul_le_mul_of_nonneg_right hr hm.le,sq_nonneg (M k)]

theorem boundary_approx (hx : Centered k x) :
    Approx 17 u.boundary (patch k x) (0.003123/M k) := by
  obtain ⟨P,hP,hp⟩ := u.early_approx hx
  obtain ⟨Q,hQ,hq⟩ := u.terminal_approx hx
  refine ⟨P+Q,natDegree_add_le_of_degree_le hP hQ,?_⟩
  intro t ht
  rw [eval_add,u.boundary_eq hx ht,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add (hp _ ht) (hq _ ht)).trans
  rw [← add_div]
  norm_num

end Arm

end StandardMapModerateThreshold.Expansion

/-!
## One common degree for the two signed boundary functions
-/

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x z t a : ℝ} {hk : 10000 ≤ K k}

namespace Arm

variable {B : ℝ} (u : Arm k B) {Z : ℂ}

open Polynomial

variable (v : Arm k B)

def shiftZ (z : ℂ) := ((8 / K k:ℝ):ℂ)/(u.rateZ z * v.rateZ z)
def shift (t : ℝ) := 8 / K k / (u.rate t*v.rate t)
def residual (a t : ℝ) := K k*B^2*a - u.boundary t - v.boundary t

theorem rate_floor (hx : Centered k x) (hz : ‖Z-(x:ℂ)‖ ≤ 0.0199*M k/1) :
    0.08 / turns k ≤ ‖u.rateZ Z‖ := by
  have ht := center_shift u.hi hx zero_lt_one le_rfl hz
  rw [one_mul] at ht
  have he : u.ρ * ‖Z‖ ≤ 0.025*M k := (mul_le_of_le_one_left (norm_nonneg _) u.maxρ).trans
    (ht.trans (mul_le_mul_of_nonneg_right (by norm_num) (sizeP u.hi).le))
  apply le_trans _ (u.rate_lower he)
  rw [div_le_iff₀ (turns_pos u.hi),mul_assoc]
  exact le_mul_of_one_le_right (by norm_num) u.minρ

theorem shift_disk (hx : Centered k x) :
    Disk (u.shiftZ v) x (0.0199*M k/1) (1*(M k)^2/1^2) := by
  have hm := sizeP u.hi
  have ht := turns_pos u.hi
  have hk : 0 < K k := by linarith only [u.hi]
  have hp : 0 < 0.08/turns k := by positivity
  refine ⟨by positivity,by positivity,?_,?_⟩
  · intro z hz
    exact (differentiableAt_const _).div ((u.rateZ_diff _).mul (v.rateZ_diff _))
      (mul_ne_zero (norm_pos_iff.mp (hp.trans_le (u.rate_floor hx hz)))
        (norm_pos_iff.mp (hp.trans_le (v.rate_floor hx hz))))
  intro z hz
  rw [shiftZ,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 / K k)
    (mul_pos hp hp) (mul_le_mul (u.rate_floor hx hz) (v.rate_floor hx hz) hp.le (norm_nonneg _))).trans
  rw [← sq,div_pow,turns_sq u.hi]
  field_simp
  linarith only [mul_le_mul (show (1:ℝ) ≤ K k by linarith only [u.hi]) (size_min u.hi)
    (by norm_num) hk.le]

theorem shift_approx (hx : Centered k x) : Approx 17 (u.shift v) (patch k x) (0.00024/M k) := by
  have he (t : ℝ) : (u.shiftZ v (t:ℂ)).re = u.shift v t := by
    rw [shiftZ,rate_real,rate_real,← Complex.ofReal_mul,← Complex.ofReal_div,Complex.ofReal_re,shift]
  simpa only [he,mul_one] using (u.shift_disk v hx).short u.hi zero_lt_one le_rfl zero_le_one

theorem residual_approx (a : ℝ) (hx : Centered k x) :
    Approx 17 (u.residual v a) (patch k x) (0.006246 / M k) := by
  obtain ⟨P,hP,hp⟩ := u.boundary_approx hx
  obtain ⟨Q,hQ,hq⟩ := v.boundary_approx hx
  refine ⟨Polynomial.C (K k*B^2*a)-P-Q,?_,?_⟩
  · exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (by rw [natDegree_C]; decide) hP)) hQ)
  intro t ht
  rw [eval_sub,eval_sub,eval_C,residual,sub_sub_sub_comm,sub_sub_sub_cancel_left]
  apply (abs_sub _ _).trans
  rw [abs_sub_comm (u.boundary t)]
  apply (add_le_add (hp _ ht) (hq _ ht)).trans
  rw [← add_div]
  norm_num

theorem signed_approx (a : ℝ) (hx : Centered k x) :
    Approx 17 (fun t => u.residual v a t + u.shift v t) (patch k x) (0.006486 / M k) := by
  obtain ⟨P,hP,hp⟩ := u.residual_approx v a hx
  obtain ⟨Q,hQ,hq⟩ := u.shift_approx v hx
  refine ⟨P+Q,natDegree_add_le_of_degree_le hP hQ,?_⟩
  intro t ht
  rw [eval_add,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add (hp _ ht) (hq _ ht)).trans
  rw [← add_div]
  norm_num

end Arm

end StandardMapModerateThreshold.Expansion
