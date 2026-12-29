module

public import StandardMapModerateThreshold.Comparable.Balance

/-!
# Normalization of the signed polynomial comparison
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Comparable

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter Motion Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y s t a r B d : ℝ} {u v : Arm k B}

structure Proxy (u v : Arm k B) (a x : ℝ) (P : Polynomial ℝ) : Prop where
  deg : P.natDegree ≤ 17
  bound : ∀ y ∈ patch k x, |P.eval y - (u.residual v a y + u.shift v y)| ≤ 0.006486 / M k

variable {P : Polynomial ℝ}

theorem Proxy.swap (h : Proxy u v a x P) : Proxy v u a x P := by
  refine ⟨h.deg,fun y hy => ?_⟩
  rw [Arm.residual,sub_right_comm,Arm.shift,mul_comm (v.rate _)]
  exact h.bound y hy

theorem free_swap (u v : Arm k B) (a x : ℝ) : free u v a x = free v u a x := by
  ext t
  exact ⟨fun ht y hy he => ht y hy (v.hit_swap u he),fun ht y hy he => ht y hy (u.hit_swap v he)⟩

theorem inv_close (hd : d ≤ 0.0002) (hr : |r-1| ≤ 0.0001*d) :
    0.999999 ≤ 1/r ∧ 1/r ≤ 1.000001 := by
  have hr' := abs_le.mp hr
  have hp : 0 < r := by linarith only [hr'.1,hd]
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [hr'.1,hr'.2,hd]

theorem product_close (hd : d ≤ 0.0002) (hs : |s-1| ≤ 0.0001*d) (ht : |t-1| ≤ 0.0001*d) :
    |1/s * (1/t)-1| ≤ 0.00001 := by
  obtain ⟨hs₁,hs₂⟩ := inv_close hd hs
  obtain ⟨ht₁,ht₂⟩ := inv_close hd ht
  exact abs_le.mpr ⟨by linarith only [mul_le_mul hs₁ ht₁ (by norm_num) (by linarith only [hs₁])],
    by linarith only [mul_le_mul hs₂ ht₂ (by linarith only [ht₁]) (by norm_num)]⟩

variable (F : Fit u x) (G : Fit v x)

def ratio (t : ℝ) := F.speed t / G.speed t

theorem corr_bound (hp : Proxy u v a x P) (ht : t ∈ patch k x) (hy : y ∈ patch k x)
    (h : |t-y| ≤ margin k) (ho : F.speed t ≤ G.speed t) :
    |(P.eval y-u.residual v a y)*F.speed t^2 - 4*eps k * ratio F G t| ≤ 0.008*eps k := by
  have hf := F.pos ht
  have hg := G.pos ht
  have hr : 0 < ratio F G t := div_pos hf hg
  have hm : ratio F G t ≤ 1 := (div_le_one hg).mpr ho
  have hk := eps_pos u.hi
  have he : |P.eval y-(u.residual v a y + u.shift v y)| ≤ 0.003243*eps k := by
    apply (hp.bound y hy).trans
    rw [div_eq_mul_one_div]; linarith only [eps_one u.hi]
  have hi := mul_le_mul he (pow_le_pow_left₀ hf.le (F.upper ht) 2)
    (sq_nonneg _) (by positivity)
  have hs := product_close (eps_max u.hi) (F.near_rate ht hy h) (G.near_rate ht hy h)
  have hj : |u.shift v y * F.speed t^2 - 4*eps k * ratio F G t| ≤ 0.00004*eps k := by
    have heq : u.shift v y * F.speed t^2 - 4*eps k * ratio F G t =
        4*eps k*ratio F G t*(1/(u.rate y/F.speed t)*(1/(v.rate y/G.speed t))-1) := by
      rw [Arm.shift,ratio,eps]
      have hu := u.rate_pos (F.center.bound hy)
      have hv := v.rate_pos (G.center.bound hy)
      field_simp
      ring
    rw [heq,abs_mul,abs_of_pos (by positivity : 0 < 4*eps k*ratio F G t)]
    apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_left hm hk.le]
  rw [show (P.eval y-u.residual v a y)*F.speed t^2 - 4*eps k * ratio F G t =
    (P.eval y-(u.residual v a y + u.shift v y))*F.speed t^2 +
      (u.shift v y * F.speed t^2 - 4*eps k * ratio F G t) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg (F.speed t))]
  linarith only [hi,hj,hk]

theorem normalize {c e C D : ℝ} (hc : c = 1 ∨ c = -1) (hs : 0 < s) (ht : 0 < t)
    (hx : C ≠ 0) (hy : D ≠ 0) (he : c*e ≤ 0) :
    1/(c*(C/s^2)) - (s/t)^2/(-c*(D/t^2)) +
      c*((e-(1/C + 1/D))*s^2) ≤ 0 := by
  convert mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg s) using 1
  rcases hc with rfl | rfl <;> field_simp <;> ring

theorem Fit.noise_coarse (ht : t ∈ patch k x) (hy : y ∈ patch k x)
    (h : |t-y| ≤ margin k) (hc : u.Contribution y a) :
    |F.noise t y a| ≤ 2.02*eps k := by
  have hd := eps_pos u.hi
  have hh := F.noise_bound ht hy h hc
  have hn := mul_le_mul_of_nonneg_right hc.coarse hd.le
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hh).1,hn,hd],
    by linarith only [(abs_le.mp hh).2,hn,hd]⟩

theorem Fit.noise_tight (ht : t ∈ patch k x) (hy : y ∈ patch k x)
    (h : |t-y| ≤ margin k) (hc : u.Contribution y a)
    (hw : 0.03 ≤ |cosine (F.phase t)|) (he : t ∉ exceptional u 113) :
    0.92*eps k ≤ F.noise t y a ∧ F.noise t y a ≤ 1.08*eps k := by
  have hd := eps_pos u.hi
  have hh := F.noise_bound ht hy h hc
  have hn := mul_le_mul_of_nonneg_right (F.tight ht hy h hc hw he) hd.le
  exact ⟨by linarith only [(abs_le.mp hh).1,hn,hd],
    by linarith only [(abs_le.mp hh).2,hn,hd]⟩

end StandardMapModerateThreshold.Comparable

/-!
## Restrictions on an enlarged hit with the wrong polynomial sign
-/

namespace StandardMapModerateThreshold.Comparable

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter Motion Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y t a r B p q d : ℝ} {u v : Arm k B}

def sensitive (c p : ℝ) := (c = 1 ∧ 0.742 ≤ p) ∨ (c = -1 ∧ p ≤ 0.667)

def defects (u v : Arm k B) := exceptional u 113 ∪ exceptional v 113

structure Restriction (u v : Arm k B) (t c p q r : ℝ) : Prop where
  lo : -0.0005 ≤ q
  hi : q ≤ r^2*p + 0.0019
  strict : t ∉ defects u v → sensitive c p → q < p

variable {P : Polynomial ℝ} {c : ℝ} (F : Fit u x) (G : Fit v x)

theorem normalized (hp : Proxy u v a x P) (ht : t ∈ patch k x) (hy : y ∈ patch k x)
    (h : |t-y| ≤ margin k) (ho : F.speed t ≤ G.speed t)
    (hc : c = 1 ∨ c = -1) (hh : u.Hit v a y) (he : c*P.eval y ≤ 0)
    (hp' : p = c*cosine (F.phase t)) (hq' : q = -c*cosine (G.phase t))
    (hl : 0.03 ≤ p) : Restriction u v t c p q (ratio F G t) := by
  obtain ⟨d,e,hd,he',hr⟩ := hh
  have hf := F.pos ht
  have hg := G.pos ht
  have hr' : 0 < ratio F G t := div_pos hf hg
  have hm : ratio F G t ≤ 1 := (div_le_one hg).mpr ho
  let S := c*(u.term y d / F.speed t^2)
  let T := -c*(v.term y e / G.speed t^2)
  let W := (P.eval y-u.residual v a y)*F.speed t^2
  have hs : S-p = c*F.noise t y d := by rw [hp',Fit.noise,mul_sub]
  have ht' : T-q = -c*G.noise t y e := by rw [hq',Fit.noise,mul_sub]
  have hw : |W - 4*eps k*ratio F G t| ≤ 0.008*eps k := corr_bound F G hp ht hy h ho
  have hca : |c| = 1 := by rcases hc with rfl|rfl <;> norm_num
  have hcn := abs_pos.mp (show 0 < |c| by rw [hca]; norm_num)
  have hpc : |p| = |cosine (F.phase t)| := by rw [hp',abs_mul,hca,one_mul]
  have hqc : |q| = |cosine (G.phase t)| := by rw [hq',abs_mul,abs_neg,hca,one_mul]
  have H : Balance (eps k) (ratio F G t) p q S T (c*W) := by
    refine ⟨eps_pos u.hi,eps_max u.hi,hr',hm,hl,
      (le_abs_self _).trans (hpc.trans_le (abs_cos_le_one _)),?_,?_,?_,?_,?_⟩
    · rw [hs,abs_mul,hca,one_mul]
      exact F.noise_coarse ht hy h hd
    · rw [ht',abs_mul,abs_neg,hca,one_mul]
      exact G.noise_coarse ht hy h he'
    · rw [abs_mul,hca,one_mul]
      have ha := eps_pos u.hi
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp hw).1,mul_pos ha hr',ha],
        by linarith only [(abs_le.mp hw).2,mul_le_mul_of_nonneg_left hm ha.le]⟩
    · exact mul_ne_zero (neg_ne_zero.mpr hcn) (div_ne_zero he'.nz (pow_ne_zero _ hg.ne'))
    · dsimp only [W]; rw [hr]
      exact normalize hc hf hg hd.nz he'.nz he
  refine ⟨H.coarse.1,H.coarse.2,?_⟩
  intro hu hv
  by_contra! hb
  have hr₁ := F.noise_tight ht hy h hd (hpc ▸ hl.trans (le_abs_self _)) (fun hx => hu (.inl hx))
  have hr₂ := G.noise_tight ht hy h he' (hqc ▸ (hl.trans hb).trans (le_abs_self _)) (fun hx => hu (.inr hx))
  apply (not_lt_of_ge hb)
  rcases hv with ⟨rfl,hu⟩|⟨rfl,hu⟩
  · exact H.up hu ((le_abs_self _).trans (hqc.trans_le (abs_cos_le_one _)))
      (by linarith only [hs,hr₁.2]) (by linarith only [ht',hr₂.2])
      (by linarith only [(abs_le.mp hw).1])
  exact H.down hu (by linarith only [hs,hr₁.1]) (by linarith only [ht',hr₂.1])

end StandardMapModerateThreshold.Comparable

/-!
## Uniform cosine thresholds in turns
-/

namespace StandardMapModerateThreshold.Comparable

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter Motion Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {z s t a b : ℝ} {j l : ℕ}

def parity (j : ℤ) : ℝ := (-1:ℝ)^j

theorem parity_sign (j : ℤ) : parity j = 1 ∨ parity j = -1 := by
  rw [parity,neg_one_zpow_eq_ite]; split <;> simp

theorem parity_succ (j : ℤ) : parity (j+1) = -parity j := by
  rw [parity,parity,zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0),zpow_one,mul_neg_one]

theorem cos_shift (z : ℝ) (j : ℤ) :
    cosine (z-(j:ℝ)/2) = parity j * cosine z := by
  rw [cosine,show 2*π*(z-(j:ℝ)/2) = 2*π*z-(j:ℝ)*π by ring,cos_sub_int_mul_pi]; rfl

theorem cos_other (z : ℝ) (j l : ℤ) :
    cosine (z-(j:ℝ)/2+0.5-(l:ℝ)) = -parity j * cosine z := by
  rw [cosine,show 2*π*(z-(j:ℝ)/2+0.5-(l:ℝ)) =
    (2*π*z-(j:ℝ)*π+π)-(l:ℝ)*(2*π) by ring,
    cos_sub_int_mul_two_pi,cos_add_pi,cos_sub_int_mul_pi,neg_mul]; rfl

theorem cos_abs (t : ℝ) : cosine |t| = cosine t := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,cosine,mul_neg,cos_neg]; rfl

theorem cos_reflect (t : ℝ) : cosine (1-t) = cosine t := by
  rw [show 1-t = -t+1 by ring,cos_turn,cosine,mul_neg,cos_neg]; rfl

theorem cos_anti (hs : 0 ≤ s) (ht : t ≤ 0.5) (h : s ≤ t) : cosine t ≤ cosine s :=
  cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_left ht pi_pos.le])
    (mul_le_mul_of_nonneg_left h (by positivity))

theorem cos_close (hs : |s| ≤ |t|) (ht : |t| ≤ 0.5) : cosine t ≤ cosine s := by
  rw [← cos_abs t,← cos_abs s]
  exact cos_anti (abs_nonneg _) ht hs

theorem sin_floor (ha : 0 ≤ a) (hb : a ≤ π/2 - 2*π*b) (hc : 0 ≤ b) :
    a - a^3/6 ≤ cosine b := by
  apply (sin_ge_sub_cube ha).trans
  have hn := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ a by linarith only [pi_pos,ha])
    (show π/2 - 2*π*b ≤ π/2 by have := mul_nonneg pi_pos.le hc; linarith only [this]) hb
  rwa [sin_pi_div_two_sub] at hn

theorem core_cos (hs : |s| ≤ 0.245) : 0.03 ≤ cosine s := by
  rw [← cos_abs s]
  apply le_trans _ (cos_anti (abs_nonneg _) (by norm_num) hs)
  apply le_trans _ (sin_floor (a:=0.031) (by norm_num) (by linarith only [pi_gt_d4]) (by norm_num))
  norm_num

theorem high_cos (hs : |s| ≤ 0.115) : 0.742 ≤ cosine s := by
  rw [← cos_abs s]
  apply le_trans _ (cos_anti (abs_nonneg _) (by norm_num) hs)
  apply le_trans _ (sin_floor (a:=0.848) (by norm_num) (by linarith only [pi_gt_d4]) (by norm_num))
  norm_num

theorem low_cos (hs : 0.135 ≤ |s|) (ht : |s| ≤ 0.5) : cosine s ≤ 0.667 := by
  rw [← cos_abs s]
  apply (cos_anti (by norm_num) ht hs).trans
  have he := cos_le_cos_of_nonneg_of_le_pi (show (0:ℝ) ≤ 0.848 by norm_num)
     (show 2*π*0.135 ≤ π by linarith only [pi_pos]) (by linarith only [pi_gt_d4])
  exact he.trans ((cos_le_one_sub_sq_div_two_add_pow_four _).trans (by norm_num))

theorem edge_cos (hs : 0.251 ≤ |s|) (ht : |s| ≤ 0.5) : cosine s < -0.0005 := by
  rw [← cos_abs s]
  apply lt_of_le_of_lt (cos_anti (by norm_num) ht hs)
  rw [cosine,show 2*π*0.251 = π/2 - (-(2*π*0.001)) by ring,cos_pi_div_two_sub,sin_neg]
  have hh := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ 0.006 by linarith only [pi_pos])
    (show 2*π*0.001 ≤ π/2 by linarith only [pi_pos]) (by linarith only [pi_gt_d4])
  linarith only [hh,sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 0.006)]

theorem mid_cos : 0.96^2 + 0.0019 < cosine 0.061 := by
  rw [cosine,mul_assoc,cos_two_mul' (π*0.061)] -- arrange the half angle
  have hh := sin_le (by positivity : 0 ≤ π*0.061)
  have hl := sin_nonneg_of_nonneg_of_le_pi
    (by positivity : 0 ≤ π*0.061) (by linarith only [pi_pos])
  linarith only [sin_sq_add_cos_sq (π*0.061),pow_le_pow_left₀ hl (show sin (π*0.061) ≤ 0.192 by
    linarith only [hh,pi_lt_d4]) 2]

theorem small_cos : 0.52^2 + 0.0019 < cosine 0.201 := by
  apply lt_of_lt_of_le _ (sin_floor (a:=0.30) (by norm_num)
    (by linarith only [pi_gt_d4]) (by norm_num))
  norm_num

theorem near_zero (hs : -0.245 ≤ s) (hst : s ≤ t) (ht : t ≤ 0)
    (he : cosine t ≤ cosine s + 0.0019) : t-s ≤ 0.011 := by
  by_contra! hh
  have ha : 0.034 ≤ -(2*π*t+2*π*s)/2 := by
    linarith only [mul_le_mul_of_nonneg_left (show 0.011 ≤ -(t+s) by linarith only [hh,ht])
      pi_pos.le,pi_gt_d4]
  have hb : 0.034 ≤ (2*π*t-2*π*s)/2 := by
    linarith only [mul_le_mul_of_nonneg_left hh.le pi_pos.le,pi_gt_d4]
  have hi : 0.033 ≤ sin 0.034 := (le_trans (by norm_num)
    (sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 0.034)))
  have h₁ := hi.trans (sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [pi_pos]) (by
      linarith only [mul_le_mul_of_nonneg_left hs pi_pos.le,
        mul_le_mul_of_nonneg_left hst pi_pos.le,pi_pos]) ha)
  have h₂ := hi.trans (sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [pi_pos]) (by
      linarith only [mul_le_mul_of_nonneg_left hs pi_pos.le,
        mul_le_mul_of_nonneg_left ht pi_pos.le,pi_pos]) hb)
  rw [neg_div,sin_neg] at h₁
  unfold cosine at he
  linarith only [he,cos_sub_cos (2*π*t) (2*π*s),
    mul_le_mul h₁ h₂ (by norm_num) (by linarith only [h₁])]

end StandardMapModerateThreshold.Comparable
