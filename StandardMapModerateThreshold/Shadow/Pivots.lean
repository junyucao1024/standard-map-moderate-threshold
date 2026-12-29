module

public import StandardMapModerateThreshold.Carry.Prefix

/-!
# Radius and cone bounds along the admissible part of an orbit
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Shadow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k : ℝ} {p : Plane} {i n : ℕ} {hk : 10000 ≤ K k}

def depth (k : ℝ) (p : Plane) (i : ℕ) := |vals k p i| / highScale k

def cutoff (i : ℕ) : ℝ :=
  if i = 0 then 350 else if i = 1 then 105 else if i < 8 then 16 else 12

structure Pass (k : ℝ) (p : Plane) (n : ℕ) : Prop where
  long : 8 ≤ n
  start : ∀ i < 9, i < n → cutoff i < depth k p i
  safe : ∀ i < n, 0.56 < depth k p i
  pairs : ∀ i, i+1 < n → min (depth k p i) (depth k p (i+1)) ≤ 12 →
    90 < max (depth k p i) (depth k p (i+1))
  endpt : ∀ i, i+1 = n → 12 < depth k p i

def cap (k : ℝ) (p : Plane) (n i : ℕ) : ℝ :=
  if i < n then
    if i = 0 then 1/100 else if i = 1 then 0.01 else if i < 8 then 1/12
    else if 90 < depth k p i then 1/80 else if 12 < depth k p i then 1/9 else 2
  else 0

def tol (i : ℕ) : ℝ :=
  if i = 0 then 0.00345 else if i < 8 then 0.0000345 * (1/12)^(i-1)
  else 0.00000000003 * (0.2)^(i-8)

theorem tol_pos (i : ℕ) : 0 < tol i := by unfold tol; split_ifs <;> positivity

theorem tol_tail (hi : 8 ≤ i) : tol i ≤ 0.00000000003 := by
  rw [tol,ite_eq_right (by omega),ite_eq_right (by omega)]
  exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

theorem tol_after (hi : 2 ≤ i) : tol i ≤ 0.000003 := by
  by_cases hl : i < 8
  · rw [tol,ite_eq_right (by omega),ite_eq_left hl]
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ i-1)) (by norm_num)) (by norm_num)
  exact (tol_tail (le_of_not_gt hl)).trans (by norm_num)

theorem cap_bound (k : ℝ) (p : Plane) (n i : ℕ) : cap k p n i ∈ Icc 0 2 := by
  unfold cap
  split_ifs <;> norm_num [mem_Icc]

theorem cap_pos (k : ℝ) (p : Plane) (hi : i < n) : 0 < cap k p n i := by
  rw [cap,ite_eq_left hi]
  split_ifs <;> norm_num

theorem Pass.no_weak (h : Pass k p n) (hi : i < n) (hu : depth k p i ≤ 12) : 9 ≤ i := by
  by_contra! he
  have hh := (h.start i he hi).trans_le hu
  unfold cutoff at hh
  split_ifs at hh <;> norm_num at hh

theorem Pass.next (h : Pass k p n) (hi : i < n) (hu : depth k p i ≤ 12) :
    cap k p n (i+1) ≤ 1/80 := by
  have hl := h.no_weak hi hu
  have ht : i+1 < n := lt_of_le_of_ne hi (fun he => hu.not_gt (h.endpt _ he))
  have hn := (lt_max_iff.mp (h.pairs i ht (min_le_of_left_le hu))).resolve_left
    (by linarith only [hu])
  rw [cap,ite_eq_left ht,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left hn]

theorem cap_regular (n : ℕ) (hu : 12 < depth k p i) : cap k p n i ≤ 1/9 := by
  unfold cap
  split_ifs <;> norm_num

theorem Pass.pair (h : Pass k p n) (i : ℕ) :
    cap k p n i * cap k p n (i+1) ≤ 0.025 := by
  by_cases ht : i+1 < n
  · rcases lt_or_ge 12 (depth k p i) with hu|hu
    · rcases lt_or_ge 12 (depth k p (i+1)) with hv|hv
      · exact (mul_le_mul (cap_regular n hu) (cap_regular n hv) (cap_bound _ _ _ _).1
          (by norm_num)).trans (by norm_num)
      have hn := h.no_weak ht hv
      have he := (lt_max_iff.mp (h.pairs i ht (min_le_of_right_le hv))).resolve_right
        (by linarith only [hv])
      rw [cap,ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_left he]
      linarith only [(cap_bound k p n (i+1)).2]
    exact (mul_le_mul (cap_bound _ _ _ _).2 (h.next (by omega) hu) (cap_bound _ _ _ _).1
      (by norm_num)).trans (by norm_num)
  simp only [cap,ite_eq_right ht,mul_zero]; norm_num

theorem depth_le (hk : 10000 ≤ K k) (p : Plane) (i : ℕ) :
    depth k p i ≤ |vals k p i| := div_le_self (abs_nonneg _) (scale_high hk)

theorem Pass.margin (h : Pass k p n) (hk : 10000 ≤ K k) (hi : i < n) :
    1 / cap k p n i + cap k p n (i+1) + 62840*tol i ≤ |vals k p i| := by
  apply le_trans _ (depth_le hk p i)
  have hh := (cap_bound k p n (i+1)).2
  rw [cap,ite_eq_left hi]
  rcases i with _|i
  · have hu := h.start 0 (by decide) hi
    norm_num [cutoff,tol] at hu ⊢
    linarith only [hu,hh]
  rcases i with _|i
  · have hu := h.start 1 (by decide) hi
    norm_num [cutoff,tol] at hu ⊢
    linarith only [hu,hh]
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  split
  next he =>
    have hu := h.start _ (by omega) hi
    rw [cutoff,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left he] at hu
    linarith only [hu,hh,tol_after (i := i+1+1) (by omega)]
  next he =>
    have ht := tol_tail (le_of_not_gt he)
    split
    next hu => linarith only [hu,hh,ht]
    split
    next hu => linarith only [hu,hh,ht]
    next hu => linarith only [h.next hi (le_of_not_gt hu),ht,h.safe _ hi]

end StandardMapModerateThreshold.Shadow

/-!
## Uniform upper bounds on the widths of the continued sections
-/

namespace StandardMapModerateThreshold.Shadow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k : ℝ} {p : Plane} {i j n : ℕ}

open Finset

theorem cap_zero (h : Pass k p n) : cap k p n 0 = 1/100 := by
  rw [cap,ite_eq_left (by have := h.long; omega),ite_eq_left rfl]

theorem cap_one (h : Pass k p n) : cap k p n 1 = 0.01 := by
  simp [cap,show 1 < n by have := h.long; omega]

theorem cap_mid (h : Pass k p n) (hl : 2 ≤ i) (hi : i < 8) : cap k p n i = 1/12 := by
  simp [cap,hi.trans_le h.long,show i ≠ 0 by omega,show i ≠ 1 by omega,hi]

theorem tol_step (hl : 1 ≤ i) (hu : i < 7) : tol (i+1) = 1/12 * tol i := by
  rw [tol,tol,ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by omega),
    ite_eq_left (by omega),show i+1-1 = i-1+1 by omega,pow_succ]
  ring

theorem tol_pair (hl : 8 ≤ i) : tol (i+2) = 0.04*tol i := by
  rw [tol,tol,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),show i+2-8 = i-8+2 by omega,pow_add]
  ring

theorem Pass.spread (h : Pass k p n) {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ i, f (i+1) ≤ cap k p n (i+1)*f i) (hu : f 0 ≤ tol 0*c) (i : ℕ) : f i ≤ tol i*c := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have step (j) (hj : j < i) : f (j+1) ≤ cap k p n (j+1) * (tol j*c) :=
      (he j).trans (mul_le_mul_of_nonneg_left (ih _ hj) (cap_bound _ _ _ _).1)
    have pair (j) (hj : j < i) : f (j+2) ≤ 0.025 * (tol j*c) := by
      apply (he _).trans
      apply (mul_le_mul_of_nonneg_left (step j hj) (cap_bound _ _ _ _).1).trans
      rw [← mul_assoc,mul_comm (cap _ _ _ (j+1+1))]
      exact mul_le_mul_of_nonneg_right (h.pair _) (mul_nonneg (tol_pos _).le hc)
    rcases i with _|i
    · exact hu
    rcases i with _|i
    · have hh := step 0 (by omega)
      norm_num [cap_one h,tol] at hh ⊢
      linarith only [hh]
    change f (i+2) ≤ tol (i+2)*c
    rcases lt_or_ge i 6 with hl|hl
    · have hh := step (i+1) (by omega)
      rw [cap_mid h (by omega) (by omega),← mul_assoc,← tol_step (by omega) (by omega)] at hh
      exact hh
    rcases lt_or_ge i 8 with hm|hm
    · interval_cases i
      · have hh := step 7 (by omega)
        rw [← mul_assoc] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (cap_bound _ _ _ _).2
          (tol_pos _).le).trans (by norm_num [tol])) hc)
      have hh := pair 7 (by omega)
      rw [← mul_assoc] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num [tol]) hc)
    rw [tol_pair hm,mul_assoc]
    exact (pair i (by omega)).trans (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (tol_pos _).le hc))

theorem tail_sum (n : ℕ) : (∑ i ∈ range n, 2 * tol (8+i)) ≤ 0.000000000075 := by
  have ht (i : ℕ) : tol (8+i) = 0.00000000003 * (0.2)^i := by
    simp [tol,show ¬8+i < 8 by omega]
  simp_rw [ht]
  rw [← mul_sum,← mul_sum,geom_sum_eq (by norm_num : (0.2:ℝ) ≠ 1) n]
  norm_num
  linarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 0.2) n]

theorem Pass.total (h : Pass k p n) :
    (∑ i ∈ range (n-1), cap k p n (i+1) * (62840 * tol (i+1))) ≤ 0.039 := by
  have hh : ∑ i ∈ range 7, cap k p n (i+1) * (62840 * tol (i+1)) ≤ 0.0385 := by
    have h0 (i : ℕ) (hi : i ∈ range 7) :
        cap k p n (i+1) = if i = 0 then 0.01 else 1/12 := by
      have := mem_range.mp hi
      split
      next he => subst i; exact cap_one h
      next he => exact cap_mid h (by omega) (by omega)
    rw [sum_congr rfl (fun i hi => congrArg (· * (62840 * tol (i+1))) (h0 i hi))]
    norm_num [sum_range_succ,tol]
  rw [show n-1 = 7+(n-8) by have := h.long; omega,sum_range_add]
  have ht : ∑ i ∈ range (n-8), cap k p n (7+i+1) * (62840 * tol (7+i+1)) ≤
      62840 * ∑ i ∈ range (n-8), 2 * tol (8+i) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [show 7+i+1 = 8+i by omega,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cap_bound _ _ _ _).2
      (tol_pos _).le) (by norm_num)
  linarith only [hh,ht,tail_sum (n-8)]

end StandardMapModerateThreshold.Shadow

/-!
## Comparison of two orbits at a fixed final phase
-/

namespace StandardMapModerateThreshold.Shadow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z s u v : ℝ} {p q w : Plane} {i j n : ℕ} {hk : 10000 ≤ K k}

def prev (k : ℝ) (p : Plane) (i : ℕ) := liftedOrbit k p.2 p.1 i

theorem phases_zero (k : ℝ) (p : Plane) : phases k p 0 = p.1 := rfl
theorem prev_zero (k : ℝ) (p : Plane) : prev k p 0 = p.2 := rfl
theorem prev_succ (k : ℝ) (p : Plane) (i : ℕ) : prev k p (i+1) = phases k p i := rfl
theorem phases_succ (k : ℝ) (p : Plane) (i : ℕ) :
    phases k p (i+1) = phi k (phases k p i) - prev k p i := rfl

def Near (k : ℝ) (p w : Plane) (n : ℕ) : Prop :=
  ∀ i < n, highScale k * |phases k w i - phases k p i| ≤ tol i * 0.5

def Along (k : ℝ) (p w : Plane) (n : ℕ) :=
  Near k p w n ∧ phases k w n = phases k p n

theorem near_refl (k : ℝ) (p : Plane) (n : ℕ) : Near k p p n := by
  intro i _
  rw [sub_self,abs_zero,mul_zero]
  exact mul_nonneg (tol_pos i).le (by norm_num)

theorem scale_pos (hk : 10000 ≤ K k) : 0 < highScale k :=
  zero_lt_one.trans_le (scale_high hk)

theorem change (hk : 10000 ≤ K k) (x y : ℝ) :
    |potential k y - potential k x| ≤ 62840 * (highScale k * |y-x|) :=
  (Zoom.second hk x y).trans_eq (by unfold highScale; ring)

theorem Near.change (h : Near k p w n) (hk : 10000 ≤ K k) (hi : i < n) :
    |vals k w i - vals k p i| ≤ 31420*tol i := by
  exact (Shadow.change hk _ _).trans ((mul_le_mul_of_nonneg_left (h _ hi)
    (by norm_num : (0:ℝ) ≤ 62840)).trans_eq (by ring))

theorem Pass.move (h : Pass k p n) (hk : 10000 ≤ K k) (hw : Near k p w n) (hi : i < n) :
    1 / cap k p n i + cap k p n (i+1) ≤ |vals k w i| := by
  have hh := abs_sub_abs_le_abs_sub (vals k p i) (vals k w i)
  rw [abs_sub_comm] at hh
  linarith only [h.margin hk hi,hw.change hk hi,hh,tol_pos i]

theorem secant (hk : 10000 ≤ K k) (hy : highScale k*|y-x| ≤ s)
    (hz : highScale k*|z-x| ≤ s) :
    (|potential k x| - 62840*s) * |y-z| ≤ |phi k y-phi k z| := by
  have ht (v : ℝ) (hv : v ∈ uIcc y z) : highScale k*|v-x| ≤ s := by
    have hl := scale_pos hk
    have h₁ := abs_le.mp ((le_div_iff₀' hl).mpr hy)
    have h₂ := abs_le.mp ((le_div_iff₀' hl).mpr hz)
    rw [← le_div_iff₀' hl,abs_le]
    constructor
    · rw [le_sub_iff_add_le]
      apply le_trans _ hv.1
      exact le_min (by linarith only [h₁.1]) (by linarith only [h₂.1])
    rw [sub_le_iff_le_add]
    exact hv.2.trans (max_le (by linarith only [h₁.2]) (by linarith only [h₂.2]))
  have hw : ∀ v ∈ uIcc y z, |potential k x|-62840*s ≤ |potential k v| := by
    intro v hv
    have hh := abs_sub_abs_le_abs_sub (potential k x) (potential k v)
    rw [abs_sub_comm] at hh
    linarith only [hh,Shadow.change hk x v,ht v hv]
  have he (a b : ℝ) (hab : a < b) (hs : Icc a b ⊆ uIcc y z) :
      (|potential k x|-62840*s)*|b-a| ≤ |phi k b-phi k a| := by
    obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope (phi k) (potential k) hab
      (Large.cont_phi k).continuousOn (fun _ _ => hasDerivAt_phi _ _)
    have hh := hw c (hs (Ioo_subset_Icc_self hc))
    rw [hc',abs_div,le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab.ne'))] at hh
    exact hh
  rcases lt_trichotomy y z with h|rfl|h
  · rw [abs_sub_comm,abs_sub_comm (phi k y)]
    exact he _ _ h (by rw [uIcc_of_le h.le])
  · simp
  exact he _ _ h (by rw [uIcc_comm,uIcc_of_le h.le])

theorem cone_step {u v c d e r : ℝ} (hr : 0 < r) (hu : 0 ≤ u)
    (ha : 1/r+c ≤ d) (hb : d*u ≤ e+v) (hc : e ≤ c*u) : u ≤ r*v := by
  have ht := (mul_le_mul_of_nonneg_right ha hu).trans hb
  rw [add_mul,one_div] at ht
  rw [← inv_mul_le_iff₀ hr]
  linarith only [ht,hc]

theorem Pass.wide_cone (h : Pass k p n) (hk : 10000 ≤ K k)
    (hw : ∀ i < n, highScale k * |phases k w i - phases k p i| ≤ tol i)
    (hq : ∀ i < n, highScale k * |phases k q i - phases k p i| ≤ tol i)
    (he : phases k w n = phases k q n) (hi : i ≤ n) :
    |phases k w i-phases k q i| ≤ cap k p n i * |prev k w i-prev k q i| := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [he,sub_self,abs_zero]
    exact mul_nonneg (cap_bound _ _ _ _).1 (abs_nonneg _)
  | of_succ i hi ih =>
    have hh := secant hk (hw i hi) (hq i hi)
    have ht : |phi k (phases k w i)-phi k (phases k q i)| ≤
        |phases k w (i+1)-phases k q (i+1)| + |prev k w i-prev k q i| := by
      rw [phases_succ,phases_succ,sub_sub_sub_comm]
      exact sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
    apply cone_step (cap_pos k p hi) (abs_nonneg _) _ (hh.trans ht) ih
    change _ ≤ |vals k p i| - _
    linarith only [h.margin hk hi]

theorem Near.wide (hw : Near k p w n) (i : ℕ) (hi : i < n) :
    highScale k * |phases k w i - phases k p i| ≤ tol i :=
  (hw _ hi).trans (by linarith only [tol_pos i])

theorem Pass.cone (h : Pass k p n) (hk : 10000 ≤ K k)
    (hw : Near k p w n) (hq : Near k p q n) (he : phases k w n = phases k q n) (hi : i ≤ n) :
    |phases k w i-phases k q i| ≤ cap k p n i * |prev k w i-prev k q i| :=
  h.wide_cone hk hw.wide hq.wide he hi

theorem Pass.join (h : Pass k p n) (hk : 10000 ≤ K k)
    (hp : Along k p w n) (hq : Along k q w n) : |p.1-q.1| ≤ 0.01*|p.2-q.2| := by
  have he (i) (hi : i < n) : highScale k * |phases k q i - phases k p i| ≤ tol i := by
    have hh := abs_sub_le (phases k q i) (phases k w i) (phases k p i)
    rw [abs_sub_comm (phases k q i) (phases k w i)] at hh
    linarith only [mul_le_mul_of_nonneg_left hh (scale_pos hk).le,hp.1 i hi,hq.1 i hi]
  have hh := h.wide_cone hk (near_refl k p n).wide he (hp.2.symm.trans hq.2) (Nat.zero_le n)
  rw [cap_zero h,show (1:ℝ)/100 = 0.01 by norm_num] at hh
  exact hh

theorem Pass.unique (h : Pass k p n) (hk : 10000 ≤ K k)
    (hw : Along k p w n) (hq : Along k p q n) (he : w.2 = q.2) : w.1 = q.1 := by
  have hh := h.cone hk hw.1 hq.1 (hw.2.trans hq.2.symm) (Nat.zero_le n)
  rw [prev_zero,prev_zero,he,sub_self,abs_zero,mul_zero] at hh
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)

theorem Pass.first (h : Pass k p n) (hk : 10000 ≤ K k) (hw : Along k p w n) :
    highScale k * |w.1-p.1| ≤ tol 0*|w.2-p.2| := by
  have hn := h.long
  have h₁ := h.cone hk hw.1 (near_refl _ _ _) hw.2 (by omega : 1 ≤ n)
  rw [cap_one h,prev_succ,prev_succ,phases_zero,phases_zero] at h₁
  let d := w.1-p.1
  have hs : highScale k * |d| ≤ 0.00345 * 0.5 := hw.1 0 (by omega)
  have hu := h.start 0 (by decide) (by omega)
  change (350:ℝ) < |potential k p.1|/highScale k at hu
  rw [lt_div_iff₀ (scale_pos hk)] at hu
  have hc : 0 ≤ k := (kick_pos (by linarith only [hk] : 1550 ≤ K k)).le
  have hr : |rem k p.1 d| ≤ 54.2*|d| := by
    apply (rem_bound hc p.1 d).trans
    have hh : 3.142*growthBase k * |d| ≤ 54.2 := by
      change M k/10000 * |d| ≤ _ at hs
      change 3.142*M k * |d| ≤ _
      linarith only [hs]
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  have he : potential k p.1*d =
      (phases k w 1-phases k p 1)+(w.2-p.2)-rem k p.1 d := by
    rw [rem,show p.1+d = w.1 by unfold d; abel]
    change _ = (phi k w.1-w.2-(phi k p.1-p.2))+_ - _
    abel
  have hv := (abs_sub ((phases k w 1-phases k p 1)+(w.2-p.2)) (rem k p.1 d)).trans
    (add_le_add (abs_add_le _ _) hr)
  rw [← he,abs_mul] at hv
  change _ ≤ 0.01 * |d| at h₁
  change highScale k * |d| ≤ 0.00345*_
  have ht := mul_le_mul_of_nonneg_right (scale_high hk) (abs_nonneg d)
  linarith only [ht,h₁,hv,mul_le_mul_of_nonneg_right hu.le (abs_nonneg d),abs_nonneg d]

theorem Pass.tight (h : Pass k p n) (hk : 10000 ≤ K k) (hw : Along k p w n) (hi : i < n) :
    highScale k * |phases k w i-phases k p i| ≤ tol i*|w.2-p.2| := by
  let f (j : ℕ) := if j < n then highScale k * |phases k w j-phases k p j| else 0
  have hf (j) : 0 ≤ f j := ite_nonneg (mul_nonneg (scale_pos hk).le (abs_nonneg _)) le_rfl
  have hl : f 0 ≤ tol 0*|w.2-p.2| := by
    rw [show f 0 = _ from ite_eq_left (show 0 < n by omega)]
    exact h.first hk hw
  have ht (j) : f (j+1) ≤ cap k p n (j+1)*f j := by
    by_cases he : j+1 < n
    · unfold f
      rw [ite_eq_left he,ite_eq_left (by omega),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h.cone hk hw.1 (near_refl _ _ _) hw.2 he.le) (scale_pos hk).le
    rw [show f (j+1) = 0 from ite_eq_right he]
    exact mul_nonneg (cap_bound _ _ _ _).1 (hf _)
  have hh := h.spread (abs_nonneg _) ht hl i
  rwa [show f i = _ from ite_eq_left hi] at hh

end StandardMapModerateThreshold.Shadow

/-!
## Backward continued fractions and the derivative of a level
-/

namespace StandardMapModerateThreshold.Shadow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k : ℝ} {p w : Plane} {i j n : ℕ} {hk : 10000 ≤ K k}

open Finset

def slope (c : ℕ → ℝ) (n i : ℕ) : ℝ :=
  if i < n then 1 / (c i - slope c n (i+1)) else 0
termination_by n-i

def pivot (c : ℕ → ℝ) (n i : ℕ) := c i - slope c n (i+1)

variable {c d : ℕ → ℝ}

theorem slope_end (c : ℕ → ℝ) (n : ℕ) : slope c n n = 0 := by
  rw [slope,ite_eq_right (lt_irrefl n)]

theorem slope_eq (c : ℕ → ℝ) (hi : i < n) : slope c n i = 1 / pivot c n i := by
  rw [slope,ite_eq_left hi]; rfl

def Secure (k : ℝ) (p : Plane) (n : ℕ) (c : ℕ → ℝ) :=
  ∀ i < n, 1/cap k p n i ≤ |pivot c n i|

theorem Pass.secure (h : Pass k p n) (hk : 10000 ≤ K k) (hw : Near k p w n) :
    Secure k p n (vals k w) := by
  let c := vals k w
  have hh (i) (hi : i ≤ n) : |slope c n i| ≤ cap k p n i ∧
      (i < n → 1/cap k p n i ≤ |pivot c n i|) := by
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [slope_end,abs_zero]
      exact ⟨(cap_bound _ _ _ _).1, fun h => ((lt_irrefl _) h).elim⟩
    | of_succ i hi ih =>
      have ht : 1/cap k p n i ≤ |pivot c n i| := by
        apply le_trans _ (abs_sub_abs_le_abs_sub _ _)
        change 1 / _ ≤ |vals k w i| - _
        linarith only [ih.1,h.move hk hw hi]
      refine ⟨?_,fun _ => ht⟩
      rw [slope_eq c hi,abs_div,abs_one]
      apply (one_div_le_one_div_of_le (div_pos one_pos (cap_pos _ _ hi)) ht).trans
      rw [one_div_one_div]
  exact fun i hi => (hh i hi.le).2 hi

theorem Secure.pos (h : Secure k p n c) (hi : i < n) : 0 < |pivot c n i| :=
  (div_pos one_pos (cap_pos _ _ hi)).trans_le (h i hi)

theorem Secure.inv (h : Secure k p n c) (hi : i < n) :
    pivot c n i * slope c n i = 1 := by
  rw [slope_eq _ hi,mul_div_cancel₀ _ (abs_pos.mp (h.pos hi))]

theorem Secure.bound (h : Secure k p n c) (hi : i < n) :
    |slope c n i| ≤ cap k p n i := by
  rw [slope_eq c hi,abs_div,abs_one]
  exact (one_div_le_one_div_of_le (div_pos one_pos (cap_pos _ _ hi)) (h i hi)).trans
    (by rw [one_div_one_div])

theorem Secure.product (h : Secure k p n c)
    (he : ∀ i < n, d (i+2) = c i*d (i+1)-d i) :
    d (n+1) = (∏ i ∈ range n, pivot c n i) * (d 1 - slope c n 0 * d 0) := by
  have hh (i) (hi : i ≤ n) : d (i+1) - slope c n i*d i =
      (∏ j ∈ range i, pivot c n j)*(d 1-slope c n 0*d 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [he i hi,prod_range_succ,mul_comm _ (pivot c n i),mul_assoc,← ih (by omega)]
      have ht := h.inv hi
      unfold pivot at ht ⊢
      linear_combination d i * ht
  simpa only [slope_end,zero_mul,sub_zero] using hh n le_rfl

theorem Secure.real (h : Secure k p n c) : (F c n).re = ∏ i ∈ range n, pivot c n i := by
  have hh := h.product (d := fun j => (P c j).re) (by intro i _; simp [P_succ,F_succ])
  simpa [P_succ,P_zero,F_zero] using hh

theorem Secure.imag (h : Secure k p n c) :
    (F c n).im = (F c n).re * (-slope c n 0) := by
  have hh := h.product (d := fun j => (P c j).im) (by intro i _; simp [P_succ,F_succ])
  rw [h.real]
  simpa [P_succ,P_zero,F_zero] using hh

theorem Secure.ne (h : Secure k p n c) : (F c n).re ≠ 0 := by
  rw [h.real]
  exact prod_ne_zero_iff.mpr fun _ hi => abs_pos.mp (h.pos (mem_range.mp hi))

end StandardMapModerateThreshold.Shadow
