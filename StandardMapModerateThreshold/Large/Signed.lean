module

public import StandardMapModerateThreshold.Large.Period

/-!
# End correction for an arbitrary arc

A short interval next to a cosine extremum costs at most the linear
allowance. This leaves a single correction on each of the two ends.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Large

open Real Set MeasureTheory intervalIntegral OAI.StandardMapEntropy Low
variable {k x a b c : ℝ}

private def Edge (c : ℝ) := ∀ x, |cos (2*π*x)| = |cos (2*π*(x-c))|

private theorem zero_edge : Edge 0 := fun _ => by rw [sub_zero]
private theorem half_edge : Edge (1/2) := fun x => by
  rw [show 2*π*(x-1/2)=2*π*x-π by ring,cos_sub_pi,abs_neg]
private theorem unit_edge : Edge 1 := fun x => by
  rw [mul_sub,mul_one,cos_sub_two_pi]

private theorem short_point (hk : 1550 ≤ K k) (h : Edge c) (hx : |x-c| ≤ 0.2) :
    scale k * weight k x ≤ 6.43 := by
  have ht : |2*π*(x-c)| ≤ 1.26 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    exact (mul_le_mul (by linarith only [pi_lt_d2] : 2*π ≤ 6.3) hx
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hs
  have hb : 0.2 ≤ |cos (2*π*x)| := by
    rw [h x]
    exact le_trans (by linarith only [one_sub_sq_div_two_le_cos (x:=2*π*(x-c)),hs])
      (le_abs_self _)
  have hp := mul_le_mul_of_nonneg_left hb (by linarith only [hk] : 0 ≤ K k)
  rw [← abs_of_pos (by linarith only [hk] : 0 < K k),← abs_mul,
    show K k*cos (2*π*x) = V k x-2 by rw [V_eq]; ring] at hp
  rw [weight,W,mul_one_div,div_le_iff₀ (by positivity)]
  have he : |V k x-2| ≤ |V k x|+2 := (abs_sub _ _).trans (by norm_num)
  linarith only [hp,le_abs_self (K k),he,le_max_right 1 |V k x|,hk,scale_le k]

private theorem anchored (hk : 1550 ≤ K k) (e : Arc k a b) (h : Edge a ∨ Edge b) :
    scale k * (∫ x in a..b, weight k x) ≤ 6.43*(b-a)+1.621 := by
  rcases le_total 0.2 (b-a) with hl|hl
  · linarith only [e.period_half hk,hl]
  have he := integral_mono_on (μ:=volume) e.le
    (((weight_cont k).intervalIntegrable _ _).const_mul (scale k))
    (intervalIntegrable_const (c:=(6.43:ℝ))) (by
      intro x hx
      rcases h with h|h <;> exact short_point hk h (by rw [abs_le]; constructor <;>
        linarith only [hx.1,hx.2,hl]))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at he
  linarith only [he]

private theorem link (k a b c : ℝ) :
    scale k * (∫ x in a..b, weight k x) + scale k * (∫ x in b..c, weight k x) =
      scale k * (∫ x in a..c, weight k x) := by
  rw [← mul_add,integral_add_adjacent_intervals
    ((weight_cont k).intervalIntegrable _ _) ((weight_cont k).intervalIntegrable _ _)]

private theorem tail (hk : 1550 ≤ K k) (ha : a ∈ Icc (0:ℝ) 1) :
    scale k * (∫ x in a..1, weight k x) ≤ 6.43*(1-a)+1.621 := by
  rcases le_total a (1/2) with h|h
  · have he := anchored hk ((first_arc_above hk).sub h
      (Icc_subset_Icc_left ha.1)) (.inr half_edge)
    linarith only [he,link k a (1/2) 1,(second_arc_above hk).period_half hk]
  exact anchored hk ((second_arc_above hk).sub ha.2 (Icc_subset_Icc_left h)) (.inr unit_edge)

private theorem front (hk : 1550 ≤ K k) (hb : b ∈ Icc (0:ℝ) 1) :
    scale k * (∫ x in (0:ℝ)..b, weight k x) ≤ 6.43*b+1.621 := by
  rcases le_total (1/2) b with h|h
  · have he := anchored hk ((second_arc_above hk).sub h
      (Icc_subset_Icc_right hb.2)) (.inl half_edge)
    linarith only [he,link k 0 (1/2) b,(first_arc_above hk).period_half hk]
  simpa using anchored hk ((first_arc_above hk).sub hb.1 (Icc_subset_Icc_right h)) (.inl zero_edge)

private theorem inside (hk : 1550 ≤ K k) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    scale k * (∫ x in a..b, weight k x) ≤ 6.43*(b-a)+3.242 := by
  rcases le_total a (1/2) with h|h
  · rcases le_total (1/2) b with h'|h'
    · have h₁ := anchored hk ((first_arc_above hk).sub h (Icc_subset_Icc_left ha)) (.inr half_edge)
      have h₂ := anchored hk ((second_arc_above hk).sub h' (Icc_subset_Icc_right hb)) (.inl half_edge)
      linarith only [h₁,h₂,link k a (1/2) b]
    linarith only [((first_arc_above hk).sub hab (Icc_subset_Icc ha h')).period_half hk,hab]
  linarith only [((second_arc_above hk).sub hab (Icc_subset_Icc h hb)).period_half hk,hab]

private theorem block_shift (k a b : ℝ) (n : ℤ) :
    (∫ x in a+n..b+n, weight k x) = ∫ x in a..b, weight k x := by
  have hh := (weight_periodic k).zsmul n
  rw [zsmul_eq_mul,mul_one] at hh
  rw [← integral_comp_add_right]
  simp_rw [hh _]

theorem weight_interval (hk : 1550 ≤ K k) (hab : a ≤ b) :
    scale k * (∫ x in a..b, weight k x) ≤ 6.43*(b-a)+3.242 := by
  let u := Int.fract a
  let v := Int.fract b
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg a,(Int.fract_lt_one a).le⟩
  have hv : v ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg b,(Int.fract_lt_one b).le⟩
  have h₁ : u+⌊a⌋=a := Int.fract_add_floor a
  have h₂ : v+⌊b⌋=b := Int.fract_add_floor b
  rcases (Int.floor_mono hab).eq_or_lt with he|he
  · rw [he] at h₁
    have hp := block_shift k u v ⌊b⌋
    rw [h₁,h₂] at hp
    rw [hp]
    linarith only [inside hk hu.1 (by linarith only [h₁,h₂,hab] : u ≤ v) hv.2,h₁,h₂]
  let n := (⌊b⌋-⌊a⌋-1).toNat
  have hn : (1:ℝ)+⌊a⌋+n=⌊b⌋ := by
    exact_mod_cast (show (1:ℤ)+⌊a⌋+n=⌊b⌋ by unfold n; omega)
  have hs := weight_blocks hk (1+⌊a⌋) n
  rw [hn] at hs
  have hp := block_shift k u 1 ⌊a⌋
  have hq := block_shift k 0 v ⌊b⌋
  rw [h₁] at hp
  rw [zero_add,h₂] at hq
  have ht := link k a (1+⌊a⌋) ⌊b⌋
  have hf := link k a ⌊b⌋ b
  rw [hp] at ht
  rw [hq] at hf
  linarith only [ht,hf,tail hk hu,front hk hv,h₁,h₂,hn,hs]

theorem weight_interval_abs (hk : 1550 ≤ K k) (a b : ℝ) :
    scale k * |∫ x in a..b, weight k x| ≤ 6.43*|b-a|+3.242 := by
  rcases le_total a b with h|h
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg (f := weight k) h fun _ _ => (W_pos _).le),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact weight_interval hk h
  rw [integral_symm,abs_neg,abs_of_nonneg (intervalIntegral.integral_nonneg (f := weight k) h
    fun _ _ => (W_pos _).le),abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  exact weight_interval hk h

end StandardMapModerateThreshold.Large

/-!
## One-sided arcs and the varying weight

The potential and its derivative have constant signs on a one-sided
arc. Either direction of monotonicity is allowed. The squared weight
appears after absorbing the Jacobian of the phase recurrence.
-/

namespace StandardMapModerateThreshold.Large

open Real Set MeasureTheory intervalIntegral OAI.StandardMapEntropy Low

structure SignedArc (k a b : ℝ) : Prop extends Arc k a b where
  side : FixedSign (V k) a b

def density (k t p : ℝ) := weight k p * weight k (phi k p-t)

def ripple (k t p : ℝ) :=
  scale k * (weight k (phi k p-t)*A k p) - 6.43*A k p

variable {k a b l r : ℝ}

theorem weight_nonneg (k x : ℝ) : 0 ≤ weight k x := (W_pos _).le

theorem weight_A (k x : ℝ) : W (A k x) = weight k x := by simp [W,A,weight]

theorem weight_eq {x : ℝ} (h : 1 ≤ A k x) : weight k x = 1/A k x := W_of_one h

theorem density_nonneg (k t p : ℝ) : 0 ≤ density k t p :=
  mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _)

theorem density_cont (k t : ℝ) : Continuous (density k t) :=
  (weight_cont k).mul ((weight_cont k).comp ((cont_phi k).sub continuous_const))

theorem ripple_cont (k t : ℝ) : Continuous (ripple k t) :=
  (continuous_const.mul (((weight_cont k).comp ((cont_phi k).sub continuous_const)).mul
    (cont_A k))).sub (continuous_const.mul (cont_A k))

theorem SignedArc.sub (e : SignedArc k a b) (h : l ≤ r) (hs : Icc l r ⊆ Icc a b) :
    SignedArc k l r := ⟨e.toArc.sub h hs,e.side.sub hs⟩

theorem SignedArc.mono_A (e : SignedArc k a b) :
    MonotoneOn (A k) (Icc a b) ∨ AntitoneOn (A k) (Icc a b) := by
  rcases e.side with h|h
  · have eq : EqOn (V k) (A k) (Icc a b) := fun x hx => (abs_of_nonneg (h x hx)).symm
    exact e.mono.imp (fun t => t.congr eq) (fun t => t.congr eq)
  have eq : EqOn (fun x => -V k x) (A k) (Icc a b) := fun x hx => (abs_of_nonpos (h x hx)).symm
  exact e.mono.symm.imp (fun t => t.neg.congr eq) (fun t => t.neg.congr eq)

theorem sq_weight_le {x y : ℝ} (h : A k x ≤ A k y) :
    weight k y^2 ≤ weight k x^2 :=
  pow_le_pow_left₀ (weight_nonneg _ _) (one_div_le_one_div_of_le
    (lt_of_lt_of_le one_pos (le_max_left 1 _)) (max_le_max le_rfl h)) _

theorem SignedArc.mono_sq (e : SignedArc k a b) :
    MonotoneOn (fun x => weight k x^2) (Icc a b) ∨
    AntitoneOn (fun x => weight k x^2) (Icc a b) :=
  e.mono_A.symm.imp (fun t _ hx _ hy h => sq_weight_le (t hx hy h))
    (fun t _ hx _ hy h => sq_weight_le (t hx hy h))

theorem SignedArc.price_A (e : SignedArc k a b) (hk : 1550 ≤ K k) :
    K k * (∫ x in a..b, weight k x) ≤
      1.01*(b-a) + 0.161*|∫ y in A k a..A k b, W y| := by
  have h := e.price hk
  rw [← subst_abs (f := V k) e.le (hasDerivAt_potential k) (cont_second k)
    e.slope W_cont (fun y => (W_pos y).le)] at h
  rw [← e.v_integral W_cont (fun y => (W_pos y).le) W_neg e.side]
  simpa only [weight_A] using! h

variable {R C : ℝ}

theorem SignedArc.weight_high (e : SignedArc k a b) (hk : 1550 ≤ K k)
    (hR : 1 ≤ R) (hC : 3.5 ≤ C) (hc : log (1603/R) ≤ C)
    (h : ∀ x ∈ Icc a b, R ≤ A k x) :
    scale k * (∫ x in a..b, weight k x) ≤ 1.01*(b-a) + 0.161*C := by
  have ha : A k a ∈ Icc R (K k + 3) := ⟨h a (left_mem_Icc.mpr e.le),potential_cap hk a⟩
  have hb : A k b ∈ Icc R (K k + 3) := ⟨h b (right_mem_Icc.mpr e.le),potential_cap hk b⟩
  have he := integral_inside W_cont (fun x => (W_pos x).le) ha hb
  rw [W_integral hR (ha.1.trans ha.2)] at he
  apply scale_from_estimate hk (mul_nonneg (by norm_num) (sub_nonneg.mpr e.le)) (e.price_A hk)
  exact (mul_le_mul_of_nonneg_left he (scale_pos hk).le).trans
    (scaled_log hk (one_pos.trans_le hR) hC hc)

theorem SignedArc.ripple_bound (e : SignedArc k a b) (hk : 1550 ≤ K k) (t : ℝ) :
    (∫ x in a..b, ripple k t x) ≤ 3.242 := by
  have hs := subst_abs (f := fun x => phi k x-t) (h := V k) e.le
    (fun x => (hasDerivAt_phi k x).sub_const t) (cont_V k) e.side
    (weight_cont k) (weight_nonneg k)
  have he := integral_eq_sub_of_hasDerivAt (f := phi k) (f' := V k)
    (a := a) (b := b) (fun x _ => hasDerivAt_phi k x) ((cont_V k).intervalIntegrable _ _)
  have hm : (∫ x in a..b, A k x) = |phi k b-phi k a| :=
    (e.side.integral e.le).trans (congrArg abs he)
  have hi : IntervalIntegrable (fun x => weight k (phi k x-t)*A k x) volume a b :=
    (((weight_cont k).comp ((cont_phi k).sub continuous_const)).mul
      (cont_A k)).intervalIntegrable _ _
  have hj := (cont_A k).intervalIntegrable (μ := volume) a b
  unfold ripple
  rw [intervalIntegral.integral_sub (hi.const_mul _) (hj.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hm]
  change scale k * (∫ x in a..b, weight k (phi k x-t)*|V k x|) - _ ≤ _
  rw [hs]
  have hu := weight_interval_abs hk (phi k a-t) (phi k b-t)
  rw [sub_sub_sub_cancel_right] at hu
  linarith only [hu]

theorem SignedArc.weighted_error (e : SignedArc k a b) (hk : 1550 ≤ K k) (t : ℝ)
    (hR : 1 ≤ R) (h : ∀ x ∈ Icc a b, R ≤ A k x) :
    (∫ x in a..b, weight k x ^ 2 * ripple k t x) ≤ 3.242/R^2 := by
  have hc (x y : ℝ) (h₁ : x ∈ Icc a b) (h₂ : y ≤ 3.242) :
      weight k x ^ 2 * y ≤ 3.242/R^2 := by
    have hv := h x h₁
    have hw : weight k x ≤ 1/R := by
      rw [weight_eq (hR.trans hv : 1 ≤ A k x)]
      exact one_div_le_one_div_of_le (one_pos.trans_le hR) hv
    exact (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_nonneg _ _) hw 2)
        (by norm_num : (0:ℝ) ≤ 3.242)).trans (by rw [div_pow,one_pow,mul_comm,mul_one_div]))
  have hi := (ripple_cont k t).intervalIntegrable (μ := volume) a b
  rcases e.mono_sq with hmono|hmono
  · obtain ⟨x,hx,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
      (f := fun x => weight k x^2) e.le (sq_nonneg _) hmono hi
    rw [he]
    exact hc b _ (right_mem_Icc.mpr e.le)
      ((e.sub hx.2 (Icc_subset_Icc_left hx.1)).ripple_bound hk t)
  obtain ⟨x,hx,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    (f := fun x => weight k x^2) e.le (sq_nonneg _) hmono hi
  rw [he]
  exact hc a _ (left_mem_Icc.mpr e.le)
    ((e.sub hx.1 (Icc_subset_Icc_right hx.2)).ripple_bound hk t)

theorem density_eq {x : ℝ} (t : ℝ) (hx : 1 ≤ A k x) :
    weight k x ^ 2 * ripple k t x =
      scale k * density k t x - 6.43*weight k x := by
  have he : weight k x*A k x = 1 := by
    rw [weight_eq hx,div_mul_cancel₀ _ (by linarith only [hx] : A k x ≠ 0)]
  unfold density ripple
  generalize weight k (phi k x-t) = y
  linear_combination weight k x*(scale k*y-6.43)*he

theorem SignedArc.density_at (e : SignedArc k a b) (hk : 1550 ≤ K k) (t : ℝ)
    (hR : 1 ≤ R) (hC : 3.5 ≤ C) (hc : log (1603/R) ≤ C)
    (h : ∀ x ∈ Icc a b, R ≤ A k x) :
    scale k * (∫ x in a..b, density k t x) ≤ 0.0042*(b-a) + (3.242/R^2+6.43/1550*(0.161*C)) := by
  have he := e.weighted_error hk t hR h
  have hg : EqOn (fun x => weight k x ^ 2 * ripple k t x)
      (fun x => scale k * density k t x - 6.43 * weight k x) (uIcc a b) := by
    rw [uIcc_of_le e.le]
    exact fun x hx => density_eq t (hR.trans (h x hx))
  rw [intervalIntegral.integral_congr hg,intervalIntegral.integral_sub
    (((density_cont k t).intervalIntegrable _ _).const_mul _)
    (((weight_cont k).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  have hn := intervalIntegral.integral_nonneg (μ := volume) (f := weight k) e.le
    (fun x _ => weight_nonneg _ _)
  linarith only [he,e.weight_high hk hR hC hc h,mul_le_mul_of_nonneg_right (scale_ge hk) hn,e.le]

theorem SignedArc.high_density (e : SignedArc k a b) (hk : 1550 ≤ K k) (t : ℝ)
    (h : ∀ x ∈ Icc a b, 70 ≤ A k x) :
    scale k * (∫ x in a..b, density k t x) ≤ 0.0042*(b-a) + 0.003 := by
  exact (e.density_at hk t (by norm_num) (by norm_num) log_high h).trans
    (add_le_add_right (by norm_num) _)

theorem log_outer : log (1603/24) ≤ 4.25 := by
  rw [Real.log_le_iff_le_exp (by norm_num),show (4.25:ℝ) = ↑(4:ℕ)*1+0.25 by norm_num,
    exp_add,exp_natCast_mul]
  have he := mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 4)
    (quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.25)) (by norm_num) (by positivity)
  linarith only [he]

theorem SignedArc.outer_density (e : SignedArc k a b) (hk : 1550 ≤ K k) (t : ℝ)
    (h : ∀ x ∈ Icc a b, 24 ≤ A k x) :
    scale k * (∫ x in a..b, density k t x) ≤ 0.0042*(b-a) + 0.00847 := by
  exact (e.density_at hk t (by norm_num) (by norm_num) log_outer h).trans
    (add_le_add_right (by norm_num) _)

end StandardMapModerateThreshold.Large
