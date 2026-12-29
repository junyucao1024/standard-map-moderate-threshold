module

public import StandardMapModerateThreshold.Glide.Fixed

/-!
# First coordinate estimates for the held-out force
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Glide

open Real Finset OAI.StandardMapEntropy Motion

variable {L k s t u x : ℝ} {c w : ℕ → ℝ} {j n : ℕ}
variable {q d : ℕ → ℝ}

theorem Base.pivot_scale (h : Base L) (c : ℕ → ℝ) (hw : Pace w) (hj : 1 ≤ j) :
    1 ≤ pivot L c * pw L (acc w j) := by
  have hi := (hw.head (show 1 ≤ 36 by decide)).trans (hw.increasing hj)
  rw [Nat.cast_one] at hi
  rw [pivot,mul_assoc,← pw_add]
  exact one_le_mul_of_one_le_of_one_le (by norm_num)
    (by rw [← pw_zero L]; exact h.mono (by linarith only [hi,show lead L c ≤ 0.588168 from min_le_left ..]))

theorem Terminal.small_kernel (h : Terminal L c w t n) (hj : j ∈ Ico 1 n) :
    |kernel c (slope c t n) 0 j| ≤ (0.000310*pivot L c)*pw L (acc w j) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  rw [kernel_zero, mul_assoc]
  refine (h.line_bound h.toRetained hu).trans ((h.decreasing h.toPace hl).trans
    ((h.second h.toPace).trans ?_))
  exact le_mul_of_one_le_right (by norm_num) (h.pivot_scale c h.toPace hl)

theorem Terminal.small_sum (h : Terminal L c w t n)
    (hx : 0 ≤ x) (hd : ∀ j, |d j| ≤ (exp L * width L w j ^ 2)*x) (h₀ : d 0 = 0) :
    |∑ j ∈ range n, kernel c (slope c t n) 0 j * d j| ≤
      0.000310 * pivot L c * (0.0595*x) := by
  rw [omit_zero h₀]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (h.toBase.cost h.toPace n) hx)
    (mul_nonneg (by norm_num) (pivot_pos L c).le))
  rw [sum_mul,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  rw [abs_mul]
  apply (mul_le_mul (h.small_kernel hj) (hd j) (abs_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) (pivot_pos _ _).le) (pw_pos _ _).le)).trans_eq
  unfold mass
  ring

theorem System.linear (h : System k L c w t n) (q : ℕ → ℝ) (hs : |s| ≤ 0.575) :
    |displ k L c w q t s n 0 - slope c t n*s| ≤ pivot L c * (0.000076*s^2) := by
  have hn : 0 < n := by have := h.long; omega
  have he := h.small_sum (by positivity) (h.load q (fixed k L c w q t s n)) (by simp [loads])
  rw [h.displ_eq q hs hn,response,line_zero,sub_right_comm,sub_self,zero_sub,abs_neg]
  refine he.trans ?_
  have hr := pow_le_pow_left₀ (norm_nonneg _) (h.radius q hs) 2
  rw [mul_pow,sq_abs] at hr
  rw [mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [hr,sq_nonneg s]) (pivot_pos L c).le

theorem System.head_lip (h : System k L c w t n) (q : ℕ → ℝ)
    (hs : |s| ≤ 0.575) (hu : |u| ≤ 0.575) :
    |displ k L c w q t s n 0 - displ k L c w q t u n 0| ≤ pivot L c * (1.000102 * |s-u|) := by
  have hn : 0 < n := by have := h.long; omega
  have he := h.small_sum (by positivity)
    (h.load_sub q (h.solution q hs).1 (h.solution q hu).1) (by simp [loads])
  rw [h.displ_eq q hs hn,h.displ_eq q hu hn,response,response,line_zero,sub_sub_sub_comm,
    ← mul_sub,← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_right (h.slope_bound h.toRetained)
    (abs_nonneg _)) he).trans
  rw [mul_assoc 0.000310,mul_left_comm 0.000310,← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [h.lip q hs hu,abs_nonneg (s-u)])
    (pivot_pos _ _).le

theorem System.head_radius (h : System k L c w t n) (q : ℕ → ℝ) (hs : |s| ≤ 0.575) :
    |displ k L c w q t s n 0| ≤ pivot L c * (1.000102 * |s|) := by
  simpa only [h.displ_zero,sub_zero] using h.head_lip q hs (u:=0) (by norm_num)

def shift (k L : ℝ) (c w q : ℕ → ℝ) (t s : ℝ) (n : ℕ) :=
  s + rem k (q 0) (displ k L c w q t s n 0)

theorem System.shift_zero (h : System k L c w t n) (q : ℕ → ℝ) :
    shift k L c w q t 0 n = 0 := by simp [shift,h.displ_zero,rem]

theorem System.change (h : System k L c w t n) (q : ℕ → ℝ)
    (hs' : |s| ≤ reachSize L c) (hu' : |u| ≤ reachSize L c) :
    |shift k L c w q t s n - shift k L c w q t u n - (s-u)| ≤ 0.992*|s-u| := by
  have hs := hs'.trans (reachSize_le L c)
  have hu := hu'.trans (reachSize_le L c)
  have hb (s : ℝ) (h₁ : |s| ≤ 0.575) (hs : |s| ≤ reachSize L c) :
      |displ k L c w q t s n 0| ≤ pivot L c * (1.000102*reachSize L c) :=
    (h.head_radius q h₁).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs (by norm_num)) (pivot_pos _ _).le)
  rw [shift,shift,add_sub_add_comm,add_sub_cancel_left]
  apply (phi_remainder_lipschitz k (q 0) _ _ _ h.kick (hb s hs hs') (hb u hu hu')).trans
  rw [h.base_eq]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left pi_lt_d4.le (by norm_num : (0:ℝ) ≤ 2)) (exp_pos _).le)
    (mul_nonneg (pivot_pos L c).le (mul_nonneg (by norm_num) (reachSize_pos _ _).le))) (h.head_lip q hs hu) (abs_nonneg _)
    (by have := pivot_pos L c; have := reachSize_pos L c; positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right (within (le_refl (reachSize L c))) (abs_nonneg (s-u)),abs_nonneg (s-u)]

end StandardMapModerateThreshold.Glide

/-!
## Continuous dependence of the fixed point
-/

namespace StandardMapModerateThreshold.Glide

open Real Finset OAI.StandardMapEntropy Motion

variable {α : Type*} [TopologicalSpace α] {D : Set α}
  {c w q : α → ℕ → ℝ} {s : α → ℝ} {k t L : ℝ} {n : ℕ}

theorem width_cont (hw : ∀ i, Continuous (fun a => w a i)) (i : ℕ) :
    Continuous (fun a => width L (w a) i) := by
  have hh := acc_cont hw (i+1)
  unfold width cap center slow pw
  fun_prop

theorem loads_cont (hw : ∀ i, Continuous (fun a => w a i)) (hq : ∀ i, Continuous (fun a => q a i))
    (X : Fin n → ℝ) (i : Fin n) :
    Continuous (fun a => loads k L (w a) (q a) X i) := by
  simp only [loads,coord_apply L _ _ i.isLt,rem]
  split_ifs
  · exact continuous_const
  have hf := (hq i).add ((width_cont (L := L) hw i).mul (continuous_const (y := X i)))
  have h₁ : Continuous (phi k) := continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_phi k x).continuousAt
  have h₂ : Continuous (potential k) := continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_potential k x).continuousAt
  exact ((h₁.comp hf).sub (h₁.comp (hq i))).sub ((h₂.comp (hq i)).mul
    ((width_cont hw i).mul continuous_const))

theorem action_cont (hc : ∀ i, Continuous (fun a => c a i)) (hw : ∀ i, Continuous (fun a => w a i))
    (hq : ∀ i, Continuous (fun a => q a i)) (hs : Continuous s)
    (ht : ∀ a ∈ D, B (c a) t n ≠ 0) (X : Fin n → ℝ) :
    ContinuousOn (fun a => action k L (c a) (w a) (q a) t (s a) n X) D := by
  apply continuousOn_pi.mpr
  intro i
  unfold action response
  refine ContinuousOn.div ?_ (width_cont hw i).continuousOn (fun a _ => (width_pos _ _ _).ne')
  refine ((line_cont hc ht i).mul hs.continuousOn).sub (continuousOn_finsetSum _ ?_)
  intro j hj
  exact (kernel_cont hc ht i j).mul
    (loads_cont hw hq X ⟨j,mem_range.mp hj⟩).continuousOn

theorem fixed_cont (hc : ∀ i, Continuous (fun a => c a i)) (hw : ∀ i, Continuous (fun a => w a i))
    (hq : ∀ i, Continuous (fun a => q a i)) (hs : Continuous s)
    (ht : ∀ a ∈ D, System k L (c a) (w a) t n) (hr : ∀ a ∈ D, |s a| ≤ 0.575) :
    ContinuousOn (fun a => fixed k L (c a) (w a) (q a) t (s a) n) D := by
  refine continuousOn_contractive_fixedPoints D {X | ‖X‖ ≤ 0.656}
    (fun a => action k L (c a) (w a) (q a) t (s a) n) _
    (fun a ha => ((ht a ha).solution _ (hr a ha)).1)
    (fun a ha => ((ht a ha).solution _ (hr a ha)).2)
    (fun a ha _ hx _ hy => (ht a ha).contract _ _ hx hy) ?_
  exact fun X _ => action_cont hc hw hq hs (fun a ha => (ht a ha).ne) X

theorem displ_cont (hc : ∀ i, Continuous (fun a => c a i)) (hw : ∀ i, Continuous (fun a => w a i))
    (hq : ∀ i, Continuous (fun a => q a i)) (hs : Continuous s)
    (ht : ∀ a ∈ D, System k L (c a) (w a) t n) (hr : ∀ a ∈ D, |s a| ≤ 0.575) (i : ℕ) :
    ContinuousOn (fun a => displ k L (c a) (w a) (q a) t (s a) n i) D := by
  unfold displ coord
  split_ifs with h
  · exact (width_cont hw i).continuousOn.mul
      (continuousOn_pi.mp (fixed_cont hc hw hq hs ht hr) ⟨i,h⟩)
  exact continuousOn_const

end StandardMapModerateThreshold.Glide

/-!
## Displacement and slope under a perturbation away from row zero
-/

namespace StandardMapModerateThreshold.Glide

open Real Finset OAI.StandardMapEntropy Motion

variable {L s t u r x : ℝ} {c b w : ℕ → ℝ} {i j p n m : ℕ}
variable {d : ℕ → ℝ}

theorem response_unique (ht : Retained c t n)
    (he : ∀ i < n, b i * line b r i = c i * line b r i + d i)
    (hb : line b r n = -t*lag b r n) (hi : i ≤ n) :
    line b r i = response c (slope c t n) n 1 d i := by
  let x := r - response c (slope c t n) n 1 d 0
  have hd (j : ℕ) (hj : j ≤ n) :
      line b r j - response c (slope c t n) n 1 d j = x * (F c j).re ∧
      lag b r j - prev c (slope c t n) n 1 d j = x * (P c j).re := by
    induction j with
    | zero => simp [x]
    | succ j ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      refine ⟨?_,by rw [lag_succ,prev_succ,P_succ,h₁]⟩
      rw [line_succ,he j hj,response_step _ _ _ _ hj,F_succ]
      simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
      linear_combination c j * h₁ - h₂
  obtain ⟨h₁,h₂⟩ := hd n le_rfl
  rw [hb,response_end ht] at h₁
  have hx : x * B c t n = 0 := by
    unfold B
    linear_combination -h₁ - t*h₂
  apply sub_eq_zero.mp
  rw [(hd i hi).1,(mul_eq_zero.mp hx).resolve_right ht.ne,zero_mul]

def centerOnly (c b : ℕ → ℝ) (i : ℕ) := if i = 0 then c 0 else b i

structure Change (L : ℝ) (c b w : ℕ → ℝ) (s : ℝ) (n : ℕ) : Prop extends Growth L c w n where
  shift : |s| ≤ 0.575
  local_shift : |s| ≤ reachSize L c
  first_diff : |b 0 - c 0| ≤ 6.284 * exp L * (pivot L c * (1.000102 * |s|))
  diff : ∀ i, 0 < i → i < n → |b i - c i| ≤ 6.284 * exp L * (width L w i * (1.14 * |s|))

theorem Change.fixed_head (h : Change L c b w s n) : Change L c (centerOnly c b) w s n := by
  refine ⟨h.toGrowth,h.shift,h.local_shift,?_,?_⟩
  · rw [centerOnly,ite_eq_left rfl,sub_self,abs_zero]
    have := pivot_pos L c
    positivity
  intro i hi hi'
  rw [centerOnly,ite_eq_right hi.ne']
  exact h.diff i hi hi'

theorem Change.less (h : Change L c b w s n) (hm : 36 ≤ m) (hn : m ≤ n) :
    Change L c b w s m :=
  ⟨{h.toGrowth with long := hm,late := fun i hi hi' => h.late i hi (hi'.trans hn)},
    h.shift,h.local_shift,h.first_diff,fun i hi hi' => h.diff i hi (hi'.trans_le hn)⟩

def effect (c b : ℕ → ℝ) (r : ℝ) (n i : ℕ) :=
  if i < n then (b i-c i)*line b r i else 0

theorem effect_identity (ht : Retained c t n) (hb : B b t n ≠ 0) (hi : i ≤ n) :
    line b (slope b t n) i = response c (slope c t n) n 1
      (effect c b (slope b t n) n) i := by
  apply response_unique ht _ (line_end hb) hi
  intro j hj
  rw [effect,ite_eq_left hj,sub_mul,add_sub_cancel]

theorem Change.applied (h : Change L c b w s n) (h₀ : b 0 = c 0)
    (hu : 0 ≤ u) (he : ∀ i, i < n → |line b r i| ≤ width L w i * u) (i : ℕ) :
    |effect c b r n i| ≤ (exp L * width L w i^2) * (4.123*u) := by
  have hh := width_pos L w i
  by_cases hi : 0 < i ∧ i < n
  · rw [effect,ite_eq_left hi.2,abs_mul]
    apply (mul_le_mul (h.diff _ hi.1 hi.2) (he _ hi.2) (abs_nonneg _)
      (by positivity)).trans
    have ht : 6.284*1.14*|s| ≤ 4.123 := by linarith only [h.shift]
    linarith only [mul_le_mul_of_nonneg_right ht
      (show 0 ≤ exp L * width L w i^2 * u by positivity)]
  have hx : effect c b r n i = 0 := by
    unfold effect
    split
    · rw [show i = 0 by omega,h₀,sub_self,zero_mul]
    rfl
  rw [hx,abs_zero]
  positivity

theorem Change.new_line (h : Change L c b w s n) (h₀ : b 0 = c 0)
    (ht : Retained c t n) (hb : B b t n ≠ 0) (i : ℕ) (hi : i < n) :
    |Motion.line b (slope b t n) i| ≤ width L w i * 1.326 := by
  let D (p : ℕ) := |Motion.line b (slope b t n) p| / width L w p
  obtain ⟨p,hp,hm⟩ := exists_max_image (range n) D ⟨i,mem_range.mpr hi⟩
  have hu : 0 ≤ D p := div_nonneg (abs_nonneg _) (width_pos _ _ _).le
  have he (j : ℕ) (hj : j < n) :
      |Motion.line b (slope b t n) j| ≤ width L w j * D p :=
    (div_le_iff₀' (width_pos _ _ _)).mp (hm _ (mem_range.mpr hj))
  have hd := (show Terminal L c w t n from ⟨h.toGrowth,ht⟩).resp
    (mem_range.mp hp) (by positivity) (h.applied h₀ hu he) (by simp [effect,h₀]) 1
  rw [← effect_identity ht hb (mem_range.mp hp).le,abs_one] at hd
  have hx : D p ≤ 1+0.0595*(4.123*D p) := (div_le_iff₀' (width_pos _ _ _)).mpr hd
  exact (he i hi).trans (mul_le_mul_of_nonneg_left (by linarith only [hx]) (width_pos _ _ _).le)

theorem Change.new_slope (h : Change L c b w s n) (h₀ : b 0 = c 0) (ht : Retained c t n)
    (hb : B b t n ≠ 0) : |Motion.slope b t n| ≤ pivot L c * 1.000102 := by
  have hd := (show Terminal L c w t n from ⟨h.toGrowth,ht⟩).small_sum
    (by norm_num : (0:ℝ) ≤ 4.123*1.326) (h.applied h₀ (by norm_num) (h.new_line h₀ ht hb))
    (by simp [effect,h₀])
  rw [← line_zero b (Motion.slope b t n),effect_identity ht hb (Nat.zero_le _),
    response,line_zero,mul_one]
  apply (abs_sub _ _).trans
  apply (add_le_add (h.slope_bound ht) hd).trans
  linarith only [pivot_pos L c]

theorem Change.first_control (h : Change L c b w s n) {a : ℝ}
    (ha : |a| ≤ pivot L c * 1.000102) : |(b 0-c 0)*a| ≤ 0.992 := by
  have hp := pivot_pos L c
  rw [abs_mul]
  apply (mul_le_mul h.first_diff ha (abs_nonneg _) (by positivity)).trans
  have hc := within h.local_shift
  linarith only [hc]

end StandardMapModerateThreshold.Glide

/-!
## Relative row perturbations and their sum
-/

namespace StandardMapModerateThreshold.Glide

open Real Finset OAI.StandardMapEntropy Motion

variable {L s r x y : ℝ} {c b w : ℕ → ℝ} {i n : ℕ}

theorem Base.rate (h : Base L) : pw L (-0.14) ≤ 0.358 :=
  h.cert 7 50 179 500 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.nearA (h : Base L) : pw L (-0.869588) ≤ 0.00168 :=
  h.cert 20 23 21 12500 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.nearB (h : Base L) : pw L (-1.215) ≤ 0.000133 :=
  h.cert 130 107 133 1000000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.nearC (h : Base L) : pw L (-2) ≤ 0.000001 :=
  h.cert 2 1 1 1000000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

def decay (L : ℝ) (i : ℕ) := pw L (-0.14*((i:ℝ)-1))

theorem decay_pos (L : ℝ) (i : ℕ) : 0 < decay L i := pw_pos _ _

theorem Base.relative (h : Base L) (hw : Pace w) (hi : 1 ≤ i) :
    exp L * width L w i ≤ 0.001864*decay L i*pw L (w i) := by
  have hd := (decay_pos L i).le
  have he := mul_nonneg hd (pw_pos L (w i)).le
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  rcases lt_or_ge i 36 with ht|ht
  · have hu := hw.head (show i+1 ≤ 36 by omega)
    rw [Nat.cast_succ] at hu
    have step {x y r : ℝ} (hr : pw L (-x) ≤ r) (hy : 1+y ≤ -x+-0.14*((i:ℝ)-1)+w i) :
        exp L * pw L y ≤ r*decay L i*pw L (w i) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hd)
        (pw_pos _ _).le)
      rw [← pw_one L,decay,← pw_add,← pw_add,← pw_add]
      exact h.mono hy
    have h₁ := step (y:=-startRate (i+1)*acc w (i+1)) h.nearA (by
      rcases hi.eq_or_lt with hi|hi
      · rw [startRate,ite_eq_left (by omega : 2 ≤ i+1 ∧ i+1 ≤ 5)]
        linarith only [hu,hw.first i ht,hi']
      have hq : (2:ℝ) ≤ i := by exact_mod_cast (by omega : 2 ≤ i)
      linarith only [hu,hw.first i ht,hq,mul_le_mul_of_nonneg_right
        (startRate_bounds (i+1)).1 (hw.nn (i+1))])
    have h₂ := step (y:=center i (acc w (i+1))) h.nearB (by
      have ht' : 0.703 ≤ headRate i + 0.238*((i:ℝ)-1) := by
        by_cases hs : i ≤ 1
        · rw [headRate,ite_eq_left hs]; linarith only [hi']
        have hq : (2:ℝ) ≤ i := by exact_mod_cast (by omega : 2 ≤ i)
        by_cases h2 : i = 2
        · subst i; norm_num [headRate]
        have h3 : (3:ℝ) ≤ i := by exact_mod_cast (show 3 ≤ i by omega)
        linarith only [h3,(headRange i).1]
      unfold center
      linarith only [hu,hw.first i ht,hi',
        min_le_left (-headRate i-0.5*acc w (i+1)) (0.04742-0.6395*acc w (i+1)),ht'])
    have h₃ := step (y:=-2.83+slow w i) h.nearC (by
      unfold slow; rw [Nat.cast_succ]; linarith only [hu,hw.first i ht,hi'])
    unfold width cap
    linarith only [h₁,h₂,h₃,he]
  have hh : (36:ℝ) ≤ i := by exact_mod_cast ht
  apply (mul_le_mul_of_nonneg_left (h.width_bound hw i) (exp_pos _).le).trans
  have hs : exp L * pw L (-0.227*(i+1:ℕ)) ≤ 0.000001*decay L i*pw L (w i) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.nearC hd)
      (pw_pos _ _).le)
    rw [← pw_one L,decay,← pw_add,← pw_add,← pw_add,Nat.cast_succ]
    exact h.mono (by linarith only [hh,hw.low i])
  linarith only [he,hs]

theorem Change.relative_diff (h : Change L c b w s n) (hi : 1 ≤ i) (hn : i < n) :
    |b i-c i| ≤ pw L (w i)*(0.01336*decay L i*|s|) := by
  apply (h.diff i hi hn).trans
  linarith only [mul_le_mul_of_nonneg_right (h.relative h.toPace hi) (abs_nonneg s),
    mul_nonneg (mul_nonneg (decay_pos L i).le (pw_pos L (w i)).le) (abs_nonneg s)]

theorem Base.diagonal (h : Base L) : pw L (-0.512) ≤ 0.0235 :=
  h.cert 22 43 47 2000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Change.first_row (h : Change L c b w s n) :
    ∃ x : ℝ, 0 ≤ x ∧ x * |s| ≤ 0.325 ∧ |b 0-c 0| ≤ pw L (w 0)*(x*|s|) := by
  have hv := pw_pos L (w 0)
  have hu := pivot_pos L c
  let C := 6.285 * exp L * pivot L c
  have hp : 0 < C := by unfold C; positivity
  refine ⟨C / pw L (w 0),by positivity,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ hv]
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    have he : exp L ≤ 0.0235 * (pw L (w 0))^2 := by
      rw [pw_sq,← pw_one L]
      apply le_trans _ (mul_le_mul_of_nonneg_right h.diagonal (pw_pos _ _).le)
      rw [← pw_add]
      exact h.mono (by linarith only [h.first 0 (by decide)])
    have hd := mul_le_mul (within h.local_shift) h.shift (abs_nonneg _) (by norm_num)
    have hn := mul_le_mul_of_nonneg_left hd (exp_pos L).le
    unfold C
    linarith only [hn,he,sq_nonneg (pw L (w 0))]
  rw [← mul_assoc,mul_div_cancel₀ _ hv.ne']
  unfold C
  linarith only [h.first_diff,mul_nonneg (mul_nonneg (exp_pos L).le hu.le) (abs_nonneg s)]

end StandardMapModerateThreshold.Glide
