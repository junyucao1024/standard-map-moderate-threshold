module

public import StandardMapModerateThreshold.Glide.Boundary

/-!
# Geometric bounds on the squared envelope
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Glide

open Real Finset OAI.StandardMapEntropy Motion

variable {L t x y : ℝ} {c b w : ℕ → ℝ} {i p n m : ℕ}

theorem Base.main (h : Base L) : pw L (-1.84256) ≤ 1.317e-06 :=
  h.cert 433 235 1317 1000000000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.mainRatio (h : Base L) : pw L (-0.34776) ≤ 0.0778 :=
  h.cert 49 141 389 5000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.nextRatio (h : Base L) : pw L (-0.210924) ≤ 0.2125 :=
  h.cert 31 147 17 80 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.far (h : Base L) : pw L (-4.78) ≤ 0.0000000000000006 :=
  h.cert 43 9 3 5000000000000000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.farRatio (h : Base L) : pw L (-0.04) ≤ 0.746 :=
  h.cert 1 25 373 500 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.endRatio (h : Base L) : pw L (-0.0011) ≤ 0.992 :=
  h.cert 1 910 124 125 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.spare (h : Base L) : pw L (-0.227) ≤ 0.189 :=
  h.cert 22 97 189 1000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.last (h : Base L) : pw L (-4.66) ≤ 0.00000000000000136 :=
  h.cert 191 41 17 12500000000000000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.middle (h : Base L) : pw L (-0.926704) ≤ 0.001104 :=
  h.cert 101 109 69 62500 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

def run (L a d : ℝ) (i p : ℕ) := pw L (-a+-d*((p:ℝ)-i))

theorem run_sum {a d A R : ℝ} (ha : pw L (-a) ≤ A) (hd : pw L (-d) ≤ R) (hr : R < 1)
    (i n : ℕ) : ∑ p ∈ Ico i n, run L a d i p ≤ A * (1/(1-R)) := by
  unfold run
  simp_rw [pw_add]
  exact (sum_decay (pw_pos _ _).le hd hr _ _).trans
    (mul_le_mul_of_nonneg_right ha (div_nonneg zero_le_one (sub_nonneg.mpr hr.le)))

theorem run_tail {a d A R : ℝ} (h : Base L) (ha : pw L (-a) ≤ A)
    (hd : pw L (-d) ≤ R) (hr : R < 1) (ht : 0.001 ≤ d) (hm : i ≤ m) (n : ℕ) :
    ∑ p ∈ Ico m n, run L a d i p ≤ A * (1/(1-R)) * pw L (-0.001*((m:ℝ)-i)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (run_sum ha hd hr m n) (pw_pos _ _).le)
  rw [sum_mul]
  apply sum_le_sum
  intro p _
  rw [run,run,← pw_add]
  exact h.mono (by linarith only [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (Nat.cast_le.mpr hm : (i:ℝ) ≤ m))])

private theorem pair {a b c : ℝ} :
    (1.017*(a+b+c))^2 ≤ 6.21*a^2+6.21*b^2+1.553*c^2 := by
  linarith only [sq_nonneg (a-b),sq_nonneg (2*(a+b)-c),sq_nonneg a,sq_nonneg b,sq_nonneg c]

theorem wscale (L d : ℝ) (w : ℕ → ℝ) (p : ℕ) :
    exp L * pw L (acc w p) * pw L d^2 = pw L (1+acc w p+2*d) := by
  rw [pw_sq,pw_add,pw_add,pw_one]

private theorem from_three {a b d A B C : ℝ}
    (h : Base L)
    (h₁ : 1+acc w p+2*(-startRate (p+1)*acc w (p+1)) ≤ a)
    (h₂ : 1+acc w p+2*center p (acc w (p+1)) ≤ b)
    (h₃ : 1+acc w p+2*(-2.83+slow w p) ≤ d)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hs : ∀ {x y z : ℝ}, (1.017*(x+y+z))^2 ≤ A*x^2+B*y^2+C*z^2) :
    mass L w p ≤ A*pw L a+B*pw L b+C*pw L d := by
  unfold mass width cap
  apply (mul_le_mul_of_nonneg_left hs (mul_nonneg (exp_pos _).le (pw_pos _ _).le)).trans
  rw [mul_add,mul_add,mul_left_comm _ A,mul_left_comm _ B,mul_left_comm _ C,
    wscale,wscale,wscale]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h.mono h₁) ha)
    (mul_le_mul_of_nonneg_left (h.mono h₂) hb)) (mul_le_mul_of_nonneg_left (h.mono h₃) hc)

private theorem quad {A B t a b c : ℝ} (ht : 0 < t)
    (ha : 1.045*(1+t) ≤ A) (hb : 1.045*(1+t) ≤ t*B) :
    (1.017*(a+b+c))^2 ≤ A*a^2+B*b^2+105*c^2 := by
  have hc : (1.017*(a+b+c))^2 ≤ 1.045*(a+b)^2+105*c^2 := by
    linarith only [sq_nonneg (a+b-100*c),sq_nonneg (a+b),sq_nonneg c]
  apply hc.trans
  apply add_le_add_left
  apply le_of_mul_le_mul_left _ ht
  linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg ht.le (sq_nonneg a)),
    mul_le_mul_of_nonneg_right hb (sq_nonneg b),sq_nonneg (t*a-b)]

private theorem Base.head_mass {A B t : ℝ} (h : Base L) (hw : Pace w)
    (hq : 1 ≤ p ∧ p ≤ 4) (ha : pw L (0.244-0.357588*((p:ℝ)+1)) ≤ x)
    (hb : pw L (0.244-2*headRate p) ≤ y)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 < t)
    (htA : 1.045*(1+t) ≤ A) (htB : 1.045*(1+t) ≤ t*B) :
    mass L w p ≤ A*x+B*y+105*0.00000000000000136 := by
  have hu := hw.head (show p+1 ≤ 36 by omega)
  have he : acc w p + 0.756 ≤ acc w (p+1) := by
    rw [acc_succ]; exact add_le_add_right (hw.first _ (by omega)) _
  apply le_trans _ (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha hA)
    (mul_le_mul_of_nonneg_left hb hB)) (mul_le_mul_of_nonneg_left h.last (by norm_num : (0:ℝ) ≤ 105)))
  refine from_three h ?_ ?_ ?_ hA hB (by norm_num) (quad ht htA htB)
  · rw [startRate,ite_eq_left (by omega : 2 ≤ p+1 ∧ p+1 ≤ 5)]
    push_cast at hu; linarith only [he,hu]
  · unfold center
    push_cast at hu
    linarith only [he,hu,min_le_left (-headRate p-0.5*acc w (p+1)) (0.04742-0.6395*acc w (p+1))]
  unfold slow
  push_cast
  linarith only [he,Nat.cast_nonneg (α:=ℝ) p]

theorem Base.oneA1 (h : Base L) : pw L (-0.471176) ≤ 0.03136 :=
  h.cert 49 104 98 3125 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.oneB1 (h : Base L) : pw L (-1.162) ≤ 0.0001957 :=
  h.cert 373 321 1957 10000000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

private theorem Base.bill1 (h : Base L) (hw : Pace w) : mass L w 1 ≤ 0.03817 := by
  exact (h.head_mass (p:=1) (t:=0.079) (A:=1.128) (B:=14.273) (x:=0.03136) (y:=0.0001957)
    hw (by decide) (by convert h.oneA1 using 2; norm_num) (by convert h.oneB1 using 2; norm_num [headRate])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)

theorem Base.oneA2 (h : Base L) : pw L (-0.828764) ≤ 0.002265 :=
  h.cert 513 619 453 200000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.oneB2 (h : Base L) : pw L (-0.956) ≤ 0.0008892 :=
  h.cert 239 250 2223 2500000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

private theorem Base.bill2 (h : Base L) (hw : Pace w) : mass L w 2 ≤ 0.00627 := by
  exact (h.head_mass (p:=2) (t:=0.627) (A:=1.701) (B:=2.712) (x:=0.002265) (y:=0.0008892)
    hw (by decide) (by convert h.oneA2 using 2; norm_num) (by convert h.oneB2 using 2; norm_num [headRate])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)

theorem Base.oneA3 (h : Base L) : pw L (-1.186352) ≤ 0.0001637 :=
  h.cert 191 161 1637 10000000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.oneB3 (h : Base L) : pw L (-0.656) ≤ 0.008062 :=
  h.cert 82 125 4031 500000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

private theorem Base.bill3 (h : Base L) (hw : Pace w) : mass L w 3 ≤ 0.011 := by
  exact (h.head_mass (p:=3) (t:=7.018) (A:=8.379) (B:=1.194) (x:=0.0001637) (y:=0.008062)
    hw (by decide) (by convert h.oneA3 using 2; norm_num) (by convert h.oneB3 using 2; norm_num [headRate])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)

theorem Base.oneA4 (h : Base L) : pw L (-1.54394) ≤ 1.182e-05 :=
  h.cert 369 239 591 50000000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.oneB4 (h : Base L) : pw L (-0.846) ≤ 0.001996 :=
  h.cert 346 409 499 250000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

private theorem Base.bill4 (h : Base L) (hw : Pace w) : mass L w 4 ≤ 0.00243 := by
  exact (h.head_mass (p:=4) (t:=12.995) (A:=14.625) (B:=1.126) (x:=1.182e-05) (y:=0.001996)
    hw (by decide) (by convert h.oneA4 using 2; norm_num) (by convert h.oneB4 using 2; norm_num [headRate])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)

theorem Base.local_cost (h : Base L) (hw : Pace w) (hp : p < 25) :
    mass L w p ≤ 18.81*run L 1.84256 0.34776 5 p +
      1.111*run L 0.926704 0.210924 5 p + 105*run L 4.66 0.0011 5 p := by
  have hu := hw.head (show p+1 ≤ 36 by omega)
  have he : acc w p + 0.756 ≤ acc w (p+1) := by
    rw [acc_succ]; exact add_le_add_right (hw.first _ (by omega)) _
  unfold run
  refine from_three h ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (quad (t:=17) (by norm_num) (by norm_num) (by norm_num))
  · have ht := mul_le_mul_of_nonneg_right (startRate_bounds (p+1)).1 (hw.nn (p+1))
    push_cast at hu ⊢; linarith only [he,hu,ht]
  · unfold center
    push_cast at hu ⊢
    linarith only [he,hu,min_le_right (-headRate p-0.5*acc w (p+1)) (0.04742-0.6395*acc w (p+1))]
  unfold slow
  push_cast
  linarith only [he]

theorem Base.remote_cost (h : Base L) (hw : Pace w) (hp : 25 ≤ p) :
    mass L w p ≤ 12.42*run L 4.78 0.04 19 p + 1.553*run L 4.66 0.0011 19 p := by
  have hu := hw.offset (show 20 ≤ p+1 by omega)
  have he := hw.increasing (Nat.le_succ p)
  rw [show (12.42:ℝ) = 6.21+6.21 by norm_num,add_mul]
  unfold run
  refine from_three h ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) pair
  · have ht := mul_le_mul_of_nonneg_right (startRate_bounds (p+1)).1 (hw.nn (p+1))
    push_cast at hu ⊢; linarith only [he,hu,ht,show (25:ℝ) ≤ p by exact_mod_cast hp]
  · unfold center
    push_cast at hu ⊢
    have hb := min_le_right (-headRate p-0.5*acc w (p+1)) (0.04742-0.6395*acc w (p+1))
    rcases le_or_gt 36 (p+1) with hx|hx
    · have hx' : (36:ℝ) ≤ p+1 := by exact_mod_cast hx
      have hd := (hw.head (le_refl 36)).trans (hw.increasing hx)
      push_cast at hd
      linarith only [he,hu,hx',hb,hd,hw.tail (p+1),Nat.cast_succ (R:=ℝ) p]
    have he' := hw.first p (by omega)
    have hu' : 0.756*((p:ℝ)+1) ≤ acc w (p+1) := by simpa using hw.head hx.le
    linarith only [he',hu',hb,acc_succ w p,show (25:ℝ) ≤ p by exact_mod_cast hp]
  unfold slow
  push_cast
  linarith only [he]

theorem Base.remote (h : Base L) (hw : Pace w) (hm : 25 ≤ m) (n : ℕ) :
    ∑ p ∈ Ico m n, mass L w p ≤
      0.00000000000030 * pw L (-0.001*((m:ℝ)-19)) := by
  apply (sum_le_sum (fun p hp => h.remote_cost hw (hm.trans (mem_Ico.mp hp).1))).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have h₁ := run_tail h h.far h.farRatio (by norm_num) (by norm_num) (by omega : 19 ≤ m) n
  have h₂ := run_tail h h.last h.endRatio (by norm_num) (by norm_num) (by omega : 19 ≤ m) n
  rw [Nat.cast_ofNat] at h₁ h₂
  linarith only [h₁,h₂,pw_pos L (-0.001*((m:ℝ)-19))]

private theorem Base.cost₂₅ (h : Base L) (hw : Pace w) :
    ∑ p ∈ Ico 1 25, mass L w p ≤ 0.05948 := by
  have hh : ∑ p ∈ Ico 5 25, mass L w p ≤ 0.00159 := by
    apply (sum_le_sum (fun _ hp => h.local_cost hw (mem_Ico.mp hp).2)).trans
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
    linarith only [run_sum h.main h.mainRatio (by norm_num) 5 25,
      run_sum h.middle h.nextRatio (by norm_num) 5 25,
      run_sum h.last h.endRatio (by norm_num) 5 25]
  rw [← sum_Ico_consecutive _ (by decide : 1 ≤ 5) (by decide : 5 ≤ 25),
    show Ico 1 5 = ({1,2,3,4} : Finset ℕ) by decide]
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  linarith only [h.bill1 hw,h.bill2 hw,h.bill3 hw,h.bill4 hw,hh]

theorem Base.cost (h : Base L) (hw : Pace w) (n : ℕ) :
    ∑ p ∈ Ico 1 n, mass L w p ≤ 0.0595 := by
  have hl := h.cost₂₅ hw
  rcases le_total n 25 with hn|hn
  · exact (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hn)
      (fun i _ _ => (mass_pos L w i).le)).trans (hl.trans (by norm_num))
  have hr := h.remote hw (le_refl 25) n
  have hr' : pw L (-0.001*(((25:ℕ):ℝ)-19)) ≤ 1 := by
    rw [← pw_zero L]
    exact h.mono (by norm_num)
  replace hr := hr.trans (mul_le_of_le_one_right (by norm_num) hr')
  rw [← sum_Ico_consecutive _ (by decide : 1 ≤ 25) hn]
  linarith only [hl,hr]

end StandardMapModerateThreshold.Glide

/-!
## The nonlinear response with the first force held out
-/

namespace StandardMapModerateThreshold.Glide

open Real Finset OAI.StandardMapEntropy Motion

def coord (L : ℝ) (w : ℕ → ℝ) {n : ℕ} (X : Fin n → ℝ) (i : ℕ) :=
  if hi : i < n then width L w i * X ⟨i,hi⟩ else 0

def loads (k L : ℝ) (w q : ℕ → ℝ) {n : ℕ} (X : Fin n → ℝ) (i : ℕ) :=
  if i = 0 then 0 else rem k (q i) (coord L w X i)

def action (k L : ℝ) (c w q : ℕ → ℝ) (t s : ℝ) (n : ℕ)
    (X : Fin n → ℝ) (i : Fin n) :=
  response c (slope c t n) n s (loads k L w q X) i / width L w i

structure Terminal (L : ℝ) (c w : ℕ → ℝ) (t : ℝ) (n : ℕ) : Prop
    extends Growth L c w n, Retained c t n

structure System (k L : ℝ) (c w : ℕ → ℝ) (t : ℝ) (n : ℕ) : Prop
    extends Terminal L c w t n where
  kick : 0 ≤ k
  base_eq : growthBase k = exp L

variable {c w q d : ℕ → ℝ} {k L t s u x : ℝ} {n i j : ℕ} {X Y : Fin n → ℝ}

theorem coord_apply (L : ℝ) (w : ℕ → ℝ) (X : Fin n → ℝ) (hi : i < n) :
    coord L w X i = width L w i * X ⟨i,hi⟩ :=
  dite_eq_left hi

theorem coord_bound (L : ℝ) (w : ℕ → ℝ) (X : Fin n → ℝ) (i : ℕ) :
    |coord L w X i| ≤ width L w i * ‖X‖ := by
  have hw := width_pos L w i
  by_cases hi : i < n
  · rw [coord_apply L w X hi,abs_mul,abs_of_pos hw]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm X ⟨i,hi⟩) hw.le
  rw [coord,dite_eq_right hi,abs_zero]
  positivity

theorem coord_sub (L : ℝ) (w : ℕ → ℝ) (X Y : Fin n → ℝ) (i : ℕ) :
    |coord L w X i-coord L w Y i| ≤ width L w i * ‖X-Y‖ := by
  have he : coord L w X i-coord L w Y i = coord L w (X-Y) i := by
    unfold coord
    split <;> simp [mul_sub]
  rw [he]
  exact coord_bound _ _ _ _

theorem System.load (h : System k L c w t n) (q : ℕ → ℝ) (X : Fin n → ℝ) (i : ℕ) :
    |loads k L w q X i| ≤ (exp L * width L w i ^ 2) * (3.142 * ‖X‖^2) := by
  rw [loads]
  split
  · rw [abs_zero]; positivity
  refine (rem_bound h.kick _ _).trans ?_
  rw [h.base_eq]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (coord_bound L w X i) 2) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem System.load_sub (h : System k L c w t n) (q : ℕ → ℝ)
    (hX : ‖X‖ ≤ 0.656) (hY : ‖Y‖ ≤ 0.656) (i : ℕ) :
    |loads k L w q X i-loads k L w q Y i| ≤
      (exp L * width L w i ^ 2) * (4.123 * ‖X-Y‖) := by
  have hw := width_pos L w i
  have hu := (coord_bound L w X i).trans (mul_le_mul_of_nonneg_left hX hw.le)
  have hv := (coord_bound L w Y i).trans (mul_le_mul_of_nonneg_left hY hw.le)
  rw [loads,loads]
  split
  · simp only [sub_zero,abs_zero]; positivity
  refine (phi_remainder_lipschitz k (q i) _ _ _ h.kick hu hv).trans ?_
  rw [h.base_eq]
  refine (mul_le_mul_of_nonneg_left (coord_sub L w X Y i) (by positivity)).trans ?_
  have hh : 2*π*0.656 ≤ 4.123 := by linarith only [pi_lt_d4]
  linarith only [mul_le_mul_of_nonneg_right hh
    (show 0 ≤ exp L * width L w i ^ 2 * ‖X-Y‖ by positivity)]

theorem Terminal.weighted (h : Terminal L c w t n) (hi : i < n)
    {a : Finset ℕ} (ha : a ⊆ range n) (hs : ∑ j ∈ a, mass L w j ≤ s)
    (hx : 0 ≤ x) (hd : ∀ j, |d j| ≤ (exp L * width L w j ^ 2) * x) :
    |∑ j ∈ a, kernel c (slope c t n) i j * d j| ≤ width L w i * (s*x) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hx)
    (width_pos _ _ _).le)
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [abs_mul]
  refine (mul_le_mul (h.kernel_bound h.toRetained hi (mem_range.mp (ha hj))) (hd j) (abs_nonneg _)
    (mul_nonneg (width_pos _ _ _).le (pw_pos _ _).le)).trans_eq ?_
  unfold mass
  ring

theorem omit_zero {d : ℕ → ℝ} (hd : d 0 = 0) (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range n, f i * d i = ∑ i ∈ Ico 1 n, f i * d i := by
  rcases n.eq_zero_or_pos with h|h
  · simp [h]
  rw [sum_Ico_eq_sub _ h,sum_range_one,hd,mul_zero,sub_zero]

theorem Terminal.resp (h : Terminal L c w t n) (hi : i < n)
    (hx : 0 ≤ x) (hd : ∀ j, |d j| ≤ (exp L * width L w j ^ 2) * x) (h₀ : d 0 = 0) (s : ℝ) :
    |response c (slope c t n) n s d i| ≤ width L w i * (|s|+0.0595*x) := by
  rw [response,mul_add,omit_zero h₀]
  refine (abs_sub _ _).trans (add_le_add ?_ (h.weighted hi (fun _ hi => mem_range.mpr (mem_Ico.mp hi).2) (h.toBase.cost h.toPace n)
    hx hd))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h.line_bound h.toRetained hi) (abs_nonneg _)

theorem System.action_bound (h : System k L c w t n)
    (q : ℕ → ℝ) (s : ℝ) (X : Fin n → ℝ) :
    ‖action k L c w q t s n X‖ ≤ |s| + 0.18695 * ‖X‖^2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hw := width_pos L w i
  rw [action,Real.norm_eq_abs,abs_div,abs_of_pos hw,div_le_iff₀ hw,mul_comm]
  refine (h.resp i.isLt (by positivity) (h.load q X) (by simp [loads]) s).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg ‖X‖]) hw.le

theorem System.action_sub (h : System k L c w t n) (q : ℕ → ℝ) (s u : ℝ)
    (hX : ‖X‖ ≤ 0.656) (hY : ‖Y‖ ≤ 0.656) :
    ‖action k L c w q t s n X - action k L c w q t u n Y‖ ≤ |s-u| + 0.24532 * ‖X-Y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hw := width_pos L w i
  rw [Pi.sub_apply,action,action,← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos hw,
    div_le_iff₀ hw,mul_comm]
  have he : response c (slope c t n) n s (loads k L w q X) i -
      response c (slope c t n) n u (loads k L w q Y) i =
      response c (slope c t n) n (s-u) (fun j => loads k L w q X j-loads k L w q Y j) i := by
    simp only [response,mul_sub,sum_sub_distrib]
    abel
  rw [he]
  refine (h.resp i.isLt (by positivity) (h.load_sub q hX hY) (by simp [loads]) _).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [norm_nonneg (X-Y)]) hw.le

end StandardMapModerateThreshold.Glide

/-!
## Contractive solve with a linear first row
-/

namespace StandardMapModerateThreshold.Glide

open Real Finset OAI.StandardMapEntropy Motion
open Metric

def fixed (k L : ℝ) (c w q : ℕ → ℝ) (t s : ℝ) (n : ℕ) : Fin n → ℝ := by
  classical
  exact if h : ∃ X : Fin n → ℝ, ‖X‖ ≤ 0.656 ∧ action k L c w q t s n X = X then
    h.choose else 0

variable {k L t s u : ℝ} {w c q : ℕ → ℝ} {n i : ℕ}

theorem System.contract (h : System k L c w t n) (q : ℕ → ℝ) (s : ℝ) {X Y : Fin n → ℝ}
    (hX : ‖X‖ ≤ 0.656) (hY : ‖Y‖ ≤ 0.656) :
    ‖action k L c w q t s n X - action k L c w q t s n Y‖ ≤ 1/2 * ‖X-Y‖ := by
  have h₁ := h.action_sub q s s hX hY
  rw [sub_self,abs_zero] at h₁
  linarith only [h₁,norm_nonneg (X-Y)]

theorem System.exists (h : System k L c w t n) (q : ℕ → ℝ) (hs : |s| ≤ 0.575) :
    ∃ X : Fin n → ℝ, ‖X‖ ≤ 0.656 ∧ action k L c w q t s n X = X := by
  let T := action k L c w q t s n
  let D := closedBall (0 : Fin n → ℝ) 0.656
  have hm : Set.MapsTo T D D := by
    intro X hX
    rw [mem_closedBall_zero_iff] at hX ⊢
    refine (h.action_bound q s X).trans ?_
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hX 2,hs]
  have hc : ContractingWith (1/2:NNReal) (hm.restrict T D D) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro X Y
    have hd := h.contract q s (mem_closedBall_zero_iff.mp X.property)
      (mem_closedBall_zero_iff.mp Y.property)
    change ‖T (X:Fin n → ℝ) - T (Y:Fin n → ℝ)‖ ≤
      (↑(1/2:NNReal):ℝ) * ‖(X:Fin n → ℝ) - (Y:Fin n → ℝ)‖
    simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hd
  obtain ⟨X,hX,hf,_⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete hm
    (x := (0:Fin n → ℝ)) (by norm_num [D]) (edist_ne_top _ _)
  exact ⟨X,mem_closedBall_zero_iff.mp hX,hf⟩

theorem System.solution (h : System k L c w t n) (q : ℕ → ℝ) (hs : |s| ≤ 0.575) :
    ‖fixed k L c w q t s n‖ ≤ 0.656 ∧
      action k L c w q t s n (fixed k L c w q t s n) = fixed k L c w q t s n := by
  rw [fixed,dite_eq_left (h.exists q hs)]
  exact (h.exists q hs).choose_spec

theorem System.radius (h : System k L c w t n) (q : ℕ → ℝ) (hs : |s| ≤ 0.575) :
    ‖fixed k L c w q t s n‖ ≤ 1.14 * |s| := by
  obtain ⟨hb,he⟩ := h.solution q hs
  have ha := h.action_bound q s (fixed k L c w q t s n)
  rw [he] at ha
  linarith only [ha,mul_le_mul_of_nonneg_left hb (norm_nonneg (fixed k L c w q t s n)),
    norm_nonneg (fixed k L c w q t s n)]

theorem System.lip (h : System k L c w t n) (q : ℕ → ℝ) (hs : |s| ≤ 0.575) (hu : |u| ≤ 0.575) :
    ‖fixed k L c w q t s n - fixed k L c w q t u n‖ ≤ 1.326 * |s-u| := by
  obtain ⟨hX,h₁⟩ := h.solution q hs
  obtain ⟨hY,h₂⟩ := h.solution q hu
  have ha := h.action_sub q s u hX hY
  rw [h₁,h₂] at ha
  linarith only [ha,norm_nonneg (fixed k L c w q t s n-fixed k L c w q t u n)]

def displ (k L : ℝ) (c w q : ℕ → ℝ) (t s : ℝ) (n : ℕ) :=
  coord L w (fixed k L c w q t s n)

def force (k L : ℝ) (c w q : ℕ → ℝ) (t s : ℝ) (n : ℕ) :=
  loads k L w q (fixed k L c w q t s n)

theorem System.displ_bound (h : System k L c w t n) (q : ℕ → ℝ) (hs : |s| ≤ 0.575) (i : ℕ) :
    |displ k L c w q t s n i| ≤ width L w i * (1.14*|s|) :=
  (coord_bound _ _ _ _).trans (mul_le_mul_of_nonneg_left (h.radius q hs) (width_pos _ _ _).le)

theorem System.displ_zero (h : System k L c w t n) (q : ℕ → ℝ) (i : ℕ) :
    displ k L c w q t 0 n i = 0 := by
  have he := h.displ_bound q (s := 0) (by norm_num) i
  simpa using he

theorem System.displ_eq (h : System k L c w t n) (q : ℕ → ℝ) (hs : |s| ≤ 0.575) (hi : i < n) :
    displ k L c w q t s n i =
      response c (slope c t n) n s (force k L c w q t s n) i := by
  have he := congrFun (h.solution q hs).2 ⟨i,hi⟩
  rw [displ,coord_apply L w _ hi,mul_comm,← he,action,div_mul_cancel₀ _ (width_pos _ _ _).ne']
  rfl

end StandardMapModerateThreshold.Glide
