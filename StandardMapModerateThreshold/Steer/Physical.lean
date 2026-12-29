module

public import StandardMapModerateThreshold.Glide.Difference
public import StandardMapModerateThreshold.Survey.Shift

/-!
# An initial segment at full weight followed by mixed rows
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (acc acc_succ acc_zero)

variable {L k t : ℝ} {i j p n : ℕ}
variable {d : ℤ → ℤ → ℝ} {W : ℤ → ℝ}

def lengthRow (d : ℤ → ℤ → ℝ) (W : ℤ → ℝ) (n i : ℕ) :=
  if i < 36 then W i else if i < n then mix d W i else 1

theorem length_le (hd : Path L d) (hw : Budget d W 0.756) (n i : ℕ) :
    steps d i ≤ lengthRow d W n i ∧ lengthRow d W n i ≤ 1 := by
  unfold lengthRow
  split
  · exact ⟨hw.step _,hw.ceiling _⟩
  split
  · exact ⟨(mix_floor hw hd).step _,(mix_floor hw hd).ceiling _⟩
  exact ⟨hd.unit.ceiling _,le_rfl⟩

theorem portion {X : ℤ → ℝ} {f : ℕ → ℝ} (hij : i ≤ j)
    (he : ∀ a, i ≤ a → a < j → f a = X a) :
    acc f j - acc f i = seg X i j := by
  have hh (k : ℕ) : acc (fun t => X t) k = seg X 0 k := by
    simpa only [zero_add,acc] using (seg_range X 0 k).symm
  rw [← sub_eq_iff_eq_add.mpr (show seg X 0 j = seg X i j + seg X 0 i from
      (seg_join X (by omega : 0 ≤ (i:ℤ)) (by omega : (i:ℤ) ≤ j)).symm.trans (add_comm _ _)),
    ← hh,← hh,acc,acc,acc,acc,← sum_Ico_eq_sub _ hij,← sum_Ico_eq_sub _ hij]
  exact sum_congr rfl fun a ha => he _ (mem_Ico.mp ha).1 (mem_Ico.mp ha).2

theorem llower (hd : Path L d) (hw : Budget d W 0.756) (n i : ℕ) :
    d 0 i ≤ acc (lengthRow d W n) i := by
  have hh := portion (X:=steps d) (f:=fun i => steps d i) (Nat.zero_le i) (fun _ _ _ => rfl)
  rw [acc_zero,sub_zero,Nat.cast_zero] at hh
  exact (hd.across (by omega)).trans (hh.symm.le.trans
    (sum_le_sum fun j _ => (length_le hd hw n j).1))

theorem lupper (hw : Budget d W 0.756) (hi : i ≤ n) :
    acc (lengthRow d W n) i ≤ seg W 0 i := by
  have hh := portion (X:=W) (f:=fun i => W i) (Nat.zero_le i) (fun _ _ _ => rfl)
  rw [acc_zero,sub_zero,Nat.cast_zero] at hh
  rw [← hh]
  apply sum_le_sum
  intro j hj
  rw [lengthRow,ite_eq_left ((mem_range.mp hj).trans_le hi)]
  split
  · exact le_rfl
  unfold mix
  linarith only [hw.step j]

def funded (d : ℤ → ℤ → ℝ) (W : ℤ → ℝ) (n i : ℕ) :=
  max (acc (lengthRow d W n) i) (0.756*i)

theorem funded_upper (hw : Budget d W 0.756) (hi : i ≤ n) :
    funded d W n i ≤ seg W 0 i := by
  have hh := hw.lower (by omega : 0 ≤ (i:ℤ))
  rw [Int.cast_zero,Int.cast_natCast,sub_zero] at hh
  exact max_le (lupper hw hi) hh

theorem funded_next (hd : Path L d) (hw : Budget d W 0.756) :
    funded d W n (i+1) ≤ funded d W n i + 1 := by
  rw [funded,acc_succ,Nat.cast_succ,funded]
  exact max_le (add_le_add (le_max_left _ _) (length_le hd hw _ _).2)
    (by linarith only [le_max_right (acc (lengthRow d W n) i) (0.756*i)])

theorem funded_sub (hi : 36 ≤ i) (hj : i ≤ j) (hn : j ≤ n) :
    funded d W n j ≤ funded d W n i + bill d W i j := by
  have he := portion (f:=lengthRow d W n) (X:=mix d W) hj (by
    intro t ht ht'
    rw [lengthRow,ite_eq_right (by omega),ite_eq_left (by omega)])
  rw [funded,funded,bill,Int.cast_natCast,Int.cast_natCast]
  apply max_le
  · exact le_trans (by linarith only [he] :
      acc (lengthRow d W n) j ≤ acc (lengthRow d W n) i + seg (mix d W) i j)
      (add_le_add (le_max_left ..) (le_max_left ..))
  exact le_trans (by linarith only :
    0.756*(j:ℝ) ≤ 0.756*i+0.756*((j:ℝ)-i)) (add_le_add (le_max_right ..) (le_max_right ..))

structure Admitted (d : ℤ → ℤ → ℝ) (W : ℤ → ℝ) (n : ℕ) : Prop where
  len : 36 ≤ n
  early : ∀ i, 1 ≤ i → i ≤ n → i ≤ 304 → Glide.startRate i*seg W 0 i ≤ d 0 i
  prior : ∀ j, 304 ≤ j → j < n →
    d 0 (cut j) + 0.601 * bill d W (cut j) j ≤ d 0 j

theorem Admitted.before (h : Admitted d W n) (hw : Budget d W 0.756)
    (hi : 51 ≤ i) (hn : i < n) : 0.601*funded d W n i + 4.86 ≤ d 0 i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases le_total i 304 with hj|hj
    · have he := hw.lower (by omega : 0 ≤ (i:ℤ))
      rw [Int.cast_zero,Int.cast_natCast,sub_zero] at he
      have h₀ := mul_le_mul_of_nonneg_right (Glide.startRate_bounds i).1 (seg_nn
        (fun j => (by norm_num : (0:ℝ) ≤ 0.756).trans (hw.floor j)) 0 (i:ℤ))
      linarith only [he,h₀,h.early i (by omega) hn.le hj,funded_upper hw hn.le,
        show (51:ℝ) ≤ i by exact_mod_cast hi]
    have ht : 51 ≤ cut i := by unfold cut; omega
    have hc := cut_lt hj
    linarith only [ih _ hc ht (hc.trans hn),h.prior i hj hn,
      funded_sub (d:=d) (W:=W) (show 36 ≤ cut i by omega) hc.le hn.le]

theorem Admitted.at_stop (h : Admitted d W n) (hd : Path L d) (hw : Budget d W 0.756)
    (hi : 36 ≤ i) (hn : i ≤ n) : 0.601*funded d W n i + 3.25 ≤ d 0 i := by
  rcases le_total i 304 with hj|hj
  · have he := hw.lower (by omega : 0 ≤ (i:ℤ))
    rw [Int.cast_zero,Int.cast_natCast,sub_zero] at he
    have h₀ := mul_le_mul_of_nonneg_right (Glide.startRate_bounds i).1 (seg_nn
      (fun j => (by norm_num : (0:ℝ) ≤ 0.756).trans (hw.floor j)) 0 (i:ℤ))
    linarith only [he,h₀,h.early i (by omega) hn hj,funded_upper hw hn,
      show (36:ℝ) ≤ i by exact_mod_cast hi]
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have he := hd.tri 0 (p+1) p
  rw [hd.symm (p+1) p] at he
  rw [Nat.cast_succ]
  linarith only [h.before hw (by omega : 51 ≤ p) (by omega),he,hd.step p,
    funded_next (n:=n) (i:=p) hd hw]

theorem Admitted.pace (h : Admitted d W n) (hd : Path L d) (hw : Budget d W 0.756) :
    Pace (lengthRow d W n) := by
  have he (i : ℕ) (hi : i < 36) : 0.756 ≤ lengthRow d W n i := by
    rw [lengthRow,ite_eq_left hi]; exact hw.floor _
  refine ⟨fun i => (hd.unit.floor i).trans (length_le hd hw n i).1,
    fun i => (length_le hd hw n i).2,he,?_⟩
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rcases lt_or_ge j 36 with hj|hj
    · rw [acc_succ,Nat.cast_succ]
      linarith only [he j hj,ih]
    rcases lt_or_ge j n with hn|hn
    · have hh := h.at_stop hd hw (show 36 ≤ j+1 by omega) hn
      exact le_trans (by unfold funded at hh
                         linarith only [hh,Nat.cast_nonneg (α:=ℝ) (j+1),
                           le_max_right (acc (lengthRow d W n) (j+1)) (0.756*(j+1:ℕ))])
        (llower hd hw n (j+1))
    rw [acc_succ,Nat.cast_succ,lengthRow,ite_eq_right hj.not_gt,ite_eq_right hn.not_gt]
    linarith only [ih]

end StandardMapModerateThreshold.Steer

/-!
## Reading a path as a row of scalar coefficients
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (pw height spanSize below_A base tape forward_T)

variable {k x : ℝ} {i j n : ℕ}
variable {U : Torus}

def weights (k : ℝ) (U : Torus) (n : ℕ) :=
  lengthRow (productDistance k U) (rowWeight 6 k U) n

abbrev Runs (k : ℝ) (U : Torus) (n : ℕ) :=
  Admitted (productDistance k U) (rowWeight 6 k U) n

theorem height_eq (k : ℝ) (U : Torus) (j : ℕ) :
    Motion.height (base k) (tape k U) j = productDistance k U 0 j := by
  rw [Motion.height,forward_T]
  have h := productDistance_forward k U 0 j
  rw [zero_add] at h
  exact h.symm

theorem base_exp (hk : 1550 ≤ K k) : exp (base k) = M k :=
  exp_log (by rw [M_eq]; linarith only [hk])

theorem base_rule (hk : 1550 ≤ K k) : Base (base k) :=
  ⟨by rw [base_exp hk,M_eq]; linarith only [hk],Sharp.log_lower hk⟩

theorem step_eq (k : ℝ) (U : Torus) (j : ℕ) :
    steps (productDistance k U) j = log ‖transferStep (tape k U j)‖ / base k :=
  rowNorm_eq _ _ _

theorem step_pos (x : ℝ) : 1 ≤ ‖transferStep x‖ :=
  (transferStep_area _).singular_pair.choose_spec.2.2.2.2

theorem base_ctrl (hk : 1550 ≤ K k) (U : Torus) (n j : ℕ) :
    ‖transferStep (tape k U j)‖ ≤ pw (base k) (weights k U n j) := by
  have he := (base_rule hk).mono
    (length_le (forward hk U) (rows_bound hk U) n j).1
  rw [step_eq,pw,mul_div_cancel₀ _ (base_rule hk).pos.ne',
    exp_log (zero_lt_one.trans_le (step_pos _))] at he
  exact he

theorem growth (hk : 1550 ≤ K k) (h : Runs k U n) :
    Growth (base k) (tape k U) (weights k U n) n := by
  have hd := forward hk U
  have hw := rows_bound hk U
  have he (i : ℕ) : productDistance k U 0 i ≤ spanSize (base k) (tape k U) i := by
    rw [← height_eq,Motion.height,spanSize]
    exact div_le_div_of_nonneg_right (log_le_log (Motion.positive _ _) (below_A _ _))
      (base_rule hk).pos.le
  refine ⟨base_rule hk,h.pace hd hw,h.len,base_ctrl hk U n,?_,?_⟩
  · intro i hi
    apply le_trans _ (he i)
    rcases i.eq_zero_or_pos with hx|hx
    · subst i
      simp
    exact (mul_le_mul_of_nonneg_left (lupper hw (hi.trans h.len)) ((by norm_num : (0:ℝ) ≤ 0.73).trans (Glide.startRate_bounds i).1)).trans
      (h.early i hx (hi.trans h.len) (by omega))
  intro i hi hj
  exact (h.at_stop hd hw hi hj).trans (he i)

theorem weights_cont (hk : 0 ≤ k) (n i : ℕ) : Continuous (fun U => weights k U n i) := by
  unfold weights lengthRow mix steps
  split_ifs
  · exact continuous_rowWeight _ _ _
  · exact (continuous_const.mul (continuous_productDistance k hk _ _)).add
      (continuous_const.mul (continuous_rowWeight _ _ _))
  exact continuous_const

end StandardMapModerateThreshold.Steer
