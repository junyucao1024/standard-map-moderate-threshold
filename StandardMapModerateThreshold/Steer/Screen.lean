module

public import StandardMapModerateThreshold.Steer.Physical

/-!
# Small change of the score after the moving cutoff
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (pw_pos pw_add base tape)

variable {L k s x r : ℝ} {i j p n : ℕ} {wide : Bool}
variable {U V : Torus}

abbrev Shift (k : ℝ) (U V : Torus) (s : ℝ) (n : ℕ) :=
  Change (base k) (tape k U) (tape k V) (weights k U n) s n

def clause (k : ℝ) (U : Torus) (i j : ℕ) :=
  bill (productDistance k U) (rowWeight 6 k U) i j

def checkRow (k : ℝ) (wide : Bool) (r : ℝ) (U : Torus) (j : ℕ) :=
  productDistance k U 0 j - productDistance k U 0 (cut j) -
    (r * clause k U (cut j) j + reserve wide j)

theorem check_equiv (k : ℝ) (U : Torus) (wide : Bool) (r : ℝ) (j : ℕ) :
    checkRow k wide r U j ≤ 0 ↔ Out (productDistance k U) (rowWeight 6 k U) 0 wide r j := by
  rw [checkRow,sub_nonpos,Out,zero_add,zero_add,clause]

theorem clause_lower (hj : 304 ≤ j) (k : ℝ) (U : Torus) :
    0.61*j ≤ clause k U (cut j) j := by
  apply le_trans _ (bill_floor ..)
  rw [Int.cast_natCast,Int.cast_natCast]
  linarith only [cut_bound j,show (304:ℝ) ≤ j by exact_mod_cast hj]

theorem log_norm {L x y v : ℝ} (hL : 1 ≤ L) (hx : 1 ≤ x) (hy : 1 ≤ y) (hv : |x-y| ≤ v) :
    |log x / L - log y / L| ≤ v := by
  rw [← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le hL)]
  have hh := (Motion.log_diff zero_lt_one hx hy).trans hv
  rw [mul_one] at hh
  exact (div_le_self (abs_nonneg _) hL).trans hh

theorem mix_diff (h : Shift k U V s n) (i : ℕ) :
    |mix (productDistance k V) (rowWeight 6 k V) i -
      mix (productDistance k U) (rowWeight 6 k U) i| ≤ |tape k V i-tape k U i| := by
  have hl : 1 ≤ base k := by linarith only [h.log]
  have h₁ : |steps (productDistance k V) i - steps (productDistance k U) i| ≤
      |tape k V i-tape k U i| := by
    rw [step_eq,step_eq]
    exact log_norm hl (step_pos _) (step_pos _)
      ((abs_norm_sub_norm_le _ _).trans (transferStep_difference_bound _ _))
  have hm := abs_max_sub_max_le_max (M k/6) (|v k V i|+2) (M k/6) (|v k U i|+2)
  rw [sub_self,abs_zero,add_sub_add_right_eq_sub,max_eq_right (abs_nonneg (|v k V i|-|v k U i|))] at hm
  have h₂ : |rowWeight 6 k V i - rowWeight 6 k U i| ≤ |tape k V i-tape k U i| :=
    log_norm hl (le_max_of_le_right (by linarith only [abs_nonneg (v k V i)]))
      (le_max_of_le_right (by linarith only [abs_nonneg (v k U i)]))
      (hm.trans (abs_abs_sub_abs_le_abs_sub _ _))
  rw [mix,mix,add_sub_add_comm,← mul_sub,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.999),
    abs_of_pos (by norm_num : (0:ℝ) < 0.001)]
  linarith only [h₁,h₂]

theorem clause_diff (h : Shift k U V s n) (hi : 40 ≤ i) (hij : i ≤ j) (hn : j ≤ n) :
    |clause k V i j - clause k U i j| ≤ 0.000000000000003 * Glide.tail i := by
  let f (z : Torus) := mix (productDistance k z) (rowWeight 6 k z)
  have hh (Z : Torus) : seg (f Z) i j = ∑ p ∈ Ico i j, f Z p :=
    (portion (X:=f Z) (f:=fun p => f Z p) hij (fun _ _ _ => rfl)).symm.trans
      (sum_Ico_eq_sub _ hij).symm
  let y : ℝ := 0.756*((j:ℤ)-(i:ℤ):ℝ)
  apply (abs_max_sub_max_le_max (seg (f V) i j) y (seg (f U) i j) y).trans
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _),hh,hh,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have ht := Motion.sum_decay (a:=13*0.000000000000000112*Glide.tail i) (by have := tail_pos i; positivity)
    h.spare (by norm_num) i j
  apply le_trans _ (ht.trans (by linarith only [tail_pos i]))
  apply sum_le_sum
  intro p hp
  apply (mix_diff h p).trans
  apply (h.small_diff ((mem_Ico.mp hp).2.trans_le hn)).trans
  have hb := mul_le_mul h.tailHead (h.tail_le hi) (pw_pos _ _).le (by norm_num)
  rw [mul_assoc 13,mul_assoc 13]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (pw_pos _ _).le)
  rw [← pw_add,← pw_add,Nat.cast_succ]
  exact h.mono (by linarith only [show (40:ℝ) ≤ i by exact_mod_cast hi])

def tol (j : ℕ) := 0.00000000016 * Glide.tail (cut j)

theorem check_diff (h : Shift k U V s n) (wide : Bool) (hr : |r| ≤ 1)
    (hj : 304 ≤ j) (hn : j ≤ n) :
    |checkRow k wide r V j - checkRow k wide r U j| ≤ tol j := by
  have he : 40 ≤ cut j := by unfold cut; omega
  have hh := h.height_diff (by unfold cut; omega : 51 ≤ cut j) (cut_lt hj).le hn
  rw [height_eq,height_eq,height_eq,height_eq] at hh
  rw [checkRow,checkRow,sub_sub_sub_comm,add_sub_add_right_eq_sub,← mul_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  apply (add_le_add hh (mul_le_mul hr (clause_diff h he (cut_lt hj).le hn) (abs_nonneg _)
    zero_le_one)).trans
  unfold tol
  linarith only [tail_pos (cut j)]

end StandardMapModerateThreshold.Steer

/-!
## Separate early peaks from the first late test
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance

variable {k s x r : ℝ} {i j n m : ℕ} {wide : Bool}
variable {U V : Torus}

def slots := insert 0 (Ico 36 304)

theorem slot_mem {a : ℕ} : a ∈ slots ↔ a = 0 ∨ 36 ≤ a ∧ a < 304 := by
  rw [slots,mem_insert,mem_Ico]

def Qualified (k : ℝ) (U : Torus) (n : ℕ) := ∀ i : ℕ, 1 ≤ i → i ≤ n →
    Glide.startRate i*seg (rowWeight 6 k U) 0 i ≤ productDistance k U 0 i

def input (k : ℝ) (wide : Bool) (m a : ℕ) :=
  {U : Torus | if a = 0 then
    Qualified k U 304 ∧ Late (productDistance k U) (rowWeight 6 k U) 0 wide m
    else Qualified k U a ∧ torusIter k a U ∈ chi k}

private theorem has_peak (h : 1 ≤ seg (peaks k U) 0 304) :
    ∃ a : ℕ, a < 304 ∧ torusIter k a U ∈ chi k := by
  by_contra! hh
  have he : seg (peaks k U) 0 304 = 0 := by
    apply sum_eq_zero
    intro i hi
    have ha := mem_Ico.mp hi
    apply Set.indicator_of_notMem
    simpa only [Int.toNat_of_nonneg ha.1] using hh i.toNat (by omega)
  linarith only [h,he]

theorem before_peak (h : ∀ j : ℕ, j < i → torusIter k j U ∉ chi k) :
    seg (peaks k U) 0 i < 1 := by
  apply lt_of_eq_of_lt _ zero_lt_one
  apply sum_eq_zero
  intro j hj
  have ha := mem_Ico.mp hj
  apply Set.indicator_of_notMem
  simpa only [Int.toNat_of_nonneg ha.1] using h j.toNat (by omega)

theorem split_input {hard : Bool} (hk : 1550 ≤ K k) (h : U ∈ Survey.passes k wide m hard) :
    ∃ a ∈ slots, U ∈ input k wide m a := by
  classical
  have lo (i : ℕ) := mul_le_mul_of_nonneg_right (prefixRate_le hard i)
    (seg_nn (fun j => (by norm_num : (0:ℝ) ≤ 0.756).trans ((rows_bound hk U).floor j)) (0:ℤ) (i:ℤ))
  obtain ⟨hr,hl⟩ := h
  by_cases he : 1 ≤ seg (peaks k U) 0 304
  · have hp := has_peak he
    let a := Nat.find hp
    obtain ⟨ha,hb⟩ : a < 304 ∧ torusIter k a U ∈ chi k := Nat.find_spec hp
    have hi : 36 ≤ a := by
      by_contra! hh
      have hx := seg_point (peaks_nn k U) (Nat.cast_nonneg a) (show (a:ℤ) < 0+36 by omega)
      have ht : peaks k U a = 1 := Set.indicator_of_mem hb _
      linarith only [ht,hx,hr.1]
    refine ⟨a,slot_mem.mpr (.inr ⟨hi,ha⟩),?_⟩
    rw [input,Set.mem_ofPred_eq,ite_eq_right (by omega)]
    refine ⟨fun i h₁ h₂ => ?_,hb⟩
    have ht := before_peak (k:=k) (U:=U) (i:=i) (by
      intro j hj hχ; exact Nat.find_min hp (lt_of_lt_of_le hj h₂) ⟨by omega,hχ⟩)
    apply (lo i).trans
    simpa only [zero_add] using hr.2 i h₁ (by omega) (by simpa using ht)
  rw [show (304:ℤ) = 0+304 by norm_num] at he
  have ht := hr.mature (peaks_nn _ _) (lt_of_not_ge he)
  refine ⟨0,slot_mem.mpr (.inl rfl),?_⟩
  rw [input,Set.mem_ofPred_eq,ite_eq_left rfl]
  exact ⟨fun i h₁ h₂ => (lo i).trans (by simpa only [zero_add] using ht i h₁ h₂),hl.resolve_left he⟩

variable {a : ℕ}

def Between (wide : Bool) (r : ℝ) := Balance.rate wide ≤ r ∧ r ≤ Balance.rate wide+0.0001

theorem Between.limits (h : Between wide r) : 0.601 ≤ r ∧ r ≤ 0.604 :=
  ⟨(rate_bounds wide).1.trans h.1,by linarith only [h.2,(rate_bounds wide).2]⟩

theorem Between.abs (h : Between wide r) : |r| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [h.limits.1,h.limits.2]

theorem check_mono (k : ℝ) (wide : Bool) (U : Torus) (hj : 304 ≤ j) :
    Antitone (fun r => checkRow k wide r U j) := by
  intro x y h
  have hi : 0 ≤ clause k U (cut j) j := (show 0 ≤ 0.61*(j:ℝ) by positivity).trans
    (clause_lower hj k U)
  unfold checkRow
  exact sub_le_sub_left (add_le_add_left (mul_le_mul_of_nonneg_right h hi) _) _

structure First (k : ℝ) (wide : Bool) (r : ℝ) (U : Torus) (n : ℕ) : Prop where
  long : 304 ≤ n
  hit : checkRow k wide r U n ≤ 0
  prior : ∀ j, 304 ≤ j → j < n → 0 < checkRow k wide r U j

def Stop (k : ℝ) (wide : Bool) (a : ℕ) (r : ℝ) (U : Torus) (n : ℕ) : Prop :=
  if a=0 then First k wide r U n else n=a

theorem Stop.unique (h : Stop k wide a r U n) (h' : Stop k wide a r U m) : n = m := by
  unfold Stop at h h'
  split at h <;> rename_i ha
  · rw [ite_eq_left ha] at h'
    rcases lt_trichotomy n m with e|e|e
    · exact False.elim ((h'.prior _ h.long e).not_ge h.hit)
    · exact e
    exact False.elim ((h.prior _ h'.long e).not_ge h'.hit)
  rw [ite_eq_right ha] at h'
  exact h.trans h'.symm

theorem exists_stop (h : U ∈ input k wide m a) (ha : a ∈ slots) (hr : Between wide r) :
    ∃ n, n ≤ max 1024 m ∧ Stop k wide a r U n := by
  classical
  rw [input,Set.mem_ofPred_eq] at h
  split at h <;> rename_i he
  · obtain ⟨j,hj,hj',hh⟩ := h.2
    have hv : ∃ j, 304 ≤ j ∧ j ≤ max 1024 m ∧ checkRow k wide r U j ≤ 0 :=
      ⟨j,hj,hj',(check_mono k wide U hj hr.1).trans ((check_equiv ..).mpr hh)⟩
    obtain ⟨hu,hb,hc⟩ := Nat.find_spec hv
    refine ⟨Nat.find hv,hb,?_⟩
    rw [Stop,ite_eq_left he]
    exact ⟨hu,hc,fun i hi hi' => lt_of_not_ge fun hh =>
      Nat.find_min hv hi' ⟨hi,hi'.le.trans hb,hh⟩⟩
  obtain ⟨_,hh⟩ := (slot_mem.mp ha).resolve_left he
  exact ⟨a,by omega,by rw [Stop,ite_eq_right he]⟩

theorem runs (h : U ∈ input k wide m a) (ha : a ∈ slots) (hr : Between wide r)
    (hs : Stop k wide a r U n) : Runs k U n := by
  rw [input,Set.mem_ofPred_eq] at h
  unfold Stop at hs
  split at h <;> rename_i he
  · rw [ite_eq_left he] at hs
    refine ⟨by have := hs.long; omega,fun i h₁ _ h₂ => h.1 _ h₁ h₂,?_⟩
    intro j hj hn
    have hh := hs.prior j hj hn
    have hp : 0 ≤ clause k U (cut j) j := (show 0 ≤ 0.61*(j:ℝ) by positivity).trans
      (clause_lower hj k U)
    unfold checkRow at hh
    change _+0.601*clause k U (cut j) j ≤ _
    linarith only [hh,reserve_nonneg j wide,mul_le_mul_of_nonneg_right hr.limits.1 hp]
  rw [ite_eq_right he] at hs
  obtain ⟨hl,hu⟩ := (slot_mem.mp ha).resolve_left he
  subst n
  exact ⟨hl,fun i h₁ h₂ _ => h.1 _ h₁ h₂,fun j h₁ h₂ => by omega⟩

def Clear (k : ℝ) (wide : Bool) (m : ℕ) (r : ℝ) (U : Torus) :=
  ∀ j, 304 ≤ j → j ≤ max 1024 m → tol j < |checkRow k wide r U j|

theorem First.stable (h : First k wide r U n) (hs : Shift k U V s n)
    (hc : Clear k wide m r U) (hr : Between wide r) (hn : n ≤ max 1024 m) :
    First k wide r V n := by
  have he (i : ℕ) (hi : 304 ≤ i) (hi' : i ≤ n) := abs_lt.mp
    ((check_diff hs wide hr.abs hi hi').trans_lt (hc i hi (hi'.trans hn)))
  refine ⟨h.long,?_,?_⟩
  · have hh := (he n h.long le_rfl).2
    rw [abs_of_nonpos h.hit] at hh
    linarith only [hh]
  intro j hj hj'
  have hh := (he j hj hj'.le).1
  rw [abs_of_pos (h.prior j hj hj')] at hh
  linarith only [hh]

theorem Stop.stable (h : Stop k wide a r U n) (hs : Shift k U V s n)
    (hc : Clear k wide m r U) (hr : Between wide r) (hn : n ≤ max 1024 m) :
    Stop k wide a r V n := by
  unfold Stop at h ⊢
  split_ifs at * <;> first | exact h | exact h.stable hs hc hr hn

theorem First.marginal (h : First k wide r U n)
    (hr : Between wide r) (hn : n ≤ max 1024 m) : U ∈ Survey.marginal k wide m :=
  ⟨n,h.long,hn,(check_equiv ..).mp ((check_mono k wide U h.long hr.2).trans h.hit)⟩

end StandardMapModerateThreshold.Steer

/-!
## A summable exclusion for the threshold grid
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (Retained)

variable {L k t r : ℝ} {c w : ℕ → ℝ} {i j n m : ℕ} {wide : Bool}
variable {U : Torus} {P : ℤ → ℝ}

def ticks (m : ℕ) := 100000 * (m+1)
def theta (wide : Bool) (m i : ℕ) := Balance.rate wide + (0.0001*i)/(ticks m:ℝ)
def terminal (i : ℕ) : ℝ := 0.0041*i - 1

def price (i : ℕ) : ℝ :=
  0.000000000053 * 0.9964^(i/10000) + (if i < 100000 then 0.00000000053 else 0) +
    (if i < 10000 then 0.0000000173 else 0)

theorem ticks_pos (m : ℕ) : 0 < ticks m := by unfold ticks; positivity
theorem price_nonneg (i : ℕ) : 0 ≤ price i := by unfold price; split_ifs <;> positivity

theorem theta_mem (wide : Bool) (hi : i ∈ range (ticks m)) : Between wide (theta wide m i) := by
  have ht : (0:ℝ) < ticks m := by exact_mod_cast ticks_pos m
  have hi' : (i:ℝ) < ticks m := Nat.cast_lt.mpr (mem_range.mp hi)
  unfold theta
  refine ⟨le_add_of_nonneg_right (by positivity),add_le_add_right ?_ _⟩
  rw [div_le_iff₀ ht]
  linarith only [hi']

theorem threshold (hj : 304 ≤ j) :
    2*tol j ≤ 0.0001*price j*clause k U (cut j) j := by
  have he := clause_lower hj k U
  have hu : Glide.tail (cut j) ≤ 0.9964^(j/10000) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold cut; omega)
  unfold tol
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by norm_num)) (by norm_num))
  rw [price]
  have h₀ : 0 ≤ (0.9964:ℝ)^(j/10000) := by positivity
  have h₁ : (0.9964:ℝ)^(j/10000) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have h₂ : 0 ≤ clause k U (cut j) j := by linarith only [he,Nat.cast_nonneg (α:=ℝ) j]
  by_cases hh : j < 10000
  · rw [ite_eq_left (by omega : j < 100000),ite_eq_left hh]
    linarith only [h₁,he,show (304:ℝ) ≤ j by exact_mod_cast hj,mul_nonneg h₀ h₂]
  rw [ite_eq_right hh, add_zero]
  split
  · linarith only [he,h₁,show (10000:ℝ) ≤ j by exact_mod_cast le_of_not_gt hh,mul_nonneg h₀ h₂]
  rename_i hf
  rw [add_zero]
  linarith only [mul_le_mul_of_nonneg_left
    (by linarith only [he,show (100000:ℝ) ≤ j by exact_mod_cast le_of_not_gt hf] :
      61000 ≤ clause k U (cut j) j) h₀,h₀]

theorem reject_price (hj : 304 ≤ j) (m : ℕ) :
    (#{i ∈ range (ticks m) | |checkRow k wide (theta wide m i) U j| ≤ tol j}:ℝ) ≤
      1+price j*ticks m := by
  apply Motion.card_span _ (mul_nonneg (price_nonneg _) (Nat.cast_nonneg _))
  intro i hi l hl
  have hp : 0 < clause k U (cut j) j := by
    linarith only [clause_lower hj k U,show (304:ℝ) ≤ j by exact_mod_cast hj]
  have ht : (0:ℝ) < ticks m := by exact_mod_cast ticks_pos m
  have he : (theta wide m l-theta wide m i)*clause k U (cut j) j ≤ 2*tol j := by
    rw [mem_filter] at hi hl
    unfold checkRow at hi hl
    linarith only [(abs_le.mp hi.2).2,(abs_le.mp hl.2).1]
  have hf := le_of_mul_le_mul_right (he.trans (threshold hj)) hp
  unfold theta at hf
  rw [add_sub_add_left_eq_sub,← sub_div,div_le_iff₀ ht] at hf
  linarith only [hf]

open scoped Classical

private theorem blocks (m : ℕ) :
    ∑ l ∈ range (10000*m), (0.9964:ℝ)^(l/10000) = 10000 * ∑ j ∈ range m, (0.9964:ℝ)^j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ _ m,mul_add]
    have he : ∑ l ∈ range 10000, (0.9964:ℝ)^((10000*m+l)/10000) =
        ∑ _ ∈ range 10000, (0.9964:ℝ)^m := by
      apply sum_congr rfl
      intro i hi
      rw [Nat.mul_add_div (by norm_num),Nat.div_eq_of_lt (mem_range.mp hi),Nat.add_zero]
    rw [he,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]

private theorem early_sum (S : Finset ℕ) (m : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    (∑ i ∈ S, if i < m then w else 0) ≤ m*w := by
  have hs : S.filter (· < m) ⊆ range m := fun i hi => mem_range.mpr (mem_filter.mp hi).2
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card hs).trans_eq (card_range _)) hw

theorem price_sum (m : ℕ) :
    ∑ j ∈ Icc 304 m, price j ≤ 0.00038 := by
  let S := range (10000*(m+1))
  have hs : Icc 304 m ⊆ S := by
    intro i hi
    exact mem_range.mpr (by have := (mem_Icc.mp hi).2; omega)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => price_nonneg i)).trans ?_
  have h₁ := early_sum S 10000 (by norm_num : (0:ℝ) ≤ 0.0000000173)
  have h₂ := early_sum S 100000 (by norm_num : (0:ℝ) ≤ 0.00000000053)
  push_cast at h₁ h₂
  unfold price
  rw [sum_add_distrib,sum_add_distrib,← mul_sum]
  unfold S at *
  rw [blocks]
  linarith only [h₁,h₂,geom_sum_mul (0.9964:ℝ) (m+1),
    show 0 ≤ (0.9964:ℝ)^(m+1) by positivity]

private theorem bad_count (S : Finset ℕ) (P : ℕ → ℕ → ℝ) (a m : ℕ) (r : ℕ → ℝ)
    (OK : ℕ → Prop) (h : ∀ i, (∀ j, a ≤ j → j ≤ m → r j < |P i j|) → OK i) :
    #{i ∈ S | ¬ OK i} ≤
    ∑ l ∈ Icc a m, #{i ∈ S | |P i l| ≤ r l} := by
  let f := fun l => {i ∈ S | |P i l| ≤ r l}
  refine le_trans (card_le_card ?_) (card_biUnion_le (t := f))
  intro i hi
  rw [mem_filter] at hi
  have hf := mt (h i) hi.2
  push Not at hf
  obtain ⟨l,hl,hl',he⟩ := hf
  exact mem_biUnion.mpr ⟨l,mem_Icc.mpr ⟨hl,hl'⟩,mem_filter.mpr ⟨hi.1,he⟩⟩

theorem rejected (k : ℝ) (U : Torus) (wide : Bool) (j : ℕ) :
    (#{i ∈ range (ticks (max 1024 j)) | ¬ Clear k wide j (theta wide (max 1024 j) i) U}:ℝ) ≤
       0.00039*ticks (max 1024 j) := by
  let m := max 1024 j
  have he := Nat.cast_le (α := ℝ) |>.mpr
    (bad_count (range (ticks m)) (fun i => checkRow k wide (theta wide m i) U) 304 m tol
      (fun i => Clear k wide j (theta wide m i) U) (fun _ he => he))
  rw [Nat.cast_sum] at he
  refine le_trans he ?_
  refine le_trans (sum_le_sum fun l hl => reject_price (mem_Icc.mp hl).1 m) ?_
  rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,mul_one]
  have hc : ((Icc 304 m).card:ℝ) ≤ (m:ℝ)+1 := by
    exact_mod_cast (show (Icc 304 m).card ≤ m+1 by rw [Nat.card_Icc]; omega)
  have ht : (ticks m:ℝ) = 100000*((m:ℝ)+1) := by unfold ticks; push_cast; rfl
  change _ ≤ 0.00039*(ticks m:ℝ)
  linarith only [hc,ht,mul_le_mul_of_nonneg_right (price_sum m) (Nat.cast_nonneg (ticks m))]

theorem terminal_mem (hi : i ∈ range 488) : |terminal i| ≤ 1 := by
  have hi' : (i:ℝ) ≤ 487 := by exact_mod_cast (show i ≤ 487 by have := mem_range.mp hi; omega)
  unfold terminal
  rw [abs_le]
  constructor <;> linarith only [hi',Nat.cast_nonneg (α := ℝ) i]

open scoped Classical

theorem rejection (h : Growth L c w n) :
    #{i ∈ range 488 | ¬ Retained c (terminal i) n} ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,h₁⟩ := mem_filter.mp hi
  obtain ⟨hj,h₂⟩ := mem_filter.mp hj
  have ht := h.unique_rejection (terminal_mem hi) h₁ (terminal_mem hj) h₂
  unfold terminal at ht
  have h₃ : (i:ℝ) < (j:ℝ) + 1 := by linarith only [(abs_lt.mp ht).2]
  have h₄ : (j:ℝ) < (i:ℝ) + 1 := by linarith only [(abs_lt.mp ht).1]
  have hi' : i < j + 1 := by exact_mod_cast h₃
  have hj' : j < i + 1 := by exact_mod_cast h₄
  omega

end StandardMapModerateThreshold.Steer

/-!
## Measurable stopped readings
-/

namespace StandardMapModerateThreshold.Steer

open Real Finset OAI.StandardMapEntropy Glide Long Balance
open Motion (base tape Retained)

variable {k t r : ℝ} {i j p n m : ℕ} {wide : Bool}
variable {U : Torus}

open MeasureTheory
local notation "μ₀" => OAI.StandardMapEntropy.area
variable {a : ℕ}

structure Request where
  wide : Bool
  m : ℕ
  a : ℕ
  mem : a ∈ slots

structure Params extends Request where
  r : ℝ
  t : ℝ
  bet : Between wide r

def kept (k : ℝ) (p : Request) (r t : ℝ) :=
  {U | ∃ n, n ≤ max 1024 p.m ∧ Stop k p.wide p.a r U n ∧ Retained (tape k U) t n}

def start (k : ℝ) (p : Request) := input k p.wide p.m p.a

def valid (k : ℝ) (p : Params) :=
  start k p.toRequest ∩ {U | Clear k p.wide p.m p.r U} ∩ kept k p.toRequest p.r p.t

def piece (k : ℝ) (p : Params) (n : ℕ) :=
  valid k p ∩ {U | Stop k p.wide p.a p.r U n}

theorem qualified_meas (hk : 0 ≤ k) (n : ℕ) :
    MeasurableSet {U : Torus | Qualified k U n} := by
  unfold Qualified
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  refine MeasurableSet.iInter (fun _ => MeasurableSet.iInter (fun _ =>
    (isClosed_le (continuous_const.mul ?_) (continuous_productDistance k hk _ _)).measurableSet))
  exact continuous_finsetSum _ fun _ _ => continuous_rowWeight _ k _

theorem start_meas (hk : 0 ≤ k) (p : Request) : MeasurableSet (start k p) := by
  unfold start input
  by_cases he : p.a = 0
  · simp only [ite_eq_left he]
    exact (qualified_meas hk 304).inter (Survey.event_meas hk p.wide (Balance.rate p.wide) p.m)
  simp only [ite_eq_right he]
  have hh : MeasurableSet (chi k) := peak_measurable _ _ _ _
  exact (qualified_meas hk p.a).inter (hh.preimage (continuous_torusIter k p.a).measurable)

theorem check_cont (hk : 0 ≤ k) (wide : Bool) (r : ℝ) (j : ℕ) :
    Continuous (fun U => checkRow k wide r U j) :=
  ((continuous_productDistance k hk _ _).sub (continuous_productDistance k hk _ _)).sub
    ((continuous_const.mul (Survey.bill_cont hk _ _)).add continuous_const)

theorem clear_meas (hk : 0 ≤ k) (p : Request) (r : ℝ) :
    MeasurableSet {U | Clear k p.wide p.m r U} := by
  unfold Clear
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (isOpen_lt continuous_const (check_cont hk _ _ _).abs).measurableSet

theorem first_meas (hk : 0 ≤ k) (wide : Bool) (r : ℝ) (n : ℕ) :
    MeasurableSet {U | First k wide r U n} := by
  by_cases hn : 304 ≤ n
  · rw [show {U | First k wide r U n} = {U | checkRow k wide r U n ≤ 0} ∩
        {U | ∀ j, 304 ≤ j → j < n → 0 < checkRow k wide r U j} from
        Set.ext fun _ => ⟨fun h => ⟨h.hit,h.prior⟩,fun h => ⟨hn,h.1,h.2⟩⟩]
    simp only [Set.ofPred_forall]
    exact (isClosed_le (check_cont hk _ _ _) continuous_const).measurableSet.inter
      (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        (isOpen_lt continuous_const (check_cont hk _ _ _)).measurableSet)
  rw [show {U | First k wide r U n} = ∅ from Set.eq_empty_of_forall_notMem
    (fun _ h => hn (First.long h))]
  exact MeasurableSet.empty

theorem stop_meas (hk : 0 ≤ k) (p : Request) (r : ℝ) (n : ℕ) :
    MeasurableSet {U | Stop k p.wide p.a r U n} := by
  unfold Stop
  split_ifs
  · exact first_meas hk _ _ _
  exact MeasurableSet.const _

theorem kept_meas (hk : 0 ≤ k) (p : Request) (r t : ℝ) :
    MeasurableSet (kept k p r t) := by
  have he : kept k p r t = ⋃ n : ℕ, ⋃ (_ : n ≤ max 1024 p.m),
      {U | Stop k p.wide p.a r U n} ∩ {U | Retained (tape k U) t n} := by
    ext
    simp only [kept,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,exists_prop]
  rw [he]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    (stop_meas hk p r n).inter (Motion.retained_meas k t n)

theorem valid_meas (hk : 0 ≤ k) (p : Params) : MeasurableSet (valid k p) :=
  ((start_meas hk p.toRequest).inter (clear_meas hk p.toRequest p.r)).inter
    (kept_meas hk p.toRequest p.r p.t)

variable {p : Params}

theorem in_piece (h : U ∈ valid k p) : ∃ n, U ∈ piece k p n := by
  obtain ⟨n,_,hf,_⟩ := h.2
  exact ⟨n,h,hf⟩

theorem piece_spec (h : U ∈ piece k p n) :
    n ≤ max 1024 p.m ∧ Retained (tape k U) p.t n := by
  obtain ⟨l,hl,hf,ht⟩ := h.1.2
  rw [Stop.unique h.2 hf]
  exact ⟨hl,ht⟩

theorem piece_system (hk : 1550 ≤ K k) (h : U ∈ piece k p n) :
    System k (base k) (tape k U) (weights k U n) p.t n :=
  ⟨⟨growth hk (runs h.1.1.1 p.mem p.bet h.2),(piece_spec h).2⟩,
    (kick_pos hk).le,(base_exp hk).symm⟩

def both (k : ℝ) (p q : Params) := valid k p ∩ Prod.swap ⁻¹' valid k q
def joint (k : ℝ) (p q : Request) := start k p ∩ Prod.swap ⁻¹' start k q

theorem both_meas (hk : 0 ≤ k) (p q : Params) : MeasurableSet (both k p q) :=
  (valid_meas hk p).inter ((valid_meas hk q).preimage measurable_swap)

theorem joint_meas (hk : 0 ≤ k) (p q : Request) : MeasurableSet (joint k p q) :=
  (start_meas hk p).inter ((start_meas hk q).preimage measurable_swap)

end StandardMapModerateThreshold.Steer
