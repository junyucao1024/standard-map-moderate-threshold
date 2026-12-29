module

public import StandardMapModerateThreshold.Motion.Clip
public import StandardMapModerateThreshold.High.Regular

/-!
# A stopping rule stable under motion of both endpoints
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy
open High (cut cut_small cut_le)

def length (L : ℝ) (c : ℕ → ℝ) (j : ℕ) :=
  acc (clip L c) j - acc (clip L c) (cut j)

def score (L : ℝ) (c : ℕ → ℝ) (t : ℝ) (j : ℕ) :=
  spanSize L c j - spanSize L c (cut j) - t * length L c j

def tol (j : ℕ) := 0.000000026 * tail (cut j)

def Selected (L : ℝ) (c : ℕ → ℝ) (m : ℕ) (t : ℝ) :=
  ∀ j, 200 ≤ j → j ≤ m → tol j < |score L c t j|

structure First (L : ℝ) (c : ℕ → ℝ) (t : ℝ) (n : ℕ) : Prop where
  long : 200 ≤ n
  hit : score L c t n ≤ 0
  prior : ∀ j, 200 ≤ j → j < n → 0 < score L c t j

structure Begins (L : ℝ) (c : ℕ → ℝ) (m : ℕ) : Prop where
  early : ∀ i, 1 ≤ i → i ≤ 200 → 0.77 * acc (clip L c) i ≤ height L c i
  bad : ∃ j, 200 ≤ j ∧ j ≤ m ∧ height L c j ≤ 0.60 * acc (clip L c) j

variable {L t s : ℝ} {b c : ℕ → ℝ} {i j m n : ℕ}

theorem cut_min (j : ℕ) : 32 ≤ cut j := by unfold cut; omega

theorem Rows.len (h : Rows L c (clip L c)) (hj : 200 ≤ j) :
    (2/3:ℝ)*j ≤ length L c j := by
  unfold length
  linarith only [h.toWeights.gap (cut_le hj),cut_small hj,Nat.cast_nonneg (α := ℝ) j]

theorem First.unique (h : First L c t n) (h' : First L c t m) : n = m := by
  rcases lt_trichotomy n m with hn|hn|hn
  · exact False.elim ((h'.prior _ h.long hn).not_ge h.hit)
  · exact hn
  exact False.elim ((h.prior _ h'.long hn).not_ge h'.hit)

theorem First.weak (h : First L c t n) (hr : Rows L c (clip L c)) (ht : t ≤ 0.609) :
    height L c n - height L c (cut n) ≤ 0.61 * length L c n := by
  have hn := hr.len h.long
  have hl : (200:ℝ) ≤ n := by exact_mod_cast h.long
  have he := h.hit
  unfold score at he
  linarith only [he,hn,hl,(hr.sandwich c n).1,(hr.sandwich c (cut n)).2,
    mul_le_mul_of_nonneg_right ht (by linarith only [hn,hl] : 0 ≤ length L c n)]

theorem First.stable (h : First L c t n) (hs : Selected L c m t) (hn : n ≤ m)
    (ht : t ∈ Set.Icc (0.605:ℝ) 0.609) (hp : Perturbed L c b (clip L c) s n) :
    First L b t n := by
  have he (j : ℕ) (hj : 200 ≤ j) (hjn : j ≤ n) :
      |score L b t j - score L c t j| < |score L c t j| := by
    refine lt_of_le_of_lt ?_ (hs j hj (hjn.trans hn))
    rw [score,score,sub_sub_sub_comm,← mul_sub]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have ht' : |t| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [ht.1,ht.2]
    have h₁ := hp.size_diff (cut_min j) (cut_le hj) hjn
    have h₂ := mul_le_mul ht' (hp.acc_diff (cut_min j) (cut_le hj) hjn)
      (abs_nonneg _) zero_le_one
    unfold length tol
    linarith only [h₁,h₂,tail_pos (cut j)]
  refine ⟨h.long,?_,?_⟩
  · have hh := he n h.long le_rfl
    rw [abs_of_nonpos h.hit] at hh
    linarith only [(abs_lt.mp hh).2]
  intro j hj hj'
  have hh := he j hj hj'.le
  rw [abs_of_pos (h.prior j hj hj')] at hh
  linarith only [(abs_lt.mp hh).1]

theorem Begins.start (h : Begins L c m) (hr : Rows L c (clip L c)) (hi : i ≤ 200) :
    0.77*acc (clip L c) i ≤ spanSize L c i := by
  refine le_trans ?_ (hr.sandwich c i).1
  by_cases h₀ : i = 0
  · rw [h₀,acc_zero,mul_zero,height]
    exact div_nonneg (log_nonneg (norm_one _ _)) hr.pos.le
  exact h.early i (by omega) hi

theorem Begins.until (h : Begins L c m) (hr : Rows L c (clip L c)) (ht : 0.605 ≤ t)
    (hi : 32 ≤ i) (hp : ∀ l, 200 ≤ l → l ≤ i → 0 < score L c t l) :
    0.605 * acc (clip L c) i + 4.35 ≤ spanSize L c i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases he : i ≤ 200
    · have hi' : (32:ℝ) ≤ i := by exact_mod_cast hi
      linarith only [h.start hr he,hr.min i,hi']
    have hc : cut i < i := by unfold cut; omega
    have hb := ih _ hc (cut_min i) (fun l hl hl' => hp _ hl (hl'.trans hc.le))
    have ht' := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (hr.increasing hc.le))
    have hs := hp i (by omega) le_rfl
    unfold score length at hs
    linarith only [hb,ht',hs]

theorem Begins.first (h : Begins L c m) (hr : Rows L c (clip L c)) (ht : 0.605 ≤ t) :
    ∃ n, n ≤ m ∧ First L c t n := by
  classical
  obtain ⟨j,hj,hm,hbad⟩ := h.bad
  have he : ∃ n, 200 ≤ n ∧ n ≤ m ∧ score L c t n ≤ 0 := by
    by_contra! hf
    have hh := h.until hr ht (i := j) (by omega) (fun l hl hl' => hf _ hl (hl'.trans hm))
    linarith only [hh,hbad,(hr.sandwich c j).2,hr.nn j]
  obtain ⟨ha,hb,hc⟩ := Nat.find_spec he
  refine ⟨Nat.find he,hb,ha,hc,fun l hl hl' => ?_⟩
  exact lt_of_not_ge fun hn => Nat.find_min he hl' ⟨hl,hl'.le.trans hb,hn⟩

theorem Begins.growth (h : Begins L c m) (hr : Rows L c (clip L c)) (ht : 0.605 ≤ t)
    (hf : First L c t n) : Growth L c (clip L c) n := by
  refine ⟨hr,hf.long,fun _ hi => h.start hr hi,?_⟩
  intro j hj hn
  rcases hn.eq_or_lt with rfl|hlt
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (show j ≠ 0 by have := hf.long; omega)
    have hu := h.until hr ht (i := a) (by have := hf.long; omega) (fun l hl ha =>
      hf.prior _ hl (by omega))
    rw [acc_succ]
    linarith only [hr.step a,hu,hr.hi a]
  have hu := h.until hr ht hj (fun l hl hl' => hf.prior _ hl (hl'.trans_lt hlt))
  linarith only [hu]

end StandardMapModerateThreshold.Motion

/-!
## A finite choice of thresholds and terminal parameters
-/

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy

def ticks (m : ℕ) := 10000 * (m+1)

def theta (m i : ℕ) := 0.605 + (0.004*i)/(ticks m:ℝ)

def terminal (i : ℕ) : ℝ := 0.004*i - 1

def price (l : ℕ) : ℝ :=
  0.00000002 * 0.964^(l/1000) + if l < 1000 then 0.0000001 else 0

variable {L : ℝ} {c w : ℕ → ℝ} {m i j l n : ℕ}

theorem ticks_pos (m : ℕ) : 0 < ticks m := by unfold ticks; positivity

theorem theta_mem (hi : i ∈ range (ticks m)) : theta m i ∈ Set.Icc (0.605:ℝ) 0.609 := by
  have ht : (0:ℝ) < ticks m := by exact_mod_cast ticks_pos m
  have hi' : (i:ℝ) < ticks m := Nat.cast_lt.mpr (mem_range.mp hi)
  unfold theta
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  rw [← le_sub_iff_add_le',div_le_iff₀ ht]
  linarith only [hi']

theorem terminal_mem (hi : i ∈ range 501) : |terminal i| ≤ 1 := by
  have hi' : (i:ℝ) ≤ 500 := by exact_mod_cast (show i ≤ 500 by have := mem_range.mp hi; omega)
  unfold terminal
  rw [abs_le]
  constructor <;> linarith only [hi',Nat.cast_nonneg (α := ℝ) i]

open scoped Classical

theorem Growth.rejection (h : Growth L c w n) :
    #{i ∈ range 501 | ¬ Retained c (terminal i) n} ≤ 1 := by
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

theorem price_nonneg (l : ℕ) : 0 ≤ price l := by
  unfold price
  split <;> positivity

theorem tol_eq (l : ℕ) : tol l = 0.000000026 * 0.964^(l/1000) := by
  simp [tol,tail,High.cut]

theorem Rows.price (h : Rows L c (clip L c)) (hl : 200 ≤ l) :
    2*tol l ≤ 0.004*Motion.price l * length L c l := by
  have h₁ := h.len hl
  have h₂ : (200:ℝ) ≤ l := by exact_mod_cast hl
  rw [tol_eq,Motion.price]
  split_ifs with hs
  · rw [Nat.div_eq_of_lt hs,pow_zero]
    linarith only [h₁,h₂]
  rw [add_zero]
  have h₃ : (1000:ℝ) ≤ l := by exact_mod_cast le_of_not_gt hs
  have h₄ : 1000*(2/3:ℝ) ≤ length L c l := by linarith only [h₁,h₃]
  linarith only [mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (0.964:ℝ)^(l/1000) by positivity),
    show 0 ≤ (0.964:ℝ)^(l/1000) by positivity]

theorem Rows.span (h : Rows L c (clip L c)) (hl : 200 ≤ l)
    (hi : |score L c (theta m i) l| ≤ tol l) (hj : |score L c (theta m j) l| ≤ tol l) :
    (j:ℝ)-i ≤ Motion.price l * ticks m := by
  have h₁ := h.len hl
  have h₂ : (200:ℝ) ≤ l := by exact_mod_cast hl
  have hp : 0 < length L c l := by linarith only [h₁,h₂]
  have ht : (0:ℝ) < ticks m := by exact_mod_cast ticks_pos m
  have h₃ : (theta m j-theta m i)*length L c l ≤ 2*tol l := by
    unfold score at hi hj
    linarith only [(abs_le.mp hi).2,(abs_le.mp hj).1]
  have h₄ := le_of_mul_le_mul_right (h₃.trans (h.price hl)) hp
  unfold theta at h₄
  rw [add_sub_add_left_eq_sub,← sub_div,div_le_iff₀ ht] at h₄
  linarith only [h₄]

theorem card_span (s : Finset ℕ) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ i ∈ s, ∀ j ∈ s, (j:ℝ)-i ≤ x) :
    (s.card:ℝ) ≤ 1+x := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp only [card_empty,Nat.cast_zero]
    positivity
  have hc : s ⊆ Icc (s.min' hs) (s.max' hs) := fun i hi =>
    mem_Icc.mpr ⟨s.min'_le _ hi,s.le_max' _ hi⟩
  have hf := card_le_card hc
  rw [Nat.card_Icc] at hf
  have hq := s.min'_le _ (s.max'_mem hs)
  have he : s.card+s.min' hs ≤ s.max' hs+1 := by omega
  have he' : (s.card:ℝ) + s.min' hs ≤ (s.max' hs:ℝ) + 1 := by exact_mod_cast he
  linarith only [he',h _ (s.min'_mem hs) _ (s.max'_mem hs)]

theorem Rows.reject_price (h : Rows L c (clip L c)) (hl : 200 ≤ l) (m : ℕ) :
    (#{i ∈ range (ticks m) | |score L c (theta m i) l| ≤ tol l}:ℝ) ≤
      1+Motion.price l * ticks m := by
  apply card_span _ (mul_nonneg (price_nonneg _) (Nat.cast_nonneg _))
  intro i hi j hj
  exact h.span hl (mem_filter.mp hi).2 (mem_filter.mp hj).2

private theorem blocks (m : ℕ) :
    ∑ l ∈ range (1000*m), (0.964:ℝ)^(l/1000) = 1000 * ∑ j ∈ range m, (0.964:ℝ)^j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ _ m,mul_add]
    have he : ∑ l ∈ range 1000, (0.964:ℝ)^((1000*m+l)/1000) =
        ∑ _ ∈ range 1000, (0.964:ℝ)^m := by
      apply sum_congr rfl
      intro i hi
      rw [Nat.mul_add_div (by norm_num),Nat.div_eq_of_lt (mem_range.mp hi),Nat.add_zero]
    rw [he,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]

theorem price_sum (m : ℕ) :
    ∑ j ∈ Icc 200 m, price j ≤ 0.0007 := by
  have hs : Icc 200 m ⊆ range (1000*(m+1)) := by
    intro i hi
    exact mem_range.mpr (by have := (mem_Icc.mp hi).2; omega)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => price_nonneg i)).trans ?_
  unfold price
  rw [sum_add_distrib,← mul_sum,blocks,← sum_filter]
  have he : {i ∈ range (1000*(m+1)) | i < 1000} = range 1000 := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    omega
  rw [he,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [geom_sum_mul (0.964:ℝ) (m+1),
    show 0 ≤ (0.964:ℝ)^(m+1) by positivity]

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

theorem Rows.rejected (h : Rows L c (clip L c)) (m : ℕ) :
    (#{i ∈ range (ticks m) | ¬ Selected L c m (theta m i)}:ℝ) ≤ 0.001*ticks m := by
  have he := Nat.cast_le (α := ℝ) |>.mpr
    (bad_count (range (ticks m)) (fun i => score L c (theta m i)) 200 m tol
      (fun i => Selected L c m (theta m i)) (fun _ he => he))
  rw [Nat.cast_sum] at he
  refine le_trans he ?_
  refine le_trans (sum_le_sum fun l hl => h.reject_price (mem_Icc.mp hl).1 m) ?_
  rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,mul_one]
  have hc : ((Icc 200 m).card:ℝ) ≤ (m:ℝ)+1 := by
    exact_mod_cast (show (Icc 200 m).card ≤ m+1 by rw [Nat.card_Icc]; omega)
  have ht : (ticks m:ℝ) = 10000*((m:ℝ)+1) := by unfold ticks; push_cast; rfl
  linarith only [hc,ht,mul_le_mul_of_nonneg_right (price_sum m) (Nat.cast_nonneg (ticks m)),
    Nat.cast_nonneg (α := ℝ) m]

end StandardMapModerateThreshold.Motion
