module

public import StandardMapModerateThreshold.Zoom.Shield

/-!
# Joint probability bound for separated dates
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Zoom

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Decay
open scoped Topology ENNReal

variable {k x y z t a b : ℝ} {i j : ℕ} {hk : 10000 ≤ K k}

open Flow Cover
open scoped Classical

def sparse (s : Finset ℕ) := ∀ i ∈ s, ∀ j ∈ s, i < j → i+26 ≤ j

theorem radius_eq (hk : 10000 ≤ K k) (x y : ℝ) (j : ℕ) :
    radius k x y j = 0.04 * pw (base k) (-(tr hk x y).f j) := by
  rw [pw_neg,tr_speed,radius,div_eq_mul_inv]

theorem radii (hr : (tr hk x y).Record 0.56 j) (hi : i+26 ≤ j) :
    1.0001 * radius k x y j ≤ ratio k * radius k x y i := by
  have hh := hr i (by omega)
  rw [Track.discount,Track.discount] at hh
  have ht := (reading_rows hk (slice y x)).toWeights.gap (show i ≤ j by omega)
  change (tr hk x y).B i + 0.825 * _ ≤ (tr hk x y).B j at ht
  have hd : (i : ℝ)+26 ≤ j := by exact_mod_cast hi
  have he : -(tr hk x y).f j ≤ -12 + -(tr hk x y).f i := by linarith only [hh,ht,hd]
  rw [radius_eq hk,radius_eq hk,ratio,mul_left_comm (2 * _),mul_assoc 2,← pw_add]
  linarith only [(regime hk).mono he,pw_pos (base k) (-(tr hk x y).f j)]

def flag (hk : 10000 ≤ K k) (x : ℝ) (i : ℕ) (y : ℝ) := early hk (slice y x) i

theorem paid_flag (hk : 10000 ≤ K k) (x : ℝ) (i : ℕ) : Pay (flag hk x i) :=
  ⟨Measurable.ite (early_meas hk x i) measurable_const measurable_const,fun _ =>
    early_nn _ _ _,1,zero_le_one,fun _ => by unfold flag early; split <;> norm_num⟩

def allFlags (hk : 10000 ≤ K k) (x : ℝ) (s : Finset ℕ) (y : ℝ) :=
  ∏ i ∈ s, flag hk x i y

theorem paid_all (hk : 10000 ≤ K k) (x : ℝ) (s : Finset ℕ) : Pay (allFlags hk x s) := by
  unfold allFlags
  induction s using Finset.induction_on with
  | empty => simpa using (pay_const (X := ℝ) zero_le_one)
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (paid_flag hk x i).mul ih

theorem flags {s : Finset ℕ} (hk : 10000 ≤ K k) (x y : ℝ) :
    allFlags hk x s y = if ∀ i ∈ s, earlyTest hk (slice y x) i then 1 else 0 := by
  unfold allFlags
  split
  next h => exact Finset.prod_eq_one fun i hi => ite_eq_left (h i hi)
  next h =>
    push Not at h
    obtain ⟨i,hi,hf⟩ := h
    exact Finset.prod_eq_zero hi (ite_eq_right hf)

def dates (s : Finset ℕ) (l : ℕ) := if h : l < s.card then s.orderEmbOfFin rfl ⟨l,h⟩ else 0

theorem date_mem {s : Finset ℕ} (hl : i < s.card) : dates s i ∈ s := by
  rw [dates,dite_eq_left hl]
  exact s.orderEmbOfFin_mem _ _

theorem date_next {s : Finset ℕ} (hs : sparse s) (hl : i+1 < s.card) :
    dates s i + 26 ≤ dates s (i+1) := by
  have hi : i < s.card := by omega
  apply hs _ (date_mem hi) _ (date_mem hl)
  rw [dates,dates,dite_eq_left hi,dite_eq_left hl]
  exact (s.orderEmbOfFin rfl).strictMono (show (⟨i,hi⟩ : Fin s.card) < ⟨i+1,hl⟩ from i.lt_succ_self)

def bet (hk : 10000 ≤ K k) (x : ℝ) (s : Finset ℕ) (y : ℝ) :=
  (0.0241 ^ s.card)⁻¹ * allFlags hk x s y

theorem paid_bet (hk : 10000 ≤ K k) (x : ℝ) (s : Finset ℕ) : Pay (bet hk x s) :=
  (pay_const (by positivity)).mul (paid_all hk x s)

variable {s : Finset ℕ}

theorem active (hb : 0 < bet hk x s y) (hj : j ∈ s) : earlyTest hk (slice y x) j := by
  rw [bet,flags] at hb
  split at hb
  next h => exact h j hj
  simp at hb

theorem funding (hb : 0 < bet hk x s y) (hl : i < s.card) :
    1 < balance (bet hk x s) 0.0241 i y := by
  rw [balance,bet,flags,ite_eq_left (fun _ hj => active hb hj),mul_one,← div_eq_mul_inv,
    one_lt_div (by positivity)]
  exact pow_right_strictAnti₀ (by norm_num) (by norm_num) hl

theorem ordered_dates (hk : 10000 ≤ K k) (x a b : ℝ) (hs : sparse s) :
    Ordered (bet hk x s) a b (0.04 * pw (base k) (-(↑(s.sup (id : ℕ → ℕ)):ℝ)))
      (ratio k) 0.0241 (fun l y => radius k x y (dates s l)) s.card := by
  refine ⟨paid_bet hk x s,by norm_num,by norm_num,
    mul_pos (by norm_num) (pw_pos _ _),mul_pos (by norm_num) (pw_pos _ _),?_,?_,?_,?_⟩
  · intro y _
    rw [balance,bet,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,flags]
    split <;> norm_num
  · intro l hl y _ _
    have hh : dates s l ≤ s.sup id := Finset.le_sup (f := id) (date_mem hl)
    rw [radius_eq hk]
    exact mul_le_mul_of_nonneg_left ((regime hk).mono (neg_le_neg
      (((tr hk x y).height_le _).trans (by exact_mod_cast hh)))) (by norm_num)
  · intro l hl y _ he
    have hh := pos_of_balance (paid_bet hk x s) (zero_lt_one.trans he)
    exact radii (active hh (date_mem hl)).1 (date_next hs hl)
  intro l hl y _ he c d _ _ hy _ hd hw
  have hh := pos_of_balance (paid_bet hk x s) (zero_lt_one.trans he)
  exact shield (active hh (date_mem hl)) hy hd (fun z hz hf =>
    ⟨active hf (date_mem hl), hw z hz (funding hf hl)⟩)

theorem joint (hk : 10000 ≤ K k) (x : ℝ) (hab : firstSize (base k) ≤ b-a) (hs : sparse s) :
    (∫ t in Ico a b, allFlags hk x s t) ≤ 1.001*(b-a)*0.0241^s.card := by
  have hw := bound_power (regime hk) (by norm_num : (-12:ℝ)+1 ≤ -10)
  change pw (base k) (-10) ≤ b-a at hab
  have hp := pw_pos (base k) (-12)
  have h := (ordered_dates hk x a b hs).bound (by linarith only [hw,hab,hp])
    (show 0 < 0.04*pw (base k) (-12) by positivity) (by
      intro y _ hy
      have hl : 0 < s.card := by
        by_contra! he
        rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero he)] at hy
        simp [bet,allFlags] at hy
      have hh := (active (zero_lt_one.trans hy) (date_mem hl)).2.1
      rw [radius_eq hk]
      exact mul_le_mul_of_nonneg_left ((regime hk).mono (neg_le_neg hh)) (by norm_num))
  unfold bet at h
  rw [integral_const_mul,mul_comm,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hw,hab,hp]) (by positivity))

end StandardMapModerateThreshold.Zoom

/-!
## Controlling all prefix excesses using one positive polynomial
-/

namespace StandardMapModerateThreshold.Zoom

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Decay
open scoped Topology ENNReal

variable {k x y t u a b : ℝ} {i j n : ℕ} {hk : 10000 ≤ K k}

open Flow
open scoped Classical

theorem exp_loss : exp (0.25 * (0-0.029)) ≤ 0.99281 := by
  rw [show (0.25 * (0-0.029):ℝ) = -0.00725 by norm_num,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [add_one_le_exp (0.00725:ℝ)]

theorem exp_win : exp (0.25 * (1-0.029)) ≤ 0.99281 + 0.2822 := by
  refine (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 5)).trans ?_
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_step (hk : 10000 ≤ K k) (x y : ℝ) (j : ℕ) :
    exp (0.25 * (flag hk x j y - 0.029)) ≤ 0.99281 + 0.2822 * flag hk x j y := by
  unfold flag early
  split
  · rw [mul_one]; exact exp_win
  rw [mul_zero,add_zero]
  exact exp_loss

theorem exp_cash {u v : ℝ} (hu : exp (0.25*u) ≤ 1+v) :
    u ≤ 8.2 + 0.2*v := by
  have he : 20 ≤ exp 3 := by
    rw [show (3:ℝ) = (↑(3:ℕ):ℝ)*1 by norm_num,exp_natCast_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _)
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (0.25*u-3)) (by norm_num : (0:ℝ) ≤ 20)
  have hv := mul_le_mul_of_nonneg_right he (exp_pos (0.25*u-3)).le
  rw [← exp_add,add_sub_cancel] at hv
  linarith only [hh,hv,hu]

def earnings (hk : 10000 ≤ K k) (x : ℝ) (s : Finset ℕ) (n : ℕ) (y : ℝ) :=
  ∑ i ∈ s, if i < n then flag hk x i y - 0.029 else 0

def Portfolio (hk : 10000 ≤ K k) (x a b : ℝ) (s : Finset ℕ) (F : ℝ → ℝ) :=
  Pay F ∧ (∀ n y, exp (0.25 * earnings hk x s n y) ≤ 1 + F y) ∧
  ∀ d : Finset ℕ, Disjoint d s → sparse (d ∪ s) →
    (∫ y in Ico a b, allFlags hk x d y * F y) ≤ 19 * (1.001*(b-a)*0.0241^d.card)

theorem sparse.mono {s d : Finset ℕ} (hs : sparse s) (hd : d ⊆ s) : sparse d :=
  fun i hi j hj => hs i (hd hi) j (hd hj)

def addFlag (hk : 10000 ≤ K k) (x : ℝ) (i : ℕ) (F : ℝ → ℝ) (y : ℝ) :=
  0.2822 * flag hk x i y + 0.99281 * F y + 0.2822 * (flag hk x i y * F y)

variable {s d : Finset ℕ} {F : ℝ → ℝ}

theorem Portfolio.step_bound (hp : Portfolio hk x a b s F) (hab : firstSize (base k) ≤ b-a)
    (hi : i ∉ s) (hd : Disjoint d (insert i s)) (hs : sparse (d ∪ insert i s)) :
    (∫ y in Ico a b, allFlags hk x d y * addFlag hk x i F y) ≤
      19 * (1.001*(b-a)*0.0241^d.card) := by
  have he : i ∉ d := fun h => Finset.disjoint_left.mp hd h (Finset.mem_insert_self _ _)
  have hd' : Disjoint d s := hd.mono_right (Finset.subset_insert _ _)
  have hj : Disjoint (insert i d) s := Finset.disjoint_insert_left.mpr ⟨hi,hd'⟩
  rw [Finset.union_insert,← Finset.insert_union] at hs
  have h₁ := joint hk x hab (hs.mono Finset.subset_union_left)
  have h₂ := hp.2.2 d hd' (hs.mono (Finset.union_subset_union (Finset.subset_insert _ _) (Finset.Subset.refl _)))
  have h₃ := hp.2.2 _ hj hs
  rw [Finset.card_insert_of_notMem he,pow_succ] at h₁ h₃
  have ht (y : ℝ) : allFlags hk x d y * addFlag hk x i F y =
      0.2822 * allFlags hk x (insert i d) y + 0.99281 * (allFlags hk x d y * F y) +
      0.2822 * (allFlags hk x (insert i d) y * F y) := by
    rw [addFlag,show allFlags hk x (insert i d) y = flag hk x i y * allFlags hk x d y by
      simp only [allFlags,Finset.prod_insert he]]
    ring
  have ha := ((paid_all hk x (insert i d)).int_on (μ := volume) (measure_Ico_lt_top (a := a) (b := b)).ne).const_mul (0.2822:ℝ)
  have hb := (((paid_all hk x d).mul hp.1).int_on (μ := volume) (measure_Ico_lt_top (a := a) (b := b)).ne).const_mul (0.99281:ℝ)
  have hc := (((paid_all hk x (insert i d)).mul hp.1).int_on (μ := volume) (measure_Ico_lt_top (a := a) (b := b)).ne).const_mul (0.2822:ℝ)
  simp_rw [ht]
  rw [integral_add (f := fun y => 0.2822 * allFlags hk x (insert i d) y + 0.99281 * (allFlags hk x d y * F y)) (ha.add hb) hc,integral_add ha hb,integral_const_mul,integral_const_mul,integral_const_mul]
  have hn := (paid_all hk x (insert i d)).nn
  have hz : 0 ≤ ∫ y in Ico a b, allFlags hk x (insert i d) y := integral_nonneg hn
  linarith only [h₁,h₂,h₃,hz]

theorem portfolio (hk : 10000 ≤ K k) (x : ℝ) (hab : firstSize (base k) ≤ b-a)
    (s : Finset ℕ) : ∃ F, Portfolio hk x a b s F := by
  induction s using Finset.induction_on_min with
  | empty =>
    have hh : 0 < b-a := (pw_pos _ _).trans_le hab
    refine ⟨_, pay_const (C := 0) le_rfl,fun n y => by simp [earnings],fun d _ _ => ?_⟩
    simp only [mul_zero,integral_zero]
    positivity
  | insert i s hi ih =>
    obtain ⟨F,hp⟩ := ih
    have he : i ∉ s := fun h => (hi i h).false
    have hu := paid_flag hk x i
    have hb := pay_const (X := ℝ) (by norm_num : (0:ℝ) ≤ 0.2822)
    have hc := pay_const (X := ℝ) (by norm_num : (0:ℝ) ≤ 0.99281)
    have hq : Pay (addFlag hk x i F) :=
      ((hb.mul hu).add (hc.mul hp.1)).add (hb.mul (hu.mul hp.1))
    refine ⟨_,hq,?_,fun _ => hp.step_bound hab he⟩
    intro n y
    by_cases ht : i < n
    · rw [earnings,Finset.sum_insert he,ite_eq_left ht,mul_add,exp_add]
      apply le_trans (mul_le_mul (exp_step hk x y i) (hp.2.1 n y)
        (exp_pos _).le (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (hu.nn _))))
      unfold addFlag
      linarith only
    have hs (j : ℕ) (hj : j ∈ insert i s) : ¬j < n := by
      rcases Finset.mem_insert.mp hj with rfl|hm
      · exact ht
      exact fun h => ht ((hi j hm).trans h)
    rw [earnings,Finset.sum_eq_zero (fun j hj => ite_eq_right (hs j hj)),mul_zero,exp_zero]
    exact le_add_of_nonneg_right (hq.nn y)

theorem premium (hk : 10000 ≤ K k) (x : ℝ) (hab : firstSize (base k) ≤ b-a)
    (hs : sparse s) :
    ∃ W, Pay W ∧ (∀ n y, earnings hk x s n y ≤ W y) ∧
      (∫ t in Ico a b, W t) ≤ 12.1*(b-a) := by
  obtain ⟨F,hf,hp,ht⟩ := portfolio hk x hab s
  have hh := ht ∅ (by simp) (by simpa using hs)
  simp only [allFlags,Finset.prod_empty,one_mul,Finset.card_empty,pow_zero,mul_one] at hh
  refine ⟨_, (pay_const (by norm_num : (0:ℝ) ≤ 8.2)).add
    ((pay_const (by norm_num : (0:ℝ) ≤ 0.2)).mul hf),fun n y => exp_cash (hp n y),?_⟩
  have ha : 0 ≤ b-a := ((pw_pos _ _).trans_le hab).le
  have hi : IntegrableOn F (Ico a b) := hf.int_on measure_Ico_lt_top.ne
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,setIntegral_const,
    volume_real_Ico,max_eq_left ha,smul_eq_mul]
  linarith only [hh,ha]

end StandardMapModerateThreshold.Zoom
