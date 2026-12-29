module

public import StandardMapModerateThreshold.Decay.Tail

/-!
# Greedy selection of disjoint intervals with a single terminal remainder
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Decay

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Set Flow

variable {M₀ : Schedule}
variable {p : ℝ → Rule} {s : Finset ℕ} {i : ℕ} {a b d C : ℝ} {Z : ℝ → ℝ}

def Sweep (M₀ : Schedule) (p : ℝ → Rule) (s : Finset ℕ) (a b d J : ℝ) (G : ℝ → ℝ) :=
  ∀ x, a ≤ x → d ≤ b-x →
    Cash M₀ p s x b (G b - G x + J) ∨
    ∃ y, d ≤ y-x ∧ d ≤ b-y ∧ Cash M₀ p s x y (G y-G x)

theorem Sweep.pay {J : ℝ} {G : ℝ → ℝ} (h : Sweep M₀ p s a b d J G)
    (hd : 0 < d) (hab : d ≤ b-a) : Cash M₀ p s a b (G b - G a + J) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/d)
  have ht := (div_lt_iff₀ hd).mp hn
  clear hn
  suffices hh : ∀ x, a ≤ x → d ≤ b-x → b-x < n*d → Cash M₀ p s x b (G b - G x + J) from
    hh a le_rfl hab ht
  clear ht
  induction n with
  | zero =>
    intro x _ hx h'
    rw [Nat.cast_zero,zero_mul] at h'
    exact (h'.not_ge (hd.le.trans hx)).elim
  | succ n ih =>
    intro x hx hx' hn
    rcases h x hx hx' with he|⟨y,hy,hy',he⟩
    · exact he
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    have hxy : x ≤ y := by linarith only [hd,hy]
    exact (he.append (ih y (hx.trans hxy) hy' (by linarith only [hn,hy])) hxy
      (by linarith only [hd,hy'])).mono (by linarith only)

theorem subdivide (hd : 0 < d) (hab : d ≤ b-a) (hi : IntegrableOn Z (Ico a b))
    (h : ∀ x y, a ≤ x → y ≤ b → d ≤ y-x → y-x ≤ 2*d →
      Cash M₀ p s x y (∫ t in Ico x y, Z t)) :
    Cash M₀ p s a b (∫ t in Ico a b, Z t) := by
  let G := fun x => ∫ t in Ico a x, Z t
  have he {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) (hw : d ≤ y-x) (hw' : y-x ≤ 2*d) :
      Cash M₀ p s x y (G y-G x) := by
    unfold G
    rw [split_integral hx (show x ≤ y by linarith only [hw,hd])
      (hi.mono_set (Ico_subset_Ico_right hy)),add_sub_cancel_left]
    exact h x y hx hy hw hw'
  have hh : Sweep M₀ p s a b d 0 G := by
    intro x hx hx'
    rcases le_or_gt (b-x) (2*d) with hw|hw
    · exact Or.inl (by rw [add_zero]; exact he hx le_rfl hx' hw)
    have hu : d ≤ b-(x+d) := by linarith only [hw]
    have hv : d ≤ x+d-x := by linarith only
    exact Or.inr ⟨_,hv,hu,he hx (by linarith only [hd,hu]) hv (by linarith only [hd])⟩
  simpa only [G,Ico_self,setIntegral_empty,sub_zero,add_zero] using hh.pay hd hab

theorem sample (hab : a < b) (hi : IntegrableOn Z (Ico a b)) :
    ∃ x ∈ Ico a b, (b-a)*Z x ≤ ∫ t in Ico a b, Z t := by
  obtain ⟨x,hx,he⟩ := exists_le_setAverage (by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab))
    measure_Ico_lt_top.ne hi
  rw [setAverage_eq,volume_real_Ico,max_eq_left (sub_nonneg.mpr hab.le),smul_eq_mul] at he
  exact ⟨x,hx,(le_inv_mul_iff₀ (sub_pos.mpr hab)).mp he⟩

/-- The local bound is robust under displacements by at most twice the
minimum length needed for the next test. -/
def Block (M₀ : Schedule) (p : ℝ → Rule) (i : ℕ) (a b d C : ℝ) :=
  ∃ Y : ℝ → ℝ, IntegrableOn Y (Ico a b) ∧ (∫ t in Ico a b, Y t) ≤ (b-a)*C ∧
    ∀ x ∈ Ico a b, ∀ t ∈ Ico a b, |x-t| ≤ 2*d → ∃ w, p x i w ∧ M₀.bid w (Y t)

theorem Block.pay (h : Block M₀ p i a b d C) (hd : 0 < d) (hab : d ≤ b-a)
    (hi : ∀ j ∈ s, i < j) (ht : ∀ x y, d ≤ y-x → Cash M₀ p s x y (y-x)) :
    Cash M₀ p (insert i s) a b ((b-a)*C) := by
  obtain ⟨Y,hy,hc,ht'⟩ := h
  apply Cash.mono _ hc
  apply subdivide hd hab hy
  intro x y hx hy' hw hw'
  have hm := Ico_subset_Ico hx hy'
  have hxy : x < y := by linarith only [hd,hw]
  obtain ⟨z,hz,he⟩ := sample hxy (hy.mono_set hm)
  -- The payment at z is only used as an upper bound for payments nearby.
  have hl (t) (h : t ∈ Ico x y) : |t-z| ≤ 2*d := by
    apply abs_le.mpr
    constructor <;> linarith only [h.1,h.2,hz.1,hz.2,hw']
  obtain ⟨w,_,h₀⟩ := ht' z (hm hz) z (hm hz) (hl _ hz)
  exact ((ht x y hw).step hxy.le hi ⟨w,h₀⟩ fun t h =>
    ht' t (hm h) z (hm hz) (hl _ h)).mono he

end StandardMapModerateThreshold.Decay

/-!
## One label on a parent interval
-/

namespace StandardMapModerateThreshold.Decay

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Set Flow

variable {M₀ : Schedule}
variable {p : ℝ → Rule} {s : Finset ℕ} {i : ℕ} {a b d : ℝ}

def discount : ℝ := 0.9999995

/-- At any active point a test may use any interval of the indicated
length containing it. The longer allowance absorbs the final small strip. -/
structure Stage (M₀ : Schedule) (p : ℝ → Rule) (i : ℕ) (d R : ℝ) where
  pos : 0 < d
  gap : 2*d ≤ R
  stop : ∀ x, ∃ y, p x i y ∧ M₀.bid y 2
  active : Set ℝ
  free : ∀ x ∉ active, ∃ y, p x i y ∧ M₀.bid y discount
  test : ∀ x ∈ active, ∃ h, d ≤ h ∧ h ≤ R ∧
    ∀ l r, x ∈ Ico l r → h ≤ r-l → r-l ≤ h+d → Block M₀ p i l r d discount

variable {R : ℝ}

theorem Stage.apply (h : Stage M₀ p i d R) (hi : ∀ j ∈ s, i < j)
    (ht : ∀ x y, d ≤ y-x → Cash M₀ p s x y (y-x))
    (hb : 4000000*R ≤ b-a) : Cash M₀ p (insert i s) a b (b-a) := by
  have hd := h.pos
  have hg := h.gap
  let G (x : ℝ) := x * discount
  have hG (x y) : G y - G x = (y-x)*discount := (sub_mul _ _ _).symm
  have hh : Sweep M₀ p (insert i s) a b d (2*R) G := by
    intro x _ hx
    have hstop (hu : b-x ≤ R) : Cash M₀ p (insert i s) x b (G b-G x+2*R) := by
      have hp : Block M₀ p i x b d 2 := by
        refine ⟨fun _ => 2,integrableOn_const measure_Ico_lt_top.ne,?_,
          fun y _ _ _ _ => h.stop y⟩
        rw [setIntegral_const,volume_real_Ico,max_eq_left (hd.le.trans hx),smul_eq_mul]
      apply (hp.pay hd hx hi ht).mono
      rw [hG,discount]
      linarith only [hx,hu,hd]
    rcases le_or_gt (b-x) (2*d) with he|he
    · exact Or.inl (hstop (he.trans hg))
    have piece (y : ℝ) (hy : d ≤ y-x) (hp : Block M₀ p i x y d discount) :
        Cash M₀ p (insert i s) x y (G y-G x) := by
      rw [hG]; exact hp.pay hd hy hi ht
    by_cases hm : ∃ y ∈ Ico x (x+d), y ∈ h.active
    · obtain ⟨z,hz,hz'⟩ := hm
      obtain ⟨w,hw,hw',hp⟩ := h.test z hz'
      rcases lt_or_ge (b-x) w with hc|hc
      · exact Or.inl (hstop (hc.le.trans hw'))
      have hz₁ := hz.2
      have hzb : z ∈ Ico x b := ⟨hz.1,by linarith only [hz₁,hc,hw]⟩
      rcases le_or_gt (x+w+d) b with hl|hl
      · have hz₂ : z ∈ Ico x (x+w) := ⟨hz.1,by linarith only [hz₁,hw]⟩
        exact Or.inr ⟨x+w,by linarith only [hw],by linarith only [hl],
          piece _ (by linarith only [hw]) (hp _ _ hz₂ (by linarith only) (by linarith only [hd]))⟩
      exact Or.inl ((piece b hx (hp _ _ hzb hc (by linarith only [hl]))).mono
        (le_add_of_nonneg_right (by linarith only [hd,hg])))
    have hv : d ≤ x+d-x := by linarith only
    refine Or.inr ⟨x+d,hv,by linarith only [he],piece _ hv ?_⟩
    refine ⟨fun _ => discount,integrableOn_const measure_Ico_lt_top.ne,?_,
      fun z hz _ _ _ => h.free z fun hh => hm ⟨z,hz,hh⟩⟩
    rw [setIntegral_const,volume_real_Ico,max_eq_left (hd.le.trans hv),smul_eq_mul]
  apply (hh.pay hd (by linarith only [hd,hb,hg])).mono
  rw [hG,discount]
  linarith only [hb]

end StandardMapModerateThreshold.Decay

/-!
## Putting the separated tests back into increasing order
-/

namespace StandardMapModerateThreshold.Decay

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Set Flow

variable {M₀ : Schedule}
variable {p : ℝ → Rule} {s : Finset ℕ} {i : ℕ} {a b d C D : ℝ} {Z : ℝ → ℝ}

open Finset

def Fund (p : ℝ → Rule) (s : Finset ℕ) (a b C : ℝ) :=
  ∃ Z, Pay Z ∧ (∀ x ∈ Set.Ico a b, Reserve (p x) s (Z x)) ∧
    (∫ x in Set.Ico a b, Z x) ≤ C

theorem Cash.fund (h : Cash M₀ p s a b C) : Fund p s a b C := by
  obtain ⟨Z,hz,hr,ht⟩ := h
  exact ⟨Z,hz,hr,ht.mean hz M₀.origin⟩

theorem Fund.empty (p : ℝ → Rule) (a b : ℝ) : Fund p ∅ a b 0 :=
  ⟨fun _ => 0,pay_const le_rfl,fun _ _ => Reserve.empty _,by simp⟩

theorem Fund.join {t : Finset ℕ} (h : Fund p s a b C) (h' : Fund p t a b D)
    (hd : Disjoint s t) : Fund p (s ∪ t) a b (C+D) := by
  obtain ⟨Z,hz,hr,ht⟩ := h
  obtain ⟨Y,hy,hr',ht'⟩ := h'
  refine ⟨_,hz.add hy,fun x hx => (hr _ hx).join (hr' _ hx) hd,?_⟩
  rw [integral_add (hz.int_on measure_Ico_lt_top.ne) (hy.int_on measure_Ico_lt_top.ne)]
  exact add_le_add ht ht'

theorem sparse {d R : ℕ → ℝ} {N : ℕ}
    (hs : ∀ i ∈ s, Nonempty (Stage M₀ p i (d i) (R i)))
    (h : ∀ i ∈ s, ∀ j ∈ s, i < j → i+N ≤ j)
    (hg : ∀ i j, i+N ≤ j → 4000000*R j ≤ d i)
    (hab : a ≤ b) (hb : ∀ i ∈ s, 4000000*R i ≤ b-a) :
    Cash M₀ p s a b (b-a) := by
  induction s using Finset.induction_on_min generalizing a b with
  | empty => exact Cash.empty _ hab
  | insert i t hi ih =>
    obtain ⟨hh⟩ := hs i (mem_insert_self _ _)
    refine hh.apply hi ?_ (hb i (mem_insert_self _ _))
    intro x y hxy
    refine ih (fun j hj => hs j (mem_insert_of_mem hj))
      (fun j hj k hk => h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      (by linarith only [hh.pos,hxy]) ?_
    intro j hj
    exact (hg _ _ (h i (mem_insert_self _ _) j (mem_insert_of_mem hj) (hi j hj))).trans hxy

theorem residues {N : ℕ} (hn : 0 < N)
    (h : ∀ r, Fund p (s.filter fun i => i % N = r) a b C) :
    Fund p s a b (N*C) := by
  let f (m : ℕ) := s.filter fun i => i % N < m
  have hh (m : ℕ) : Fund p (f m) a b (m*C) := by
    induction m with
    | zero =>
      simpa [f] using Fund.empty p a b
    | succ m ih =>
      have he : f (m+1) = f m ∪ s.filter fun i => i % N = m := by
        ext i; simp only [f,mem_filter,Finset.mem_union,← and_or_left]
        exact and_congr_right fun _ => by omega
      have hd : Disjoint (f m) (s.filter fun i => i % N = m) := by
        exact Finset.disjoint_left.mpr fun i hi hi' =>
          (mem_filter.mp hi).2.ne (mem_filter.mp hi').2
      rw [he,Nat.cast_succ,add_mul,one_mul]
      exact ih.join (h m) hd
  have ht : f N = s := filter_true_of_mem (fun i _ => Nat.mod_lt i hn)
  exact ht ▸ hh N

theorem packages {d R : ℕ → ℝ} {N : ℕ} (hn : 0 < N)
    (hs : ∀ i ∈ s, Nonempty (Stage M₀ p i (d i) (R i)))
    (hg : ∀ i j, i+N ≤ j → 4000000*R j ≤ d i)
    (hab : a ≤ b) (hb : ∀ i ∈ s, 4000000*R i ≤ b-a) :
    Fund p s a b (N*(b-a)) := by
  apply residues hn
  intro r
  apply Cash.fund
  refine sparse (fun i hi => hs i (mem_filter.mp hi).1) ?_ hg hab
    (fun i hi => hb i (mem_filter.mp hi).1)
  intro i hi j hj hij
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  obtain ⟨m,hm⟩ := Nat.modEq_iff_dvd' hij.le |>.mp (show Nat.ModEq N i j from hi'.trans hj'.symm)
  have ht : 1 ≤ m := by
    by_contra! h'
    rw [Nat.lt_one_iff.mp h',mul_zero] at hm
    omega
  have hh := Nat.mul_le_mul_left N ht
  omega

end StandardMapModerateThreshold.Decay

/-!
## A linear price for each activated block
-/

namespace StandardMapModerateThreshold.Decay

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Set Flow

variable {p : ℝ → Rule} {s : Finset ℕ} {i : ℕ} {a b d C : ℝ} {Z : ℝ → ℝ}

private theorem exp_six : exp 0.06 ≤ 1.06184 := by
  have he := exp_bound (by norm_num : |(0.06:ℝ)| ≤ 1) (by decide : 0 < 6)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith only [(abs_le.mp he).2]

theorem credit_le : exp (-0.000001) ≤ discount := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),discount]
  linarith only [add_one_le_exp 0.000001]

theorem ticket_le {y : ℝ} (h : y ∈ Icc (0:ℝ) 1) :
    exp (ticket 1 y) ≤ 0.97727 + 0.06044*y := by
  have hh := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ 0.06)
    (sub_nonneg.mpr h.2) h.1 (sub_add_cancel _ _)
  rw [smul_eq_mul,mul_zero,zero_add,smul_eq_mul,mul_comm y,smul_eq_mul,exp_zero,mul_one,
    smul_eq_mul] at hh
  apply (exp_le_exp.mpr (show ticket 1 y ≤ 0.06*y-0.023 by unfold ticket; linarith only)).trans
  rw [exp_sub,div_le_iff₀ (exp_pos _)]
  have hu := quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.023)
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by linarith only [h.1] :
    (0:ℝ) ≤ 0.97727+0.06044*y))
  linarith only [hh,h.1,mul_le_mul_of_nonneg_left exp_six h.1]

theorem last_le : exp (ticket 1 1) ≤ 2 :=
  (ticket_le ⟨zero_le_one,le_rfl⟩).trans (by norm_num)

/-- A single real variable bounds every charge in a small child interval. -/
structure Price (p : ℝ → Rule) (i : ℕ) (a b d : ℝ) (Z : ℝ → ℝ) : Prop where
  int : IntegrableOn Z (Ico a b)
  price : (∫ t in Ico a b, Z t) ≤ (b-a)*0.375
  unit : ∀ t ∈ Ico a b, Z t ∈ Icc 0 1
  test : ∀ x ∈ Ico a b, ∀ t ∈ Ico a b, |x-t| ≤ 2*d → p x i (ticket 1 (Z t))

theorem Price.block (h : Price p i a b d Z) (hab : a ≤ b) :
    Block continuousSchedule p i a b d discount := by
  have hc := integrableOn_const (C := (0.97727:ℝ)) (μ := volume) (s := Ico a b) measure_Ico_lt_top.ne
  refine ⟨_,hc.add (h.int.const_mul 0.06044),?_,
    fun x hx t ht hh => ⟨_,h.test x hx t ht hh,ticket_le (h.unit t ht)⟩⟩
  simp only [Pi.add_apply]
  rw [integral_add hc (h.int.const_mul _),integral_const_mul,
    setIntegral_const,volume_real_Ico,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul,discount]
  linarith only [h.price,hab]

end StandardMapModerateThreshold.Decay
