module

public import StandardMapModerateThreshold.Trial.Pair

/-!
# A clipped sum of excess charges on a moving segment
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Pilot

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y t a b s D B : ℝ} {i n : ℕ} {hk : 1550 ≤ K k}

open Meter (entry restarts admission rest_fee avg₀)
open Signal (Live)

variable {p : Point}

def excess (i : ℕ) (x : ℝ) := max 0 (0.0745*x - 60.36032 + 0.2235*((i-10:ℕ):ℝ))

def factor (i : ℕ) : ℝ := 1.22^(i-20)

theorem factor_pos (i : ℕ) : 0 < factor i := by unfold factor; positivity

theorem first_exp (i : ℕ) :
    exp (0.197872*((i-20:ℕ):ℝ)) ≤ factor i := by
  rw [mul_comm,exp_natCast_mul]
  apply pow_le_pow_left₀ (exp_pos _).le
  refine (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 5)).trans ?_
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem raise (x : ℝ) : 1+x-3 ≤ 0.05 * exp x := by
  have he := add_one_le_exp (x-3)
  have hu : 1 ≤ 0.05 * exp 3 := by linarith only [exp_three]
  have hv := mul_le_mul_of_nonneg_right hu (exp_pos (x-3)).le
  rw [mul_assoc,← exp_add,add_sub_cancel,one_mul] at hv
  linarith only [he,hv]

private theorem shift_bound (i n : ℕ) (hn : i+n = 2210) :
    0.025628*n + 0.2235*((i-10:ℕ):ℝ) ≤ 58.36032 + 0.197872*((i-20:ℕ):ℝ) := by
  have hh : (i:ℝ)+n = 2210 := by exact_mod_cast hn
  rcases le_or_gt 20 i with hi|hi
  · rw [Nat.cast_sub hi,Nat.cast_sub (show 10 ≤ i by omega)]
    push_cast; linarith only [hh]
  rw [Nat.sub_eq_zero_of_le hi.le,Nat.cast_zero]
  rcases le_or_gt 10 i with ht|ht
  · rw [Nat.cast_sub ht]
    push_cast; linarith only [hh,show (i:ℝ) ≤ 20 by exact_mod_cast hi.le]
  rw [Nat.sub_eq_zero_of_le ht.le,Nat.cast_zero]
  linarith only [hh,Nat.cast_nonneg (α:=ℝ) i]

theorem major (hn : i+n = 2210) (ht : t ≤ x)
    (hs : 0 ≤ s) (hu : 0.94*exp (0.0745*x-0.025628*n-1.058*s) ≤ y) :
    excess i t ≤ (0.054*factor i)*y + 1.058*s := by
  have hy := (show 0 ≤ 0.94*exp (0.0745*x-0.025628*n-1.058*s) by positivity).trans hu
  have hf := factor_pos i
  apply max_le (by positivity)
  have hh := (mul_le_mul_of_nonneg_right (first_exp i)
    (exp_pos (0.0745*x-0.025628*n-1.058*s)).le)
  rw [← exp_add] at hh
  have ha := raise (0.197872*((i-20:ℕ):ℝ)+(0.0745*x-0.025628*n-1.058*s))
  have hl := shift_bound i n hn
  linarith only [ht,hl,hh,ha,mul_le_mul_of_nonneg_left hu hf.le,
    mul_nonneg hf.le hy]

def output (k : ℝ) (i n : ℕ) (p : Point) :=
  (0.054*factor i)*entry k n p + 1.058*restarts k n p

theorem output_live (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (i n : ℕ) :
    Live (output k i n) := by
  have he := Meter.entry_live hk hu n
  have hr := (rest_fee hk hu n).1
  have hf := factor_pos i
  refine ⟨((pay_const (by positivity)).mul he.toPay).add
    ((pay_const (by norm_num)).mul hr.toPay),?_⟩
  intro x y a b
  rw [output,output,he.period,hr.period]

def Allow (k B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ n ≤ 2210, 1.058 * avg₀ (restarts k n) ≤ B

theorem allow_of_charge (hk : 1550 ≤ K k) (hu : K k ≤ 10000)
    (hD : Meter.Charge k D) (hd : 0 ≤ D) (hb : 1.058*D*2210 ≤ B) :
    Allow k B := by
  refine ⟨le_trans (by positivity) hb,?_⟩
  intro n hn
  have hl : (n:ℝ) ≤ 2210 := by exact_mod_cast hn
  linarith only [hb,(Meter.rest_fee_at hD hk hu n).2,mul_le_mul_of_nonneg_left hl hd]

theorem anytime (hk : 1550 ≤ K k) (hu : K k ≤ 10000) : Allow k 0.3821 :=
  allow_of_charge hk hu (Meter.restart hk) (by norm_num) (by norm_num)

theorem output_cost (ha : Allow k B) (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (i : ℕ) (hn : n ≤ 2210) :
    avg₀ (output k i n) ≤ B+0.055*factor i := by
  have he := Meter.entry_live hk hu n
  have hr := (rest_fee hk hu n).1
  have hi := he.toPay.int (μ:=OAI.StandardMapEntropy.area) lift_meas.aemeasurable
  have hj := hr.toPay.int (μ:=OAI.StandardMapEntropy.area) lift_meas.aemeasurable
  have hh := admission hk hu n
  have hs := ha.2 n hn
  unfold avg₀ output at *
  rw [integral_add (Integrable.const_mul hi _) (Integrable.const_mul hj _),
    integral_const_mul,integral_const_mul]
  linarith only [hs,mul_le_mul_of_nonneg_left hh (factor_pos i).le,factor_pos i]

end StandardMapModerateThreshold.Pilot

/-!
## Projection of the excess charge to invariant area
-/

namespace StandardMapModerateThreshold.Pilot

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k C B : ℝ} {i n : ℕ} {hk : 1550 ≤ K k}

open Meter (score count count_mono count_pay rest_fee avg₀)
open Prism (Transfer Pass depth Along)
open Relay (unit_pos unit_one)
open Trial (shift)
variable {p w : Point}

open Finset

def tally (k : ℝ) (n : ℕ) (p : Point) :=
  ∑ i ∈ range n, count (depth k p (2+i)+0.0495)

theorem tally_pay (k : ℝ) (n : ℕ) : Pay (tally k n) := by
  induction n with
  | zero => simpa [show tally k 0 = fun _ => 0 by ext; simp [tally]] using
      (pay_const (X:=Point) (le_refl (0:ℝ)))
  | succ n ih =>
    rw [show tally k (n+1) = fun p => tally k n p + count (depth k p (2+n)+0.0495) by
      ext; rw [tally,tally,sum_range_succ]]
    exact ih.add (count_pay.comp ((Spill.depth_cont k (2+n)).measurable.add_const _))

theorem score_sum (k : ℝ) (n : ℕ) (p : Point) :
    score k n p = ∑ i ∈ range n, count (depth k p i) := by
  induction n generalizing p with
  | zero => simp [score]
  | succ n ih =>
    simp only [score,ih,sum_range_succ']
    rw [add_comm]
    simp only [shift]
    rfl

def cross (k : ℝ) (n : ℕ) (p : Point) :=
  {p | Pass k p (2+n)}.indicator (fun p => excess (2210-n) (tally k n p)) p

theorem cross_pay (k : ℝ) (n : ℕ) : Pay (cross k n) := by
  have he := tally_pay k n
  obtain ⟨C,hc,hh⟩ := he.bd
  refine Pay.ind ?_ (Spill.measurable_pass _ _)
  exact ⟨(show Continuous (excess (2210-n)) by unfold excess; fun_prop).measurable.comp he.meas,
    fun _ => le_max_left _ _,excess (2210-n) C,le_max_left _ _,fun p => max_le_max le_rfl
      (by linarith only [hh p])⟩

theorem tally_le (hk : 1550 ≤ K k) (hw : Along k p w (2+n)) :
    tally k n p ≤ score k n (advancePoint k (advancePoint k w)) := by
  rw [score_sum]
  unfold tally
  apply sum_le_sum
  intro i hi
  apply count_mono
  have he : |depth k w (2+i) - depth k p (2+i)| ≤ 0.0495 := by
    rw [depth,depth,← sub_div,abs_div,abs_of_pos (unit_pos hk)]
    exact (div_le_self (abs_nonneg _) (unit_one hk)).trans
      ((abs_abs_sub_abs_le_abs_sub _ _).trans
      ((hw.1.change hk (Nat.add_lt_add_left (mem_range.mp hi) 2)).trans
        (by linarith only [Prism.tol_after (by omega : 2 ≤ 2+i)])))
  have hs : depth k w (2+i) = depth k (advancePoint k (advancePoint k w)) i := by
    rw [show 2+i = i+1+1 by omega,shift,shift]; rfl
  rw [hs] at he
  linarith only [(abs_le.mp he).2]

theorem crossing (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (hn : n ≤ 2210) :
    Transfer k (2+n) (cross k n) (Meter.later k (Meter.later k (output k (2210-n) n))) := by
  have hl := Meter.later_live k (Meter.later_live k (output_live hk hu (2210-n) n))
  refine ⟨cross_pay k n,hl.toPay,hl.period,?_,?_⟩
  · intro p hp
    by_contra h
    rw [cross,indicator_of_notMem h] at hp
    exact lt_irrefl _ hp
  intro p w hp h
  have he : cross k n p ≤ excess (2210-n) (tally k n p) :=
    indicator_le_self' (fun _ _ => le_max_left _ _) _
  exact he.trans (major (by omega) (tally_le hk h) ((rest_fee hk hu n).1.nn _)
    (Meter.moment hk hu n _))

theorem cross_trace (ha : Allow k B) (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (hn : n ≤ 2210) :
    Zoom.Trace 0.2 (cross k n)
      (1.05*(B+0.055*factor (2210-n))) (1.054*(B+0.055*factor (2210-n))) := by
  apply (crossing hk hu hn).trace hk
  change avg₀ _ ≤ _
  rw [Meter.avg_later _ (Meter.later_live _ (output_live hk hu _ _)).period,
    Meter.avg_later _ (output_live hk hu _ _).period]
  exact output_cost ha hk hu _ hn

end StandardMapModerateThreshold.Pilot

/-!
## A uniform price for all delayed starts of the projection
-/

namespace StandardMapModerateThreshold.Pilot

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y t u a b B : ℝ} {i j m : ℕ} {hk : 1550 ≤ K k}
variable {F G : Point → ℝ}
variable {p : Point} {e : ℝ}

open Trial (check check_trace)
open Zoom (state)
open Carry (Trace trace_of_bound)

variable {hu : K k ≤ 10000}

def seek (k : ℝ) : ℕ → ℕ → Point → ℝ
  | 0, _ => fun _ => 0
  | m+1, i => check k 200 (seek k m (i+1)) (fun p =>
      check k 350 (seek k m (i+2))
        (check k 70 (seek k m (i+3)) (fun _ => 0)) p +
        cross k (2210-(i+1)) p)

def pay (k : ℝ) := Transit.depart k (seek k 12) 20 0

def budget (k : ℝ) (F : Point → ℝ) (B x : ℝ) :=
  Trace k 0.2 F (0.014359+1.366716*B+0.120475*x) (0.002225+0.021247*B+0.004167*x)

theorem third (ha : Allow k B) (hk : 1550 ≤ K k) (hx : 0 ≤ x) (hf : budget k F B (1.22^3*x)) :
    Trace k 0.2 (check k 70 F (fun _ => 0)) (0.004406+0.053481*B+0.011544*x) (0.002212+0.026848*B+0.005796*x) := by
  apply check_trace hk (u:=0.0574) (v:=0.028) (e:=0.004406+0.053481*B+0.011544*x)
    (by constructor <;> norm_num) hf (trace_of_bound k (Zoom.trace_zero 0.2)) <;>
    linarith only [hx, ha.1]

theorem second (ha : Allow k B) (hk : 1550 ≤ K k) (hx : 0 ≤ x) (hf : budget k F B (1.22^2*x))
    (hg : budget k G B (1.22^3*x)) :
    Trace k 0.2 (check k 350 F (check k 70 G (fun _ => 0))) (0.009921+0.264703*B+0.041057*x)
      (0.002768+0.10602*B+0.014813*x) := by
  apply check_trace hk (u:=0.0115) (v:=0.149) (e:=0.005512+0.211194*B+0.029506*x)
    (by constructor <;> norm_num) hf (third ha hk hx hg) <;> linarith only [hx, ha.1]

theorem factor_step (i j : ℕ) : factor (i+j) ≤ 1.22^j * factor i := by
  unfold factor
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem expand {x y : ℝ} (hf : budget k F B x) (h : x ≤ y) : budget k F B y :=
  hf.mono le_rfl (by linarith only [h]) (by linarith only [h])

theorem front (ha : Allow k B) (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (i : ℕ) :
    Trace k 0.2 (cross k (2210-(i+1))) (1.059*B+0.071059*factor i)
      (1.063*B+0.071328*factor i) := by
  have hh : factor (2210-(2210-(i+1))) ≤ 1.22*factor i := by
    apply le_trans _ (show factor (i+1) ≤ 1.22*factor i by simpa using factor_step i 1)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply (trace_of_bound k (cross_trace ha hk hu (Nat.sub_le 2210 (i+1)))).mono le_rfl <;>
    linarith only [hh,factor_pos i,ha.1]

theorem seek_trace (ha : Allow k B) (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (m i : ℕ) :
    budget k (seek k m i) B (factor i) := by
  induction m generalizing i with
  | zero =>
    rw [seek]
    have hh := factor_pos i
    have := ha.1
    exact (trace_of_bound k (Zoom.trace_zero 0.2)).mono le_rfl (by positivity) (by positivity)
  | succ m ih =>
    have hx := (factor_pos i).le
    have hg := Trial.combine (second ha hk hx (expand (ih _) (factor_step i 2))
      (expand (ih _) (factor_step i 3))) (front ha hk hu i)
    rw [seek]
    apply check_trace hk (u:=0.0201) (v:=0.084) (e:=0.004432+0.042324*B+0.0083*factor i)
      (by constructor <;> norm_num) (expand (ih _) (factor_step i 1)) hg <;> linarith only [hx, ha.1]

theorem late_trace (ha : Allow k B) (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (i : ℕ) (hi : i ≤ 20) :
    budget k (seek k 12 i) B 1 := by
  have he : factor i = 1 := by rw [factor,Nat.sub_eq_zero_of_le hi,pow_zero]
  simpa only [he] using seek_trace ha hk hu 12 i

theorem pay_pay (hk : 1550 ≤ K k) (hu : K k ≤ 10000) : Pay (pay k) :=
  (Transit.depart_trace hk (late_trace (anytime hk hu) hk hu) (le_refl (0+20))).pay

theorem pay_bound (ha : Allow k B) (h : Transit.Sample hk x t a b i j) (hu : K k ≤ 10000) :
    (∫ y in Ico a b, pay k (state k x y j)) ≤ (b-a)*(0.155+1.469*B) :=
  (Transit.initial h (late_trace ha hk hu)).trans
    (mul_le_mul_of_nonneg_left (by linarith only [ha.1]) (sub_nonneg.mpr h.patch.ab))

end StandardMapModerateThreshold.Pilot

/-!
## Recovering the starting date from the two tests
-/

namespace StandardMapModerateThreshold.Pilot

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z a r : ℝ} {i j n m : ℕ} {hk : 1550 ≤ K k}
variable {F G : Point → ℝ}

open Meter (count)
open Prism (depth)
open Trial (shift)
variable {p : Point} {d e : ℝ}

open Trial (check check_eq)
open Zoom (state advance coeff)
open Relay (val)
variable {hu : K k ≤ 10000}

open Finset
open Spill (future)

def shifted (k : ℝ) (p : Point) (m n : ℕ) :=
  ∑ i ∈ range n, count (depth k p (m+2+i)+0.0495)

def Found (k : ℝ) (p : Point) (i : ℕ) (e : ℝ) :=
  ∃ m : ℕ, i+m ≤ 56 ∧ (∀ n < m+2, 5.79 < depth k p n) ∧
    excess (i+m) (shifted k p m (2210-(i+m))) ≤ e

theorem Found.back (h : Found k (advance k p) (i+1) e)
    (hp : 5.79 < val k p) : Found k p i e := by
  obtain ⟨m,hm,hs,he⟩ := h
  refine ⟨m+1,by omega,?_,?_⟩
  · rintro (_|n) hn
    · exact hp
    rw [shift]; exact hs n (by omega)
  have hh (n : ℕ) : shifted k p (m+1) n = shifted k (advance k p) m n := by
    unfold shifted
    apply sum_congr rfl
    intro j _
    rw [show m+1+2+j = m+2+j+1 by omega,shift]
  rw [show i+(m+1) = i+1+m by omega,hh]
  exact he

theorem Found.less (h : Found k p i d) (he : d ≤ e) : Found k p i e := by
  obtain ⟨m,hm,hs,ht⟩ := h
  exact ⟨m,hm,hs,ht.trans he⟩

theorem at_open (hk : 1550 ≤ K k) (hi : i ≤ 56) (ha : 350 < val k p)
    (hb : 70 < val k (advance k p)) (ht : Trial.first k 7 (advance k (advance k p)) < 1)
    (hf : future k (2212-i) p < 1) : Found k p i (cross k (2210-i) p) := by
  have hs := Trial.opening ha hb ht
  have hp := (Spill.future_ok hk (by omega) hs hf).1.pass hs
    (show 8 ≤ 2+(2210-i) by omega) (by omega)
  refine ⟨0,by omega,?_,?_⟩
  · rintro (_|n) hn
    · exact lt_trans (by norm_num) ha
    rw [show n = 0 by omega,shift]
    exact lt_trans (by norm_num) hb
  rw [cross,indicator_of_mem hp,show 2210-(2210-i) = i by omega]
  exact le_rfl

theorem branch {Q Y : Point → ℝ} (ha : 5.79 ≤ a)
    (h : check k a F G p < 1) :
    5.79 < val k p ∧
      (F (advance k p) < 1 ∧ Q (advance k p) ≤ check k a Q Y p ∨
      a < val k p ∧ G (advance k p) < 1 ∧ Y (advance k p) ≤ check k a Q Y p) := by
  rw [check_eq _ _ ha] at h ⊢
  have hh : 5.79 < val k p := lt_of_not_ge fun he => by
    rw [ite_eq_left he] at h; exact lt_irrefl _ h
  rw [ite_eq_right hh.not_ge] at h ⊢
  refine ⟨hh,?_⟩
  rcases le_or_gt (val k p) a with hc|hc
  · rw [ite_eq_left hc] at h ⊢; exact .inl ⟨h,le_rfl⟩
  rw [ite_eq_right hc.not_ge] at h ⊢; exact .inr ⟨hc,h,le_rfl⟩

theorem seek_ok (hk : 1550 ≤ K k) (hu : K k ≤ 10000)
    (hi : i+3*m ≤ 56) (ht : Trial.seek k m i p < 1) :
    Found k p i (seek k m i p) := by
  induction m generalizing i p with
  | zero => rw [Trial.seek] at ht; exact (lt_irrefl _ ht).elim
  | succ m ih =>
    rw [Trial.seek] at ht
    rw [seek]
    let Y := check k 70 (seek k m (i+3)) (fun _ => 0)
    let Q := check k 350 (seek k m (i+2)) Y
    obtain ⟨hp,⟨ht,he⟩|⟨_,ht,he⟩⟩ := branch (Q:=seek k m (i+1))
      (Y:=fun p => Q p + cross k (2210-(i+1)) p) (by norm_num) ht
    · exact ((ih (by omega) ht).less he).back hp
    refine Found.back (Found.less ?_ he) hp
    have hf := (Spill.future_trace hk hu (Nat.sub_le 2212 (i+1))).pay.nn (advance k p)
    have ha := (Trial.second hk (by positivity : 0 ≤ (0.5391:ℝ)^m)
      (Trial.seek_trace hk hu m (i+2)) (Trial.seek_trace hk hu m (i+3))).pay.nn (advance k p)
    have he₁ := le_add_of_nonneg_right (a:=Q (advance k p))
      ((cross_pay k (2210-(i+1))).nn (advance k p))
    have he₂ := (second (anytime hk hu) hk (factor_pos i).le (expand (seek_trace (anytime hk hu) hk hu m _) (factor_step i 2))
      (expand (seek_trace (anytime hk hu) hk hu m _) (factor_step i 3))).pay.nn (advance k p)
    obtain ⟨hq,⟨hq',hu'⟩|⟨ha',hq',hu'⟩⟩ := branch (Q:=seek k m (i+2))
      (Y:=Y) (by norm_num) ((le_add_of_nonneg_right hf).trans_lt ht)
    · exact ((ih (by omega) hq').back hq).less (hu'.trans he₁)
    obtain ⟨hr,⟨hr',hv⟩|⟨hb,hr',_⟩⟩ := branch (Q:=seek k m (i+3))
      (Y:=fun _ => 0) (by norm_num) hq'
    · exact (((ih (by omega) hr').back hr).back hq).less (hv.trans (hu'.trans he₁))
    exact (at_open hk (by omega) ha' hb hr' ((le_add_of_nonneg_left ha).trans_lt ht)).less
      (le_add_of_nonneg_left he₂)

open Relay (Fail value shortBand fastBand enter)
open Transit (depart)

theorem depart_ok (hk : 1550 ≤ K k) (hK : K k ≤ 10000) (hi : i+m ≤ 20) (hf : ¬ Fail k (coeff k x y) j m)
    (hc : ∀ n ≤ m, |value k (coeff k x y) (j+n) - value k (coeff k x z) (j+n)| ≤ 0.000001)
    (ht : depart k (Trial.seek k 12) m i (state k x z j) < 1) :
    Found k (state k x z j) i (depart k (seek k 12) m i (state k x z j)) := by
  induction m using Nat.strong_induction_on generalizing i j with
  | ind m ih =>
    cases m with
    | zero => rw [depart] at ht ⊢; exact seek_ok hk hK (by omega) ht
    | succ m =>
      have he := abs_le.mp (hc 0 (by omega))
      rw [Nat.add_zero] at he
      have hc' (r : ℕ) (hr : r ≤ m) (n : ℕ) (hn : n ≤ r) :
          |value k (coeff k x y) (j+1+n) - value k (coeff k x z) (j+1+n)| ≤ 0.000001 := by
        rw [show j+1+n = j+(n+1) by omega]; exact hc _ (by omega)
      rw [depart,Transit.pair,enter,enter,shortBand,fastBand,Set.mem_Ioc,Set.mem_Ioi,
        Relay.read,Zoom.next] at ht ⊢
      refine Found.back ?_ ?_
      · rw [Zoom.next]
        rcases Relay.fail_step hf with ⟨⟨h₁,h₂⟩,h⟩|⟨ha,h⟩
        · have hu : 5.79 < value k (coeff k x z) j ∧ value k (coeff k x z) j ≤ 200 :=
            ⟨by linarith only [h₁,he],by linarith only [h₂,he]⟩
          rw [ite_eq_left hu,ite_eq_right hu.2.not_gt,add_zero] at ht ⊢
          exact ih m (by omega) (by omega) h (hc' m le_rfl) ht
        unfold Relay.high at ha
        have hu : 200 < value k (coeff k x z) j := by linarith only [ha,he]
        rw [ite_eq_right (fun h => hu.not_ge h.2),ite_eq_left hu,zero_add] at ht ⊢
        exact ih (m-Relay.skip m) (by omega) (by omega) h (hc' _ (by omega)) ht
      rw [Relay.read]
      rcases Relay.fail_step hf with ⟨⟨h₁,_⟩,_⟩|⟨ha,_⟩
      · linarith only [h₁,he]
      unfold Relay.high at ha; linarith only [ha,he]

end StandardMapModerateThreshold.Pilot

/-!
## Comparison with the sum on the full scoring interval
-/

namespace StandardMapModerateThreshold.Pilot

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z t a b r : ℝ} {i j n m : ℕ} {hk : 1550 ≤ K k}

open Meter (count count_mono count_pay)
open Prism (depth)

variable {p : Point}

open Zoom (state coeff)

variable {hu : K k ≤ 10000}
open Finset
open Trial (at_site)
open Zoom (coeff state)
open Relay (value Fail)

variable {c : ℕ → ℝ}

def point (k : ℝ) (c : ℕ → ℝ) (j n : ℕ) :=
  count (value k c (j+(12+n)) + 0.0499)

def scoreAll (k : ℝ) (c : ℕ → ℝ) (j : ℕ) :=
  ∑ n ∈ range 2200, point k c j n

theorem compare (hm : m ≤ 56) (ho : ∀ n < m+2, 5.79 < depth k p n)
    (hc : ∀ n ≤ 2212, depth k p n ≤ value k c (j+n)+0.000001) :
    scoreAll k c j ≤ 3*((m-10:ℕ):ℝ) + shifted k p m (2210-m) := by
  let r := 2200-(m-10)
  have h₁ : 2200 = (m-10)+r := by unfold r; omega
  have h₂ : 2210-m = (10-m)+r := by unfold r; omega
  unfold scoreAll shifted
  rw [h₁,h₂,sum_range_add,sum_range_add,← add_assoc]
  apply add_le_add
  · apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => count_pay.nn _)
    apply le_trans (b:=∑ _n ∈ range (m-10), (3:ℝ))
    · apply sum_le_sum
      intro n hn
      replace hn := mem_range.mp hn
      apply le_trans (b:=count 2) _ (by norm_num [count])
      apply count_mono
      linarith only [hc (12+n) (by omega),ho (12+n) (by omega)]
    simp [mul_comm]
  apply sum_le_sum
  intro n hn
  replace hn := mem_range.mp hn
  apply count_mono
  rw [show m+2+(10-m+n) = 12+(m-10+n) by omega]
  unfold r at hn
  linarith only [hc (12+(m-10+n)) (by omega)]

theorem estimate (h : Transit.Sample hk x t a b i j) (hu : K k ≤ 10000)
    (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) (hd : |y-z| ≤ 3*Slope.mesh (Motion.base k) i)
    (hf : ¬ Fail k (coeff k x y) j 20) (ht : Trial.fee k x j z < 1) :
    0.0745*scoreAll k (coeff k x y) j ≤ 60.36032 + pay k (state k x z j) := by
  have hc (n : ℕ) (hn : n ≤ 2212) := Trial.close h hy hz hd (hn.trans (by decide))
  have hh : Found k (state k x z j) 0 (pay k (state k x z j)) :=
    depart_ok hk hu le_rfl hf (fun n hn => hc n (by omega)) ht
  obtain ⟨m,hm,ho,he⟩ := hh
  rw [Nat.zero_add,excess] at he
  have hs := compare (j:=j) (c:=coeff k x y) (by omega) ho (fun n hn => by
    rw [at_site]; linarith only [(abs_le.mp (hc n hn)).1])
  linarith only [hs,(max_le_iff.mp he).2]

end StandardMapModerateThreshold.Pilot
