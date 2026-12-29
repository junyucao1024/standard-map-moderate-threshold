module

public import StandardMapModerateThreshold.Spill.Penalty

/-!
# An integral estimate for a trial with two continuations
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Trial

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x t u a b C R D B J : ℝ} {m : ℕ} {hk : 1550 ≤ K k}
variable {S : Set ℝ} {g : ℝ → ℝ} {F G : Point → ℝ}

open Carry (Trace)
open Relay (val unit unit_one unit_pos applyGate ticket)
open Zoom (advance ticket_one)
open Transit (gate_int band_rate)
variable {R' d e v : ℝ} {p : Point}

def check (k a : ℝ) (F G : Point → ℝ) (p : Point) :=
  gate k (unit k) (Iic 5.79) p.1 +
    applyGate k (Ioc 5.79 a) F p + applyGate k (Ioi a) G p

theorem check_pay (k a : ℝ) (hf : Pay F) (hg : Pay G) : Pay (check k a F G) :=
  (((gate_pay k (unit k) measurableSet_Iic).comp measurable_fst).add
    ((ticket 5.79 a).pay hf k _)).add ((ticket_one a).pay hg k _)

theorem check_eq (k a : ℝ) (ha : 5.79 ≤ a) (F G : Point → ℝ) (p : Point) :
    check k a F G p =
      if val k p ≤ 5.79 then 1 else if val k p ≤ a then F (advance k p) else G (advance k p) := by
  rw [check,Relay.enter,Relay.enter]
  change (Iic (5.79:ℝ)).indicator _ (val k p) + _ + _ = _
  rcases le_or_gt (val k p) 5.79 with h|h
  · simp only [indicator_of_mem (mem_Iic.mpr h),mem_Ioc,h.not_gt,false_and,
      mem_Ioi,(h.trans ha).not_gt,ite_false,ite_eq_left h,add_zero]
  rw [indicator_of_notMem (notMem_Iic.mpr h),ite_eq_right h.not_ge,zero_add]
  rcases le_or_gt (val k p) a with hu|hu
  · simp [h,hu,hu.not_gt]
  simp [hu,hu.not_ge]

theorem sum_le (k a : ℝ) (ha : 5.79 ≤ a) (hw : Window S) :
    (∫ x in S, gate k (unit k) (Ioc 5.79 a) x) + (∫ x in S, gate k (unit k) (Ioi a) x)
      ≤ volume.real S - (∫ x in S, gate k (unit k) (Iic 5.79) x) := by
  have hi := (gate_pay k (unit k) (measurableSet_Ioc (a := 5.79) (b := a))).int_on
    (μ := volume) hw.vol
  have hj := (gate_pay k (unit k) (measurableSet_Ioi (a := a))).int_on
    (μ := volume) hw.vol
  have hl := (gate_pay k (unit k) (measurableSet_Iic (a := 5.79))).int_on
    (μ := volume) hw.vol
  rw [le_sub_iff_add_le,← integral_add hi hj]
  erw [← integral_add (hi.add hj) hl]
  have ht (x : ℝ) : gate k (unit k) (Ioc 5.79 a) x + gate k (unit k) (Ioi a) x +
      gate k (unit k) (Iic 5.79) x ≤ 1 := by
    unfold gate
    rcases le_or_gt (rad k (unit k) x) 5.79 with h|h
    · rw [indicator_of_notMem (show rad k (unit k) x ∉ Ioc 5.79 a from fun m => h.not_gt m.1),
        indicator_of_notMem (notMem_Ioi.mpr (h.trans ha)),indicator_of_mem (mem_Iic.mpr h)]
      norm_num
    rw [indicator_of_notMem (notMem_Iic.mpr h),add_zero]
    by_cases hh : rad k (unit k) x ∈ Ioc 5.79 a
    · rw [indicator_of_mem hh,indicator_of_notMem (notMem_Ioi.mpr hh.2),add_zero]
    rw [indicator_of_notMem hh,zero_add]
    exact indicator_le_self' (fun _ _ => zero_le_one) _
  simpa only [setIntegral_const,smul_eq_mul,mul_one,Pi.add_apply] using
    setIntegral_mono_on ((hi.add hj).add hl) (integrableOn_const hw.vol)
      hw.op.measurableSet (fun x _ => ht x)

theorem density (hk : 1550 ≤ K k) : Density k (unit k) 0.00043 350 := by
  apply density_test (c := 0.23) (t := 0.972) (by linarith only [hk])
    (unit_pos hk) (by norm_num) (by norm_num)
  · rw [unit,M_eq]; linarith only [hk]
  · norm_num
  rw [unit,M_eq]; linarith only [hk]

structure Choice (a u v : ℝ) : Prop where
  lo : 5.79 ≤ a
  hi : a ≤ 350
  nn : 0 ≤ u
  inv : 4 ≤ u*(a-0.2)
  main : 1.00052*(0.00043*(a-5.79)) ≤ v

theorem Choice.volume (h : Choice a u v) (hk : 1550 ≤ K k) (hw : Window S) :
    1.00052 * (∫ x in S, gate k (unit k) (Ioc 5.79 a) x) ≤ v*Flow.span S 0.502 := by
  have he := (ticket 5.79 a).low_mass (density hk) hk (by norm_num) h.hi hw (cost hk hw le_rfl)
  rw [setIntegral_const,volume_real_Ioc,max_eq_left (sub_nonneg.mpr h.lo),smul_eq_mul,mul_one] at he
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1.00052)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.main (span_nn _ (by norm_num))

theorem check_price {d : ℝ} (hk : 1550 ≤ K k) (ha : Choice a u v) (hf : Trace k 0.2 F C R)
    (hh : Trace k 0.2 G D R') (hc : D ≤ C) (h₁d : d ≤ 1) (hDd : d ≤ D)
    (he : 0.002403*(1-d) + v*(C-D) + 0.716*R + u*R' ≤ e)
    (hd : 1.00052*D+e ≤ B) (hj : 0.502*e ≤ J) :
    Trace k 0.2 (check k a F G) B J := by
  have hnn := hh.mass
  have h₀ := hf.rest
  have h₁ := hh.rest
  have hu := ha.nn
  have hv : 0 ≤ v := le_trans (by have := sub_nonneg.mpr ha.lo; positivity) ha.main
  have h₀d := sub_nonneg.mpr h₁d
  have hen : 0 ≤ e := le_trans (by have := sub_nonneg.mpr hc; positivity) he
  refine ⟨check_pay _ _ hf.pay hh.pay,?_,(by positivity : 0 ≤ 1.00052*D+e).trans hd,
    (by positivity : 0 ≤ 0.502*e).trans hj⟩
  intro S hw g hg
  have hw' := (gate_pay k (unit k) (measurableSet_Iic (a := 5.79))).int_on
    (μ := volume) hw.vol
  have hi := gate_int hw hg (ticket 5.79 a) hf.pay
  have hk' := gate_int hw hg (ticket_one a) hh.pay
  unfold check
  rw [integral_add _ hk',integral_add hw' hi]
  · have hδ := span_nn S (by norm_num : (0:ℝ) ≤ 0.502)
    have hl := band_rate hk hw hg le_rfl (ticket 5.79 a) hf
      (by norm_num : (0:ℝ) ≤ 0.716) (by norm_num)
    have hr := band_rate hk hw hg ha.lo (ticket_one a) hh hu ha.inv
    have hs := mul_le_mul_of_nonneg_left (sum_le k a ha.lo hw)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.00052) hnn)
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right hd measureReal_nonneg) hj)
    have hx := mul_le_mul_of_nonneg_right he hδ
    rw [Flow.span] at hx
    have hz := Relay.gate_bound hk (by norm_num : (0:ℝ) ≤ 5.79) (by norm_num) hw
    have hnn' : 0 ≤ ∫ x in S, gate k (unit k) (Iic 5.79) x :=
      integral_nonneg fun x => (gate_pay k (unit k) measurableSet_Iic).nn x
    have hfactor := mul_le_mul_of_nonneg_right (by linarith only [hDd,hnn] : d ≤ 1.00052*D) hnn'
    have hgate := mul_le_mul_of_nonneg_left hz h₀d
    have hy := mul_le_mul_of_nonneg_right (ha.volume hk hw) (sub_nonneg.mpr hc)
    have hu₁ := mul_le_mul_of_nonneg_right (div_le_self
      (by positivity : 0 ≤ 0.716*R) (unit_one hk)) hδ
    have hu₂ := mul_le_mul_of_nonneg_right (div_le_self (mul_nonneg hu h₁) (unit_one hk)) hδ
    unfold Flow.span at hl hr hy hgate hδ hu₁ hu₂
    linarith only [hl,hr,hs,hx,hgate,hfactor,hy,hu₁,hu₂,mul_nonneg h₀d hδ]
  exact hw'.add hi

theorem check_trace (hk : 1550 ≤ K k) (ha : Choice a u v) (hf : Trace k 0.2 F C R)
    (hh : Trace k 0.2 G D R') (hc : D ≤ C)
    (he : 0.00241 + v*(C-D) + 0.716*R + u*R' ≤ e)
    (hd : 1.00052*D+e ≤ B) (hj : 0.502*e ≤ J) :
    Trace k 0.2 (check k a F G) B J :=
  check_price hk ha hf hh hc zero_le_one hh.mass (by linarith only [he]) hd hj

end StandardMapModerateThreshold.Trial

/-!
## A bounded search for the start of the area estimate
-/

namespace StandardMapModerateThreshold.Trial

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y t u a b r s C R D B J : ℝ} {i j n m : ℕ} {hk : 1550 ≤ K k}
variable {S : Set ℝ} {g : ℝ → ℝ} {F G : Point → ℝ}

open Carry (Trace)
open Zoom (state)

variable {R' d e v : ℝ} {p : Point}

open Carry (trace_of_bound)
open Spill (future future_trace)

def first (k : ℝ) : ℕ → Point → ℝ
  | 0 => fun _ => 0
  | n+1 => check k 5.79 (fun _ => 0) (first k n)

def seek (k : ℝ) : ℕ → ℕ → Point → ℝ
  | 0, _ => fun _ => 1
  | m+1, i => check k 200 (seek k m (i+1)) (fun p =>
      check k 350 (seek k m (i+2))
        (check k 70 (seek k m (i+3)) (first k 7)) p +
        future k (2212-(i+1)) p)

def pay (k : ℝ) := Transit.depart k (seek k 12) 20 0

/-- The charge on the failed gate replaces the continuation on that gate. -/
private theorem first_step (hk : 1550 ≤ K k) {d r : ℝ}
    (hh : Trace k 0.2 (first k n) d r) (hu : d ≤ 1)
    (he : 0.002403*(1-d) + 0.716*r ≤ e)
    (hb : 1.00052*d+e ≤ B) (hj : 0.502*e ≤ J) :
    Trace k 0.2 (first k (n+1)) B J := by
  have hz : Trace k 0.2 (fun _ => 0) d 0 :=
    (trace_of_bound k (Zoom.trace_zero 0.2)).mono le_rfl hh.mass le_rfl
  exact check_price hk (u:=0.716) (v:=0) (by constructor <;> norm_num)
    hz hh le_rfl hu le_rfl (by linarith only [he]) hb hj

theorem first_trace (hk : 1550 ≤ K k) :
    Trace k 0.2 (first k 7) 0.024 0.00185 := by
  have h0 : Trace k 0.2 (first k 0) 0 0 := trace_of_bound k (Zoom.trace_zero 0.2)
  have h1 := first_step hk (B:=0.002403) (J:=0.001207) (e:=0.002403) h0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := first_step hk (B:=0.005667) (J:=0.001638) (e:=0.003262) h1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := first_step hk (B:=0.009233) (J:=0.001789) (e:=0.003563) h2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := first_step hk (B:=0.0129) (J:=0.001839) (e:=0.003662) h3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := first_step hk (B:=0.016596) (J:=0.001852) (e:=0.003689) h4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := first_step hk (B:=0.020295) (J:=0.001853) (e:=0.00369) h5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := first_step hk (B:=0.024) (J:=0.00185) (e:=0.003681) h6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h7

theorem combine (hf : Trace k 0.2 F C R) (hg : Trace k 0.2 G D R') :
    Trace k 0.2 (fun p => F p + G p) (C+D) (R+R') := by
  refine ⟨hf.pay.add hg.pay,?_,add_nonneg hf.mass hg.mass,add_nonneg hf.rest hg.rest⟩
  intro S hw g hh
  rw [integral_add (graph_int hw hh.toGraph hf.pay) (graph_int hw hh.toGraph hg.pay),
    add_mul,add_add_add_comm]
  exact add_le_add (hf.bound _ hw _ hh) (hg.bound _ hw _ hh)

def budget (k : ℝ) (F : Point → ℝ) (x : ℝ) :=
  Trace k 0.2 F (0.0916479+x) (0.0028665+0.15267*x)

theorem third (hk : 1550 ≤ K k) (hx : 0 ≤ x) (hf : budget k F x) :
    Trace k 0.2 (check k 70 F (first k 7)) (0.0303851+0.1369365*x) (0.0031991+0.0687422*x) := by
  have he := first_trace hk
  apply check_price hk (d:=0.024) (u:=0.0573066) (v:=0.0276247) (e:=0.0063726+0.1369365*x)
    (by constructor <;> norm_num) hf he <;> linarith only [hx]

theorem second (hk : 1550 ≤ K k) (hx : 0 ≤ x) (hf : budget k F x) (hg : budget k G x) :
    Trace k 0.2 (check k 350 F (check k 70 G (first k 7))) (0.0438923+0.3749144*x)
      (0.0067727+0.1194292*x) := by
  apply check_price hk (d:=0.0303851) (u:=0.0114352) (v:=0.1480873) (e:=0.0134913+0.2379066*x)
    (by constructor <;> norm_num) hf (third hk hx hg) <;> linarith only [hx]

theorem next (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (hx : 0 ≤ x) (hf : budget k F x) (hg : budget k G x)
    {H : Point → ℝ} (hh : budget k H x) (i : ℕ) :
    budget k (check k 200 F (fun p =>
      check k 350 G (check k 70 H (first k 7)) p + future k (2212-(i+1)) p)) (0.5391*x) := by
  have he := combine (second hk hx hg hh) (trace_of_bound k
    (future_trace hk hu (Nat.sub_le 2212 (i+1))))
  apply check_price hk (d:=0.0858933) (u:=0.0200201) (v:=0.0835538) (e:=0.0057095+0.163931*x)
    (by constructor <;> norm_num) hf he <;> linarith only [hx]

theorem seek_trace (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (m i : ℕ) : budget k (seek k m i) (0.5391^m) := by
  induction m generalizing i with
  | zero =>
    rw [seek,pow_zero]
    refine ⟨pay_const zero_le_one,?_,by norm_num,by norm_num⟩
    intro S hw g hg
    rw [setIntegral_const,smul_eq_mul]
    linarith only [measureReal_nonneg (μ := volume) (s := S)]
  | succ m ih =>
    rw [seek,pow_succ']
    exact next hk hu (by positivity) (ih _) (ih _) (ih _) _

theorem late_trace (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (i : ℕ) :
    Trace k 0.2 (seek k 12 i) 0.0922506 0.0029585 :=
  (seek_trace hk hu _ i).mono le_rfl (by norm_num) (by norm_num)

theorem pay_pay (hk : 1550 ≤ K k) (hu : K k ≤ 10000) : Pay (pay k) :=
  (Transit.depart_trace hk (fun i _ => late_trace hk hu i) (le_refl (0+20))).pay

theorem pay_bound (h : Transit.Sample hk x t a b i j) (hu : K k ≤ 10000) :
    (∫ y in Ico a b, pay k (state k x y j)) ≤ (b-a)*0.102653 :=
  (Transit.initial h (fun i _ => late_trace hk hu i)).trans
    (mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.mpr h.patch.ab))

end StandardMapModerateThreshold.Trial

/-!
## The row and product conditions inherited after a successful search
-/

namespace StandardMapModerateThreshold.Trial

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z a r : ℝ} {i j n m : ℕ} {hk : 1550 ≤ K k}
variable {F G : Point → ℝ}

open Relay (val)
open Zoom (advance state)

variable {d : ℝ} {p : Point}

open Spill (future future_nn start)
open Prism (depth cutoff)
open Zoom (coeff)

theorem shift (k : ℝ) (p : Point) (i : ℕ) :
    depth k p (i+1) = depth k (advance k p) i := by
  rw [Spill.depth_eq,Spill.depth_eq,show advance k p = advancePoint k p by rfl,
    advance_proj,level,level,v_shift,Nat.cast_succ]

theorem at_start (k : ℝ) (p : Point) : depth k p 0 = val k p := rfl

theorem at_site (k x y : ℝ) (j i : ℕ) :
    depth k (state k x y j) i = Relay.value k (coeff k x y) (j+i) := by
  induction i generalizing j with
  | zero => exact Relay.read k x y j
  | succ i ih =>
    rw [shift,Zoom.next,ih,show j+1+i = j+(i+1) by omega]

structure Safe (k : ℝ) (p : Point) (n : ℕ) (d : ℝ) : Prop where
  opening : ∀ i, i < 9 ∨ i+2199 < n → 5.79 < depth k p i
  all : ∀ i < n+128, 0.0085 < depth k p i
  pair : ∀ i, i+1 < n+128 → 5.42 < depth k p i * depth k p (i+1)
  last : 0.51 < depth k p (n-1)
  tip : 30.2 < depth k p (n-1) * depth k p n
  cost : Finish.cost (Finish.raw k n p) ≤ d

theorem Safe.prepend (h : Safe k (advance k p) n d)
    (hn : 0 < n) (hp : 5.79 < val k p) : Safe k p (n+1) d := by
  refine ⟨?_,?_,?_,?_,by rw [show n+1-1 = n-1+1 by omega,shift,shift]; exact h.tip,?_⟩
  · rintro (_|i) hi
    · exact hp
    rw [shift]; exact h.opening _ (by omega)
  · rintro (_|i) hi
    · exact lt_trans (by norm_num) hp
    rw [shift]; exact h.all _ (by omega)
  · rintro (_|i) hi
    · rw [at_start,shift]
      exact lt_of_lt_of_le (by norm_num)
        (mul_le_mul hp.le (h.opening 0 (.inl (by decide))).le (by norm_num) (by linarith only [hp]))
    rw [shift,shift k p]
    exact h.pair _ (by omega)
  · rw [show n+1-1 = n-1+1 by omega,shift]; exact h.last
  have he : Finish.raw k (n+1) p = Finish.raw k n (advance k p) := by
    unfold Finish.raw
    apply Finset.sum_congr rfl
    intro a _
    rw [show n+1+a = n+a+1 by omega,shift]
  rw [he]; exact h.cost

theorem first_ok (h : first k n p < 1) : ∀ i < n, 5.79 < depth k p i := by
  induction n generalizing p with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [first,check_eq _ _ le_rfl] at h
    have hh : 5.79 < val k p := lt_of_not_ge fun he => by
      rw [ite_eq_left he] at h; exact lt_irrefl _ h
    rw [ite_eq_right hh.not_ge,ite_eq_right hh.not_ge] at h
    rintro (_|i) hi
    · exact hh
    rw [shift]
    exact ih h i (by omega)

theorem opening (ha : 350 < val k p) (hb : 70 < val k (advance k p))
    (ht : first k 7 (advance k (advance k p)) < 1) : start k p := by
  rintro (_|_|i) hi
  · exact ha
  · rw [shift]; exact hb
  rw [shift,shift]
  exact first_ok ht i (by omega)

theorem check_ok (ha : 5.79 ≤ a) (h : check k a F G p ≤ d) (ht : d < 1) :
    5.79 < val k p ∧ (F (advance k p) ≤ d ∨ a < val k p ∧ G (advance k p) ≤ d) := by
  rw [check_eq _ _ ha] at h
  split at h
  · exact (ht.not_ge h).elim
  rename_i hp
  refine ⟨lt_of_not_ge hp,?_⟩
  split at h
  · exact .inl h
  exact .inr ⟨lt_of_not_ge ‹_›,h⟩

theorem success (hk : 1550 ≤ K k) (hl : 9 ≤ n) (hu : n ≤ 2208) (hs : start k p)
    (ht : future k n p ≤ d) (hd : d < 1) : Safe k p n d := by
  obtain ⟨hc,hh,hj,he⟩ := Spill.future_ok hk hl hs (ht.trans_lt hd)
  refine ⟨fun i hi => lt_of_le_of_lt ?_ (hs i (by omega)),fun _ => hc.safe,fun _ => hc.pair,hh,hj,he.trans ht⟩
  unfold cutoff; split_ifs <;> norm_num

theorem Safe.back (h : Safe k (advance k p) (2212-(i+1)) d)
    (hi : i ≤ 56) (hp : 5.79 < val k p) : Safe k p (2212-i) d := by
  rw [show 2212-i = 2212-(i+1)+1 by omega]
  exact h.prepend (by omega) hp

theorem seek_ok (hk : 1550 ≤ K k) (hK : K k ≤ 10000) (hi : i+3*m ≤ 56) (hl : 4 ≤ i)
    (ht : seek k m i p ≤ d) (hd : d < 1) : Safe k p (2212-i) d := by
  induction m generalizing i p with
  | zero => rw [seek] at ht; exact (hd.not_ge ht).elim
  | succ m ih =>
    rw [seek] at ht
    obtain ⟨hp,ht|⟨_,ht⟩⟩ := check_ok (by norm_num) ht hd
    · exact (ih (by omega) (by omega) ht).back (by omega) hp
    apply Safe.back _ (by omega) hp
    have hf := future_nn hk (2212-(i+1)) (advance k p)
    have ha := (second hk (by positivity : 0 ≤ (0.5391:ℝ)^m)
      (seek_trace hk hK m (i+2)) (seek_trace hk hK m (i+3))).pay.nn (advance k p)
    obtain ⟨hq,hq'|⟨ha',hq'⟩⟩ := check_ok (by norm_num)
      ((le_add_of_nonneg_right hf).trans ht) hd
    · exact (ih (by omega) (by omega) hq').back (by omega) hq
    obtain ⟨hr,hr'|⟨hb,hr'⟩⟩ := check_ok (by norm_num) hq' hd
    · exact ((ih (by omega) (by omega) hr').back (by omega) hr).back (by omega) hq
    exact success hk (by omega) (by omega) (opening ha' hb (hr'.trans_lt hd))
      ((le_add_of_nonneg_left ha).trans ht) hd

open Relay (Fail value shortBand fastBand enter)
open Transit (depart)

theorem depart_ok (hk : 1550 ≤ K k) (hK : K k ≤ 10000) (hi : i+m ≤ 20) (hl : 20 ≤ 5*i+m) (hf : ¬ Fail k (coeff k x y) j m)
    (hc : ∀ n ≤ m, |value k (coeff k x y) (j+n) - value k (coeff k x z) (j+n)| ≤ 0.000001)
    (ht : depart k (seek k 12) m i (state k x z j) ≤ d) (hd : d < 1) :
    Safe k (state k x z j) (2212-i) d := by
  induction m using Nat.strong_induction_on generalizing i j with
  | ind m ih =>
    cases m with
    | zero => rw [depart] at ht; exact seek_ok hk hK (by omega) (by omega) ht hd
    | succ m =>
      have he := abs_le.mp (hc 0 (by omega))
      rw [Nat.add_zero] at he
      have hc' (r : ℕ) (hr : r ≤ m) (n : ℕ) (hn : n ≤ r) :
          |value k (coeff k x y) (j+1+n) - value k (coeff k x z) (j+1+n)| ≤ 0.000001 := by
        rw [show j+1+n = j+(n+1) by omega]; exact hc _ (by omega)
      rw [depart,Transit.pair,enter,enter,shortBand,fastBand,mem_Ioc,mem_Ioi,
        Relay.read,Zoom.next] at ht
      refine Safe.back ?_ (by omega) ?_
      · rw [Zoom.next]
        rcases Relay.fail_step hf with ⟨⟨h₁,h₂⟩,h⟩|⟨ha,h⟩
        · have hu : 5.79 < value k (coeff k x z) j ∧ value k (coeff k x z) j ≤ 200 :=
            ⟨by linarith only [h₁,he],by linarith only [h₂,he]⟩
          rw [ite_eq_left hu,ite_eq_right hu.2.not_gt,add_zero] at ht
          exact ih m (by omega) (by omega) (by omega) h (hc' m le_rfl) ht
        unfold Relay.high at ha
        have hu : 200 < value k (coeff k x z) j := by linarith only [ha,he]
        rw [ite_eq_right (fun h => hu.not_ge h.2),ite_eq_left hu,zero_add] at ht
        have := Relay.skip_max m
        exact ih (m-Relay.skip m) (by omega) (by omega) (by omega) h (hc' _ (by omega)) ht
      rw [Relay.read]
      rcases Relay.fail_step hf with ⟨⟨h₁,_⟩,_⟩|⟨ha,_⟩
      · linarith only [h₁,he]
      unfold Relay.high at ha; linarith only [ha,he]

end StandardMapModerateThreshold.Trial
