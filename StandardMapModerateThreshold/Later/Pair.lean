module

public import StandardMapModerateThreshold.Later.Tail

/-!
# Integrating the clipped penalty of the last row
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Later

open Shadow Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x u : ℝ} {p : Plane} {hk : 10000 ≤ K k}

open Decay

def toll (k u : ℝ) := pen (base k) ((u-0.00001)*highScale k)

theorem toll_pay (hk : 10000 ≤ K k) : Pay (toll k) :=
  ⟨((pen_cont _).comp (show Continuous (fun u => (u-0.00001)*highScale k) by fun_prop)).measurable,
    fun _ => pen_nn _ _,1,zero_le_one,fun _ => pen_le (regime hk) _⟩

theorem coeff_bound (hk : 10000 ≤ K k) : log 11200 - 0.2*base k ≤ log 1800 := by
  have hh : pw (base k) (-0.2) ≤ 1800 / 11200 :=
    (regime hk).pow_cert 1 5 9 56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl := log_le_log (pw_pos _ _) hh
  rw [pw,log_exp,log_div (by norm_num) (by norm_num)] at hl
  linarith only [hl]

theorem log_bound (hk : 10000 ≤ K k) (hu : 0 < u) :
    toll k (u+1) ≤ max 0 ((log 1800-log u)/(base k*0.8)) := by
  have hr := scale_high hk
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  have hs : u*M k/11200 ≤ max 1 (((u+1-0.00001)*highScale k-0.5)/1.12) := by
    apply le_max_of_le_right
    rw [show u*M k/11200 = u*highScale k/1.12 by unfold highScale; ring]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith only [hr]
  have hb := log_le_log (by positivity) hs
  rw [log_div (by positivity) (by norm_num),log_mul hu.ne' hm.ne'] at hb
  have hl := (regime hk).pos
  unfold toll pen
  apply max_le_max le_rfl
  have he := coeff_bound hk
  unfold base at *
  field_simp
  linarith only [hb,he]

theorem toll_zero (hk : 10000 ≤ K k) (hu : 1801 ≤ u) : toll k u ≤ 0 := by
  have hl : 1800 ≤ u-1 := by linarith only [hu]
  have hh := log_bound hk (show 0 < u-1 by linarith only [hl])
  rw [sub_add_cancel] at hh
  exact hh.trans (max_le le_rfl (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (log_le_log (by norm_num) hl)) (mul_nonneg (regime hk).pos.le (by norm_num))))

theorem toll_bill (hk : 10000 ≤ K k) : (∫ u in Ioc 0 1801, toll k u) ≤ 246 := by
  have hf := toll_pay hk
  have h₀ : (∫ u in (0:ℝ)..1, toll k u) ≤ 1 := by
    simpa using intervalIntegral.integral_mono_on zero_le_one (hf.interval 0 1)
      (intervalIntegrable_const (c := (1:ℝ))) (fun u _ => pen_le (regime hk) _)
  have hs : IntervalIntegrable log volume 0 1800 := intervalIntegral.intervalIntegrable_log'
  have ht := intervalIntegral.integral_comp_add_right (a := 0) (b := 1800) (toll k) 1
  simp only [zero_add,show (1800:ℝ)+1=1801 by norm_num] at ht
  have hn := (regime hk).pos
  have h₁ : (∫ u in (1:ℝ)..1801, toll k u) ≤ 245 := by
    rw [← ht]
    calc
      _ ≤ ∫ u in (0:ℝ)..1800, (log 1800-log u)/(base k*0.8) := by
        have hi := (hf.comp (measurable_id'.add_const 1)).interval 0 1800
        apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hi
          ((intervalIntegrable_const.sub hs).div_const _)
        intro u hu
        refine (log_bound hk hu.1).trans (max_le ?_ le_rfl)
        exact div_nonneg (sub_nonneg.mpr (log_le_log hu.1 hu.2.le)) (by positivity)
      _ ≤ 245 := by
        rw [intervalIntegral.integral_div,intervalIntegral.integral_sub intervalIntegrable_const hs,
          intervalIntegral.integral_const,smul_eq_mul,integral_log,log_zero,
          div_le_iff₀ (by positivity)]
        linarith only [(regime hk).base]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1801),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.interval 0 1) (hf.interval 1 1801)]
  linarith only [h₀,h₁]

theorem avg_toll (hk : 10000 ≤ K k) : avg k (toll k) ≤ 0.01604 := by
  have hf := toll_pay hk
  have hs := (hf.comp (rad_cont k (highScale k)).measurable).int_on (μ := volume)
    (S := Ioo 0 1) measure_Ioo_lt_top.ne
  have hl : 1550 ≤ K k := by linarith only [hk]
  have ht := (wide_density hk).on_range hl (window_Ioo 0 1) (cost_period hl) (le_refl 0)
    (by norm_num : (1801:ℝ) ≤ 2000) hs (hf.int_on measure_Ioc_lt_top.ne) (fun _ _ => hf.nn _)
    (fun _ _ _ => le_rfl) (fun x _ hx hn => toll_zero hk
      (le_of_not_gt fun hu => hn ⟨hx,hu.le⟩))
  rw [span_period,mul_one] at ht
  exact ht.trans (by linarith only [toll_bill hk])

def future (k : ℝ) (p : Point) := tail k p + single k 1500 (toll k) p

theorem future_trace (hk : 10000 ≤ K k) : Zoom.Trace 0.017 (future k) 0.08653 0.08769 :=
  (add (tail_trace hk) (single_trace hk 1500 (toll_pay hk) (avg_toll hk))).mono
    le_rfl (by norm_num) (by norm_num)

end StandardMapModerateThreshold.Later

/-!
## The first ten tests and the cost after the eleven early gates
-/

namespace StandardMapModerateThreshold.Later

open Shadow Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y s t : ℝ} {p q : Plane} {i j n : ℕ} {hk : 10000 ≤ K k}

open Zoom Carry Decay
variable {a b : ℝ} {F : Point → ℝ}

def first (k : ℝ) :=
  hit k 90.01 (hit k 350.01 (hit k 105.01 (Zoom.scan k 16.01 7 (fun _ => 0))))

theorem first_trace (hk : 10000 ≤ K k) : Zoom.Trace 0.25 (first k) 0.04391 0.00316 := by
  have h₀ := seven hk (by decide : 7 ≤ 7)
  have h₁ := h₀.hit hk (s := 0.25) (q := 105.01) (d := 0.00676)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := h₁.hit hk (s := 0.25) (q := 350.01) (d := 0.02245)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := h₂.hit hk (s := 0.25) (q := 90.01) (d := 0.00629)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h₃.mono le_rfl (by norm_num) (by norm_num)

theorem pass_many (k x y s : ℝ) (j n : ℕ) (F : Point → ℝ)
    (h : ∀ i < n, s < value k (coeff k x y) (j+i)) :
    (Zoom.pass k s)^[n] F (state k x y j) = F (state k x y (j+n)) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',pass_eq,read,ite_eq_left (show s < value k (coeff k x y) j from h 0 (Nat.succ_pos _)),Zoom.next,
      ih _ (fun i hi => by rw [show j+1+i = j+(i+1) by omega]; exact h _ (by omega)),
      show j+1+n = j+(n+1) by omega]

def relaxed (k : ℝ) (c : ℕ → ℝ) (j : ℕ) :=
  ∀ i < 11, Decay.gate i-0.01 < value k c (j+i)

theorem inside_eq (h : relaxed k (coeff k x y) j) (F : Point → ℝ) :
    inside k F (state k x y j) = F (state k x y (j+11)) := by
  have h₁ (i : ℕ) (hi : i < 4) : 5.99 < value k (coeff k x y) (j+i) := by
    have hh := h i (by omega)
    rw [Decay.gate,ite_eq_left hi] at hh
    linarith only [hh]
  have h₂ (i : ℕ) (hi : i < 7) : 15.99 < value k (coeff k x y) (j+4+i) := by
    have hh := h (4+i) (by omega)
    rw [Decay.gate,ite_eq_right (by omega),← add_assoc] at hh
    linarith only [hh]
  rw [inside,pass_many _ _ _ _ _ _ _ h₁,pass_many _ _ _ _ _ _ _ h₂]

theorem at_site (k x y : ℝ) (j i : ℕ) :
    depth k (state k x y j) i = value k (coeff k x y) (j+i) := by
  induction i generalizing j with
  | zero => exact read k x y j
  | succ i ih =>
    have he (p : Point) : depth k p (i+1) = depth k (Zoom.advance k p) i := by
      rw [depth_eq,depth_eq,show Zoom.advance k p = advancePoint k p by rfl,
        advance_proj,Flow.level,Flow.level,v_shift,Nat.cast_succ]
    rw [he,Zoom.next,ih,show j+1+i = j+(i+1) by omega]

theorem first_ok (h : first k (state k x y (j+11)) < 1) :
    90.01 < value k (coeff k x y) (j+11) ∧ start k (state k x y (j+12)) := by
  have test {q : ℝ} {f : Point → ℝ} {j : ℕ} (h : hit k q f (state k x y j) < 1) :
      q < value k (coeff k x y) j ∧ f (state k x y (j+1)) < 1 := by
    rw [hit,Zoom.next,read] at h
    split at h
    · exact (lt_irrefl _ h).elim
    next hn => exact ⟨lt_of_not_ge hn,h⟩
  obtain ⟨h₀,h'⟩ := test h
  obtain ⟨h₁,h'⟩ := test h'
  obtain ⟨h₂,h'⟩ := test h'
  refine ⟨h₀,fun i hi => ?_⟩
  rw [at_site]
  rcases i with _|_|i
  · exact lt_of_le_of_lt (by norm_num [cutoff]) h₁
  · exact lt_of_le_of_lt (by norm_num [cutoff]) h₂
  have hs : 16.01 < value k (coeff k x y) (j+12+(i+2)) := by
    rw [show j+12+(i+2) = j+14+i by omega,← Zoom.read]
    exact lt_of_not_ge fun hu => h'.not_ge (scan_cost k x y 16.01 (j+14) 7 _
      (Or.inr ⟨i,by omega,hu⟩))
  suffices hq : cutoff (i+2) + 0.01 ≤ 16.01 from hq.trans_lt hs
  rw [cutoff,ite_eq_right (by omega),ite_eq_right (by omega)]
  split <;> norm_num

def bill (k : ℝ) (p : Point) := inside k (first k) p + enter k (future k) p

theorem pay_inside (k : ℝ) (hf : Pay F) : Pay (inside k F) := by
  have h (F : Point → ℝ) (hf : Pay F) (q : ℝ) (n : ℕ) : Pay ((Zoom.pass k q)^[n] F) := by
    induction n with
    | zero => exact hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact pass_pay ih k q
  exact h _ (h _ hf _ _) _ _

theorem paid_bill (hk : 10000 ≤ K k) : Pay (bill k) :=
  (pay_inside k (first_trace hk).pay).add (pay_inside k (pass_pay (future_trace hk).pay k 89.99))

theorem bill_sum (h : Sample hk x t a b i j) :
    (∫ y in Ico a b, bill k (state k x y j)) ≤ (b-a)*0.1405 := by
  have hi (F : Point → ℝ) (hf : Pay F) : IntegrableOn (fun y => inside k F (state k x y j))
      (Ico a b) := ((pay_inside k hf).comp (state_cont k x j).measurable).int_on measure_Ico_lt_top.ne
  have hh := h.inside (trace_of_bound _ (first_trace hk))
  have he := h.enter (trace_of_bound _ (future_trace hk))
  unfold bill enter
  rw [integral_add (hi _ (first_trace hk).pay) (hi _ (pass_pay (future_trace hk).pay k _))]
  exact (add_le_add hh he).trans (by rw [← mul_add]; gcongr; exact sub_nonneg.mpr h.patch.ab; norm_num)

end StandardMapModerateThreshold.Later

/-!
## The same payment works throughout a mesh neighborhood
-/

namespace StandardMapModerateThreshold.Later

open Shadow Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z t : ℝ} {p : Plane} {i j n : ℕ} {hk : 10000 ≤ K k}

open Zoom Decay Carry

variable {a b : ℝ} {c : ℕ → ℝ}

def site (k : ℝ) (c : ℕ → ℝ) (j i : ℕ) := value k c (j+12+i)

structure Wide (k : ℝ) (c : ℕ → ℝ) (j : ℕ) : Prop where
  early : ∀ i < 11, Decay.gate i < value k c (j+i)
  bridge : 90.0001 < value k c (j+11)
  first : ∀ i < 9, cutoff i < site k c j i
  rows : ∀ i < 1500, 0.561 < site k c j i
  pair : ∀ i < 1499, min (site k c j i) (site k c j (i+1)) ≤ 12 →
    90.0001 < max (site k c j i) (site k c j (i+1))
  endpt : 12 < site k c j 1499

theorem close (h : Sample hk x t a b i j) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b)
    (hd : |y-z| ≤ 3*mesh (base k) i) (hn : n ≤ 1512) :
    |value k (coeff k x y) (j+n) - value k (coeff k x z) (j+n)| ≤ 0.00001 := by
  have hr := regime hk
  have hu : speedAt k x t j ≤ pw (base k) (label i+1) := h.seed.scale.2
  have hs : speedAt k x t j * |y-z| ≤ pw (base k) (-(n:ℝ)-8) := by
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_right hd (speedAt_pos _ _ _ _).le).trans
      ((show 3*mesh (base k) i*speedAt k x t j ≤ pw (base k) (-1520) by
        refine (mul_le_mul_of_nonneg_left hu (show 0 ≤ 3*mesh (base k) i from mul_nonneg (by norm_num) (pw_pos _ _).le)).trans ?_
        rw [mesh,mul_assoc,← pw_add,show -label i-1523+(label i+1) = -1522 by ring,
          show (-1520:ℝ) = 2 + -1522 by norm_num,pw_add]
        apply mul_le_mul_of_nonneg_right _ (pw_pos _ _).le
        have hb := hr.mono (by norm_num : (1:ℝ) ≤ 2)
        rw [show pw (base k) 1 = exp (base k) by rw [pw,mul_one]] at hb
        exact le_trans (by norm_num : (3:ℝ) ≤ 10000) (hr.size.trans hb)).trans (hr.mono ?_))
    have hh : (n:ℝ) ≤ 1512 := by exact_mod_cast hn
    linarith only [hh]
  exact (h.patch.small_change hy hz hs).trans
    ((mul_le_mul_of_nonneg_left (show pw (base k) (-8) ≤ 0.000000000001 from
      hr.pow_cert 3 1 1 1000000000000 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) (by norm_num : (0:ℝ) ≤ 120000)).trans (by norm_num))

theorem wide_of_clear (h : Clear k p) (he : ∀ i < 11, Decay.gate i < value k c (j+i))
    (hb : 90.0001 < value k c (j+11))
    (hd : ∀ i < 1500, depth k p i ≤ site k c j i + 0.00001) :
    Wide k c j := by
  refine ⟨he,hb,?_,?_,?_,by linarith only [hd 1499 (by decide),h.last]⟩
  · intro i hi
    linarith only [hd i (by omega),h.first i hi]
  · intro i hi
    rcases (show i ≤ 1499 by omega).eq_or_lt with rfl|hl
    · linarith only [hd 1499 hi,h.last]
    have ht : 0.5611 < depth k p i := lt_of_not_ge fun hu => h.all i hl (.inl hu)
    linarith only [ht,hd i hi]
  intro i hi hm
  apply lt_of_not_ge
  intro hh
  obtain ⟨hu,hv⟩ := max_le_iff.mp hh
  have hi' := hd i (by omega)
  have hj := hd (i+1) (by omega)
  apply h.all i hi
  rcases min_le_iff.mp hm with hl|hl
  · exact .inr (.inl ⟨by linarith only [hi',hl],by linarith only [hj,hv]⟩)
  exact .inr (.inr ⟨by linarith only [hi',hu],by linarith only [hj,hl]⟩)

def fee (k x : ℝ) (j : ℕ) (y : ℝ) := bill k (state k x y j)

theorem pay_fee (hk : 10000 ≤ K k) (x : ℝ) (j : ℕ) :
    Pay (fee k x j) := (paid_bill hk).comp (state_cont k x j).measurable

theorem robust (h : Sample hk x t a b i j) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b)
    (hd : |y-z| ≤ 2*mesh (base k) i) (hf : ¬ Fail k (coeff k x y) j)
    (ht : fee k x j z < 1) :
    Wide k (coeff k x y) j ∧ pen (base k) |coeff k x y (j+1512)| ≤ fee k x j z := by
  have hd : |y-z| ≤ 3*mesh (base k) i := hd.trans
    (mul_le_mul_of_nonneg_right (by norm_num) (pw_pos _ _).le)
  have he (n : ℕ) (hn : n < 11) : Decay.gate n < value k (coeff k x y) (j+n) :=
    lt_of_not_ge fun hl => hf ⟨n,hn,hl⟩
  have hu (n : ℕ) (hn : n ≤ 1512) : value k (coeff k x y) (j+n) -
      value k (coeff k x z) (j+n) ≤ 0.00001 := (abs_le.mp (close h hy hz hd hn)).2
  have hr : relaxed k (coeff k x z) j := fun n hn => by
    linarith only [he n hn,hu n (by omega)]
  let p := state k x z (j+12)
  have hc (n : ℕ) (hn : n ≤ 1500) : depth k p n ≤ site k (coeff k x y) j n + 0.00001 := by
    unfold p site
    rw [at_site,add_assoc]
    linarith only [(abs_le.mp (close h hy hz hd (show 12+n ≤ 1512 by omega))).1]
  have hb := (pass_pay (future_trace hk).pay k 89.99).nn (state k x z (j+11))
  have ha := (first_trace hk).pay.nn (state k x z (j+11))
  unfold fee bill enter at ht ⊢
  rw [inside_eq hr,inside_eq hr] at ht ⊢
  obtain ⟨h₁,h₂⟩ := first_ok (show first k (state k x z (j+11)) < 1 by linarith only [ht,hb])
  have hx : 89.99 < value k (coeff k x z) (j+11) := by linarith only [h₁]
  rw [pass_eq,Zoom.next,Zoom.read,ite_eq_left hx] at ht ⊢
  have ht' : future k p < 1 := (le_add_of_nonneg_left ha).trans_lt ht
  have ht₀ := (tail_trace hk).pay.nn p
  have ht₁ := (single_trace hk 1500 (toll_pay hk) (avg_toll hk)).pay.nn p
  have hh := clear_of_lt hk h₂ ((le_add_of_nonneg_right ht₁).trans_lt ht')
  refine ⟨wide_of_clear hh he ?_ (fun i hi => hc i hi.le),?_⟩
  · linarith only [h₁,(abs_le.mp (close h hy hz hd (by decide : 11 ≤ 1512))).1]
  refine le_trans ?_ ((le_add_of_nonneg_left ht₀).trans (le_add_of_nonneg_left ha))
  rw [single,indicator_of_mem hh.pass]
  apply pen_mono (regime hk)
  rw [← le_div_iff₀ (Shadow.scale_pos hk)]
  exact sub_le_iff_le_add.mpr (hc 1500 le_rfl)

end StandardMapModerateThreshold.Later

/-!
## A joint interval for the forward and backward tests
-/

namespace StandardMapModerateThreshold.Later

open Shadow Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z s t v : ℝ} {i j : ℕ} {hk : 10000 ≤ K k}

open Zoom Decay Carry

variable {a b c : ℝ} {l : ℕ}

def mirror (k x y : ℝ) := phi k x-y

theorem right_eq (k x y : ℝ) : right k (slice x y) = slice (mirror k x y) x :=
  (advance_proj k (x,y)).symm

theorem reflected (k x a b : ℝ) : mirror k x a-mirror k x b = b-a := by
  unfold mirror; abel

theorem flip_dist (k x a b : ℝ) : |mirror k x a-mirror k x b| = |a-b| := by
  rw [reflected,abs_sub_comm]

theorem flip_mem (k x : ℝ) (hy : y ∈ Icc a b) :
    mirror k x y ∈ Icc (mirror k x b) (mirror k x a) :=
  ⟨sub_le_sub_left hy.2 _,sub_le_sub_left hy.1 _⟩

theorem flip_sum (hab : a ≤ b) (k x : ℝ) (f : ℝ → ℝ) :
    (∫ y in Ico a b, f (mirror k x y)) =
      ∫ y in Ico (mirror k x b) (mirror k x a), f y := by
  have ht := sub_le_sub_left hab (phi k x)
  unfold mirror
  rw [setIntegral_congr_set Ico_ae_eq_Ioc,setIntegral_congr_set (s := Ico _ _) Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hab,← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left]

structure Duo (hk : 10000 ≤ K k) (x t a b : ℝ) (i j l : ℕ) : Prop where
  pair : Pair hk x t i j l
  loc : t ∈ Ico a b
  size : (b-a)*initial k (slice x t) j l ∈ Icc 0.00074 0.00075

theorem Duo.ab (h : Duo hk x t a b i j l) : a < b := h.loc.1.trans_lt h.loc.2

theorem sample_of_scale (hs : Seed hk (slice t x) i j) (ht : t ∈ Icc a b)
    (hi : c ≤ pw (base k) (label i+1)) (hc : speedAt k x t j ≤ c)
    (he : (b-a)*c ∈ Icc 0.00074 0.00075) : Sample hk x t a b i j := by
  have ha := sub_nonneg.mpr (ht.1.trans ht.2)
  have hm : 0 < M k := by rw [M_eq]; linarith only [hk]
  have hh : c ≤ M k * speedAt k x t j := by
    apply hi.trans
    rw [pw_add,show pw (base k) 1 = M k by rw [pw,mul_one,exp_base hk],mul_comm]
    exact mul_le_mul_of_nonneg_left hs.scale.1 hm.le
  refine ⟨hs,ht,?_,?_⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hc ha).trans he.2
  rw [← mul_assoc,mul_comm]
  exact he.1.trans (mul_le_mul_of_nonneg_left hh ha)

theorem Duo.neg (h : Duo hk x t a b i j l) : Sample hk x t a b i j :=
  sample_of_scale h.pair.neg (Ico_subset_Icc_self h.loc) h.pair.scale.2 (le_max_left _ _) h.size

theorem Duo.pos (h : Duo hk x t a b i j l) :
    Sample hk x (mirror k x t) (mirror k x b) (mirror k x a) i l := by
  have hs := h.pair.pos
  rw [right_eq] at hs
  apply sample_of_scale hs (flip_mem k x (Ico_subset_Icc_self h.loc)) h.pair.scale.2
  · rw [initial,right_eq]
    exact le_max_right _ _
  rw [reflected]
  exact h.size

def joint (k x : ℝ) (j l : ℕ) (y : ℝ) :=
  fee k x j y + fee k x l (mirror k x y)

theorem joint_pay (hk : 10000 ≤ K k) (x : ℝ) (j l : ℕ) : Pay (joint k x j l) :=
  (pay_fee hk x j).add ((pay_fee hk x l).comp (measurable_const.sub measurable_id'))

theorem Duo.joint (h : Duo hk x t a b i j l) :
    (∫ y in Ico a b, Later.joint k x j l y) ≤ (b-a)*0.281 := by
  have hi := (pay_fee hk x j).int_on (μ := volume) (S := Ico a b) measure_Ico_lt_top.ne
  have hg : Pay (fun y => fee k x l (mirror k x y)) :=
    (pay_fee hk x l).comp (measurable_const.sub measurable_id')
  have he := bill_sum h.pos
  rw [reflected] at he
  unfold Later.joint
  rw [integral_add hi (hg.int_on measure_Ico_lt_top.ne),flip_sum h.ab.le]
  exact (add_le_add (bill_sum h.neg) he).trans_eq (by ring)

def success (k x : ℝ) (j l : ℕ) (y : ℝ) :=
  Wide k (coeff k x y) j ∧ Wide k (coeff k x (mirror k x y)) l ∧
    matchAt (potential k x) (coeff k x y) (coeff k x (mirror k x y)) j l

def Rare (hk : 10000 ≤ K k) :=
  ∀ ⦃x t a b : ℝ⦄ ⦃i j l : ℕ⦄, Duo hk x t a b i j l →
    ∃ J : ℝ → ℝ, Pay J ∧ (∫ y in Ico a b, J y) ≤ (b-a)*0.094 ∧
      ∀ y ∈ Ico a b, success k x j l y → ∀ z ∈ Ico a b,
        |y-z| ≤ 2*mesh (base k) i → 1 ≤ J z

theorem Rare.tests (h : Rare hk) : Tests hk := by
  intro x t i j l hp a b ht he
  have hh : Duo hk x t a b i j l := ⟨hp,ht,he⟩
  obtain ⟨J,hJ,hj,hu⟩ := h hh
  let F := joint k x j l
  have hf : Pay F := joint_pay hk _ _ _
  let Z := fun z => min 1 (F z+J z)
  have hz (z : ℝ) : Z z ∈ Icc 0 1 := ⟨le_min zero_le_one (add_nonneg (hf.nn _) (hJ.nn _)),
    min_le_left _ _⟩
  have hz' : Pay Z := ⟨measurable_const.min (hf.meas.add hJ.meas),fun z => (hz z).1,1,
    zero_le_one,fun z => (hz z).2⟩
  have hi := hz'.int_on (μ := volume) (S := Ico a b) measure_Ico_lt_top.ne
  refine ⟨Z,hi,?_,fun z _ => hz z,?_⟩
  · apply (integral_mono hi ((hf.add hJ).int_on measure_Ico_lt_top.ne)
      (fun z => min_le_right _ _)).trans
    rw [integral_add (hf.int_on measure_Ico_lt_top.ne) (hJ.int_on measure_Ico_lt_top.ne)]
    exact (add_le_add hh.joint hj).trans_eq (by ring)
  intro y hy z hz₀ hd
  have hy' := Ico_subset_Icc_self hy
  have hz₁ := Ico_subset_Icc_self hz₀
  have h₁ : Selected hk (left (slice x y)) i j := hh.neg.select hy'
  have h₂ : Selected hk (right k (slice x y)) i l := by
    rw [right_eq]; exact hh.pos.select (flip_mem k x hy')
  apply selected hp.hi (hz z).1 h₁ h₂
  intro hs hleft hright
  have hl : Z z = F z + J z := min_eq_right
    ((min_lt_iff.mp hs).resolve_left (lt_irrefl _)).le
  have hj' : J z ≤ Z z := hl.symm ▸ le_add_of_nonneg_left (hf.nn _)
  have hv : F z ≤ Z z := hl.symm ▸ le_add_of_nonneg_right (hJ.nn _)
  have hd₁ : fee k x j z ≤ Z z :=
    (le_add_of_nonneg_right ((pay_fee hk x l).nn (mirror k x z))).trans hv
  have hd₂ : fee k x l (mirror k x z) ≤ Z z :=
    (le_add_of_nonneg_left ((pay_fee hk x j).nn z)).trans hv
  rw [right_eq] at hright ⊢
  obtain ⟨hw,hm⟩ := robust hh.neg hy' hz₁ hd hleft (hd₁.trans_lt hs)
  obtain ⟨hw',hm'⟩ := robust hh.pos (flip_mem k x hy') (flip_mem k x hz₁)
    ((flip_dist _ _ _ _).trans_le hd) hright (hd₂.trans_lt hs)
  refine ⟨fun hm => ?_,hm.trans hd₁,hm'.trans hd₂⟩
  have heq : v k (slice x y) 0 = potential k x := by rw [v,q_zero]; rfl
  rw [heq] at hm
  exact hs.not_ge ((hu y hy ⟨hw,hw',hm⟩ z hz₀ hd).trans hj')

end StandardMapModerateThreshold.Later
