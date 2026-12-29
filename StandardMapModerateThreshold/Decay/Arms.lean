module

public import StandardMapModerateThreshold.Decay.Debit
public import StandardMapModerateThreshold.Motion.Reading

/-!
# Tangent pairs and the normalized boundary solution
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Decay

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Finset Motion

variable {c w : ℕ → ℝ} {L r : ℝ} {n i : ℕ}

def speed (c : ℕ → ℝ) (n : ℕ) := (F c n).re
def old (c : ℕ → ℝ) (n : ℕ) := (P c n).re
def scale (c : ℕ → ℝ) (n : ℕ) := max |speed c n| |old c n|
def tau (L : ℝ) (c : ℕ → ℝ) (n : ℕ) := log (scale c n)/L

@[simp] theorem speed_zero (c : ℕ → ℝ) : speed c 0 = 1 := rfl
@[simp] theorem old_zero (c : ℕ → ℝ) : old c 0 = 0 := rfl
@[simp] theorem old_succ (c : ℕ → ℝ) (i : ℕ) : old c (i+1) = speed c i := rfl

theorem speed_succ (c : ℕ → ℝ) (i : ℕ) :
    speed c (i+1) = c i*speed c i-old c i := by
  simp [speed,old,F_succ]

theorem determinant (c : ℕ → ℝ) (r : ℝ) (i : ℕ) :
    speed c i*lag c r i - old c i*line c r i = 1 :=
  wronskian_re c r i

theorem scale_pos (c : ℕ → ℝ) (i : ℕ) : 0 < scale c i := by
  by_contra! h
  obtain ⟨ha,hb⟩ := max_le_iff.mp h
  have hh := determinant c 0 i
  rw [abs_nonpos_iff.mp ha, abs_nonpos_iff.mp hb] at hh
  norm_num at hh

theorem scale_up (c : ℕ → ℝ) (i : ℕ) :
    scale c (i+1) ≤ (|c i|+1)*scale c i := by
  have h : |speed c i| ≤ scale c i := le_max_left _ _
  have h' : |old c i| ≤ scale c i := le_max_right _ _
  rw [add_mul,one_mul]
  apply max_le
  · rw [speed_succ]
    apply (abs_sub _ _).trans
    rw [abs_mul]; gcongr
  rw [old_succ]
  exact le_add_of_nonneg_of_le (mul_nonneg (abs_nonneg _) (scale_pos _ _).le) h

theorem exp_div (h : Regime L) {a : ℝ} (ha : 0 < a) :
    pw L (log a/L) = a := by
  rw [pw,mul_div_cancel₀ _ h.pos.ne',exp_log ha]

theorem pw_tau (h : Regime L) (c : ℕ → ℝ) (i : ℕ) :
    pw L (tau L c i) = scale c i :=
  exp_div h (scale_pos _ _)

def track (h : Rows L c w) : Track where
  f := tau L c
  B := acc w
  start := by simp [tau,scale]
  zero := acc_zero _
  up i := by
    rw [acc_succ,add_sub_cancel_left,sub_le_iff_le_add,h.iff.symm,
      pw_add,pw_tau h.toRegime,pw_tau h.toRegime]
    exact (scale_up _ _).trans (mul_le_mul_of_nonneg_right (h.ctrl _) (scale_pos _ _).le)
  lo i := by rw [acc_succ,add_sub_cancel_left]; exact h.lo i
  hi i := by rw [acc_succ,add_sub_cancel_left]; exact h.hi i

def point (c : ℕ → ℝ) (r : ℝ) (i : ℕ) : ℂ := ⟨line c r i,lag c r i⟩

theorem point_pos (c : ℕ → ℝ) (r : ℝ) (i : ℕ) : 0 < ‖point c r i‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have h := determinant c r i
  rw [show lag c r i = 0 from congrArg Complex.im hz,show line c r i = 0 from
    congrArg Complex.re hz] at h
  norm_num at h

theorem point_step (c : ℕ → ℝ) (r : ℝ) (i : ℕ) :
    point c r (i+1) = transferStep (c i) (point c r i) :=
  Complex.ext (line_succ c i r) rfl

def Final (c : ℕ → ℝ) (r : ℝ) (n : ℕ) (E : ℝ) :=
  |line c r n| ≤ E ∧ |lag c r n| ≤ E

theorem Final.product {E : ℝ} (hf : Final c r n E) : 1 ≤ scale c n * (2*E) := by
  have hp := (abs_nonneg _).trans hf.1
  have h : |speed c n| ≤ scale c n := le_max_left _ _
  have h' : |old c n| ≤ scale c n := le_max_right _ _
  have ht := abs_sub (speed c n * lag c r n) (old c n * line c r n)
  rw [determinant,abs_one,abs_mul,abs_mul] at ht
  rw [two_mul,mul_add]
  exact ht.trans (add_le_add (mul_le_mul h hf.2 (abs_nonneg _) (scale_pos _ _).le)
    (mul_le_mul h' hf.1 (abs_nonneg _) (scale_pos _ _).le))

theorem Final.norm {E : ℝ} (hf : Final c r n E) : ‖point c r n‖ ≤ 2*E := by
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hf.1 hf.2)

theorem log_two (h : Regime L) : log 2 / L ≤ 0.08 := by
  rw [div_le_iff₀ h.pos]
  linarith only [log_two_lt_d9,h.base]

theorem Final.height {E : ℝ} (h : Rows L c w) (he : 0 < E)
    (hf : Final c r n E) : -log E/L - 0.08 ≤ (track h).f n := by
  have ht := log_le_log zero_lt_one hf.product
  rw [log_one,log_mul (scale_pos _ _).ne' (by positivity),log_mul (by norm_num) he.ne'] at ht
  change _ ≤ log _/L
  rw [← div_le_div_iff_of_pos_right h.pos] at ht
  simp only [add_div,zero_div] at ht
  rw [neg_div]
  linarith only [ht,log_two h.toRegime]

end StandardMapModerateThreshold.Decay

/-!
## Telescoping logarithmic deficits for the real boundary vector
-/

namespace StandardMapModerateThreshold.Decay

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Finset Motion

variable {c w : ℕ → ℝ} {L r : ℝ} {n i : ℕ}

def row (L : ℝ) (c : ℕ → ℝ) (i : ℕ) := log ‖transferStep (c i)‖ / L
def size (L : ℝ) (c : ℕ → ℝ) (r : ℝ) (i : ℕ) := log ‖point c r i‖ / L
def deficit (L : ℝ) (c : ℕ → ℝ) (r : ℝ) (i : ℕ) :=
  row L c i + (size L c r (i+1)-size L c r i)

theorem norm_le_row (v : ℝ) : 1 ≤ ‖transferStep v‖ :=
  (transferStep_area v).singular_pair.choose_spec.2.2.2.2

theorem norm_row_pos (v : ℝ) : 0 < ‖transferStep v‖ :=
  zero_lt_one.trans_le (norm_le_row v)

theorem row_nn (h : Regime L) (c : ℕ → ℝ) (i : ℕ) : 0 ≤ row L c i :=
  div_nonneg (log_nonneg (norm_le_row _)) h.pos.le

theorem deficit_nn (h : Regime L) (c : ℕ → ℝ) (r : ℝ) (i : ℕ) :
    0 ≤ deficit L c r i := by
  have hv := (transferStep_area (c i)).norm_inverse
    (transferStepInv_area _) (transferStep_inv _) (transferStepInv_inv _)
  have ht := (transferStepInv (c i)).le_opNorm (point c r (i+1))
  rw [point_step,transferStepInv_inv,← hv,← point_step] at ht
  have hb := log_le_log (point_pos _ _ _) ht
  rw [log_mul (norm_row_pos _).ne' (point_pos _ _ _).ne'] at hb
  rw [deficit,row,size,size,← sub_div,← add_div]
  exact div_nonneg (by linarith only [hb]) h.pos.le

theorem size_start (h : Regime L) (c : ℕ → ℝ) (r : ℝ) : 0 ≤ size L c r 0 := by
  apply div_nonneg _ h.pos.le
  apply log_nonneg
  have hv : |lag c r 0| ≤ ‖point c r 0‖ := Complex.abs_im_le_norm (point c r 0)
  simpa using hv

theorem Final.deficit_sum {E : ℝ} (h : Regime L) (he : 0 < E) (hf : Final c r n E) :
    ∑ i ∈ range n, deficit L c r i ≤ acc (row L c) n - (-log E/L) + 0.08 := by
  have ht := log_le_log (point_pos _ _ _) hf.norm
  rw [log_mul (by norm_num) he.ne'] at ht
  have hu := div_le_div_of_nonneg_right ht h.pos.le
  rw [add_div] at hu
  unfold deficit
  rw [sum_add_distrib,sum_range_sub,neg_div]
  have hs : size L c r n ≤ log 2/L + log E/L := hu
  unfold acc
  linarith only [size_start h c r,hs,log_two h]

def endpoint {E W : ℝ} (h : Rows L c w) (he : 0 < E) (hf : Final c r n E)
    {e : ℕ → ℝ} (hn : ∀ i, 0 ≤ e i) (hc : ∑ i ∈ range n, e i ≤ 0.029*n+W) :
    EndPoint (track h) (-log E/L) n e W where
  S := acc (row L c) n
  d := deficit L c r
  height := hf.height h he
  nonneg := sum_nonneg fun _ _ => row_nn h.toRegime _ _
  pos := fun _ _ => deficit_nn h.toRegime _ _ _
  total := hf.deficit_sum h.toRegime he
  early := hn
  counted := hc

/-- The penalty only needs a single clipped logarithm. -/
def pen (L x : ℝ) := max 0 (1 - log (max 1 ((x-0.5)/1.12))/L / 0.8)

theorem pen_nn (L x : ℝ) : 0 ≤ pen L x := le_max_left _ _

theorem pen_le (h : Regime L) (x : ℝ) : pen L x ≤ 1 := by
  apply max_le zero_le_one
  have ht := log_nonneg (le_max_left (1:ℝ) ((x-0.5)/1.12))
  exact sub_le_self _ (by have := h.pos; positivity)

theorem pen_mono (h : Regime L) : Antitone (pen L) := by
  intro x y hxy
  unfold pen
  refine max_le_max le_rfl (sub_le_sub_left ?_ _)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply div_le_div_of_nonneg_right _ h.pos.le
  exact log_le_log (zero_lt_one.trans_le (le_max_left _ _)) (by gcongr)

theorem pen_cont (L : ℝ) : Continuous (pen L) := by
  unfold pen
  refine continuous_const.max (continuous_const.sub (((Continuous.log ?_ ?_).div_const _).div_const _))
  · fun_prop
  · exact fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne'

private theorem incoming {z : ℂ} (h : 2*|z.im| ≤ |z.re|) :
    ‖z‖ ≤ 1.12*|z.re| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,mul_pow,sq_abs]
  have ht := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,sq_abs,sq_abs] at ht
  nlinarith only [ht,sq_nonneg z.re]

private theorem outgoing {z : ℂ} (v : ℝ) (h : 2*|z.im| ≤ |z.re|) :
    (|v|-0.5)*|z.re| ≤ ‖transferStep v z‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm (transferStep v z))
  rw [transferStep_re,sub_mul,← abs_mul]
  linarith only [abs_sub_abs_le_abs_sub (v*z.re) z.im,h]

private theorem row_product {z : ℂ} (v : ℝ) (h : 2*|z.im| ≤ |z.re|)
    (hv : 1 < (|v|-0.5)/1.12) :
    ((|v|-0.5)/1.12)^2 * ‖z‖ ≤ ‖transferStep v‖ * ‖transferStep v z‖ := by
  have hp : 0 < (|v|-0.5)/1.12 := zero_lt_one.trans hv
  have ht : (|v|-0.5)/1.12 ≤ ‖transferStep v‖ := by
    have hh : |v| ≤ ‖transferStep v‖ := by
      simpa using (Complex.abs_re_le_norm (transferStep v 1)).trans ((transferStep v).le_opNorm 1)
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<1.12)]
    linarith only [hh,norm_le_row v]
  rw [sq,mul_assoc]
  apply mul_le_mul ht _ (mul_nonneg hp.le (norm_nonneg _)) (norm_row_pos _).le
  refine (mul_le_mul_of_nonneg_left (incoming h) hp.le).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (by norm_num)]
  exact outgoing v h

theorem penalty (h : Regime L) (hg : 2*|lag c r i| ≤ |line c r i|) :
    1 - pen L |c i| ≤ (5/8) * deficit L c r i := by
  have ht := le_max_right (0:ℝ) (1 - log (max 1 ((|c i|-0.5)/1.12))/L / 0.8)
  change _ ≤ pen L |c i| at ht
  rcases le_or_gt ((|c i|-0.5)/1.12) 1 with hv|hv
  · rw [max_eq_left hv,log_one,zero_div,zero_div,sub_zero] at ht
    exact (sub_nonpos.mpr ht).trans (mul_nonneg (by norm_num) (deficit_nn h _ _ _))
  rw [max_eq_right hv.le] at ht
  have hp := zero_lt_one.trans hv
  have he := row_product (z := point c r i) (c i) hg hv
  rw [← point_step] at he
  have hq := log_le_log (mul_pos (pow_pos hp 2) (point_pos _ _ _)) he
  rw [log_mul (pow_pos hp _).ne' (point_pos _ _ _).ne',
    log_mul (norm_row_pos _).ne' (point_pos _ _ _).ne',log_pow,Nat.cast_ofNat] at hq
  have hs := div_le_div_of_nonneg_right hq h.pos.le
  rw [add_div,add_div,mul_div_assoc] at hs
  rw [div_eq_mul_inv _ (0.8:ℝ),show (0.8:ℝ)⁻¹ = 5/4 by norm_num] at ht
  unfold deficit row size
  linarith only [hs,ht]

end StandardMapModerateThreshold.Decay

/-!
## The two outward fundamental solutions and their common central row
-/

namespace StandardMapModerateThreshold.Decay

open Real MeasureTheory Filter OAI.StandardMapEntropy
open scoped Topology ENNReal
open Finset Motion

variable {c : ℕ → ℝ} {r : ℝ} {n i j : ℕ}
variable {k : ℝ} {z : Torus} {u : Field} {a b : ℕ}

def left (z : Torus) := z.swap
def right (k : ℝ) (z : Torus) := torusIter k 1 z

theorem tape_left (k : ℝ) (z : Torus) (i : ℕ) :
    tape k (left z) i = v k z (-i - 1) := by
  rw [left,tape,v,v,q,q,torus_backward_pair_coordinate]

theorem tape_right (k : ℝ) (z : Torus) (i : ℕ) :
    tape k (right k z) i = v k z (i + 1) := v_shift k z _ _

theorem cost_split (f : ℤ → ℝ) (a b : ℕ) :
    ∑ i ∈ interiorRows (a+1) (b+1), f i =
      (∑ i ∈ range a, f (-i-1)) + (∑ i ∈ range b, f (i+1)) := by
  let l := fun i : ℕ => -(i:ℤ)-1
  let r := fun i : ℕ => (i:ℤ)+1
  have he : interiorRows (a+1) (b+1) = (range a).image l ∪ (range b).image r := by
    ext i
    simp only [interiorRows,mem_erase,mem_Ioo,mem_union,mem_image,mem_range,l,r]
    constructor
    · intro hi
      rcases lt_or_ge i 0 with h|h
      · exact Or.inl ⟨(-i-1).toNat,by omega,by omega⟩
      exact Or.inr ⟨(i-1).toNat,by omega,by omega⟩
    rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩) <;> omega
  have hd : Disjoint ((range a).image l) ((range b).image r) := by
    simp only [disjoint_left,mem_image,mem_range,l,r]
    rintro i ⟨j,hj,rfl⟩ ⟨m,hm,h⟩
    omega
  rw [he,sum_union hd,sum_image (by intro x _ y _; unfold l; omega : Set.InjOn l ↑(range a)),
    sum_image (by intro x _ y _; unfold r; omega : Set.InjOn r ↑(range b))]

def orbitTrack (hk : 10000 ≤ K k) (z : Torus) := track (reading_rows hk z)

theorem coeff_left (k : ℝ) (z : Torus) (i : ℕ) :
    v k (left z) i = v k z (-i-1) := tape_left k z i

theorem coeff_right (k : ℝ) (z : Torus) (i : ℕ) :
    v k (right k z) i = v k z (i+1) := tape_right k z i

theorem split_weight (hk : 10000 ≤ K k) (z : Torus) (a b : ℕ) :
    rowSum (rowWeight 5 k) (a+1) (b+1) z =
    (orbitTrack hk (left z)).B a + (orbitTrack hk (right k z)).B b := by
  rw [rowSum,cost_split]
  unfold orbitTrack track
  simp only [acc,reading_cost hk,rowWeight,coeff_left,coeff_right]

theorem split_norm (k : ℝ) (z : Torus) (a b : ℕ) :
    rowSum (rowNorm k) (a+1) (b+1) z =
    acc (row (base k) (tape k (left z))) a + acc (row (base k) (tape k (right k z))) b := by
  rw [rowSum,cost_split]
  simp only [acc,rowNorm_eq,row,tape_left,tape_right,base]

theorem solution {u : ℕ → ℝ} (hu : u 0 = 1)
    (hs : ∀ i < n, u (i+2) = c i * u (i+1) - u i) :
    line c (u 1) n = u (n+1) ∧ lag c (u 1) n = u n := by
  induction n with
  | zero => simp [hu]
  | succ n ih =>
    obtain ⟨hl,hr⟩ := ih fun i hi => hs i (by omega)
    rw [lag_succ,line_succ,hl,hr,hs n (by omega)]
    exact ⟨rfl,rfl⟩

theorem ends (h : Admissible k z u (a+1) (b+1) 0) :
    Final (tape k (left z)) (u (-1)) a (endSize (a+1) (b+1) u) ∧
    Final (tape k (right k z)) (u 1) b (endSize (a+1) (b+1) u) := by
  have hl := solution (c := tape k (left z)) (n := a) (u := fun i => u (-i))
    (by simpa only [Nat.cast_zero,neg_zero] using h.1) fun i hi => by
      rw [tape_left]
      have he := h.exact_step (i := -i-1) (by omega) (by omega)
      rw [sub_add_cancel] at he
      rw [show -((i+2:ℕ):ℤ) = -i-1-1 by omega,show -((i+1:ℕ):ℤ) = -i-1 by omega]
      linarith only [he]
  have hr := solution (c := tape k (right k z)) (n := b) (u := fun i => u i)
    (by simpa only [Nat.cast_zero] using h.1) fun i hi => by
      rw [tape_right]
      have he := h.exact_step (i := i+1) (by omega) (by omega)
      rw [add_sub_cancel_right] at he
      rw [show ((i+2:ℕ):ℤ) = i+1+1 by omega,Nat.cast_add,Nat.cast_one]
      linarith only [he]
  simp only [Nat.cast_one] at hl hr
  rw [Final,Final,hl.1,hl.2,hr.1,hr.2,endSize,
    show -((a+1:ℕ):ℤ)+1 = -a by omega,show ((b+1:ℕ):ℤ)-1 = b by omega]
  exact ⟨⟨(le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans
    (le_max_left _ _)⟩,(le_max_right _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans (le_max_right _ _)⟩

theorem central (h : Admissible k z u (a+1) (b+1) 0) :
    |u (-1)| ≤ 1 ∧ |u 1| ≤ 1 ∧ u (-1)+u 1 = v k z 0 := by
  have he := h.exact_step (i := 0) (by omega) (by omega)
  rw [h.1,mul_one,zero_sub,zero_add] at he
  exact ⟨h.2.1 _ (by omega) (by omega),h.2.1 _ (by omega) (by omega),by linarith only [he]⟩

theorem end_le (h : Admissible k z u (a+1) (b+1) 0) :
    endSize (a+1) (b+1) u ≤ 1 := by
  unfold endSize
  simp only [max_le_iff]
  exact ⟨⟨h.2.1 _ (by omega) (by omega),h.2.1 _ (by omega) (by omega)⟩,
    h.2.1 _ (by omega) (by omega),h.2.1 _ (by omega) (by omega)⟩

end StandardMapModerateThreshold.Decay
