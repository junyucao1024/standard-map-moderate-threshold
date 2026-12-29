module

public import StandardMapModerateThreshold.Saddle.Flat
public import StandardMapModerateThreshold.Long.Shared

/-!
# Subtracting one-row errors in both directions from the same window
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Saddle

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x Λ : ℝ} {d : ℤ → ℤ → ℝ} {f u : ℤ → ℝ}
variable {i j : ℕ} {a b t s : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area
open scoped Classical

variable {i e c : ℤ}

structure Discount (Λ : ℝ) (d : ℤ → ℤ → ℝ) (f u : ℤ → ℝ) : Prop where
  path : Path Λ d
  fn : ∀ i, 0 ≤ f i
  nn : ∀ i, 0 ≤ u i
  lower : ∀ {a b : ℤ}, a < b →
    seg f a b ≤ excess d a b + f a + f (b-1) + seg u a b

theorem Discount.reverse (h : Discount Λ d f u) :
    Discount Λ (flipPath d) (backwards f) (backwards u) := by
  refine ⟨h.path.reverse,fun _ => h.fn _,fun _ => h.nn _,?_⟩
  intro a b hab
  rw [excess_reverse h.path,seg_rev,seg_rev,backwards,backwards,show -(b-1)-1 = -b by omega,
    add_right_comm _ (f (-a-1))]
  exact h.lower (by omega)

def balance (d : ℤ → ℤ → ℝ) (f : ℤ → ℝ) (x i : ℤ) :=
  incoming d x (i+1) - f i

def clip (d : ℤ → ℤ → ℝ) (f : ℤ → ℝ) (c e i : ℤ) (j : ℕ) :=
  if c ≤ i+j ∧ i+j < e then balance d f (i-493) (i+j) else 0

theorem clipped_sum (d : ℤ → ℤ → ℝ) (f : ℤ → ℝ) (c e i : ℤ) :
    (∑ j ∈ Finset.range 494, clip d f c e i j) =
      seg (balance d f (i-493)) (max i c) (min e (i+494)) := by
  have ht : (∑ j ∈ Finset.range 494, clip d f c e i j) =
      seg (fun t => if c ≤ t ∧ t < e then balance d f (i-493) t else 0) i (i+494) := by
    rw [show (494:ℤ) = (↑(494:ℕ):ℤ) by rfl,seg_range]
    rfl
  rw [ht,seg,← Finset.sum_filter,seg]
  apply congrArg (fun s : Finset ℤ => ∑ t ∈ s, balance d f (i-493) t)
  ext t
  simp only [Finset.mem_filter,Finset.mem_Ico]
  omega

theorem clip_range (d : ℤ → ℤ → ℝ) (f : ℤ → ℝ) (a c e : ℤ) (j : ℕ) :
    seg (fun i => clip d f c e i j) a e =
      seg (fun i => piece d 494 i j) (max a (c-j)) (e-j) - seg f (max (a+j) c) e := by
  have he : seg (fun i => clip d f c e i j) a e =
      seg (fun i => balance d f (i-493) (i+j)) (max a (c-j)) (e-j) := by
    unfold clip
    rw [seg,← Finset.sum_filter,seg]
    apply congrArg (fun s : Finset ℤ => ∑ i ∈ s, balance d f (i-493) (i+j))
    ext t
    simp only [Finset.mem_filter,Finset.mem_Ico]
    omega
  rw [he]
  have hh (i : ℤ) : i-493 = i-↑(494:ℕ)+1 := by omega
  simp only [balance,hh,seg_sub,seg_translate,sub_add_cancel,piece,
    show max a (c-↑j)+↑j = max (a+↑j) c by omega]

end StandardMapModerateThreshold.Saddle

/-!
## A triangular window charge with both endpoints clipped
-/

namespace StandardMapModerateThreshold.Saddle

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {p g : ℤ → ℝ}
variable {i j n : ℕ} {a b s : ℤ}

open Finset

variable {a b e i : ℤ}

def wedge (a b i : ℤ) : ℝ := ↑(2 * min (i-a) (b-1-i) + 1 : ℤ)

def tent (p : ℤ → ℝ) (a b : ℤ) :=
  seg (fun i => wedge a b i * p i) a b

theorem wedge_nat (a : ℤ) {n j : ℕ} (h : j < n) :
    wedge a (a+n) (a+j) = Short.oddWeight n j := by
  rw [wedge,Short.oddWeight,show a+↑j-a = j by omega,
    show a+↑n-1-(a+↑j) = (↑(n-1-j:ℕ):ℤ) by omega,← Nat.cast_min]
  push_cast
  rfl

theorem tent_eq (p : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    tent p a (a+n) = ∑ i ∈ range n, Short.oddWeight n i * p (a+i) := by
  rw [tent,seg_range]
  exact sum_congr rfl fun i hi => congrArg (· * p (a+i)) (wedge_nat _ (mem_range.mp hi))

theorem tent_rev (p : ℤ → ℝ) (a b : ℤ) :
    tent (backwards p) a b = tent p (-b) (-a) := by
  unfold tent
  have he : (fun i => wedge a b i * backwards p i) =
      backwards (fun i => wedge (-b) (-a) i * p i) := by
    ext j
    rw [backwards,backwards,wedge,wedge]
    congr 3
    omega
  rw [he,seg_rev]

theorem wedge_pos (ha : a ≤ i) (hb : i < b) : 0 ≤ wedge a b i := by
  unfold wedge
  exact_mod_cast (by omega : 0 ≤ 2 * min (i-a) (b-1-i)+1)

theorem tent_nn (hp : ∀ i, 0 ≤ p i) (a b : ℤ) : 0 ≤ tent p a b :=
  sum_nonneg fun i hi => mul_nonneg (wedge_pos (mem_Ico.mp hi).1 (mem_Ico.mp hi).2) (hp i)

theorem tent_mono (hp : ∀ i, 0 ≤ p i) (h : b ≤ e) : tent p a b ≤ tent p a e := by
  refine le_trans (seg_le (g:=fun i => wedge a e i*p i) fun i _ _ =>
    mul_le_mul_of_nonneg_right ?_ (hp i)) ?_
  · exact Int.cast_le.mpr (by omega)
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right h)
    fun i hi _ => mul_nonneg (wedge_pos (mem_Ico.mp hi).1 (mem_Ico.mp hi).2) (hp i)

def before (p : ℤ → ℝ) (e i : ℤ) := if i < e then p i else 0

theorem before_nn (hp : ∀ i, 0 ≤ p i) (e i : ℤ) : 0 ≤ before p e i :=
  ite_nonneg (hp _) le_rfl

theorem before_seg (p : ℤ → ℝ) (a e b : ℤ) :
    seg (before p e) a b = seg p a (min e b) := by
  rw [seg,seg]
  unfold before
  rw [← Finset.sum_filter]
  apply congrArg (fun s => ∑ i ∈ s, p i)
  ext i
  rw [mem_filter,Finset.mem_Ico,Finset.mem_Ico]
  omega

theorem slide (hp : ∀ i, 0 ≤ p i) (a e : ℤ) (j : ℕ) :
    seg (fun i => before p e (i-493+j)) (a+493) e ≤ seg p a e := by
  simp only [show ∀ i : ℤ, i-493+j = i+(-493+j) by intro; omega,
    seg_translate (before p e),before_seg]
  exact seg_mono hp (by omega) (min_le_left _ _)

theorem slide_block (hp : ∀ i, 0 ≤ p i) (a e : ℤ) (n : ℕ) :
    seg (fun i => seg p (i-493) (min e (i-493+n))) (a+493) e ≤ (n:ℝ)*seg p a e := by
  simp only [← before_seg,seg_range (before p e)]
  rw [seg,sum_comm]
  have hh := sum_le_sum (s:=range n) fun j _ => slide hp a e j
  rwa [sum_const,card_range,nsmul_eq_mul] at hh

theorem slide_tent (hp : ∀ i, 0 ≤ p i) (a e : ℤ) :
    seg (fun i => tent p (i-493) (min e (i+494))) (a+493) e ≤ 488072*seg p a e := by
  let n : ℕ := 988
  have hh (i : ℤ) : tent p (i-493) (min e (i+494)) ≤
      tent (before p e) (i-493) (i-493+n) := by
    refine le_trans (le_of_eq ?_) (tent_mono (before_nn hp e)
      (by unfold n; omega : min e (i+494) ≤ i-493+n))
    unfold tent seg
    refine sum_congr rfl fun j hj => ?_
    simp only [before,ite_eq_left ((Finset.mem_Ico.mp hj).2.trans_le (min_le_left ..))]
  refine le_trans (seg_le fun i _ _ => hh i) ?_
  simp only [tent_eq]
  rw [seg,sum_comm]
  have hu := sum_le_sum (s:=range n) fun j _ => mul_le_mul_of_nonneg_left (slide hp a e j)
    (show 0 ≤ Short.oddWeight n j by unfold Short.oddWeight; positivity)
  simp only [← Finset.mul_sum]
  rw [← sum_mul,Short.weight_sum (show Even n from ⟨494,rfl⟩)] at hu
  rw [show (n:ℝ)^2 / 2 = 488072 by norm_num [n]] at hu
  exact hu

end StandardMapModerateThreshold.Saddle

/-!
## Local payment inside an arm
-/

namespace StandardMapModerateThreshold.Saddle

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {Λ : ℝ} {d : ℤ → ℤ → ℝ} {z p f u : ℤ → ℝ}
variable {i j : ℕ} {a b t s : ℤ}

open High (windowFee)
open Finset

variable {i e c : ℤ}

structure Local (Λ : ℝ) (d : ℤ → ℤ → ℝ) (f u p z : ℤ → ℝ) : Prop
    extends Discount Λ d f u where
  pn : ∀ j, 0 ≤ p j
  zn : ∀ j, 0 ≤ z j
  upper : ∀ {a b : ℤ}, a+494 ≤ b → b ≤ a+987 →
    excess d a b - seg f a b ≤ seg z a b + 1.005*tent p a b + 0.0000001

variable (h : Local Λ d f u p z)
include h

theorem Local.reverse : Local Λ (flipPath d) (backwards f) (backwards u)
    (backwards p) (backwards z) := by
  refine ⟨h.toDiscount.reverse,fun _ => h.pn _,fun _ => h.zn _,?_⟩
  intro a b ha hb
  rw [excess_reverse h.path,seg_rev,seg_rev,tent_rev]
  exact h.upper (by omega) (by omega)

theorem Local.lower_cut (hc : c < min e (i+494)) (hi : i < min e (i+494)) :
    seg f (i-493) (max i c) ≤ excess d (i-493) (max i c) +
      f (i-493) + f (i-1) + seg u (i-493) (min e (i+494)) +
        2*extraDay (c+31) 525 i := by
  rcases le_or_gt c i with hl|hl
  · rw [max_eq_left hl]
    linarith only [h.lower (by omega : i-493 < i),extra_nn (c+31) 525 i,
      seg_mono h.nn (le_refl (i-493)) hi.le]
  rw [max_eq_right hl.le,extraDay,ite_eq_left (by omega : c+31-525+1 ≤ i ∧ i < c+31-31)]
  have hs := h.lower (by omega : i-493 < c+1)
  rw [seg_succ f (by omega : i-493 ≤ c),add_sub_cancel_right,h.path.excess_step (by omega : i-493 ≤ c)] at hs
  linarith only [hs,h.path.incoming_le (i-493) (c+1), h.fn (i-1),
    seg_mono h.nn (le_refl (i-493)) (show c+1 ≤ min e (i+494) by omega)]

theorem Local.ticket (c : ℤ) (hi : i < e) :
    (∑ j ∈ range 494, clip d f c e i j) ≤
      seg z (i-493) (min e (i+494)) + 1.005*tent p (i-493) (min e (i+494)) +
      0.0000001 + f (i-493) + f (i-1) + seg u (i-493) (min e (i+494)) +
      2*extraDay (c+31) 525 i := by
  let t := min e (i+494)
  have ht : i < t := by unfold t; omega
  rw [clipped_sum]
  rcases lt_or_ge c t with hc|hc
  · have he := h.upper (a:=i-493) (b:=t) (by omega) (by unfold t; omega)
    have hh := h.lower_cut hc ht
    have hm := max_lt ht hc
    change seg (fun j => incoming d (i-493) (j+1) - f j) (max i c) t ≤ _
    rw [seg_sub,incoming_sum d _ hm.le]
    unfold excess at he hh
    rw [← seg_join _ (by omega : i-493 ≤ max i c) hm.le,
      ← seg_join f (by omega : i-493 ≤ max i c) hm.le] at he
    linarith only [he,hh]
  rw [seg_zero _ (hc.trans (le_max_right i c) : t ≤ max i c)]
  linarith only [seg_nn h.zn (i-493) t,tent_nn h.pn (i-493) t,h.fn (i-493),h.fn (i-1),
    seg_nn h.nn (i-493) t,extra_nn (c+31) 525 i]

theorem Local.start (a c e : ℤ) (hj : j < 494) :
    seg (fun i => recent d (i+1) (494+j)) (max (a+986) c) e ≤
      seg (fun i => clip d f c e i j) (a+493) e + seg f c e := by
  have he : (fun i => recent d (i+1) (494+j)) = fun i => piece d 494 (i+ -(j:ℤ)) j := by
    ext i
    rw [recent,piece,show i+ -(j:ℤ)+↑j+1 = i+1 by omega,
      show i+1-↑(494+j:ℕ) = i+ -(j:ℤ)-↑(494:ℕ)+1 by omega]
  rw [he,seg_translate (fun i => piece d 494 i j),← sub_eq_add_neg e,clip_range]
  have hp : ∀ i, 0 ≤ piece d 494 i j := fun _ => h.path.incoming_nonneg _ _
  linarith only [seg_mono hp (by omega : max (a+493) (c-↑j) ≤ max (a+986) c + -(j:ℤ)) (le_refl (e-j)),
    seg_mono h.fn (by omega : c ≤ max (a+493+↑j) c) (le_refl e)]

theorem Local.total (c : ℤ) (ha : a+986 ≤ e) :
    seg (fun i => ∑ j ∈ range 494, clip d f c e i j) (a+493) e ≤
      987*seg z a e + 1.005*(488072*seg p a e) + 0.0000001*((e:ℝ)-a) +
        2*seg f a e + 987*seg u a e + 986 := by
  have ht := seg_le (a:=a+493) (b:=e) fun i _ hi => h.ticket c hi
  rw [seg_add,seg_add,seg_add,seg_add,seg_add,seg_add,seg_mul,seg_mul,
    seg_const _ (by omega : a+493 ≤ e)] at ht
  have hz := slide_block h.zn a e 987
  have hu := slide_block h.nn a e 987
  have hx := padded_sum (fun _ => 0) (a+493) e (c+31) (by decide : (60:ℤ) ≤ 525)
  unfold padded at hx
  rw [seg_add,seg_mul] at hx
  simp only [Nat.cast_ofNat,show ∀ i : ℤ, i-493+987 = i+494 by intro; omega] at hz hu
  have hf₁ := seg_mono h.fn (by omega : a ≤ a+493+ -493) (by omega : e+ -493 ≤ e)
  have hf₂ := seg_mono h.fn (by omega : a ≤ a+493+ -1) (by omega : e+ -1 ≤ e)
  rw [← seg_translate] at hf₁ hf₂
  simp only [← sub_eq_add_neg] at hf₁ hf₂
  push_cast at ht
  linarith only [ht,hz,hu,hx,hf₁,hf₂,slide_tent h.pn a e]

def lineCost (f u z : ℤ → ℝ) (i : ℤ) := 2*z i + 2*u i + 0.006*f i

theorem Local.line_nn (i : ℤ) : 0 ≤ lineCost f u z i :=
  add_nonneg (add_nonneg (mul_nonneg (by norm_num) (h.zn i)) (mul_nonneg (by norm_num) (h.nn i)))
    (mul_nonneg (by norm_num) (h.fn i))

theorem Local.window (c : ℤ) (hw : err Λ 494 ≤ 0.0000005) (ha : a ≤ e) :
    seg (windowFee Λ d 494) (max (a+986) c) e ≤
      seg (lineCost f u z) a e + seg f c e + 2 + 994*seg p a e + 0.000001*((e:ℝ)-a) := by
  have hl : (a:ℝ) ≤ e := by exact_mod_cast ha
  rcases le_or_gt (max (a+986) c) e with hc|hc
  · have hh := sum_le_sum (s:=range 494) (fun j hj => h.start a c e (mem_range.mp hj))
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hh
    have ht := h.total c (by omega : a+986 ≤ e)
    unfold seg at hh
    rw [sum_comm,sum_comm (s:=range 494) (t:=Finset.Ico (a+493) e)] at hh
    have he := mul_le_mul_of_nonneg_right hw
      (show 0 ≤ (e:ℝ)-a by linarith only [hl])
    have hp := error_nn h.path.pos 494
    have ha₀ : (a:ℝ) ≤ ↑(max (a+986) c) := by exact_mod_cast (show a ≤ max (a+986) c by omega)
    have hle := mul_le_mul_of_nonneg_left ha₀ hp
    unfold windowFee lineCost
    rw [seg_add,seg_const _ hc,seg_add,seg_add,seg_mul,seg_mul,seg_mul]
    unfold seg localMean
    rw [← sum_div]
    push_cast at hh hle ⊢
    have hz := seg_nn h.zn a e
    have hu := seg_nn h.nn a e
    have hq := seg_nn h.pn a e
    have hf := seg_nn h.fn a e
    unfold seg at ht hz hu hq hf
    linarith only [ht,hh,he,hp,hle,hl,hz,hu,hq,hf]
  rw [seg_zero _ hc.le]
  linarith only [seg_nn h.line_nn a e,seg_nn h.fn c e,seg_nn h.pn a e,hl]

omit h in
theorem bounded_row (hd : Path Λ d) (hw : err Λ 494 ≤ 0.0000005) (i : ℤ) :
    windowFee Λ d 494 i ≤ 2.001 := by
  have hh := sum_le_sum (s:=range 494) (fun j _ =>
    show recent d (i+1) (494+j) ≤ 2 from hd.incoming_le _ _)
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  unfold windowFee localMean
  push_cast at hh ⊢
  linarith only [hh,hw]

end StandardMapModerateThreshold.Saddle

/-!
## Window costs for the standard map
-/

namespace StandardMapModerateThreshold.Saddle

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k : ℝ} {d : ℤ → ℤ → ℝ} {z f u : ℤ → ℝ}
variable {i n : ℕ} {a b R : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area
open scoped Classical

variable {v i e : ℤ}
open High (windowFee)

variable {U : Torus}
open Bridge (difference tail bond)

def bonds (k : ℝ) := observe k (bond k)
def tails (k : ℝ) := observe k (tail k)

theorem bonds_nn (hk : 1550 ≤ K k) (U : Torus) (i : ℤ) : 0 ≤ bonds k U i :=
  div_nonneg (Bridge.bonus_nn zero_le_one _) (log_growthBase_pos k (kick_pos hk).le).le

theorem tails_nn (hk : 1550 ≤ K k) (U : Torus) (i : ℤ) : 0 ≤ tails k U i :=
  div_nonneg (Bridge.bonus_nn Bridge.εpos.le _) (log_growthBase_pos k (kick_pos hk).le).le

theorem discount (hk : 1550 ≤ K k) (hr : Bridge.regular k U) :
    Discount (log (M k)) (productDistance k U) (difference k U) (bonds k U) := by
  have hp := (kick_pos hk).le
  refine ⟨(process hk).path U,Bridge.difference_nn hp U,bonds_nn hk U,?_⟩
  intro a b hab
  have ht := Bridge.upper hp hr hab
  have hv : seg (observe k (bond k) U) (a+1) b ≤ seg (bonds k U) a b :=
    seg_mono (bonds_nn hk U) (by omega) le_rfl
  change seg (fun i => steps (productDistance k U) i - plain k U i) a b ≤ _
  rw [seg_sub,excess]
  linarith only [ht,hv]

def accrual (k : ℝ) (U : Torus) (i : ℤ) :=
  1.005 * Bridge.debit k U i + 0.005 * (difference k U i + Balance.full k U i)

def savings (k : ℝ) (U : Torus) :=
  lineCost (difference k U) (bonds k U) (accrual k U)

theorem accrual_nn (hk : 1550 ≤ K k) (i : ℤ) : 0 ≤ accrual k U i :=
  add_nonneg (mul_nonneg (by norm_num) (Bond.physical_nn hk))
    (mul_nonneg (by norm_num) (add_nonneg (Bridge.difference_nn (kick_pos hk).le U i)
      (Trail.full_nn ..)))

theorem savings_nn (hk : 1550 ≤ K k) (i : ℤ) : 0 ≤ savings k U i :=
  add_nonneg (add_nonneg (mul_nonneg (by norm_num) (accrual_nn hk i)) (mul_nonneg (by norm_num) (bonds_nn hk U i)))
    (mul_nonneg (by norm_num) (Bridge.difference_nn (kick_pos hk).le U i))

theorem in_window (hk : 1550 ≤ K k) (ha : a+494 ≤ b) (hb : b ≤ a+987) :
    seg (plain k U) a b - seg (Bridge.debit k U) a b - tent (peaks k U) a b ≤
      Short.detLog k (productDistance k U a b) := by
  obtain ⟨n,hn,hn',rfl⟩ : ∃ n : ℕ, 0 < n ∧ n ≤ 580000 ∧ b = a+n :=
    ⟨(b-a).toNat,by omega,by omega,by omega⟩
  have hh := Bond.bound hk (torusIter k a U) hn hn'
  rw [productDistance_shift,zero_add,add_comm (n:ℤ)] at hh
  rw [plain,Bridge.debit,seg_observe,seg_observe,tent_eq]
  have he : ∑ i ∈ Finset.range n, Short.oddWeight n i * peaks k U (a+i) =
      Short.penalty k n (chi k) (torusIter k a U) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [peaks,observe,add_comm a,torusIter_add]
  rw [he]
  exact hh

theorem local_cost (hk : 1550 ≤ K k) (hr : Bridge.regular k U) (hg : Bridge.good k U) :
    Local (log (M k)) (productDistance k U) (difference k U) (bonds k U)
      (peaks k U) (accrual k U) := by
  refine ⟨discount hk hr,peaks_nn k U,accrual_nn hk,?_⟩
  intro a b ha hb
  have ht := (in_window (U:=U) hk ha hb).trans (Bridge.surplus hk hg (by omega))
  have h₁ := seg_nn (Bridge.difference_nn (kick_pos hk).le U) a b
  have h₂ := seg_nn (f:=Balance.full k U) (fun _ => Trail.full_nn ..) a b
  have h₃ := seg_nn (f:=Bridge.debit k U) (fun _ => Bond.physical_nn hk) a b
  have he : seg (difference k U) a b =
      seg (steps (productDistance k U)) a b - seg (plain k U) a b := seg_sub ..
  unfold accrual
  rw [seg_add,seg_mul,seg_mul,seg_add]
  unfold Balance.full at h₂ ⊢
  unfold excess at ht ⊢
  linarith only [ht,h₁,h₂,h₃,he,tent_nn (peaks_nn k U) a b]

def avgDiff (k : ℝ) := distanceMean k 1 - ∫ U, ell k U ∂μ₀
def avgBond (k : ℝ) := ∫ U, bond k U ∂μ₀
def avgTail (k : ℝ) := ∫ U, tail k U ∂μ₀

theorem small_error (hk : 1550 ≤ K k) {R : ℕ} (hr : R ≤ 1500) :
    2000^2 * err (log (M k)) R ≤ 0.001 := by
  have hm : 1550 ≤ M k := by rw [M_eq]; linarith only [hk]
  have hl := log_M_gt hk
  have ht : (R:ℝ) ≤ 1500 := by exact_mod_cast hr
  have he : exp (-4*log (M k)) ≤ 1/(1550^4) := by
    rw [neg_mul,exp_neg,show (4:ℝ) = ↑(4:ℕ) by norm_num,exp_natCast_mul,
      exp_log (by linarith only [hm] : 0 < M k),one_div]
    exact inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hm _)
  have hp := mul_le_mul ht he (exp_pos _).le (by norm_num)
  rw [err,← mul_div_assoc,div_le_iff₀ (by linarith only [hl] : 0 < log (M k))]
  linarith only [hp,hl]

theorem initial_loss (hk : 1550 ≤ K k) (hi : Initial (peaks k U) a b) :
    excess (productDistance k U) a b ≤
      seg (difference k U) a b + seg (Bridge.debit k U) a b + 0.1 := by
  have hd := (process hk).path U
  rcases hi.1.eq_or_lt with rfl|hab
  · rw [excess_empty hd,seg_empty,seg_empty]
    norm_num
  have ht := (Bridge.clear hk hab (by have := hi.2.1; omega) hi.2.2).trans
    (Short.detLog_le hk (hd.nonneg a b))
  have he : seg (difference k U) a b =
      seg (steps (productDistance k U)) a b - seg (plain k U) a b := seg_sub ..
  unfold excess
  linarith only [ht,he]

theorem pair {c v : ℤ} (hk : 1550 ≤ K k) (hr : Bridge.regular k U) (hg : Bridge.good k U)
    (ha : a < e) (hb : e+2751 ≤ b) (he : 1 ≤ peaks k U e) :
    Initial (peaks k U) a c → c ≤ e-1 → Initial (backwards (peaks k U)) (-b) v → v ≤ -e-1 →
    part (log (M k)) (productDistance k U) a c e +
      part (log (M k)) (flipPath (productDistance k U)) (-b) v (-e) ≤
      seg (savings k U) a b + seg (difference k U) a b + seg (Bridge.debit k U) a b +
        994*(seg (peaks k U) a b-1) +
        6.201 + 0.000001*((b:ℝ)-a) := by
  intro hc hc₁ hv₀ hv₁
  have hac := hc.1
  have hvb := hv₀.1
  have h := local_cost hk hr hg
  have hw : err (log (M k)) 494 ≤ 0.0000005 := by
    linarith only [small_error hk (by decide : 494 ≤ 1500)]
  have hv := h.reverse.window (a:=-b) (e:=-e-1) v hw (by omega)
  have h₀ : lineCost (backwards (difference k U)) (backwards (bonds k U))
      (backwards (accrual k U)) = backwards (savings k U) := rfl
  rw [h₀,seg_rev,seg_rev,seg_rev,neg_neg,show -(-e-1) = e+1 by omega] at hv
  have ht := h.window c hw ha.le
  have hs := bounded_row (d:=flipPath (productDistance k U)) h.path.reverse hw (-e-1)
  have hq := seg_succ (windowFee (log (M k)) (flipPath (productDistance k U)) 494)
    (by omega : max (-b+986) v ≤ -e-1)
  rw [sub_add_cancel] at hq
  have hr : Initial (peaks k U) (-v) b := by
    obtain ⟨h₁,h₂,h₃⟩ := hv₀
    rw [seg_rev,neg_neg] at h₃
    exact ⟨by omega,by omega,h₃⟩
  have hm := initial_loss hk hc
  have hn := initial_loss hk hr
  have hs₁ := seg_mono (savings_nn (U:=U) hk) (by omega : e ≤ e+1) (le_refl b)
  have hs₂ := seg_mono h.fn (by omega : e ≤ e+1) (le_refl (-v))
  have hd (i : ℤ) : 0 ≤ Bridge.debit k U i := Bond.physical_nn hk
  have he₁ := seg_mono hd (le_refl a) (by omega : c ≤ e)
  have he₂ := seg_mono hd (by omega : e ≤ -v) (le_refl b)
  rw [← seg_join (savings k U) ha.le (by omega : e ≤ b),
    ← seg_join (Bridge.debit k U) ha.le (by omega : e ≤ b),
    ← seg_join (difference k U) ha.le (by omega : e ≤ b),
    ← seg_join (difference k U) hac (by omega : c ≤ e),
    ← seg_join (difference k U) (by omega : e ≤ -v) (by omega : -v ≤ b),
    ← seg_join (peaks k U) ha.le (by omega : e ≤ b),seg_cons (peaks k U) (by omega : e < b)]
  push_cast at hv
  unfold part
  rw [excess_reverse h.path,neg_neg]
  change _ ≤ seg (savings k U) a e + _ + _ + _ + _ at ht
  linarith only [ht,hv,hq,hs,hs₁,hs₂,hm,hn,he₁,he₂,he]

theorem window (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (hn : 100 ≤ n)
    (hn' : n ≤ 580000) (he : Even n) :
    0.996 * scaledLoss k n ≤ 2000^2*avgDiff k + 1 + Bridge.charge k + (n:ℝ)/2 * Low.mass (chi k) := by
  have hp := (kick_pos hk).le
  obtain ⟨hyi,hy⟩ := Trail.full_mean hk hu
  have hi := (High.orbit_exp k n (ell_integrable hk)).sub
    (High.orbit_exp k n (KernelMean.int_physical k))
  have hs : Expectation (fun u => productDistance k u 0 n) (distanceMean k n) :=
    ⟨integrable_productDistance k hp _ _,rfl⟩
  have hh := (hs.add (Expectation.const (0.24/2000^2))).add
    (((loss_exp hp n).add ((observed k hyi).start n)).mul 0.004)
  have hd := (hi.sub (High.penalty_exp k he)).le hh ((Trail.full_bound hk hu).mono fun u h =>
    (Bond.bound hk u (by omega : 0 < n) hn').trans (Bridge.surplus hk h (by omega)))
  unfold totalLoss at hd
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn₁ : (100:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ := mul_le_mul_of_nonneg_left hy hn₀.le
  apply le_of_mul_le_mul_left _ hn₀
  unfold scaledLoss avgDiff Bridge.charge Low.mass
  linarith only [h₂,hd,beta_mul_length hp n,hn₁]

def avgSave (k : ℝ) :=
  2*(1.005*(∫ z, Bond.physical k z ∂μ₀) + 0.005*(avgDiff k + Survey.fullMean k)) +
    2*avgBond k + 0.006*avgDiff k

theorem savings_mean (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    Mean (savings k) (avgSave k) := by
  have hf : Mean (difference k) (avgDiff k) := Bridge.diff_mean hk
  have hb : Mean (bonds k) (avgBond k) := observed k (Bridge.bond_mean hk hu).1
  have ht : Mean (Balance.full k) (Survey.fullMean k) := (Survey.rates hk hu).full
  have hd := observed k (KernelMean.int_physical k)
  exact ((((hd.mul 1.005).add ((hf.add ht).mul 0.005)).mul 2).add (hb.mul 2)).add (hf.mul 0.006)

theorem save_le (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    2000^2 * avgSave k ≤ 40 + 2.01*Bridge.charge k := by
  have hd : 2000^2*avgDiff k ≤ 448 := Sharp.row_error hk
  have hb : 2000^2*avgBond k ≤ 15.3 := (Bridge.bond_mean hk hu).2
  unfold avgSave Survey.fullMean Bridge.charge
  linarith only [hd,hb,(Trail.full_mean hk hu).2]

def singleMean (k : ℝ) :=
  (totalLoss k 239 - totalLoss k 119) / 120 + err (log (M k)) 120

theorem single_mean (hk : 1550 ≤ K k) :
    Mean (fun U => windowFee (log (M k)) (productDistance k U) 120) (singleMean k) :=
  (((process hk).window 119 120).translate 1).add (Mean.constant _)

theorem single_le (hk : 1550 ≤ K k) (hu : K k ≤ 10000) :
    2000^2 * singleMean k ≤ 481 + 2.009*Bridge.charge k + 241*Low.mass (chi k) := by
  have hp := (kick_pos hk).le
  have ht : 119*avgDiff k ≤ totalLoss k 119 + 2*avgDiff k+119*avgBond k := by
    have hf : Mean (difference k) (avgDiff k) := Bridge.diff_mean hk
    have hb : Mean (bonds k) (avgBond k) := observed k (Bridge.bond_mean hk hu).1
    have hl := (hf.start 119).le ((((loss_exp hp 119).add (hf.at_date 0)).add
      (hf.at_date (119-1))).add (hb.start 119)) (by
      filter_upwards [Bridge.ae_regular hk] with U hr
      exact (discount hk hr).lower (by norm_num : (0:ℤ) < 119))
    push_cast at hl
    linarith only [hl]
  have hm := total_mono hk (by decide : 239 ≤ 240)
  have hx := window hk hu (by decide : 100 ≤ 240) (by decide) ⟨120,rfl⟩
  have hd : 2000^2*avgDiff k ≤ 448 := Sharp.row_error hk
  have hb : 2000^2*avgBond k ≤ 15.3 := (Bridge.bond_mean hk hu).2
  have he : 0 ≤ Bridge.charge k := mul_nonneg (sq_nonneg _)
    (integral_nonneg (fun _ => Bond.physical_nn hk))
  have hχ : 0 ≤ Low.mass (chi k) := mul_nonneg (sq_nonneg _) measureReal_nonneg
  unfold totalLoss at hm
  unfold scaledLoss at hx
  unfold singleMean totalLoss
  unfold totalLoss at ht
  push_cast at hm hx ht ⊢
  linarith only [hm,hx,hd,hb,he,hχ,ht,small_error hk (by decide : 120 ≤ 1500)]

end StandardMapModerateThreshold.Saddle
