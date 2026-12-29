module

public import StandardMapModerateThreshold.Trim.Longer

public import StandardMapModerateThreshold.Saddle.Strings
public import StandardMapModerateThreshold.Trim.Purse

/-!
# Combining two short-prefix charges with the ticket at the same date
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Saddle

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x Λ : ℝ} {d : ℤ → ℤ → ℝ} {w y z p q g f u : ℤ → ℝ}
variable {i n : ℕ} {a b t L R N : ℤ}

open High (mirror seg_mirror)
local notation "μ₀" => OAI.StandardMapEntropy.area
open scoped Classical

def bad (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (L t : ℤ) :=
  Fall (flipPath d) (backwards w) (-t) (t-L).toNat

def joint (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (L R t : ℤ) :=
  bad d w L t ∧ Fall d w t (R-t).toNat

structure Strings (d : ℤ → ℤ → ℝ) (w p : ℤ → ℝ) (L R : ℤ) (g : ℤ → ℝ) : Prop where
  nn : ∀ t, 0 ≤ g t
  pay : ∀ {a b : ℤ}, L < a → a ≤ b → b ≤ R →
    ∀ δ : ℤ → ℝ, (∀ i, 0 ≤ δ i) →
    (∀ i, a ≤ i → i < b → joint d w L R i ∨ 1 ≤ near p i ∨ 1.35 ≤ δ i) →
    seg (steps d) a b ≤ 394.5 + seg g a b + seg δ a b

theorem joint.dual (h : Purse d w p q f 0.00682 false) (hd : Path Λ d) (hi : joint d w 0 N t)
    (hb : Both d w p t false) : Dual d w p t N false := by
  refine ⟨to_alternative hb.1 h.pn (fun hm => hm.of_fall h.rows hi.2),
    to_alternative hb.2 (h.reverse hd).pn (fun hm => hm.of_fall (h.reverse hd).rows ?_)⟩
  simpa only [bad,sub_zero] using hi.1

theorem paid (h : Purse d w p q f 0.00682 false) (hf : ∀ i, w i - steps d i ≤ f i+0.001053 ∧ 0.756 - steps d i ≤ f i)
    (i : ℤ) : steps d i + 0.34900665 ≤ 11.17*f i + 1.366*Steer.ticket (w i) (steps d i) := by
  have ht := le_max_right 0 ((w i+0.36077-11.17*(w i-steps d i))/1.366)
  unfold Steer.ticket
  linarith only [(div_le_iff₀ (by norm_num : (0:ℝ)<1.366)).mp ht,h.rows.step i,(hf i).1]

def bundle (d : ℤ → ℤ → ℝ) (w p f : ℤ → ℝ) (i : ℤ) :=
  demand d w p f i + mirror (demand (flipPath d) (backwards w) (backwards p)
    (backwards f)) i + 1.35 * near p i

private theorem adjusted_payment {a b u v y z : ℝ}
    (ha : a+0.34900665 ≤ 11.17*u+1.366*y) (hb : b+0.34900665 ≤ 11.17*v+1.366*z)
    (ha' : a ≤ 1) (hb' : b ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : 0.756-a ≤ u) (hg : 0.756-b ≤ v) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0.5*(a+b)+0.34900665 ≤ 0.683*(Steer.allowance 0.625 a*Steer.allowance 0.625 b)*(y+z) + (5.585*u+5.585*v) := by
  unfold Steer.allowance
  split_ifs <;> linarith

theorem bundle_le (h : Purse d w p q f 0.00682 false) (hd : Path Λ d) (hf : ∀ i, w i - steps d i ≤ f i+0.001053 ∧ 0.756 - steps d i ≤ f i)
    (hv : 0 ≤ x)
    (he : Both d w p t false → x = 0.683*Steer.margin d t*(Steer.ticket (w t) (steps d t) +
      Steer.ticket (w (t-1)) (steps d (t-1)))) :
    price d t ≤ x + bundle d w p f t := by
  have hn := demand_nn h hd t
  have hr := demand_nn (h.reverse hd) hd.reverse (-t)
  have hp : 0 ≤ near p t := seg_nn h.pn _ _
  have hh := price_le hd t
  unfold bundle mirror
  by_cases ha : 1 ≤ near p t
  · linarith only [hn,hr,hv,ha,hh]
  by_cases ha' : Pass d w p t false
  · by_cases hb : Pass (flipPath d) (backwards w) (backwards p) (-t) false
    · have ht : Both d w p t false := by
        refine ⟨⟨(seg_mono h.pn (by omega : t-36 ≤ t) le_rfl).trans_lt (lt_of_not_ge ha),ha'⟩,?_,hb⟩
        rw [seg_rev,neg_neg,show -(-t+36) = t-36 by omega]
        exact (seg_mono h.pn le_rfl (by omega : t ≤ t+36)).trans_lt (lt_of_not_ge ha)
      rw [demand,demand,ite_eq_left ha',ite_eq_left hb,price_reverse hd,backwards,neg_neg]
      rcases le_total (price d t) (5.585*f t) with h₁|h₁
      · rw [min_eq_left h₁]
        rw [demand,ite_eq_left hb,price_reverse hd,backwards,neg_neg] at hr
        linarith only [hr,hp,hv]
      rw [min_eq_right h₁]
      rcases le_total (price d t) (5.585*f (t-1)) with h₂|h₂
      · rw [min_eq_left h₂]
        linarith only [h.fn t,hp,hv]
      rw [min_eq_right h₂,he ht,price]
      apply (adjusted_payment (paid h hf t) (paid h hf (t-1)) (hd.unit.ceiling t)
        (hd.unit.ceiling (t-1)) (h.fn _) (h.fn _)
        (hf t).2
        (hf (t-1)).2
        (le_max_left ..) (le_max_left ..)).trans
      unfold Steer.margin
      linarith only [hp]
    rw [show demand (flipPath d) (backwards w) (backwards p) (backwards f) (-t) = price d t by rw [demand,ite_eq_right hb,price_reverse hd]]
    linarith only [hn,hp,hv]
  rw [demand,ite_eq_right ha']
  linarith only [hr,hp,hv]

theorem bundle_sum (h : Purse d w p q f 0.00682 false) (hd : Path Λ d) (hab : a ≤ b) :
    seg (bundle d w p f) a b ≤ 0.34900665*((b:ℝ)-a) + 394 + seg (bill d w p q f) a b := by
  have hs := (delayed (h.reverse hd) hd.reverse).spend_bound (by omega : -b+1 ≤ -a+1)
  rw [show ((-a+1:ℤ):ℝ) - ((-b+1:ℤ):ℝ) = (b:ℝ)-a by push_cast; abel] at hs
  unfold bundle bill payment
  rw [seg_add,seg_add,seg_mirror,seg_add,seg_add,seg_mirror]
  linarith only [hs,(delayed h hd).spend_bound hab]

def levy (k : ℝ) (U : Torus) (n : ℕ) (i : ℤ) :=
  Steer.fare k n U i + bill (productDistance k U) (rowWeight 6 k U) (peaks k U)
    (shortExtras k U) (shortPurse k U) i

def reserve (k : ℝ) (U : Torus) :=
  leftover (productDistance k U) (rowWeight 6 k U) (peaks k U)
    (shortExtras k U) (shortPurse k U)

variable {U : Torus}

theorem funded (hk : 1550 ≤ K k) (h : Purse (productDistance k U)
    (rowWeight 6 k U) (peaks k U) (shortExtras k U) (shortPurse k U) 0.00682 false)
    (hc : ∀ a b : ℤ, a ≤ b → seg (rowWeight 6 k U) a b ≤ seg (plain k U) a b +
      0.0323*((b:ℝ)-a)+35.15+seg (clipped k U) a b) :
    Refund (productDistance k U) (rowWeight 6 k U) (peaks k U) (reserve k U) := by
  have hd := (process hk).path U
  refine ⟨(delayed h hd).spare_nn,?_⟩
  intro a b hab hl hp
  have ht := Trim.longer_clear hk hab hl hp
  have hx := Short.detLog_le hk (hd.nonneg a b)
  have hf := refund_bound h hd hab.le
  unfold reserve
  change 5.585 * seg (fun i => clipped k U i + Trim.debit k U i) a b ≤
    _ + seg (reserve k U) a b at hf
  rw [seg_add] at hf
  unfold reserve at hf
  linarith only [ht,hx,hf,hc a b hab.le,show (a:ℝ) ≤ b by exact_mod_cast hab.le]

theorem strings (hk : 1550 ≤ K k) (h : Purse (productDistance k U)
    (rowWeight 6 k U) (peaks k U) (shortExtras k U) (shortPurse k U) 0.00682 false) (n : ℕ) :
    Strings (productDistance k U) (rowWeight 6 k U) (peaks k U) 0 n (levy k U n) := by
  have hd := (process hk).path U
  have hf (i : ℤ) : rowWeight 6 k U i - steps (productDistance k U) i ≤ shortPurse k U i+0.001053 ∧
      0.756 - steps (productDistance k U) i ≤ shortPurse k U i := by
    have hs : plain k U i ≤ steps (productDistance k U) i := High.log_le_step (kick_pos hk).le U i
    have hn : 0 ≤ Trim.debit k U i := Trim.effective_nn hk
    unfold shortPurse
    constructor
    · linarith only [Trail.b_le hk U i,hs,hn]
    have hl : Real.log (M k/6)/Real.log (M k) - plain k U i ≤ Trail.smallPart k U i := le_max_right ..
    linarith only [hl,hs,hn,Balance.floor hk]
  refine ⟨fun _ => add_nonneg (Steer.fare_nn ..) (bill_nn h hd _),?_⟩
  intro a b _ hab _ δ hδ ht
  have hs : seg (price (productDistance k U)) a b ≤ seg (fun i => Steer.fare k n U i +
      bundle (productDistance k U) (rowWeight 6 k U) (peaks k U) (shortPurse k U) i + δ i) a b := by
    apply seg_le
    intro i hi hi'
    rcases ht i hi hi' with hh|hh|hh
    · exact (bundle_le h hd hf (Steer.fare_nn ..)
        (fun hb => Steer.fare_dual hk (hh.dual h hd hb))).trans (le_add_of_nonneg_right (hδ _))
    · unfold bundle
      have hb := demand_nn (h.reverse hd) hd.reverse (-i)
      unfold mirror
      linarith only [Steer.fare_nn k n U i,hh,price_le hd i,demand_nn h hd i,hδ i,hb]
    exact (price_le hd i).trans (le_add_of_nonneg_of_le (add_nonneg (Steer.fare_nn ..)
      (add_nonneg (add_nonneg (demand_nn h hd _) (demand_nn (h.reverse hd) hd.reverse _))
        (mul_nonneg (by norm_num) (seg_nn h.pn _ _)))) (by linarith only [hh]))
  rw [price_sum _ hab,seg_add,seg_add] at hs
  unfold levy
  rw [seg_add]
  linarith only [hs,bundle_sum h hd hab,hd.unit.floor (a-1),hd.unit.ceiling (b-1)]

theorem levy_sum (hk : 1550 ≤ K k) (h : Purse (productDistance k U)
    (rowWeight 6 k U) (peaks k U) (shortExtras k U) (shortPurse k U) 0.00682 false) (hn : 1 ≤ n) :
    seg (levy k U n) 1 n + seg (reserve k U) 0 n ≤ Steer.outlay k n U +
      (11.17*seg (shortExtras k U) (-304) (n+304) + 97.2*seg (peaks k U) (-35) (n+36)) := by
  unfold levy
  rw [seg_add,add_assoc]
  refine add_le_add (Steer.fare_sum ..) ?_
  unfold reserve
  have ht := total h ((process hk).path U) (by omega : 1 ≤ (n:ℤ))
  norm_num at ht
  linarith only [ht]

end StandardMapModerateThreshold.Saddle
