module

public import StandardMapModerateThreshold.Long.Surplus

public import StandardMapModerateThreshold.Steer.Dates

/-!
# Symmetric costs on dates and one-sided payments
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Saddle

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {Λ : ℝ} {d : ℤ → ℤ → ℝ} {w p q g f u : ℤ → ℝ}
variable {i j : ℕ} {a b t : ℤ}

open High (mirror seg_mirror)
local notation "μ₀" => OAI.StandardMapEntropy.area
open scoped Classical

def price (d : ℤ → ℤ → ℝ) (i : ℤ) := 0.5*(steps d i+steps d (i-1)) + 0.34900665

def demand (d : ℤ → ℤ → ℝ) (w p f : ℤ → ℝ) (i : ℤ) :=
  if Pass d w p i false then min (price d i) (5.585*f i) else price d i

theorem price_le (hd : Path Λ d) (i : ℤ) : price d i ≤ 1.35 := by
  unfold price
  linarith only [hd.unit.ceiling i,hd.unit.ceiling (i-1)]

theorem price_ge (hd : Path Λ d) (i : ℤ) : 0.34900665 ≤ price d i := by
  unfold price
  linarith only [hd.unit.floor i,hd.unit.floor (i-1)]

theorem price_reverse (hd : Path Λ d) (i : ℤ) : price (flipPath d) (-i) = price d i := by
  rw [price,price,steps_reverse hd,backwards,backwards,neg_neg,show -(-i-1)-1=i by omega,
    add_comm (steps d i)]

theorem price_sum (d : ℤ → ℤ → ℝ) (hab : a ≤ b) :
    seg (price d) a b = seg (steps d) a b +
      0.5*(steps d (a-1)-steps d (b-1)) + 0.34900665*((b:ℝ)-a) := by
  have ht := seg_diff (fun i => steps d (i-1)) hab
  simp only [add_sub_cancel_right,seg_sub] at ht
  unfold price
  rw [seg_add,seg_mul,seg_add,seg_const _ hab]
  linarith only [ht]

theorem shifted_le (hd : Path Λ d) (hw : Budget d w 0.756) (hab : a < b)
    (ht : seg (steps d) a b + reduction (b-a).toNat ≤ seg w a b) :
    seg (steps d) a b + 0.5*(steps d (a-1)-steps d (b-1)) +
      0.5*(reduction (b-a).toNat - 0.244) ≤ seg w a b := by
  have he : a ≤ b-1 := by omega
  have hs : seg (steps d) a (b-1) ≤ seg w a (b-1) := seg_le fun i _ _ => hw.step i
  have h₁ := seg_succ (steps d) he
  have h₂ := seg_succ w he
  rw [sub_add_cancel] at h₁ h₂
  linarith only [hs,h₁,h₂,hd.unit.ceiling (a-1),hw.floor (b-1),hw.step (b-1),ht]

theorem missed (h : Purse d w p q f 0.00682 false) (hd : Path Λ d) (ht : ¬Pass d w p t false) :
    ∃ j : ℤ, t < j ∧ j ≤ t+304 ∧ seg (price d) t j ≤ seg (fun i => 5.585*f i) t j := by
  unfold Pass at ht
  push Not at ht
  obtain ⟨i,hi,hi',hp,he⟩ := ht
  have ha : t < t+i := by omega
  have heq : (t+(i:ℤ)-t).toNat = i := by omega
  have hh := h.failed ha (by omega) hp (by rwa [heq])
  simp only [prefixRate,missingRate,Bool.false_eq_true,ite_false,heq] at he hh
  refine ⟨t+i,ha,by omega,?_⟩
  rw [seg_mul]
  rcases hi.eq_or_lt with hi|hi
  · subst i
    simp only [Nat.cast_one,seg_one,price,ite_true] at hh he ⊢
    change steps d t < _ at he
    norm_num [Glide.startRate] at he hh
    linarith only [he,hh,h.rows.floor t,hd.unit.ceiling (t-1)]
  rw [ite_eq_right (by omega : t+i ≠ t+1)] at hh
  rw [price_sum _ ha.le]
  have hl : (t:ℝ)+2 ≤ ↑(t+(i:ℤ)) := by exact_mod_cast (by omega : t+2 ≤ t+i)
  have hm := h.rows.lower ha.le
  have hq : d t (t+i) < 0.746*seg w t (t+i) :=
    he.trans_le (mul_le_mul_of_nonneg_right ((Glide.startRate_bounds i).2.trans (by norm_num : (0.7365:ℝ) ≤ 0.746))
      (by linarith only [hm,hl]))
  have hs := shifted_le hd h.rows ha (h.drop (by omega) hq)
  rw [heq] at hs
  by_cases hi₅ : i ≤ 5
  · rw [Glide.startRate,ite_eq_left ⟨hi,hi₅⟩] at hh
    unfold reduction at hs
    split_ifs at hs
    · have hu : (↑(t+(i:ℤ)):ℝ) ≤ t+2 := by exact_mod_cast (show t+(i:ℤ) ≤ t+2 by omega)
      linarith only [hm,hs,hu,hh,hl]
    · have hu : (↑(t+(i:ℤ)):ℝ) ≤ t+4 := by exact_mod_cast (show t+(i:ℤ) ≤ t+4 by omega)
      linarith only [hm,hs,hu,hh,hl]
    have hu : (↑(t+(i:ℤ)):ℝ) ≤ t+5 := by exact_mod_cast (show t+(i:ℤ) ≤ t+5 by omega)
    linarith only [hm,hs,hu,hh,hl]
  rw [Glide.startRate,ite_eq_right (by omega : ¬ (2 ≤ i ∧ i ≤ 5))] at hh
  unfold reduction at hs
  rw [ite_eq_right (by omega : ¬ i ≤ 2),ite_eq_right (by omega : ¬ i ≤ 4)] at hs
  linarith only [hm,hs,hh,hl]

theorem demand_nn (h : Purse d w p q f 0.00682 false) (hd : Path Λ d) (i : ℤ) :
    0 ≤ demand d w p f i := by
  have hs : 0 ≤ price d i := (by norm_num : (0:ℝ) ≤ 0.34900665).trans (price_ge hd i)
  unfold demand
  split
  · exact le_min hs (mul_nonneg (by norm_num) (h.fn i))
  exact hs

theorem delayed (h : Purse d w p q f 0.00682 false) (hd : Path Λ d) :
    Delay (demand d w p f) (fun i => 5.585*q i) 0.174503325 197 304 := by
  refine ⟨demand_nn h hd,fun i => mul_nonneg (by norm_num) (h.qn i),by norm_num,by norm_num,
    by norm_num,?_⟩
  intro a b hab
  have hl (i : ℤ) : demand d w p f i ≤ price d i := by
    rw [demand]; split
    · exact min_le_left ..
    exact le_rfl
  let g := fun i => min (price d i) (5.585*f i)
  let u := fun i => demand d w p f i - g i
  have hh (i : ℤ) : u i ≤ price d i - g i := sub_le_sub_right (hl i) _
  obtain ⟨j,hj,hj',he⟩ := stretch (f:=fun i => 5.585*f i - g i)
    (fun i => sub_nonneg.mpr (min_le_right ..)) hh hab (by
      intro t _ _ hh
      have ht : ¬ Pass d w p t false := by
        intro ht
        rw [show u t = 0 by simp [u,demand,ht,g]] at hh
        exact lt_irrefl _ hh
      obtain ⟨j,hj,hj',hh⟩ := missed h hd ht
      refine ⟨j,hj,hj',?_⟩
      rw [seg_sub,seg_sub]
      exact sub_le_sub_right hh _)
  unfold u at he
  rw [seg_sub,seg_sub,seg_sub,seg_mul,← seg_join g hab hj] at he
  rw [seg_mul]
  have hu := seg_lower (f:=price d) hj (fun i _ _ => price_ge hd i)
  have hm : (b:ℝ) ≤ j := by exact_mod_cast hj
  have hUp := h.upper (hab.trans hj)
  rw [ite_eq_right Bool.false_ne_true] at hUp
  linarith only [hu,hm,he,hUp,seg_mono h.qn (le_refl a) hj']

def payment (d : ℤ → ℤ → ℝ) (w p q f : ℤ → ℝ) :=
  Delay.spend (demand d w p f) (fun i => 5.585*q i) 0.174503325 197

def leftover (d : ℤ → ℤ → ℝ) (w p q f : ℤ → ℝ) :=
  Delay.spare (demand d w p f) (fun i => 5.585*q i) 0.174503325 197

/-- Only intervals with unusually large extras need a separate charge. -/
structure Refund (d : ℤ → ℤ → ℝ) (w p u : ℤ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ u i
  cover : ∀ {a b : ℤ}, a < b → b ≤ a+580000 → seg p a b < 1 →
    5.585*(seg w a b - d a b - 0.0323*((b:ℝ)-a) - 39.5) ≤
      seg w a b + 0.377*((b:ℝ)-a) + 556 + seg u a b

theorem Refund.reverse (h : Refund d w p u) (hd : Path Λ d) :
    Refund (flipPath d) (backwards w) (backwards p) (backwards u) := by
  refine ⟨fun _ => h.nn _,?_⟩
  intro a b hab hl hp
  rw [seg_rev] at hp
  rw [seg_rev,seg_rev,flipPath,hd.symm,← High.reverse_length a b]
  exact h.cover (neg_lt_neg hab) (by omega) hp

theorem refund_bound (h : Purse d w p q f 0.00682 false) (hd : Path Λ d)
    (hab : a ≤ b) : 5.585 * seg q a b ≤ seg w a b + 0.34901*((b:ℝ)-a) + 556 +
      seg (leftover d w p q f) a b := by
  have hl (i : ℤ) : demand d w p f i ≤ price d i := by
    unfold demand
    split
    · exact min_le_left ..
    exact le_rfl
  have hs := (delayed h hd).spare_lower (fun i => (hl i).trans (price_le hd i)) (by norm_num) hab
  rw [seg_mul] at hs
  have hv := seg_le (a:=a) (b:=b) fun i _ _ => hl i
  rw [price_sum d hab] at hv
  unfold leftover
  push_cast at hs
  linarith only [hs,hv,h.rows.covers a b,hd.unit.ceiling (a-1),hd.unit.floor (b-1),
    show (a:ℝ) ≤ b by exact_mod_cast hab]

def bill (d : ℤ → ℤ → ℝ) (w p q f : ℤ → ℝ) (i : ℤ) :=
  payment d w p q f i +
    mirror (payment (flipPath d) (backwards w) (backwards p) (backwards q) (backwards f)) i +
    1.35 * near p i

theorem bill_nn (h : Purse d w p q f 0.00682 false) (_hd : Path Λ d) (i : ℤ) :
    0 ≤ bill d w p q f i :=
  add_nonneg (add_nonneg (Delay.spend_nn _ _ _ _ i)
    (Delay.spend_nn _ _ _ _ (-i)))
    (mul_nonneg (by norm_num) (seg_nn h.pn _ _))

theorem total (h : Purse d w p q f 0.00682 false) (hd : Path Λ d) (hab : a ≤ b) :
    seg (bill d w p q f) a b + seg (leftover d w p q f) (a-1) b ≤ 11.17*seg q (a-305) (b+304) + 1.35*(72*seg p (a-36) (b+36)) := by
  have hr := delayed (h.reverse hd) hd.reverse
  have ht := hr.total_bound (by omega : -b+1 ≤ -a+1)
  have hs := (delayed h hd).total_bound (by omega : a-1 ≤ b)
  have hf := seg_nn hr.spare_nn (-b+1) (-a+1)
  rw [Delay.spare_sum] at hf
  have hm := seg_mono (Delay.spend_nn (demand d w p f) (fun i => 5.585*q i) 0.174503325 197)
    (by omega : a-1 ≤ a) (le_refl b)
  rw [seg_mul,seg_rev] at ht
  rw [seg_mul] at hs
  have hh := neighbourhood h.pn a b (-36) 72
  have he (i : ℤ) : i + -36 + ((72:ℕ):ℤ) = i+36 := by omega
  simp only [he,show ((72:ℕ):ℝ) = 72 by norm_num] at hh
  change seg (near p) a b ≤ 72*seg p (a-36) (b+36) at hh
  unfold bill payment
  rw [seg_add,seg_add,seg_mirror,seg_mul]
  unfold leftover
  rw [Delay.spare_sum]
  linarith only [hs,ht,hf,hm,hh,seg_mono h.qn (show a-305 ≤ a-1 by omega) (le_refl (b+304)),
    seg_mono h.qn (by omega : a-305 ≤ -(-a+1+304)) (by omega : -(-b+1) ≤ b+304)]

end StandardMapModerateThreshold.Saddle
