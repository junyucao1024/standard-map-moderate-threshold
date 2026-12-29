module

public import StandardMapModerateThreshold.Saddle.Prefix

/-!
# A near return and a peak that nearly realizes its height
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Saddle

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {Λ : ℝ} {d : ℤ → ℤ → ℝ} {w y z p q g : ℤ → ℝ}
variable {i j : ℕ} {a b t L R : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area
open scoped Classical

variable {i e : ℤ} {D : ℝ}
variable {T j : ℤ}

structure Span (Λ : ℝ) (d : ℤ → ℤ → ℝ) (w y z p q g : ℤ → ℝ) (L R a b : ℤ)
    (D : ℝ) (T : ℤ) : Prop extends Regular Λ d w y z p q where
  strings : Strings d w p L R g
  left : L ≤ a
  right : b ≤ R
  long : a+120 ≤ b
  close : d a b ≤ D
  depth : D ≤ 5 + ((b:ℝ)-a)/1000000
  width : (T:ℝ) ≤ 60 + ((b:ℝ)-a)/100000
  radius : 60 ≤ T
  gap : 2*D+3.1 ≤ 0.227*T

structure Summit (Λ : ℝ) (d : ℤ → ℤ → ℝ) (w y z p q g : ℤ → ℝ) (L R a b : ℤ)
    (D : ℝ) (T e : ℤ) : Prop extends Span Λ d w y z p q g L R a b D T where
  first : a+2751 ≤ e
  last : e+2751 ≤ b
  top : ∀ i, a ≤ i → i ≤ b → d a i ≤ d a e + 0.1
  peak : 1 ≤ p e

theorem threshold_cap (h : 7 < Λ) {j : ℕ} :
    threshold Λ 120 j ≤ 5 + (j:ℝ)/1000000 := by
  rcases j.eq_zero_or_pos with rfl|hj
  · norm_num [threshold]
  have he := log_le_sub_one_of_pos (show 0 < ((j:ℝ)/120)/2048 by positivity)
  rw [log_div (by positivity) (by norm_num)] at he
  have hh : log 2048 ≤ 7.7 := by
    rw [show (2048:ℝ) = 2^11 by norm_num,log_pow]
    push_cast
    linarith only [log_two_lt_d9]
  have hw := mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ 1 + (j:ℝ)/1000000)
  have hu : log ((j:ℝ)/120) / Λ ≤ 1 + (j:ℝ)/1000000 :=
    (div_le_iff₀ (by linarith only [h] : 0 < Λ)).mpr
      (by linarith only [he,hh,hw,Nat.cast_nonneg (α:=ℝ) j])
  rw [threshold]
  push_cast
  linarith only [hu]

theorem of_return (h : Regular Λ d w y z p q) (hf : Strings d w p L R g)
    (hl : L ≤ a) (hr : b ≤ R) (hj : a+120 ≤ b)
    (hd : d a b ≤ threshold Λ 120 (b-a).toNat) :
    Span Λ d w y z p q g L R a b (threshold Λ 120 (b-a).toNat) (60+(b-a)/100000) := by
  have ht := threshold_cap (j:=(b-a).toNat) h.path.base
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub] at ht
  refine ⟨h,hf,hl,hr,hj,hd,ht,?_,by omega,?_⟩
  · have hv : 100000 * (((b-a)/100000:ℤ):ℝ) ≤ (b:ℝ)-a := by
      exact_mod_cast (show 100000*((b-a)/100000) ≤ b-a by omega)
    rw [Int.cast_add,Int.cast_ofNat]
    linarith only [hv]
  have hv : (b:ℝ)-a ≤ 100000 * (((b-a)/100000:ℤ):ℝ)+100000 := by
    exact_mod_cast (show b-a ≤ 100000*((b-a)/100000)+100000 by omega)
  have hm : (a:ℝ)+120 ≤ b := by exact_mod_cast hj
  rw [Int.cast_add,Int.cast_ofNat]
  linarith only [ht,hv,hm]

theorem Span.nn (h : Span Λ d w y z p q g L R a b D T) : 0 ≤ D :=
  (h.path.nonneg _ _).trans h.close

theorem bad_flip (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (R t : ℤ) :
    bad (flipPath d) (backwards w) (-R) (-t) ↔ Fall d w t (R-t).toNat := by
  simp [bad,show -t - -R = R-t by omega]

theorem away (hd : Path Λ d) (hw : Budget d w 0.756) (hl : L ≤ a)
    (he : a ≤ e) (ht : e < t) (hg : D + 3 ≤ 0.227*((t:ℝ)-e))
    (hm : d a t ≤ d a e + D) : bad d w L t := by
  by_contra hn
  have h₁ := drift hd hw hl he ht hn
  have h₂ := (floor_back hd ht (.inl (hl.trans he)) hn).trans (hd.across ht.le)
  have h₃ : (e:ℝ) < t := by exact_mod_cast ht
  linarith only [h₁,h₂,h₃,hm,hg]

variable (h : Summit Λ d w y z p q g L R a b D T e)
include h

theorem Summit.initial : a < e := by have := h.first; omega
theorem Summit.final : e < b := by have := h.last; omega

theorem Summit.height (ht : a ≤ t) (ht' : t ≤ b) :
    d b t ≤ d b e + (2*D+0.1) := by
  have he := h.path.tri b a t
  rw [h.path.symm b a] at he
  linarith only [he,h.top t ht ht',h.path.tri a b e,h.close]

theorem Summit.away_left (ht : a ≤ t) (ht' : t+T ≤ e) : Fall d w t (R-t).toNat := by
  have hm : (t:ℝ)+T ≤ e := by exact_mod_cast ht'
  have hr := h.radius
  rw [← bad_flip]
  refine away (d := flipPath d) h.path.reverse (h.rows.reverse h.path)
    (neg_le_neg h.right) (neg_le_neg h.final.le) (by omega) (D:=2*D+0.1) ?_ ?_
  · push_cast
    linarith only [hm,h.gap]
  rw [flipPath,flipPath,neg_neg,neg_neg,neg_neg]
  exact h.height ht (by have := h.final; omega)

theorem Summit.away_right (ht : e+14 ≤ t) (ht' : t ≤ b) : bad d w L t := by
  have hm : (e:ℝ)+14 ≤ t := by exact_mod_cast ht
  exact away h.path h.rows h.left h.initial.le (by omega) (by linarith only [hm])
    (h.top t (by have := h.initial; omega) ht')

end StandardMapModerateThreshold.Saddle

/-!
## Joining the inward readings and their exceptions
-/

namespace StandardMapModerateThreshold.Saddle

open Real MeasureTheory Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {Λ : ℝ} {d : ℤ → ℤ → ℝ} {w y z p q g f u : ℤ → ℝ}
variable {i j : ℕ} {a b t s L R : ℤ}

open High (mirror seg_mirror)
local notation "μ₀" => OAI.StandardMapEntropy.area
open scoped Classical

variable {i e : ℤ} {D : ℝ}
variable {T j : ℤ}

def extraDay (e T i : ℤ) := if e-T+1 ≤ i ∧ i < e-31 then (1:ℝ) else 0
def padded (f : ℤ → ℝ) (e T i : ℤ) := f i + 1.35*extraDay e T i

theorem extra_nn (e T i : ℤ) : 0 ≤ extraDay e T i := by
  unfold extraDay; split <;> norm_num

open Finset in
theorem padded_sum (f : ℤ → ℝ) (a b e : ℤ) (hT : 60 ≤ T) :
    seg (padded f e T) a b ≤ seg f a b + 1.35*((T:ℝ)-32) := by
  have h : seg (extraDay e T) a b ≤ seg (extraDay e T) (e-T+1) (e-31) := by
    let s := (Ico a b) ∩ (Ico (e-T+1) (e-31))
    have ht : seg (extraDay e T) a b = ∑ i ∈ s, extraDay e T i := by
      apply Eq.symm
      apply sum_subset inter_subset_left
      intro i hi hi'
      exact ite_eq_right (fun h => hi' (mem_inter.mpr ⟨hi,mem_Ico.mpr h⟩))
    rw [ht]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => extra_nn _ _ _)
  unfold extraDay at h
  rw [seg_indicator (by omega : e-T+1 ≤ e-31) (fun _ hi hi' => ⟨hi,hi'⟩)] at h
  push_cast at h
  unfold padded extraDay
  rw [seg_add,seg_mul]
  linarith only [h]

theorem shift_cost (hd : Path Λ d) (hab : a ≤ b) :
    seg (steps d) a b ≤ 1 + seg (steps d) (a+1) (b+1) := by
  have ht := seg_cons (steps d) (show a < b+1 by omega)
  linarith only [ht,seg_succ (steps d) hab,hd.unit.floor b,hd.unit.ceiling a]

variable (h : Summit Λ d w y z p q g L R a b D T e)
include h

theorem Summit.padded_nn (t : ℤ) : 0 ≤ padded g e T t :=
  add_nonneg (h.strings.nn _) (mul_nonneg (by norm_num) (extra_nn _ _ _))

theorem Summit.pays (hi : a < i) (hij : i ≤ j) (hj : j ≤ b)
    (hb : ∀ t, i ≤ t → t < j → t < e → bad d w L t)
    (hf : ∀ t, i ≤ t → t < j → e < t → Fall d w t (R-t).toNat) :
    seg (steps d) i j ≤ 394.5 + seg (padded g e T) i j := by
  unfold padded
  rw [seg_add,← add_assoc]
  refine h.strings.pay (h.left.trans_lt hi) hij (hj.trans h.right) _
    (fun _ => mul_nonneg (by norm_num) (extra_nn _ _ _)) ?_
  intro t ht ht'
  have hr := h.radius
  rcases le_or_gt (t+T) e with he|he
  · exact Or.inl ⟨hb t ht ht' (by omega),h.away_left (by omega) he⟩
  rcases le_or_gt (e+14) t with he'|he'
  · exact Or.inl ⟨h.away_right he' (by omega),hf t ht ht' (by omega)⟩
  right
  rcases le_or_gt (e-31) t with h₁|h₁
  · exact Or.inl (h.peak.trans (seg_point h.ppos (by omega : t-36 ≤ e) (by omega)))
  exact Or.inr (by simp [extraDay,show e-T+1 ≤ t by omega,h₁])

variable (fund : Refund d w p u)
include fund

theorem Summit.rising : Arm Λ d w y z p q u (padded g e T) L a e := by
  refine ⟨h.toRegular,fund,h.padded_nn,h.left,h.initial,?_⟩
  intro i j hi hij hj hb
  have hh := h.pays hi hij (hj.trans h.final.le)
    (fun t ht ht' _ => hb t ht ht') (fun _ _ _ _ => by omega)
  linarith only [hh]

theorem Summit.falling :
    Arm Λ (flipPath d) (backwards w) (backwards y) (backwards z) (backwards p) (backwards q) (backwards u)
      (mirror (padded g e T)) (-R) (-b) (-e) := by
  refine ⟨h.toRegular.reverse,fund.reverse h.path,fun _ => h.padded_nn _,neg_le_neg h.right,neg_lt_neg h.final,?_⟩
  intro i j hi hij hj hb
  rw [seg_mirror,steps_reverse h.path,seg_rev]
  have hh := h.pays (by have := h.initial; omega : a < -j+1) (by omega : -j+1 ≤ -i+1)
    (by omega) (fun _ _ _ _ => by omega)
    (fun t ht ht' _ => (bad_flip d w _ _).mp (hb (-t) (by omega) (by omega)))
  linarith only [hh,shift_cost h.path (neg_le_neg hij)]

theorem Summit.right_end :
    ∃ c j, Initial (backwards p) (-b) c ∧ c ≤ -e-1 ∧ e < j ∧ j ≤ b ∧ (∀ t, e < t → t < j → Fall d w t (R-t).toNat) ∧
      excess d e b ≤ 39 + seg (padded g e T) j b + side (backwards p) (backwards u) (-b) (-e)
      + part Λ (flipPath d) (-b) c (-e) + seg (steps d) e j + (2*D+0.1) := by
  have hm (t : ℤ) (ht : -b ≤ t) (ht' : t ≤ -e) :
      flipPath d (-b) t ≤ flipPath d (-b) (-e) + (2*D+0.1) := by
    rw [flipPath,flipPath,neg_neg,neg_neg]
    exact h.height (by have := h.initial; omega) (by omega)
  obtain ⟨c,s,hc₀,hc₁,hs,hs',hb,hc⟩ := (h.falling fund).terminal hm
  rw [excess_reverse h.path,neg_neg,neg_neg,seg_mirror,show -(-b+1)+1 = b by omega,
    steps_reverse h.path,seg_rev,neg_neg] at hc
  refine ⟨c,-s+1,hc₀,hc₁,by omega,by omega,?_,?_⟩
  · intro t ht ht'
    exact (bad_flip d w _ _).mp (hb (-t) (by omega) (by omega))
  exact hc.trans (add_le_add_left (add_le_add_right
    (seg_mono h.path.unit.floor le_rfl (by omega : -s ≤ -s+1)) _) _)

theorem Summit.arms :
    ∃ c z', Initial p a c ∧ c ≤ e-1 ∧ Initial (backwards p) (-b) z' ∧ z' ≤ -e-1 ∧
    excess d a e + excess d e b ≤ seg g (a+1) b + side p u a e +
      side (backwards p) (backwards u) (-b) (-e) + part Λ d a c e + part Λ (flipPath d) (-b) z' (-e) +
      472.7 + 2*D + 1.35*((T:ℝ)-32) := by
  obtain ⟨c,i,hc₀,hc₁,hi,hi',hb,h₁⟩ := (h.rising fund).terminal
    (fun t ht ht' => h.top t ht (ht'.trans h.final.le))
  obtain ⟨z',j,hz₀,hz₁,hj,hj',hf,h₂⟩ := h.right_end fund
  refine ⟨c,z',hc₀,hc₁,hz₀,hz₁,?_⟩
  have hij := hi'.trans hj.le
  have ht := h.pays hi hij hj' (fun t hti _ hte => hb t hti hte)
    (fun t _ htj hte => hf t hte htj)
  rw [← seg_join _ hi' hj.le] at ht
  have hp := padded_sum g (a+1) b e h.radius
  rw [← seg_join (padded g e T) (by omega : a+1 ≤ i) (hij.trans hj'),
    ← seg_join _ hij hj'] at hp
  linarith only [h₁,h₂,hp,ht]

omit h in
theorem side_strict :
    side p u a e ≤ seg u a e + 515*seg p a (e-1) := by
  unfold side cash
  rw [seg_add,seg_mul]
  exact add_le_add (seg_mono fund.nn le_rfl (by omega)) le_rfl

omit h in
theorem side_le (hp : ∀ i, 0 ≤ p i) :
    side p u a e ≤ seg u a e + 515*seg p a e :=
  (side_strict fund).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (seg_mono hp le_rfl (by omega)) (by norm_num)))

theorem Summit.cost :
    ∃ c z', Initial p a c ∧ c ≤ e-1 ∧ Initial (backwards p) (-b) z' ∧ z' ≤ -e-1 ∧
    excess d a e + excess d e b ≤ seg g (a+1) b + seg u a b +
      515*(seg p a b-1) + part Λ d a c e + part Λ (flipPath d) (-b) z' (-e) +
      512.7 + 2*D + 0.00001544*((b:ℝ)-a) := by
  obtain ⟨c,z',hc₀,hc₁,hz₀,hz₁,ha⟩ := h.arms fund
  refine ⟨c,z',hc₀,hc₁,hz₀,hz₁,?_⟩
  have h₁ := side_le (a:=a) (e:=e) fund h.ppos
  have h₂ := side_strict (a:=-b) (e:=-e) (fund.reverse h.path)
  rw [seg_rev,seg_rev,neg_neg,neg_neg,show -(-e-1) = e+1 by omega] at h₂
  rw [← seg_join u h.initial.le h.final.le,← seg_join p h.initial.le h.final.le,seg_cons p h.final]
  linarith only [ha,h₁,h₂,h.width,h.peak,show 60 ≤ (T:ℝ) by exact_mod_cast h.radius]

end StandardMapModerateThreshold.Saddle

/-!
## Removing a return with no high excursion
-/

namespace StandardMapModerateThreshold.Saddle

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {Λ : ℝ} {d : ℤ → ℤ → ℝ} {w y z p q g : ℤ → ℝ}
variable {i j : ℕ} {a b t L R : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area
open scoped Classical

variable {i : ℤ} {D : ℝ}
variable {T j : ℤ}

theorem short_steps (h : Regular Λ d w y z p q) (hab : a ≤ b)
    (hl : b ≤ a+580000) (hp : seg p a b < 1) :
    seg (steps d) a b ≤ 1.048*(d a b + 35.25 + seg q a b) := by
  rcases hab.eq_or_lt with rfl|hab
  · rw [seg_empty,seg_empty,h.path.self]
    norm_num
  linarith only [h.short hab hl hp,h.rows.covers a b,h.rows.lower hab.le,
    h.path.nonneg a b,seg_nn h.qpos a b]

theorem split_peaks (h : Regular Λ d w y z p q) (hp : ∀ i, 0 < p i → 1 ≤ p i)
    (hab : a ≤ b) (hl : b ≤ a+580000)
    (hm : ∀ i, a ≤ i → i ≤ b → d a i ≤ 2758) :
    seg (steps d) a b ≤ 1.048*(d a b + 35.25 + seg q a b + 5554*seg p a b) := by
  have ht : ∀ i, a ≤ i → i ≤ b → Flow.Clear (fun t => 0 < p t) i b →
      seg (steps d) i b ≤ 1.048*(d a i+d a b+35.25+seg q i b + 5554*seg p i b) := by
    intro i hi hi' hc
    have hh : seg p i b ≤ 0 := by
      simpa using seg_upper hi' (fun j hj hj' => le_of_not_gt (hc j hj hj'))
    have hv := h.path.tri i a b
    rw [h.path.symm i a] at hv
    linarith only [hv,short_steps h hi' (by omega) (by linarith only [hh]),
      seg_nn h.ppos i b]
  suffices a ≤ a → a ≤ b →
      seg (steps d) a b ≤ 1.048*(d a a+d a b+35.25+seg q a b+5554*seg p a b) from by
    simpa only [h.path.self,zero_add] using this le_rfl hab
  refine induct_up_to b (fun i => a ≤ i → i ≤ b →
    seg (steps d) i b ≤ 1.048*(d a i+d a b+35.25+seg q i b+5554*seg p i b)) ?_ ?_
  · intro i hi hi' hi''
    exact ht _ hi' hi'' (fun _ _ _ => by omega)
  intro i hai hib ih _ _
  rcases Flow.first_or_clear (fun t => 0 < p t) i b with hc|⟨j,hj,hj',hp',hc⟩
  · exact ht i hai hib.le hc
  have hh : seg p i j ≤ 0 := by
    simpa using seg_upper hj (fun t h₁ h₂ => le_of_not_gt (hc t h₁ h₂))
  have hs := short_steps h hj (by omega) (by linarith only [hh])
  have hv := h.path.tri i a j
  rw [h.path.symm i a] at hv
  rw [← seg_join _ hj hj'.le,seg_cons _ hj',← seg_join q hj hj'.le,seg_cons q hj',
    ← seg_join p hj hj'.le,seg_cons p hj']
  linarith only [hs,hv,h.path.unit.ceiling j,h.qpos j,hp _ hp',seg_nn h.ppos i j,
    hm j (by omega) (by omega),hm (j+1) (by omega) (by omega),ih (j+1) (by omega) (by omega) (by omega)]

variable (h : Span Λ d w y z p q g L R a b D T)
include h

theorem Span.level (hp : ∀ i, 0 < p i → 1 ≤ p i) (hb : b ≤ a+580000)
    (hm : ∀ i, a ≤ i → i ≤ b → d a i ≤ D+2752) :
    seg (steps d) a b + D ≤ 2.2*seg q a b + 5880*seg p a b := by
  have hh : (b:ℝ) ≤ a+580000 := by exact_mod_cast hb
  have hd : D ≤ 6 := by linarith only [hh,h.depth]
  have hl := h.long
  rcases le_or_gt 1 (seg p a b) with he|he
  · have ht := split_peaks h.toRegular hp (by omega : a ≤ b) hb
      (fun i hi hi' => by linarith only [hm i hi hi',hd])
    linarith only [ht,he,h.close,hd,seg_nn h.qpos a b]
  have hs := h.short (by omega : a < b) hb he
  linarith only [hs,h.close,hd,h.rows.lower (by omega : a ≤ b),
    h.rows.covers a b,seg_nn h.ppos a b,show (a:ℝ)+120 ≤ b by exact_mod_cast hl]

theorem Span.level_both (ha : a+6500+T ≤ t) (hb : t ≤ b-(6500+T)) (hm : d a t ≤ D+2752) :
    joint d w L R t := by
  have h₁ : (a:ℝ)+6500+T ≤ t := by exact_mod_cast ha
  have h₂ : (t:ℝ) ≤ b-(6500+T:ℝ) := by exact_mod_cast hb
  have h₃ := h.radius
  have h₄ : (60:ℝ) ≤ T := by exact_mod_cast h₃
  constructor
  · rw [bad_iff h.path]
    refine ⟨a,by omega,.inl h.left,?_⟩
    linarith only [h₁,h₄,h.gap,h.nn,hm,bill_floor d w a t]
  refine ⟨(b-t).toNat,by omega,by have := h.right; omega,?_⟩
  rw [show t+↑(b-t).toNat=b by omega]
  have ht := h.path.tri t a b
  rw [h.path.symm t a] at ht
  linarith only [h₂,h₄,h.gap,h.close,ht,hm,bill_floor d w t b]

theorem Span.plateau (hb : a+580000 < b)
    (hm : ∀ i, a ≤ i → i ≤ b → d a i ≤ D+2752) :
    0.25*(seg (steps d) a b + D) ≤ seg g (a+1) b + 0.008*seg y a b := by
  have hh : (a:ℝ)+580000 < b := by exact_mod_cast hb
  have hr := h.radius
  have hu : (a:ℝ)+6500+T ≤ b-(6500+T:ℝ) := by linarith only [hh,h.width]
  have ht : a+6500+T ≤ b-(6500+T) := by exact_mod_cast hu
  have hc := h.strings.pay (by have := h.left; omega : L < a+6500+T)
    ht (by have := h.right; omega) (fun _ => 0) (fun _ => le_rfl)
      (fun i hi hi' => Or.inl (h.level_both hi hi'.le (hm i (by omega) (by omega))))
  rw [seg_const _ ht,mul_zero,add_zero] at hc
  have hv := seg_mono h.strings.nn (by omega : a+1 ≤ a+6500+T) (by omega : b-(6500+T) ≤ b)
  have hs : seg (steps d) a b ≤ seg (steps d) (a+6500+T) (b-(6500+T)) + 2*(6500+T:ℝ) := by
    rw [← seg_join _ (by omega : a ≤ a+6500+T) (by omega : a+6500+T ≤ b),
      ← seg_join _ ht (by omega : b-(6500+T) ≤ b)]
    have h₁ := h.path.unit.upper (by omega : a ≤ a+6500+T)
    have h₂ := h.path.unit.upper (by omega : b-(6500+T) ≤ b)
    push_cast at h₁ h₂
    linarith only [h₁,h₂]
  linarith only [hc,hv,hs,h.lower (by omega : a ≤ b),hh,h.width,h.depth,seg_nn h.strings.nn (a+1) b]

end StandardMapModerateThreshold.Saddle
