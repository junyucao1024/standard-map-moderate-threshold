module

public import StandardMapModerateThreshold.Balance.Denied
public import StandardMapModerateThreshold.High.Dates

/-!
# Reversing at a date and charging two initial peak windows
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Balance

open Real MeasureTheory Set Filter Long OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {Λ : ℝ} {d : ℤ → ℤ → ℝ} {w p q f : ℤ → ℝ}
variable {i n : ℕ} {a b t : ℤ}

open High (mirror seg_mirror)

def Both (d : ℤ → ℤ → ℝ) (w p : ℤ → ℝ) (a : ℤ) (hard : Bool := true) :=
  Ready d w p a hard ∧ Ready (flipPath d) (backwards w) (backwards p) (-a) hard

def misses (d : ℤ → ℤ → ℝ) (w p : ℤ → ℝ) (i : ℤ) :=
  miss d w p i + mirror (miss (flipPath d) (backwards w) (backwards p)) i

def near (p : ℤ → ℝ) (i : ℤ) := seg p (i-36) (i+36)

def days (d : ℤ → ℤ → ℝ) (w p q : ℤ → ℝ) (i : ℤ) :=
  day d w p q i + mirror (day (flipPath d) (backwards w) (backwards p) (backwards q)) i

def due (d : ℤ → ℤ → ℝ) (w p q : ℤ → ℝ) (i : ℤ) :=
  days d w p q i + near p i

theorem misses_nn (d : ℤ → ℤ → ℝ) (w p : ℤ → ℝ) (i : ℤ) :
    0 ≤ misses d w p i := add_nonneg (miss_nn _ _ _ _) (miss_nn _ _ _ _)

theorem Purse.due_nn (h : Purse d w p q f) (hd : Path Λ d) (i : ℤ) :
    0 ≤ due d w p q i :=
  add_nonneg (add_nonneg (h.delay.payment_nn _) ((h.reverse hd).delay.payment_nn _))
    (seg_nn h.pn _ _)

theorem either (hp : ∀ i, 0 ≤ p i) (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (a : ℤ) :
    Both d w p a ∨ 1 ≤ misses d w p a + near p a := by
  have hn := seg_nn hp (a-36) (a+36)
  by_cases h : 1 ≤ near p a
  · exact .inr (le_add_of_nonneg_of_le (misses_nn _ _ _ _) h)
  by_cases hf : Pass d w p a
  · by_cases hb : Pass (flipPath d) (backwards w) (backwards p) (-a)
    · apply Or.inl
      refine ⟨⟨(seg_mono hp (by omega) le_rfl).trans_lt (lt_of_not_ge h),hf⟩,?_,hb⟩
      rw [seg_rev,neg_neg,show -(-a+36) = a-36 by omega]
      exact (seg_mono hp le_rfl (by omega)).trans_lt (lt_of_not_ge h)
    apply Or.inr
    rw [misses,mirror,miss,ite_eq_left hf,miss,ite_eq_right hb,zero_add]
    exact le_add_of_nonneg_right hn
  apply Or.inr
  rw [misses,miss,ite_eq_right hf]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (miss_nn _ _ _ _)) hn

theorem Purse.loss (h : Purse d w p q f) (hd : Path Λ d) (hab : a ≤ b) :
    seg (misses d w p) a b ≤ 0.3854*((b:ℝ)-a)+420+seg (days d w p q) a b := by
  unfold misses days day
  rw [seg_add,seg_add,seg_mirror,seg_mirror]
  have hs := (h.reverse hd).delay.local_bound (by omega : -b+1 ≤ -a+1)
  rw [show ((-a+1:ℤ):ℝ) - ((-b+1:ℤ):ℝ) = (b:ℝ)-a by push_cast; abel] at hs
  linarith only [hs,h.delay.local_bound hab]

theorem neighbourhood (hp : ∀ i, 0 ≤ p i) (a b t : ℤ) (n : ℕ) :
    seg (fun i => seg p (i+t) (i+t+n)) a b ≤ n*seg p (a+t) (b+t+n) := by
  simp only [seg_range p]
  unfold seg
  rw [Finset.sum_comm]
  apply le_trans (b := ∑ _i ∈ Finset.range n, seg p (a+t) (b+t+n))
  · refine Finset.sum_le_sum fun i hi => ?_
    have hh := Finset.mem_range.mp hi
    simp only [add_assoc]
    rw [← seg,seg_translate]
    exact seg_mono hp (by omega) (by omega)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rfl

theorem Purse.due_total (h : Purse d w p q f) (hd : Path Λ d) (hab : a ≤ b) :
    seg (due d w p q) a b ≤ 12*seg q (a-305) (b+304) + 72*seg p (a-36) (b+36) := by
  have ht := (h.reverse hd).delay.total_bound (by omega : -b+1 ≤ -a+1)
  have hs := h.delay.total_bound hab
  rw [seg_mul,seg_rev] at ht
  rw [seg_mul] at hs
  have hh := neighbourhood h.pn a b (-36) 72
  have he (i : ℤ) : i + -36 + ((72:ℕ):ℤ) = i+36 := by omega
  simp only [he,show ((72:ℕ):ℝ) = 72 by norm_num] at hh
  unfold due days day
  rw [seg_add,seg_add,seg_mirror]
  refine add_le_add ?_ hh
  linarith only [hs,ht,seg_mono h.qn (show a-305 ≤ a by omega) (le_refl (b+304)),
    seg_mono h.qn (by omega : a-305 ≤ -(-a+1+304)) (by omega : -(-b+1) ≤ b+304)]

end StandardMapModerateThreshold.Balance

/-!
## Covering marked starts by the surrounding qualified dates
-/

namespace StandardMapModerateThreshold.Balance

open Real MeasureTheory Set Filter Long OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {Λ : ℝ} {d : ℤ → ℤ → ℝ} {w p q g f u : ℤ → ℝ}
variable {i j : ℕ} {a b t r N : ℤ}

theorem expand {P : ℤ → Prop} (hf : ∀ i, f i ≤ 1) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ i j : ℤ, i ≤ j → (∀ t, i ≤ t → t < j → P t) →
      0.6146*((j:ℝ)-i)-420 ≤ seg g i j)
    (hh : ∀ i, a ≤ i → i < b → 0 < f i → ∀ t, i-452 ≤ t → t ≤ i+253 → P t) :
    0.6146*seg f a b ≤ seg g (a-452) (b+253) := by
  refine induct_up_to b (fun i => 0.6146*seg f i b ≤ seg g (i-452) (b+253)) ?_ ?_
  · intro i hi
    rw [seg_zero f hi,mul_zero]
    exact seg_nn hg _ _
  intro i hai hib ih
  rcases le_or_gt (f i) 0 with hi|hi
  · rw [seg_cons _ hib]
    refine le_trans ?_ ((ih (i+1) (by omega)).trans (seg_mono hg (by omega) le_rfl))
    linarith only [hi]
  have ht (j : ℤ) (hj : i+253 < j) (hp : ∀ t, i-452 ≤ t → t < j → P t) :
      0.6146*seg f i (j-253) ≤ seg g (i-452) j := by
    have hu := h (i-452) j (by omega) hp
    have hb := seg_upper (show i ≤ j-253 by omega) (fun t _ _ => hf t)
    push_cast at hu hb
    linarith only [hu,hb]
  rcases Flow.first_or_clear (fun t => ¬ P t) (i-452) (b+253) with hc|⟨j,h₁,h₂,hj,hc⟩
  · have he := ht (b+253) (by omega) (fun t h₁ h₂ => not_not.mp (hc t h₁ h₂))
    rwa [add_sub_cancel_right] at he
  have hj' : i+253 < j := lt_of_not_ge fun hv => hj (hh i hai hib hi j h₁ hv)
  let r := min (j+452) b
  have hr : j-253 ≤ r := by unfold r; omega
  have hr' : r ≤ b := min_le_right _ _
  have hv : seg f (j-253) r ≤ 0 := by
    have : seg f (j-253) r ≤ 0*((r:ℝ)-↑(j-253)) := by
      apply seg_upper hr
      intro t ht₁ ht₂
      apply le_of_not_gt
      intro hf
      unfold r at ht₂
      exact hj (hh t (by omega) (by omega) hf _ (by omega) (by omega))
    simpa using this
  have hp := ht j hj' (fun t hl hu => not_not.mp (hc t hl hu))
  rw [← seg_join _ (by omega : i ≤ j-253) (hr.trans hr'),
    ← seg_join f hr hr',← seg_join g h₁ h₂.le]
  rcases le_or_gt b (j+452) with hb|hb
  · rw [show r = b from min_eq_right hb,seg_empty]
    linarith only [hp,show seg f (j-253) b ≤ 0 by rwa [show r = b from min_eq_right hb] at hv,
      seg_nn hg j (b+253)]
  have hs := ih r (by unfold r; omega)
  rw [show r-452 = j by unfold r; omega] at hs
  linarith only [hp,hv,hs]

theorem Purse.expand (h : Purse d w p q f) (hd : Path Λ d)
    (hu : ∀ i, u i ≤ 1) (hg : ∀ i, 0 ≤ g i)
    (hh : ∀ i, 0 ≤ i → i < N → 0 < u i → ∀ t, i-452 ≤ t → t ≤ i+253 →
      Both d w p t → 1 ≤ g t) :
    0.6146*seg u 0 N ≤ seg (fun t => g t + due d w p q t) (-452) (N+253) := by
  refine Balance.expand (P := fun i => Both d w p i → 1 ≤ g i) hu
    (fun i => add_nonneg (hg i) (h.due_nn hd i)) ?_ hh
  intro i j hij hp
  have he : 1*((j:ℝ)-i) ≤ seg (fun t => g t + (misses d w p t + near p t)) i j := by
    refine seg_lower hij ?_
    intro t ht ht'
    rcases either h.pn d w t with hm|hm
    · exact le_add_of_le_of_nonneg (hp t ht ht' hm)
        (add_nonneg (misses_nn _ _ _ _) (seg_nn h.pn _ _))
    exact le_add_of_nonneg_of_le (hg t) hm
  rw [seg_add,seg_add] at he
  unfold due
  rw [seg_add,seg_add]
  linarith only [he,h.loss hd hij]

theorem Purse.enlarged (h : Purse d w p q f) (hd : Path Λ d)
    (hu : ∀ i, u i ≤ 1) (hg : ∀ i, 0 ≤ g i) (hl : ∀ i, i < 0 → g i = 0)
    (hr : ∀ i, N ≤ i → g i = 0)
    (hh : ∀ i, 0 ≤ i → i < N → 0 < u i → ∀ t, i-452 ≤ t → t ≤ i+253 →
      Both d w p t → 1 ≤ g t) (hn : 0 ≤ N) :
    0.6146*seg u 0 N ≤ seg g 0 N + 12*seg q (-757) (N+557) + 72*seg p (-488) (N+289) := by
  have hv := h.expand hd hu hg hh
  rw [seg_add,← seg_join g (by decide : (-452:ℤ) ≤ 0) (by omega),
    ← seg_join g hn (by omega : N ≤ N+253)] at hv
  have he : seg g (-452) 0 ≤ 0 := by
    simpa using seg_upper (by decide : (-452:ℤ) ≤ 0) (fun i _ hi => (hl i hi).le)
  have hf : seg g N (N+253) ≤ 0 := by
    simpa using seg_upper (by omega : N ≤ N+253) (fun i hi _ => (hr i hi).le)
  have hc := h.due_total hd (by omega : (-452:ℤ) ≤ N+253)
  rw [show N+253+304 = N+557 by omega,show N+253+36 = N+289 by omega] at hc
  norm_num at hc
  linarith only [hc,hv,he,hf]

end StandardMapModerateThreshold.Balance

/-!
## Two failures on a common interval around a long witness
-/

namespace StandardMapModerateThreshold.Balance

open Real MeasureTheory Set Filter Long OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {Λ H : ℝ} {d : ℤ → ℤ → ℝ} {w p q g f u : ℤ → ℝ}
variable {i j m : ℕ} {a b t s r N : ℤ}

def Mark (Λ : ℝ) (d : ℤ → ℤ → ℝ) (i : ℤ) :=
  2920 ≤ i+1 ∧ ¬ Clear d Λ (i+1) 1460 (i+1).toNat

theorem low_return (h : 7 < Λ) (hj : 1460 ≤ j) :
    threshold Λ 1460 j ≤ 0.003*j := by
  have hh : (1460:ℝ) ≤ j := by exact_mod_cast hj
  have ht := log_le_sub_one_of_pos (show 0 < (j:ℝ)/1460 by positivity)
  rw [threshold]
  push_cast
  rw [← le_sub_iff_add_le',div_le_iff₀ (by linarith only [h] : 0 < Λ)]
  exact (ht.trans (by linarith only [hh] : (j:ℝ)/1460-1 ≤ (0.003*j-4)*7)).trans
    (mul_le_mul_of_nonneg_left h.le (by linarith only [hh] : 0 ≤ 0.003*(j:ℝ)-4))

theorem Mark.back (h : Mark Λ d a) (hd : Path Λ d) (w : ℤ → ℝ)
    (hl : a-452 ≤ t) (hr : t ≤ a+335) :
    Fall (flipPath d) (backwards w) (-t) t.toNat := by
  obtain ⟨ha,hn⟩ := h
  unfold Clear at hn
  push Not at hn
  obtain ⟨j,hj,hu,he⟩ := hn
  let s := a+1-(j:ℤ)
  have hs : 0 ≤ s := by unfold s; omega
  have hs' : s < t := by unfold s; omega
  refine ⟨(t-s).toNat,by omega,by omega,?_⟩
  rw [show -t+↑(t-s).toNat = -s by omega,bill_rev hd,neg_neg,neg_neg,flipPath,neg_neg,neg_neg,
    hd.symm t s]
  apply le_trans _ (mul_le_mul_of_nonneg_left (bill_floor d w s t) (by norm_num))
  have hj' : (1460:ℝ) ≤ j := by exact_mod_cast hj
  have h₁ := he.trans (low_return hd.base hj)
  have h₂ : (s:ℝ) = a+1-(j:ℝ) := by unfold s; push_cast; rfl
  have h₃ := hd.tri s (a+1) t
  change d s (a+1) ≤ _ at h₁
  rcases le_total t (a+1) with h|h
  · have hv := hd.gap h
    have ht : (a:ℝ)-452 ≤ t := by exact_mod_cast hl
    rw [hd.symm (a+1) t] at h₃
    push_cast at hv
    linarith only [hj',h₁,h₂,h₃,hv,ht]
  have hv := hd.gap h
  have ht : (t:ℝ) ≤ a+335 := by exact_mod_cast hr
  push_cast at hv
  linarith only [hj',h₁,h₂,h₃,hv,ht]

theorem Out.head (ho : Out d w a false (rate false + 0.0001) j)
    (hw : Budget d w 0.756) (hd : Path Λ d) (hj : 304 ≤ j) :
    d a (a+j) ≤ 0.6011*bill d w a (a+j) + 0.546*(cut j:ℝ) := by
  have hm := bill_shift hw hd (show a ≤ a+cut j by omega) (a := a+cut j)
    (show a+cut j ≤ a+j by have := cut_lt hj; omega)
  have ht := hd.gap (show a ≤ a+cut j by omega)
  push_cast at hm ht
  norm_num [Out,rate,reserve] at ho
  have hn := Nat.cast_nonneg (α:=ℝ) (cut j)
  linarith only [hm,ht,ho,hn]

def Internal (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (a N : ℤ) :=
  ∃ j : ℕ, 2350 ≤ j ∧ a+j ≤ N ∧ Out d w a false (rate false + 0.0001) j

theorem Internal.forward (h : Internal d w a N) (hw : Budget d w 0.756) (hd : Path Λ d)
    (hl : a-452 ≤ t) (hr : t ≤ a+253) (hm : Mature d w t) :
    Late d w t true (N-t).toNat := by
  obtain ⟨j,hj,hj',ho⟩ := h
  let b := a+(j:ℤ)
  have hb : t+2095 ≤ b := by unfold b; omega
  apply hm.late hw (i := (b-t).toNat) (by omega) (by unfold b; omega)
  have hr' : reserve true (b-t).toNat = 431.12 := by
    have hu : (2095:ℝ) ≤ (b-t).toNat := by exact_mod_cast (show 2095 ≤ (b-t).toNat by omega)
    rw [reserve,ite_eq_left rfl,min_eq_left]
    exact le_max_of_le_right (by linarith only [hu])
  rw [show t+↑(b-t).toNat = b by omega,hr',show rate true = 0.603 by rfl]
  have he : d a b ≤ 0.6011*bill d w a b + 0.546*(cut j:ℝ) := ho.head hw hd (by omega)
  have ht := bill_floor d w t b
  have hc := cut_bound j
  have hb' : (b:ℝ) = a+(j:ℝ) := by unfold b; push_cast; rfl
  have hn : (2350:ℝ) ≤ j := by exact_mod_cast hj
  have hh := hd.tri t a b
  rcases le_total t a with hu|hu
  · have hv := bill_shift hw hd hu (show a ≤ b by omega)
    have ht' : (a:ℝ)-452 ≤ t := by exact_mod_cast hl
    linarith only [he,ht,hc,hb',hn,hh,hv,ht',hd.gap hu]
  have hv := bill_triangle d w hu (show t ≤ b by omega)
  have ht' : (t:ℝ) ≤ a+253 := by exact_mod_cast hr
  rw [hd.symm t a] at hh
  linarith only [he,ht,hc,hb',hn,hh,hv,ht',hd.gap hu,(bill_bound hw hu).2,hw.upper hu]

def Alternative (d : ℤ → ℤ → ℝ) (w p : ℤ → ℝ) (a : ℤ) (wide : Bool) (m : ℕ) (hard : Bool := true) :=
  Ready d w p a hard ∧ (1 ≤ seg p a (a+304) ∨ Late d w a wide m)

def Dual (d : ℤ → ℤ → ℝ) (w p : ℤ → ℝ) (a N : ℤ) (wide : Bool) :=
  Alternative d w p a wide (N-a).toNat wide ∧
  Alternative (flipPath d) (backwards w) (backwards p) (-a) false a.toNat wide

theorem to_alternative {wide hard : Bool} (hr : Ready d w p a hard) (hp : ∀ i, 0 ≤ p i)
    (hl : Mature d w a hard → Late d w a wide m) : Alternative d w p a wide m hard :=
  ⟨hr,(le_or_gt 1 _).imp_right (fun h => hl (hr.mature hp h))⟩

def Recent (Λ : ℝ) (d : ℤ → ℤ → ℝ) (i : ℤ) := ∃ j, i-80 ≤ j ∧ j ≤ i ∧ Mark Λ d j

theorem around (h : Purse d w p q f) (hd : Path Λ d) (hm : Recent Λ d a)
    (hi : Internal d w a N) (hl : a-452 ≤ t) (hr : t ≤ a+253) (hb : Both d w p t) :
    Dual d w p t N true := by
  refine ⟨to_alternative hb.1 h.pn (hi.forward h.rows hd hl hr),
    to_alternative hb.2 (h.reverse hd).pn (fun hc => ?_)⟩
  obtain ⟨j,hj,hj',hm⟩ := hm
  exact hc.of_fall (h.rows.reverse hd) (hm.back hd w (by omega) (by omega))

theorem marked_cost (h : Purse d w p q f) (hd : Path Λ d)
    (hu : ∀ i, u i ≤ 1) (hg : ∀ i, 0 ≤ g i) (hl : ∀ i, i < 0 → g i = 0)
    (hr : ∀ i, N ≤ i → g i = 0)
    (hu' : ∀ i, 0 ≤ i → i < N → 0 < u i → Recent Λ d i ∧ Internal d w i N)
    (hg' : ∀ i, 0 ≤ i → i < N → Dual d w p i N true → 1 ≤ g i) (hn : 0 ≤ N) :
    0.6146*seg u 0 N ≤ seg g 0 N + 12*seg q (-757) (N+557) + 72*seg p (-488) (N+289) := by
  apply h.enlarged hd hu hg hl hr _ hn
  intro i hi hi' hp t ht ht' hb
  obtain ⟨hm,hh⟩ := hu' _ hi hi' hp
  have H := around h hd hm hh ht ht' hb
  obtain ⟨j,hj,hj',_⟩ := hh
  obtain ⟨r,_,hr,hm⟩ := hm
  exact hg' t (by have := hm.1; omega) (by omega) H

end StandardMapModerateThreshold.Balance

/-!
## Witnesses with bounded length
-/

namespace StandardMapModerateThreshold.Balance

open Real MeasureTheory Set Filter Long OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {ρ Λ : ℝ} {d : ℤ → ℤ → ℝ} {w y z p q : ℤ → ℝ}
variable {j : ℕ} {a : ℤ}
variable {wide : Bool}

theorem Out.drop (ho : Out d w a wide ρ j)
    (hw : Budget d w 0.756) (hd : Path Λ d) (hj : 304 ≤ j)
    (hl : 0 ≤ ρ) (hu : ρ ≤ 1) :
    d a (a+j) + (1-ρ)*(0.756*(j-51-0.0001*(j:ℝ))) ≤ seg w a (a+j) + reserve wide j := by
  have ht : a+cut j ≤ a+j := by have := cut_lt hj; omega
  have hh := hw.lower ht
  push_cast at hh
  have hm := hw.dist hd (show a ≤ a+cut j by omega)
  have hv := mul_le_mul_of_nonneg_left (bill_bound hw ht).2 hl
  rw [← seg_join _ (by omega : a ≤ a+cut j) ht]
  have h₀ : 0.756*((j:ℝ)-51-0.0001*j) ≤ seg w (a+cut j) (a+j) := by
    linarith only [hh,cut_bound j]
  unfold Out at ho
  linarith only [hm,ho,hv,mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hu)]

theorem Regular.price (h : Regular Λ d w y z p q) (hj : 304 ≤ j) (hu : j ≤ 580000)
    (hp : seg p a (a+j) < 1) (ho : Out d w a wide (rate wide+0.0001) j) :
    (1-(rate wide+0.0001))*(0.756*(j-51-0.0001*(j:ℝ))) -
      0.0323*j - 35.25 - reserve wide j ≤ seg q a (a+j) := by
  have hd := ho.drop h.rows h.path hj (by linarith only [(rate_bounds wide).1])
    (by linarith only [(rate_bounds wide).2])
  have he := h.short (by omega) (by omega) hp
  rw [Int.cast_add,Int.cast_natCast,add_sub_cancel_left] at he
  linarith only [hd,he]

theorem Regular.brief (h : Regular Λ d w y z p q) (hj : 304 ≤ j) (hu : j ≤ 2350)
    (ho : Out d w a false (rate false+0.0001) j) :
    (j:ℝ) ≤ 9.74*seg q a (a+j)+2350*seg p a (a+j) := by
  rcases le_or_gt 1 (seg p a (a+j)) with hp|hp
  · have hh : (j:ℝ) ≤ 2350 := by exact_mod_cast hu
    linarith only [hp,hh,seg_nn h.qpos a (a+j)]
  have he := h.price hj (by omega) hp ho
  have hl : (304:ℝ) ≤ j := by exact_mod_cast hj
  norm_num [rate,reserve] at he
  linarith only [he,hl,seg_nn h.ppos a (a+j)]

theorem Regular.brief_wide (h : Regular Λ d w y z p q) (hj : 304 ≤ j) (hu : j ≤ 3150)
    (ho : Out d w a true (rate true+0.0001) j) :
    (j:ℝ) ≤ 26.54*seg q a (a+j)+3150*seg p a (a+j) := by
  rcases le_or_gt 1 (seg p a (a+j)) with hp|hp
  · have hh : (j:ℝ) ≤ 3150 := by exact_mod_cast hu
    linarith only [hp,hh,seg_nn h.qpos a (a+j)]
  have he := h.price hj (by omega) hp ho
  have hl : (304:ℝ) ≤ j := by exact_mod_cast hj
  simp only [rate,reserve,ite_true,max_eq_right (show 0 ≤ 0.23*((j:ℝ)-220) by linarith only [hl])] at he
  linarith only [he,hl,seg_nn h.ppos a (a+j),min_le_right 431.12 (0.23*((j:ℝ)-220))]

theorem Regular.long (h : Regular Λ d w y z p q) (hj : 2350 ≤ j)
    (ho : Out d w a false (rate false+0.0001) j) :
    1 ≤ seg p a (a+j)+seg q a (a+j)/575 + (j:ℝ)/580000 := by
  have hl : (2350:ℝ) ≤ j := by exact_mod_cast hj
  have hp := seg_nn h.ppos a (a+j)
  have hq := seg_nn h.qpos a (a+j)
  rcases le_or_gt 580000 j with ht|ht
  · have hu : (580000:ℝ) ≤ j := by exact_mod_cast ht
    linarith only [hu,hp,hq]
  rcases le_or_gt 1 (seg p a (a+j)) with hs|hs
  · linarith only [hl,hq,hs]
  have he := h.price (by omega) ht.le hs ho
  norm_num [rate,reserve] at he
  linarith only [he,hl,hp]

theorem Regular.long_wide (h : Regular Λ d w y z p q) (hj : 3150 ≤ j)
    (ho : Out d w a true (rate true+0.0001) j) :
    1 ≤ seg p a (a+j)+seg q a (a+j)/350 + (j:ℝ)/580000 := by
  have hl : (3150:ℝ) ≤ j := by exact_mod_cast hj
  have hp := seg_nn h.ppos a (a+j)
  have hq := seg_nn h.qpos a (a+j)
  rcases le_or_gt 580000 j with ht|ht
  · have hu : (580000:ℝ) ≤ j := by exact_mod_cast ht
    linarith only [hu,hp,hq]
  rcases le_or_gt 1 (seg p a (a+j)) with hs|hs
  · linarith only [hl,hq,hs]
  have he := h.price (by omega) ht.le hs ho
  simp only [rate,reserve,ite_true] at he
  linarith only [he,hl,hp,min_le_left 431.12 (max 0 (0.23*((j:ℝ)-220)))]

end StandardMapModerateThreshold.Balance
