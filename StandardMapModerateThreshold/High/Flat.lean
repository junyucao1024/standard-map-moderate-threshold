module

public import StandardMapModerateThreshold.High.Terminal

/-!
# A long segment nearly returning to its initial date
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long

structure Span (Λ : ℝ) (d : ℤ → ℤ → ℝ) (w f : ℤ → ℝ) (l r a b : ℤ)
    (D : ℝ) (T : ℤ) : Prop where
  path : Path Λ d
  rows : Budget d w 0.825
  strings : Strings d w l r f
  left : l ≤ a
  right : b ≤ r
  long : a+1500 ≤ b
  close : d a b ≤ D
  depth : D ≤ 4.3 + ((b:ℝ)-a)/150000
  width : (T:ℝ) ≤ 200 + ((b:ℝ)-a)/30000
  radius : 200 ≤ T
  gap : 2*D+4 ≤ 0.4125*T

variable {Λ D : ℝ} {d : ℤ → ℤ → ℝ} {w f : ℤ → ℝ} {l r a b t i e T : ℤ}

theorem threshold_cap (h : 9.21 < Λ) {j : ℕ} (hj : 1500 ≤ j) :
    threshold Λ 1500 j ≤ 4.3 + (j:ℝ)/150000 := by
  have ht : (1500:ℝ) ≤ j := by exact_mod_cast hj
  have he := log_le_sub_one_of_pos (show 0 < ((j:ℝ)/1500)/12 by positivity)
  rw [log_div (by positivity) (by norm_num)] at he
  have hh : log 12 ≤ 2.5 := by
    rw [show (12:ℝ) = 2^2*3 by norm_num, log_mul (by norm_num) (by norm_num),log_pow]
    push_cast
    linarith only [log_two_lt_d9,log_three_lt_d9]
  have hp : 0 ≤ 0.3 + (j:ℝ)/150000 := by positivity
  rw [threshold]
  push_cast
  have hw := mul_le_mul_of_nonneg_left h.le hp
  have hu : log ((j:ℝ)/1500) / Λ ≤ 0.3 + (j:ℝ)/150000 :=
    (div_le_iff₀ (by linarith only [h] : 0 < Λ)).mpr (by linarith only [he,hh,ht,hw])
  linarith only [hu]

theorem span_of_return (p : Path Λ d) (hh : 9.21 < Λ) (hw : Budget d w 0.825)
    (hf : Strings d w l r f) (hl : l ≤ a) (hr : b ≤ r) (hj : a+1500 ≤ b)
    (hd : d a b ≤ threshold Λ 1500 (b-a).toNat) :
    Span Λ d w f l r a b (threshold Λ 1500 (b-a).toNat) (200+(b-a)/30000) := by
  have ht := threshold_cap hh (show 1500 ≤ (b-a).toNat by omega)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub] at ht
  refine ⟨p,hw,hf,hl,hr,hj,hd,ht,?_,by omega,?_⟩
  · have hv : 30000 * (((b-a)/30000:ℤ):ℝ) ≤ (b:ℝ)-a := by
      exact_mod_cast (show 30000*((b-a)/30000) ≤ b-a by omega)
    rw [Int.cast_add,Int.cast_ofNat]
    linarith only [hv]
  have hv : (b:ℝ)-a ≤ 30000 * (((b-a)/30000:ℤ):ℝ)+30000 := by
    exact_mod_cast (show b-a ≤ 30000*((b-a)/30000)+30000 by omega)
  have hm : (a:ℝ)+1500 ≤ b := by exact_mod_cast hj
  rw [Int.cast_add,Int.cast_ofNat]
  linarith only [ht,hv,hm]

theorem Span.nn (h : Span Λ d w f l r a b D T) : 0 ≤ D :=
  (h.path.nonneg _ _).trans h.close

theorem Span.bounds (h : Span Λ d w f l r a b D T) :
    (1500:ℝ) ≤ (b:ℝ)-a ∧ 0 ≤ (T:ℝ) := by
  have hh : (a:ℝ)+1500 ≤ b := by exact_mod_cast h.long
  exact ⟨by linarith only [hh],by exact_mod_cast (by have := h.radius; omega : (0:ℤ) ≤ T)⟩

theorem Span.height (h : Span Λ d w f l r a b D T)
    (hm : ∀ i, a ≤ i → i ≤ b → d a i ≤ d a e) (t : ℤ) (ht : a ≤ t) (ht' : t ≤ b) :
    d b t ≤ d b e + 2*D := by
  have he := h.path.tri b a t
  rw [h.path.symm b a] at he
  linarith only [he,hm t ht ht',h.path.tri a b e,h.close]

theorem away (p : Path Λ d) (hw : Budget d w 0.825) (hl : l ≤ a) (he : a ≤ e)
    (ht : e+T ≤ t) (hr : 200 ≤ T) (hg : 2*D+4 ≤ 0.4125*T)
    (hm : d a t ≤ d a e + 2*D) : back d w l t := by
  by_contra hn
  have h₁ := drift_back p hw hl he (show e+200 ≤ t by omega) hn
  have h₂ := hw.lower (show e ≤ t by omega)
  have h₃ : (e:ℝ)+T ≤ t := by exact_mod_cast ht
  linarith only [h₁,h₂,h₃,hm,hg]

theorem Span.away_left (h : Span Λ d w f l r a b D T) (hb : e ≤ b)
    (hm : ∀ i, a ≤ i → i ≤ b → d a i ≤ d a e) (ht : a ≤ t) (ht' : t+T ≤ e) :
    front d w r t := by
  rw [← back_flip]
  refine away (d := flipPath d) h.path.reverse (h.rows.reverse h.path)
    (neg_le_neg h.right) (neg_le_neg hb) (by omega) h.radius h.gap ?_
  rw [flipPath,flipPath,neg_neg,neg_neg,neg_neg]
  exact h.height hm t ht (by have := h.radius; omega)

theorem Span.away_right (h : Span Λ d w f l r a b D T) (ha : a ≤ e)
    (hm : ∀ i, a ≤ i → i ≤ b → d a i ≤ d a e) (ht : e+T ≤ t) (ht' : t ≤ b) :
    back d w l t := by
  have hh := hm t (by have := h.radius; omega) ht'
  exact away h.path h.rows h.left ha ht h.radius h.gap (by linarith only [h.nn,hh])

end StandardMapModerateThreshold.High

/-!
## One charge for both terminal strings at the summit
-/

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long

variable {Λ D : ℝ} {d : ℤ → ℤ → ℝ} {w f : ℤ → ℝ} {l r a b t i j e T : ℤ}

def extraDay (e T i : ℤ) := if e-T+1 ≤ i ∧ i < e+T then (1:ℝ) else 0
def padded (f : ℤ → ℝ) (e T i : ℤ) := f i + extraDay e T i

theorem extra_nn (e T i : ℤ) : 0 ≤ extraDay e T i := by
  unfold extraDay; split <;> norm_num

theorem padded_sum (f : ℤ → ℝ) (a b e : ℤ) (hT : 200 ≤ T) :
    seg (padded f e T) a b ≤ seg f a b + 2*(T:ℝ)-1 := by
  have h : seg (extraDay e T) a b ≤ seg (extraDay e T) (e-T+1) (e+T) := by
    let s := (Ico a b) ∩ (Ico (e-T+1) (e+T))
    have ht : seg (extraDay e T) a b = ∑ i ∈ s, extraDay e T i := by
      apply Eq.symm
      apply sum_subset inter_subset_left
      intro i hi hi'
      exact ite_eq_right (fun h => hi' (mem_inter.mpr ⟨hi,mem_Ico.mpr h⟩))
    rw [ht]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => extra_nn _ _ _)
  unfold extraDay at h
  rw [seg_indicator (by omega : e-T+1 ≤ e+T) (fun _ hi hi' => ⟨hi,hi'⟩)] at h
  push_cast at h
  unfold padded extraDay
  rw [seg_add]
  linarith only [h]

structure Summit (Λ : ℝ) (d : ℤ → ℤ → ℝ) (w f : ℤ → ℝ) (l r a b : ℤ)
    (D : ℝ) (T e : ℤ) : Prop extends Span Λ d w f l r a b D T where
  first : a < e
  last : e < b
  top : ∀ i, a ≤ i → i ≤ b → d a i ≤ d a e

theorem Summit.padded_nn (h : Summit Λ d w f l r a b D T e) (t : ℤ) :
    0 ≤ padded f e T t := add_nonneg (h.strings.nn _) (extra_nn _ _ _)

theorem Summit.pays (h : Summit Λ d w f l r a b D T e)
    (hi : a < i) (hij : i ≤ j) (hj : j ≤ b)
    (hb : ∀ t, i ≤ t → t < j → t < e → back d w l t)
    (hf : ∀ t, i ≤ t → t < j → e < t → front d w r t) :
    0.70*((j:ℝ)-i)-450 ≤ seg (padded f e T) i j := by
  unfold padded
  rw [seg_add]
  refine h.strings.pay (h.left.trans_lt hi) hij (hj.trans h.right) _ (extra_nn _ _) ?_
  intro t ht ht'
  have hr := h.radius
  rcases le_or_gt (t+T) e with he|he
  · exact Or.inl ⟨hb t ht ht' (by omega),h.away_left h.last.le h.top (by omega) he⟩
  rcases le_or_gt (e+T) t with he'|he'
  · exact Or.inl ⟨h.away_right h.first.le h.top he' (by omega),hf t ht ht' (by omega)⟩
  exact Or.inr (by simp [extraDay,show e-T+1 ≤ t by omega,he'])

theorem Summit.rising (h : Summit Λ d w f l r a b D T e) :
    Arm Λ d w (padded f e T) l a e :=
  ⟨h.path,h.rows,h.padded_nn,h.left,h.first,fun hi hij hj hb =>
    h.pays hi hij (hj.trans h.last.le) (fun t ht ht' _ => hb t ht ht')
      (fun _ _ _ _ => by omega)⟩

theorem Summit.falling (h : Summit Λ d w f l r a b D T e) :
    Arm Λ (flipPath d) (backwards w) (mirror (padded f e T)) (-r) (-b) (-e) := by
  refine ⟨h.path.reverse,h.rows.reverse h.path,fun _ => h.padded_nn _,
    neg_le_neg h.right,neg_lt_neg h.last,?_⟩
  intro i j hi hij hj hb
  rw [seg_mirror,← show ((-i+1:ℤ):ℝ) - ((-j+1:ℤ):ℝ) = (j:ℝ)-i by push_cast; abel]
  refine h.pays (by have := h.first; omega) (by omega) (by omega)
    (fun _ _ _ _ => by omega) ?_
  intro t ht ht' _
  exact (back_flip _ _ _ _).mp (hb (-t) (by omega) (by omega))

theorem Summit.left_terminal (h : Summit Λ d w f l r a b D T e) :
    ∃ i, a < i ∧ i ≤ e ∧ (∀ t, i ≤ t → t < e → back d w l t) ∧
      0.70*excess d a e ≤ 432 + seg (padded f e T) (a+1) i + 0.70*part Λ d a e +
        0.70*((e:ℝ)-i+1) := by
  have hm (t : ℤ) (ht : a ≤ t) (ht' : t ≤ e) : d a t ≤ d a e + 0 := by
    rw [add_zero]; exact h.top t ht (ht'.trans h.last.le)
  simpa only [add_zero] using h.rising.terminal hm

theorem Summit.right_terminal (h : Summit Λ d w f l r a b D T e) :
    ∃ j, e < j ∧ j ≤ b ∧ (∀ t, e < t → t < j → front d w r t) ∧
      0.70*excess d e b ≤ 432 + seg (padded f e T) j b +
        0.70*part Λ (flipPath d) (-b) (-e) + 0.70*((j:ℝ)-e+2*D) := by
  have hm (t : ℤ) (ht : -b ≤ t) (ht' : t ≤ -e) :
      flipPath d (-b) t ≤ flipPath d (-b) (-e) + 2*D := by
    rw [flipPath,flipPath,neg_neg,neg_neg]
    exact h.height h.top (-t) (by have := h.first; omega) (by omega)
  obtain ⟨s,hs,hs',hb,hc⟩ := h.falling.terminal hm
  rw [excess_reverse h.path,neg_neg,neg_neg,seg_mirror,show -(-b+1)+1 = b by omega] at hc
  refine ⟨-s+1,by omega,by omega,?_,?_⟩
  · intro t ht ht'
    exact (back_flip _ _ _ _).mp (hb (-t) (by omega) (by omega))
  rwa [show ((-s+1:ℤ):ℝ)-e+2*D = ((-e:ℤ):ℝ)-s+1+2*D by push_cast; abel]

def combined (Λ : ℝ) (d : ℤ → ℤ → ℝ) (a b e : ℤ) :=
  part Λ d a e + part Λ (flipPath d) (-b) (-e)

theorem combined_nn (p : Path Λ d) (a b e : ℤ) : 0 ≤ combined Λ d a b e :=
  add_nonneg (part_nn p _ _) (part_nn (d := flipPath d) p.reverse _ _)

theorem Summit.arms (h : Summit Λ d w f l r a b D T e) :
    0.70*(excess d a e+excess d e b) ≤ seg f a b + 0.70*combined Λ d a b e +
      1314 + 1.40*D + 2*T := by
  obtain ⟨i,hi,hi',hb,h₁⟩ := h.left_terminal
  obtain ⟨j,hj,hj',hf,h₂⟩ := h.right_terminal
  have hij := hi'.trans hj.le
  have ht := h.pays hi hij hj' (fun t hti _ hte => hb t hti hte)
    (fun t _ htj hte => hf t hte htj)
  have hp := (seg_mono h.padded_nn (show a ≤ a+1 by omega) (le_refl b)).trans
    (padded_sum f a b e h.radius)
  rw [← seg_join _ (by omega : a+1 ≤ i) (hij.trans hj'),← seg_join _ hij hj'] at hp
  unfold combined
  linarith only [h₁,h₂,hp,ht]

end StandardMapModerateThreshold.High

/-!
## Returns whose entire excursion stays low
-/

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long

variable {Λ D : ℝ} {d : ℤ → ℤ → ℝ} {w f : ℤ → ℝ} {l r a b t i e T : ℤ}

theorem Span.radius_le (h : Span Λ d w f l r a b D T) :
    a+T ≤ b-T := by
  have hp : (a:ℝ)+T ≤ (b:ℝ)-T := by linarith only [h.bounds.1,h.width]
  exact_mod_cast hp

theorem Span.both (h : Span Λ d w f l r a b D T) (ht : a+T ≤ t) (ht' : t ≤ b-T)
    (hm : d a t ≤ D + 16) :
    back d w l t ∧ front d w r t := by
  have hr := h.radius
  have hl : (200:ℝ) ≤ T := by exact_mod_cast hr
  have hx : (a:ℝ)+T ≤ t := by exact_mod_cast ht
  have hy : (t:ℝ) ≤ b-T := by exact_mod_cast ht'
  constructor
  · apply back_of_shortfall h.path (by omega : a+200 ≤ t) (Or.inr h.left)
    linarith only [h.rows.lower (by omega : a ≤ t),hm,h.gap,h.nn,hl,hx]
  apply front_of_shortfall (by omega : t+200 ≤ b) (Or.inr h.right)
  have he := h.path.tri t a b
  rw [h.path.symm t a] at he
  linarith only [h.rows.lower (by omega : t ≤ b),hm,h.gap,h.close,hl,hy,he]

theorem Span.flat (h : Span Λ d w f l r a b D T)
    (hm : ∀ i, a ≤ i → i ≤ b → d a i ≤ D+16) :
    0.10*(seg (steps d) a b + D) ≤ seg f a b := by
  have hr := h.radius
  have hc := h.strings.pay (by have := h.left; omega : l < a+T)
    h.radius_le (by have := h.right; omega) (fun _ => 0) (fun _ => le_rfl)
      (fun i hi hi' => Or.inl (h.both hi hi'.le (hm i (by omega) (by omega))))
  rw [seg_const _ h.radius_le,mul_zero,add_zero] at hc
  push_cast at hc
  have hf := hc.trans (seg_mono h.strings.nn (by omega : a ≤ a+T) (by omega : b-T ≤ b))
  linarith only [hf,h.path.unit.upper (by have := h.long; omega : a ≤ b),
    h.depth,h.width,h.bounds.1]

theorem Span.cases (h : Span Λ d w f l r a b D T) :
    0.10*(seg (steps d) a b + D) ≤ seg f a b ∨
      ∃ e, Summit Λ d w f l r a b D T e ∧ D+16 < d a e := by
  have ha := h.long
  obtain ⟨e,he,hm⟩ := exists_max_image (Icc a b) (d a)
    ⟨a,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp he
  have hh (i : ℤ) (hi : a ≤ i) (hi' : i ≤ b) := hm i (mem_Icc.mpr ⟨hi,hi'⟩)
  rcases le_or_gt (d a e) (D+16) with hl|hl
  · exact Or.inl (h.flat fun i hi hi' => (hh i hi hi').trans hl)
  refine Or.inr ⟨e,⟨h,h₁.lt_of_ne ?_,h₂.lt_of_ne ?_,hh⟩,hl⟩
  · intro h'
    rw [← h',h.path.self] at hl
    linarith only [h.nn,hl]
  intro h'
  rw [h'] at hl
  linarith only [h.close,hl]

end StandardMapModerateThreshold.High
