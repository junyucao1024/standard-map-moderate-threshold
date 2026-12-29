module

public import StandardMapModerateThreshold.High.Dates

/-!
# Costs of strings of simultaneous directional failures
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long
open MeasureTheory

structure Strings (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (l r : ℤ) (f : ℤ → ℝ) : Prop where
  nn : ∀ t, 0 ≤ f t
  pay : ∀ {a b : ℤ}, l < a → a ≤ b → b ≤ r →
    ∀ δ : ℤ → ℝ, (∀ i, 0 ≤ δ i) →
    (∀ i, a ≤ i → i < b → (back d w l i ∧ front d w r i) ∨ 1 ≤ δ i) →
    0.70*((b:ℝ)-a) - 450 ≤ seg f a b + seg δ a b

variable {d : ℤ → ℤ → ℝ} {w q : ℤ → ℝ} {a b : ℤ}

def day (d : ℤ → ℤ → ℝ) (w q : ℤ → ℝ) := Delay.payment (denied d w) q 0.15 225

def duties (d : ℤ → ℤ → ℝ) (w q : ℤ → ℝ) (i : ℤ) : ℝ :=
  day d w q i + day (flipPath d) (backwards w) (backwards q) (-i)

def misses (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (i : ℤ) :=
  denied d w i + denied (flipPath d) (backwards w) (-i)

variable {Λ : ℝ} {g : ℤ → ℝ}

theorem Prefix.duties_nn (h : Prefix d w q g) (p : Path Λ d) (i : ℤ) :
    0 ≤ duties d w q i :=
  add_nonneg (h.delay.payment_nn _) ((h.reverse p).delay.payment_nn _)

theorem Prefix.sum_misses (h : Prefix d w q g) (p : Path Λ d) (hab : a ≤ b) :
    seg (misses d w) a b ≤ 0.30*((b:ℝ)-a)+450+seg (duties d w q) a b := by
  change seg (fun i => denied d w i + mirror (denied (flipPath d) (backwards w)) i) a b ≤
    _ + seg (fun i => day d w q i +
      mirror (day (flipPath d) (backwards w) (backwards q)) i) a b
  rw [seg_add,seg_add,seg_mirror,seg_mirror]
  have hs := h.delay.local_bound hab
  have ht := (h.reverse p).delay.local_bound (by omega : -b+1 ≤ -a+1)
  rw [show ((-a+1:ℤ):ℝ) - ((-b+1:ℤ):ℝ) = (b:ℝ)-a by push_cast; abel] at ht
  unfold day
  linarith only [ht,hs]

theorem Prefix.sum_duties (h : Prefix d w q g) (p : Path Λ d) (hab : a ≤ b) :
    seg (duties d w q) a b ≤ 2*seg q (a-201) (b+200) := by
  change seg (fun i => day d w q i +
      mirror (day (flipPath d) (backwards w) (backwards q)) i) a b ≤ _
  rw [seg_add,seg_mirror,two_mul]
  have ht := (h.reverse p).delay.total_bound (by omega : -b+1 ≤ -a+1)
  rw [seg_rev] at ht
  exact add_le_add ((h.delay.total_bound hab).trans (seg_mono h.qpos (by omega) le_rfl))
    (ht.trans (seg_mono h.qpos (by omega) (by omega)))

variable {k : ℝ} {u : Torus} {N : ℕ} {y z : ℤ → ℝ}

def hit (k : ℝ) (u : Torus) (N : ℕ) (i : ℤ) :=
  (doubleFailure k N i).indicator (1 : Torus → ℝ) u

theorem hit_nn (k : ℝ) (u : Torus) (N : ℕ) (i : ℤ) : 0 ≤ hit k u N i :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem hit_total (k : ℝ) (u : Torus) (N : ℕ) : seg (hit k u N) 0 N = count k N u := by
  rw [← zero_add (N:ℤ),seg_range]
  simp only [zero_add]
  rfl

theorem hit_or_miss {i : ℤ} (hi : 0 ≤ i) (hi' : i ≤ N)
    (hf : back (productDistance k u) (rowWeight 5 k u) 0 i ∧
      front (productDistance k u) (rowWeight 5 k u) N i) :
    1 ≤ hit k u N i + misses (productDistance k u) (rowWeight 5 k u) i := by
  have hn := hit_nn k u N i
  unfold misses
  by_cases hg : good (productDistance k u) (rowWeight 5 k u) i
  · rw [denied,ite_eq_left hg,zero_add]
    by_cases hg' : good (revDist k u) (revWeight k u) (-i)
    · have hm : u ∈ doubleFailure k N i :=
        ⟨⟨qualifies hg,fails_front hi hf.2⟩,⟨qualifies_rev hg',fails_back hi' hf.1⟩⟩
      rw [hit,Set.indicator_of_mem hm,Pi.one_apply]
      exact le_add_of_nonneg_right (denied_nn _ _ _)
    unfold revDist revWeight at hg'
    rw [denied,ite_eq_right hg']
    exact le_add_of_nonneg_left hn
  rw [denied,ite_eq_right hg]
  exact le_add_of_nonneg_of_le hn (le_add_of_nonneg_right (denied_nn _ _ _))

def levy (k : ℝ) (u : Torus) (N : ℕ) (z : ℤ → ℝ) (i : ℤ) :=
  hit k u N i + duties (productDistance k u) (rowWeight 5 k u) (quote k u z) i

theorem Debts.strings (h : Debts k u y z) (hk : 10000 ≤ K k) (N : ℕ) :
    Strings (productDistance k u) (rowWeight 5 k u) 0 N (levy k u N z) := by
  have hp := (h.regular hk).path
  have ht := h.prefix hk
  refine ⟨fun i => add_nonneg (hit_nn _ _ _ _) (ht.duties_nn hp i),?_⟩
  intro a b ha hab hb δ hδ hf
  have hh : 1*((b:ℝ)-a) ≤ seg (fun i => hit k u N i +
      misses (productDistance k u) (rowWeight 5 k u) i + δ i) a b := by
    apply seg_lower hab
    intro i hi hi'
    rcases hf i hi hi' with h'|h'
    · exact (hit_or_miss (ha.le.trans hi) (hi'.le.trans hb) h').trans
        (le_add_of_nonneg_right (hδ _))
    exact h'.trans (le_add_of_nonneg_left (add_nonneg (hit_nn _ _ _ _)
      (add_nonneg (denied_nn _ _ _) (denied_nn _ _ _))))
  rw [seg_add,seg_add] at hh
  unfold levy
  rw [seg_add]
  linarith only [hh,ht.sum_misses hp hab]

theorem Debts.levy_total (h : Debts k u y z) (hk : 10000 ≤ K k) (N : ℕ) :
    seg (levy k u N z) 0 N ≤ count k N u + 2*seg (quote k u z) (-201) (N+200) := by
  unfold levy
  rw [seg_add,hit_total]
  exact add_le_add_right ((h.prefix hk).sum_duties (h.regular hk).path (by omega : 0 ≤ (N:ℤ))) _

end StandardMapModerateThreshold.High

/-!
## One reading of a path ending at its approximate highest point
-/

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long

variable {Λ : ℝ} {d : ℤ → ℤ → ℝ} {w f : ℤ → ℝ} {l a t i v e : ℤ}

structure Arm (Λ : ℝ) (d : ℤ → ℤ → ℝ) (w f : ℤ → ℝ) (l a e : ℤ) : Prop where
  path : Path Λ d
  rows : Budget d w 0.825
  nn : ∀ i, 0 ≤ f i
  start : l ≤ a
  stop : a < e
  pay : ∀ {i j : ℤ}, a < i → i ≤ j → j ≤ e →
    (∀ t, i ≤ t → t < j → back d w l t) →
    0.70*((j:ℝ)-i)-450 ≤ seg f i j

theorem strong_back (p : Path Λ d) (hl : l ≤ a) (ha : a+200 ≤ t) (hn : ¬back d w l t) :
    0.60*seg w a t < d a t :=
  lt_of_not_ge fun hd => hn (back_of_shortfall p ha (Or.inr hl) hd)

theorem drift_back (p : Path Λ d) (h : Budget d w 0.825)
    (hl : l ≤ a) (hv : a ≤ v) (ht : v+200 ≤ t) (hn : ¬back d w l t) :
    0.50*seg w v t - 3 ≤ d a t - d a v := by
  refine p.drift_rows h (by norm_num) hv (by omega) (ρ := 0.60)
    (by norm_num) (by norm_num) (by norm_num) ?_
  intro i hi hi'
  exact (strong_back p (hl.trans hi) (by omega) hn).le

theorem Arm.drift (h : Arm Λ d w f l a e) (hv : a ≤ v) (ht : v+200 ≤ t)
    (hn : ¬back d w l t) : excess d a t - excess d a v ≤ 0.5*((t:ℝ)-v)+3 := by
  have hd := drift_back h.path h.rows h.start hv ht hn
  have hv' : v ≤ t := by omega
  rw [excess,excess,← seg_join _ hv hv']
  linarith only [hd,h.rows.covers v t,h.rows.upper hv']

theorem Arm.short (h : Arm Λ d w f l a e) (ht : a ≤ t) (ht' : t ≤ a+900)
    (hn : ¬back d w l t) : 0.70*excess d a t ≤ 432 := by
  rcases le_or_gt (a+200) t with hu|hu
  · have hb := strong_back h.path h.start hu hn
    have hl : (t:ℝ) ≤ a+900 := by exact_mod_cast ht'
    unfold excess
    linarith only [hb,hl,h.rows.upper ht,h.rows.covers a t]
  have hl : (t:ℝ) < a+200 := by exact_mod_cast hu
  unfold excess
  linarith only [hl,h.path.unit.upper ht,h.path.nonneg a t]

theorem Arm.prefix (h : Arm Λ d w f l a e) (ht : a+900 ≤ t) (he : t ≤ e)
    (hn : ¬back d w l t) (hb : ∀ i, a+900 ≤ i → i < t → back d w l i) :
    0.70*excess d a t ≤ 432 + seg f (a+1) t := by
  have hc := h.pay (by omega) ht he hb
  push_cast at hc
  have hu := seg_mono h.nn (by omega : a+1 ≤ a+900) (le_refl t)
  have hp := seg_nn h.nn (a+1) t
  have hd := strong_back h.path h.start (by omega) hn
  unfold excess
  linarith only [hd,hc,hu,hp,h.rows.upper (by omega : a ≤ t),h.rows.covers a t]

theorem Arm.full (h : Arm Λ d w f l a e) (hv : a ≤ v) (ht : v+1350 ≤ t) (he : t ≤ e)
    (hn : ¬back d w l t) (hb : ∀ i, v < i → i < t → back d w l i) :
    0.70*(excess d a t - excess d a v) ≤ seg f v t := by
  have hc := h.pay (by omega : a < v+1) (by omega) he (fun i hi => hb i (by omega))
  have hu := seg_mono h.nn (by omega : v ≤ v+1) (le_refl t)
  have hl : (v:ℝ)+1350 ≤ t := by exact_mod_cast ht
  push_cast at hc
  linarith only [hc,hu,hl,h.drift hv (by omega : v+200 ≤ t) hn]

end StandardMapModerateThreshold.High

/-!
## A return close to its start forces a long string
-/

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long

variable {Λ : ℝ} {d : ℤ → ℤ → ℝ} {w f : ℤ → ℝ} {l a b t i v e : ℤ} {j : ℕ}

theorem threshold_small (h : 7 < Λ) (hj : 900 ≤ j) :
    threshold Λ 900 j ≤ 0.005*j := by
  have hh : (900:ℝ) ≤ j := by exact_mod_cast hj
  have ht := log_le_sub_one_of_pos (show 0 < (j:ℝ)/900 by positivity)
  rw [threshold]
  push_cast
  rw [← le_sub_iff_add_le',div_le_iff₀ (by linarith only [h] : 0 < Λ)]
  exact (ht.trans (by linarith only [hh] : (j:ℝ)/900-1 ≤ (0.005*j-4)*7)).trans
    (mul_le_mul_of_nonneg_left h.le (by linarith only [hh] : 0 ≤ 0.005*(j:ℝ)-4))

theorem nearby (p : Path Λ d) (h : Budget d w 0.825)
    (hl : t < a+1800 ∨ l ≤ a) (ha : a+900 ≤ t)
    (hd : d a t ≤ 0.005*((t:ℝ)-a)) (hb : t-270 ≤ b) (hb' : b ≤ t+1080) : back d w l b := by
  refine back_of_shortfall p (by omega : a+200 ≤ b) (by omega) ?_
  have hc := h.lower (by omega : a ≤ t)
  have ht : (a:ℝ)+900 ≤ t := by exact_mod_cast ha
  have he := p.tri a t b
  rcases le_total b t with h₁|h₁
  · rw [← seg_join _ (by omega : a ≤ b) h₁] at hc
    rw [p.symm t b] at he
    have hv : (t:ℝ)-270 ≤ b := by exact_mod_cast hb
    linarith only [ht,hv,hd,hc,he,h.dist p h₁,h.upper h₁]
  rw [← seg_join _ (by omega : a ≤ t) h₁]
  have hv : (b:ℝ) ≤ t+1080 := by exact_mod_cast hb'
  linarith only [ht,hv,hd,hc,he,h.dist p h₁,h.upper h₁]

theorem Arm.mark (h : Arm Λ d w f l a e) (hi : v < i) (hi' : i ≤ t)
    (hv' : ¬back d w l v) (ht : ¬back d w l t) (ht' : t < v+1350) :
    Clear d Λ i 900 (max (900+900-1) (i-a).toNat) := by
  intro j hj hj'
  by_contra! hr
  have hs : d (i-j) i ≤ 0.005*((i:ℝ)-((i-j:ℤ):ℝ)) := by
    rw [Int.cast_sub,Int.cast_natCast,sub_sub_cancel]
    exact hr.trans (threshold_small h.path.base hj)
  have hn (b : ℤ) : i-270 ≤ b → b ≤ i+1080 → back d w l b :=
    nearby h.path h.rows (by have := h.start; omega) (by omega) hs
  rcases le_total (i-270) v with he|he
  · exact hv' (hn v he (by omega))
  exact ht (hn t (by omega) (by omega))

def windowFee (Λ : ℝ) (d : ℤ → ℤ → ℝ) (R : ℕ) (i : ℤ) :=
  localMean d (i+1) R R + err Λ R

theorem fee_nn (p : Path Λ d) (R : ℕ) (i : ℤ) :
    0 ≤ windowFee Λ d R i := by
  have ht := p.pos
  exact add_nonneg (p.localMean_nonneg _ _ _) (by unfold err; positivity)

theorem fee_at (p : Path Λ d) {R : ℕ} (hr : 0 < R) (hi : a+R ≤ i)
    (h : Clear d Λ i R (max (R+R-1) (i-a).toNat)) :
    incoming d a i ≤ windowFee Λ d R (i-1) := by
  have hh := p.average hr hr (by omega : R ≤ (i-a).toNat) h
  rw [recent,show i-↑(i-a).toNat = a by omega] at hh
  rwa [windowFee,sub_add_cancel]

theorem Arm.unmarked (h : Arm Λ d w f l a e) (hv : a+900 ≤ v) (ht : v ≤ t)
    (hv' : ¬back d w l v) (ht' : ¬back d w l t) (hs : t < v+1350) :
    excess d a t - excess d a v ≤ seg (windowFee Λ d 900) v t := by
  have ha : a ≤ v := by omega
  rw [← h.path.increments (ha.trans ht),← seg_join _ ha ht,← h.path.increments ha,
    add_sub_cancel_left]
  refine seg_le fun i hi hi' => ?_
  have hu := h.mark (by omega : v < i+1) (by omega) hv' ht' hs
  simpa only [add_sub_cancel_right] using fee_at h.path (by decide : 0 < 900)
    (by omega : a+900 ≤ i+1) hu

theorem Arm.consecutive (h : Arm Λ d w f l a e) (hv : a+900 ≤ v) (ht : v < t) (he : t ≤ e)
    (hv' : ¬back d w l v) (ht' : ¬back d w l t)
    (hb : ∀ i, v < i → i < t → back d w l i) :
    0.70*(excess d a t - excess d a v) ≤ seg f v t + 0.70*seg (windowFee Λ d 900) v t := by
  rcases le_or_gt (v+1350) t with hi|hi
  · exact (h.full (by omega) hi he ht' hb).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (seg_nn (fee_nn h.path 900) v t)))
  exact le_add_of_nonneg_of_le (seg_nn h.nn v t)
    (mul_le_mul_of_nonneg_left (h.unmarked hv ht.le hv' ht' hi) (by norm_num))

end StandardMapModerateThreshold.High

/-!
## Charging an arm up to its last non-failing date
-/

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long

variable {Λ D : ℝ} {d : ℤ → ℤ → ℝ} {w f : ℤ → ℝ} {l a b t i v e : ℤ}

theorem last_before {P : ℤ → Prop} (hex : ∃ i, a ≤ i ∧ i < b ∧ P i) :
    ∃ v, a ≤ v ∧ v < b ∧ P v ∧ ∀ i, v < i → i < b → ¬P i := by
  classical
  let s := (Ico a b).filter P
  have hs : s.Nonempty := by
    obtain ⟨i,h₁,h₂,h₃⟩ := hex
    exact ⟨i,mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁,h₂⟩,h₃⟩⟩
  obtain ⟨hi,hp⟩ := mem_filter.mp (s.max'_mem hs)
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
  refine ⟨_,h₁,h₂,hp,?_⟩
  intro i hvi hib hp'
  exact hvi.not_ge (le_max' s i (mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁.trans hvi.le,hib⟩,hp'⟩))

def part (Λ : ℝ) (d : ℤ → ℤ → ℝ) (a t : ℤ) :=
  seg (windowFee Λ d 900) (a+899) t

theorem part_mono (p : Path Λ d) (a : ℤ) (ht : t ≤ e) :
    part Λ d a t ≤ part Λ d a e := seg_mono (fee_nn p 900) le_rfl ht

theorem part_nn (p : Path Λ d) (a t : ℤ) : 0 ≤ part Λ d a t :=
  seg_nn (fee_nn p 900) _ _

theorem Arm.to_nonbad (h : Arm Λ d w f l a e) (ht : a+900 ≤ t) (he : t ≤ e)
    (hn : ¬back d w l t) :
    0.70*excess d a t ≤ 432 + seg f (a+1) t + 0.70*part Λ d a t := by
  have step (j : ℤ) (hj : a+900 ≤ j) (hj' : j ≤ e)
      (hn' : ¬back d w l j) (hb : ∀ i, a+900 ≤ i → i < j → back d w l i) :=
    (h.prefix hj hj' hn' hb).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.70) (part_nn h.path a j)))
  refine induct_down_to (a+900)
    (fun t => a+900 ≤ t → t ≤ e → ¬back d w l t →
      0.70*excess d a t ≤ 432+seg f (a+1) t+0.70*part Λ d a t) ?_ ?_ ht he hn
  · exact fun j hj hj' hje hh => step j hj' hje hh (fun _ _ _ => by omega)
  intro j _ _ ih hj hje hh
  by_cases hb : ∀ i, a+900 ≤ i → i < j → back d w l i
  · exact step j hj hje hh hb
  push Not at hb
  obtain ⟨v,hv,hvj,hv',hs⟩ := last_before hb
  have hu := ih v hvj hv (hvj.le.trans hje) hv'
  have hc := h.consecutive hv hvj hje hv' hh (fun i hi hi' => not_not.mp (hs i hi hi'))
  unfold part at hu ⊢
  rw [← seg_join f (by omega : a+1 ≤ v) hvj.le,
      ← seg_join _ (by omega : a+899 ≤ v) hvj.le]
  linarith only [hu,hc]

theorem Arm.before (h : Arm Λ d w f l a e) (ht : a ≤ t) (he : t ≤ e)
    (hn : ¬back d w l t ∨ t = a) :
    0.70*excess d a t ≤ 432 + seg f (a+1) t + 0.70*part Λ d a t := by
  rcases hn with hn|rfl
  · rcases le_total (a+900) t with hh|hh
    · exact h.to_nonbad hh he hn
    linarith only [h.short ht hh hn,seg_nn h.nn (a+1) t,part_nn h.path a t]
  rw [excess_empty h.path]
  linarith only [seg_nn h.nn (t+1) t,part_nn h.path t t]

theorem Arm.last (h : Arm Λ d w f l a e) :
    ∃ t, a ≤ t ∧ t ≤ e ∧ (¬back d w l t ∨ t = a) ∧
      ∀ i, t < i → i ≤ e → back d w l i := by
  have hx : ∃ i, a ≤ i ∧ i < e+1 ∧ (¬back d w l i ∨ i = a) :=
    ⟨a,le_rfl,by have := h.stop; omega,Or.inr rfl⟩
  obtain ⟨t,ht,ht',hn,hb⟩ := last_before hx
  exact ⟨t,ht,by omega,hn,fun i hi hi' =>
    not_not.mp fun hn' => hb i hi (by omega) (Or.inl hn')⟩

/-- The half-open terminal interval excludes the common tip of the two arms. -/
theorem Arm.terminal (h : Arm Λ d w f l a e)
    (hm : ∀ t, a ≤ t → t ≤ e → d a t ≤ d a e + D) :
    ∃ s, a < s ∧ s ≤ e ∧ (∀ i, s ≤ i → i < e → back d w l i) ∧
      0.70*excess d a e ≤ 432 + seg f (a+1) s + 0.70*part Λ d a e +
        0.70*((e:ℝ)-s+1+D) := by
  obtain ⟨t,ht,ht',hn,hb⟩ := h.last
  have ha := h.stop
  let s := min (t+1) e
  have hs : s ≤ t+1 := min_le_left _ _
  refine ⟨s,by unfold s; omega,min_le_right _ _,?_,?_⟩
  · intro i hi hi'
    exact hb _ (by unfold s at hi; omega) hi'.le
  have hu : excess d a e - excess d a t ≤ (e:ℝ)-t+D := by
    unfold excess
    rw [← seg_join _ ht ht']
    linarith only [hm t ht ht',h.path.unit.upper ht']
  have hf := seg_mono h.nn (le_refl (a+1)) (by unfold s; omega : t ≤ s)
  have hs' : (s:ℝ) ≤ t+1 := by exact_mod_cast hs
  linarith only [h.before ht ht' hn,hu,hf,hs',part_mono h.path a ht']

end StandardMapModerateThreshold.High
