module

public import StandardMapModerateThreshold.High.Physical
public import StandardMapModerateThreshold.Long.DetError
public import StandardMapModerateThreshold.Long.Allocate

/-!
# Charging unsuccessful short prefix tests in both directions
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long
open scoped Classical

def denied (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (a : ℤ) :=
  if good d w a then (0:ℝ) else 1

structure Prefix (d : ℤ → ℤ → ℝ) (w q f : ℤ → ℝ) : Prop where
  qpos : ∀ i, 0 ≤ q i
  fpos : ∀ i, 0 ≤ f i
  ticket : ∀ {a b : ℤ}, a < b → b ≤ a+200 →
    d a b < 0.77*seg w a b → (b:ℝ)-a ≤ seg f a b
  total : ∀ {a b : ℤ}, a ≤ b → seg f a b ≤ 0.15*((b:ℝ)-a-200)+225+seg q a b

variable {d : ℤ → ℤ → ℝ} {w q f : ℤ → ℝ} {Λ : ℝ} {k : ℝ}
variable {u : Torus} {y z : ℤ → ℝ} {a b : ℤ}

theorem Prefix.reverse (h : Prefix d w q f) (hp : Path Λ d) :
    Prefix (flipPath d) (backwards w) (backwards q) (backwards f) := by
  refine ⟨fun _ => h.qpos _,fun _ => h.fpos _,?_,?_⟩
  · intro a b hab hb ht
    rw [seg_rev,flipPath,hp.symm] at ht
    rw [seg_rev,← reverse_length a b]
    exact h.ticket (by omega) (by omega) ht
  intro a b hab
  rw [seg_rev,seg_rev,← reverse_length a b]
  exact h.total (neg_le_neg hab)

theorem denied_nn (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (i : ℤ) : 0 ≤ denied d w i := by
  unfold denied; split <;> norm_num

theorem denied_le (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (i : ℤ) : denied d w i ≤ 1 := by
  unfold denied; split <;> norm_num

theorem Prefix.count (h : Prefix d w q f) (hab : a ≤ b) :
    seg (denied d w) a b ≤ seg f a (b+200) := by
  refine (Account.seg h.fpos).count (by omega) (by omega) zero_le_one (denied_le _ _) ?_
  intro i _ _ hh
  have hn : ¬good d w i := fun hi => by simp [denied,hi] at hh
  unfold good at hn
  push Not at hn
  obtain ⟨j,hj,hj',hd⟩ := hn
  refine ⟨i+j,by omega,by omega,?_⟩
  rw [one_mul]
  exact h.ticket (by omega) (by omega) hd

theorem Prefix.delay (h : Prefix d w q f) : Delay (denied d w) q 0.15 225 200 := by
  refine ⟨denied_nn _ _,h.qpos,by norm_num,by norm_num,by norm_num,?_⟩
  intro a b hab
  refine (h.count hab).trans ((h.total (by omega : a ≤ b+200)).trans ?_)
  push_cast
  linarith only

def quote (k : ℝ) (u : Torus) (z : ℤ → ℝ) (i : ℤ) :=
  (1/0.189)*(z i+cost k u i) + 200*peaks k u i

theorem quote_nn (hk : 1550 ≤ K k) (u : Torus) (hz : ∀ i, 0 ≤ z i) (i : ℤ) :
    0 ≤ quote k u z i :=
  add_nonneg (mul_nonneg (by norm_num) (add_nonneg (hz _) (cost_nn hk u _)))
    (mul_nonneg (by norm_num) (peaks_nn _ _ _))

theorem quote_sum (k : ℝ) (u : Torus) (z : ℤ → ℝ) (a b : ℤ) :
    seg (quote k u z) a b =
      (1/0.189)*(seg z a b+seg (cost k u) a b) + 200*seg (peaks k u) a b := by
  unfold quote
  rw [seg_add,seg_mul,seg_add,seg_mul]

theorem ticket (hk : 10000 ≤ K k) (hab : a < b) (hb : b ≤ a+200)
    (hd : productDistance k u a b < 0.77*seg (rowWeight 5 k u) a b) :
    (b:ℝ)-a ≤ seg (quote k u (clip k u)) a b := by
  have hl : 1550 ≤ K k := by linarith only [hk]
  rw [quote_sum]
  rcases le_or_gt 1 (seg (peaks k u) a b) with hp|hp
  · have h₁ : (b:ℝ) ≤ a+200 := by exact_mod_cast hb
    linarith only [hp,h₁,seg_nn (clip_nn k u) a b,seg_nn (cost_nn hl u) a b]
  have hg : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
  have hw := (high_rows hk u).lower hab.le
  have ht := det_cut hk (by linarith only [hw,hg] : 0.825 ≤ seg (rowWeight 5 k u) a b)
    (productDistance_nonneg k (kick_pos hl).le u a b) hd.le
  have h₁ := (clear_det hl hab (by omega) hp).trans ht
  unfold plain at h₁
  linarith only [h₁,seg_weight hk u hab.le,hw,hg,seg_nn (peaks_nn k u) a b]

theorem Debts.prefix (h : Debts k u y z) (hk : 10000 ≤ K k) :
    Prefix (productDistance k u) (rowWeight 5 k u) (quote k u z) (quote k u (clip k u)) := by
  have hl : 1550 ≤ K k := by linarith only [hk]
  refine ⟨quote_nn hl u h.zpos,quote_nn hl u (clip_nn _ _),ticket hk,?_⟩
  intro a b hab
  rw [quote_sum,quote_sum]
  have ht : (a:ℝ) ≤ b := by exact_mod_cast hab
  linarith only [h.upper hab,ht]

end StandardMapModerateThreshold.High

/-!
## Row reversal and reversal at dates between rows
-/

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long

def mirror (v : ℤ → ℝ) (a : ℤ) := v (-a)

@[simp] theorem flip_twice (d : ℤ → ℤ → ℝ) : flipPath (flipPath d) = d := by
  ext i j; simp [flipPath]

@[simp] theorem backwards_twice (w : ℤ → ℝ) : backwards (backwards w) = w := by
  ext i; rw [backwards,backwards]; congr 1; omega

theorem seg_mirror (v : ℤ → ℝ) (a b : ℤ) : seg (mirror v) a b = seg v (-b+1) (-a+1) := by
  have he : mirror v = backwards (fun i => v (i+1)) := by
    ext i; rw [backwards,sub_add_cancel]; rfl
  rw [he,seg_rev,seg_translate]

def front (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (r t : ℤ) := bad d w t (r-t).toNat
def back (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (l t : ℤ) :=
  front (flipPath d) (backwards w) (-l) (-t)

variable {Λ : ℝ} {d : ℤ → ℤ → ℝ} {w : ℤ → ℝ} {a b l r : ℤ}
variable {k : ℝ} {u : Torus} {N : ℕ} {t : ℤ}

theorem front_of_shortfall (h : a+200 ≤ b) (hr : b < a+8000 ∨ b ≤ r)
    (hd : d a b ≤ 0.60*seg w a b) : front d w r a := by
  refine ⟨(b-a).toNat,by omega,by omega,?_⟩
  rwa [show a+↑(b-a).toNat = b by omega]

theorem back_of_shortfall (hp : Path Λ d) (h : a+200 ≤ b) (hl : b < a+8000 ∨ l ≤ a)
    (hd : d a b ≤ 0.60*seg w a b) : back d w l b := by
  refine front_of_shortfall (b := -a) (by omega) (by omega) ?_
  rwa [flipPath,seg_rev,neg_neg,neg_neg,hp.symm]

theorem back_flip (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (r t : ℤ) :
    back (flipPath d) (backwards w) (-r) (-t) ↔ front d w r t := by
  simp [back]

theorem qualifies (h : good (productDistance k u) (rowWeight 5 k u) t) :
    u ∈ qualified k t 1 := by
  simp only [qualified,Set.mem_iInter,Set.mem_Icc,Set.mem_ofPred_eq]
  intro i hi
  rw [one_mul,L,min_eq_left (by omega),max_eq_right (by omega)]
  exact h i hi.1 hi.2

theorem qualifies_rev (h : good (revDist k u) (revWeight k u) (-t)) :
    u ∈ qualified k t (-1) := by
  simp only [qualified,Set.mem_iInter,Set.mem_Icc,Set.mem_ofPred_eq]
  intro i hi
  have hh := h i hi.1 hi.2
  rw [revDist,flipPath,revWeight,seg_rev,neg_neg,show -(-t+i) = t + -1*(i:ℤ) by omega] at hh
  rw [L,min_eq_right (by omega),max_eq_left (by omega)]
  exact hh

theorem fails_front (ht : 0 ≤ t) (h : front (productDistance k u) (rowWeight 5 k u) N t) :
    u ∈ fails k N t 1 := by
  obtain ⟨i,hi,hi',hd⟩ := h
  refine Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨⟨hi,?_⟩,?_⟩⟩
  · simp only [Set.mem_Icc,one_mul]; omega
  simp only [Set.mem_ofPred_eq,one_mul,L,min_eq_left (show t ≤ t+i by omega),
    max_eq_right (show t ≤ t+i by omega)]
  exact hd

theorem fails_back (ht : t ≤ N) (h : back (productDistance k u) (rowWeight 5 k u) 0 t) :
    u ∈ fails k N t (-1) := by
  obtain ⟨i,hi,hi',hd⟩ := h
  refine Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨⟨hi,?_⟩,?_⟩⟩
  · simp only [Set.mem_Icc,neg_one_mul]; omega
  rw [flipPath,seg_rev,neg_neg,show -(-t+i) = t + -1*(i:ℤ) by omega] at hd
  simp only [Set.mem_ofPred_eq,L,min_eq_right (show t+ -1*(i:ℤ) ≤ t by omega),
    max_eq_left (show t+ -1*(i:ℤ) ≤ t by omega)]
  exact hd

end StandardMapModerateThreshold.High
