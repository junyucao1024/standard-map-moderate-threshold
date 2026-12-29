module

public import StandardMapModerateThreshold.Balance.Purse
public import StandardMapModerateThreshold.Long.Allocate

/-!
# Greedy coverage of the dates that fail qualification
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Balance

open Real MeasureTheory Set Filter Long OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x : ℝ} {d : ℤ → ℤ → ℝ} {w p q g f u : ℤ → ℝ}
variable {i j : ℕ} {a b t r : ℤ}

open scoped Classical

def Pass (d : ℤ → ℤ → ℝ) (w p : ℤ → ℝ) (a : ℤ) (hard : Bool := true) :=
  ∀ i : ℕ, 1 ≤ i → i ≤ 304 → seg p a (a+i) < 1 → prefixRate hard i*seg w a (a+i) ≤ d a (a+i)

def Ready (d : ℤ → ℤ → ℝ) (w p : ℤ → ℝ) (a : ℤ) (hard : Bool := true) :=
  seg p a (a+36) < 1 ∧ Pass d w p a hard

def miss (d : ℤ → ℤ → ℝ) (w p : ℤ → ℝ) (a : ℤ) :=
  if Pass d w p a then (0:ℝ) else 1

theorem miss_nn (d : ℤ → ℤ → ℝ) (w p : ℤ → ℝ) (a : ℤ) : 0 ≤ miss d w p a := by
  unfold miss; split <;> norm_num

theorem miss_le (d : ℤ → ℤ → ℝ) (w p : ℤ → ℝ) (a : ℤ) : miss d w p a ≤ 1 := by
  unfold miss; split <;> norm_num

theorem Ready.mature {hard : Bool} (h : Ready d w p a hard) (hp : ∀ i, 0 ≤ p i) (ht : seg p a (a+304) < 1) :
    Mature d w a hard :=
  fun i hi hi' => h.2 i hi hi' ((seg_mono hp le_rfl (by omega)).trans_lt ht)

/-- An extension past the last start is paid in full. This avoids adding the drift
for all possible lengths at every boundary. -/
theorem stretch (hn : ∀ i, 0 ≤ f i) (hu : ∀ i, u i ≤ g i)
    (hab : a ≤ b)
    (hh : ∀ t, a ≤ t → t < b → 0 < u t →
      ∃ j, t < j ∧ j ≤ t+304 ∧ seg g t j ≤ seg f t j) :
    ∃ j, b ≤ j ∧ j ≤ b+304 ∧ seg u a b + seg g b j ≤ seg f a j := by
  refine induct_up_to b (fun i => i ≤ b →
    ∃ j, b ≤ j ∧ j ≤ b+304 ∧ seg u i b + seg g b j ≤ seg f i j) ?_ ?_ hab
  · intro i hi _
    exact ⟨b,le_rfl,by omega,by rw [seg_zero _ hi,seg_empty,seg_zero _ hi,add_zero]⟩
  intro t hat htb ih _
  rcases le_or_gt (u t) 0 with ht|ht
  · obtain ⟨j,hj,hj',he⟩ := ih (t+1) (by omega) (by omega)
    refine ⟨j,hj,hj',?_⟩
    rw [seg_cons _ htb,seg_cons f (show t < j by omega)]
    linarith only [ht,hn t,he]
  obtain ⟨r,hr,hr',hh⟩ := hh t hat htb ht
  have hm (x : ℤ) : seg u t x ≤ seg g t x := seg_le fun i _ _ => hu i
  rcases le_total r b with hb|hb
  · obtain ⟨j,hj,hj',he⟩ := ih r hr hb
    refine ⟨j,hj,hj',?_⟩
    rw [← seg_join _ hr.le hb,← seg_join f hr.le (hb.trans hj)]
    linarith only [he,hm r,hh]
  refine ⟨r,hb,by omega,?_⟩
  rw [← seg_join g htb.le hb] at hh
  exact (add_le_add_left (hm b) _).trans hh

theorem Purse.missing (h : Purse d w p q f) (hm : 0 < miss d w p a) :
    ∃ j : ℤ, a < j ∧ j ≤ a+304 ∧ 0.2218 * seg w a j ≤ seg f a j := by
  have hv : ¬ Pass d w p a := by
    intro ht
    rwa [miss,ite_eq_left ht,lt_self_iff_false] at hm
  unfold Pass at hv
  push Not at hv
  obtain ⟨i,hi,hi',hp,hd⟩ := hv
  refine ⟨a+i,by omega,by omega,?_⟩
  simp only [prefixRate,ite_true] at hd
  simpa only [sub_zero,ite_self,missingRate,ite_true] using h.failed (by omega) (by omega) hp hd

theorem Purse.failed_count (h : Purse d w p q f) (hab : a ≤ b) :
    seg (miss d w p) a b ≤ 0.1927*((b:ℝ)-a)+210+6*seg q a (b+304) := by
  have ht (i : ℤ) : 0.16767 * miss d w p i ≤ 0.16767 := by
    linarith only [miss_le d w p i]
  obtain ⟨j,hj,hj',he⟩ := stretch (g := fun _ => 0.16767) h.fn ht hab (by
    intro i _ _ h₁
    obtain ⟨j,hj,hj',hh⟩ := h.missing (show 0 < miss d w p i by linarith only [h₁])
    refine ⟨j,hj,hj',?_⟩
    rw [seg_const _ hj.le]
    have hi : (i:ℝ) ≤ j := by exact_mod_cast hj.le
    linarith only [hi,hh,h.rows.lower hj.le])
  rw [seg_mul,seg_const _ hj] at he
  have hh := h.upper (hab.trans hj)
  simp only [ite_true] at hh
  have h₁ : (a:ℝ) ≤ b := by exact_mod_cast hab
  have h₂ : (b:ℝ) ≤ j := by exact_mod_cast hj
  linarith only [h₁,h₂,he,hh,seg_nn h.qn a j,seg_mono h.qn (le_refl a) hj']

def day (d : ℤ → ℤ → ℝ) (w p q : ℤ → ℝ) :=
  Delay.payment (miss d w p) (fun i => 6*q i) 0.1927 210

theorem Purse.delay (h : Purse d w p q f) :
    Delay (miss d w p) (fun i => 6*q i) 0.1927 210 304 := by
  refine ⟨miss_nn _ _ _,fun i => mul_nonneg (by norm_num) (h.qn i),by norm_num,by norm_num,
    by norm_num,?_⟩
  intro a b hab
  rw [seg_mul]
  exact h.failed_count hab

end StandardMapModerateThreshold.Balance
