module

public import StandardMapModerateThreshold.High.Flat
public import StandardMapModerateThreshold.Long.Excursion

/-!
# Charging a tall excursion to a single observed score
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long
open MeasureTheory
local notation "μ₀" => OAI.StandardMapEntropy.area
variable {k : ℝ} {z : Torus} {a b i e : ℤ} {p q N : ℕ} {u : Field}

def observedScore {k : ℝ} (hk : 0 ≤ k) (N : ℕ) :=
  observe k (scores k (price k) (continuous_price hk) (windows 3 N)).best

theorem score_nn (hk : 0 ≤ k) (N : ℕ) (z : Torus) (i : ℤ) :
    0 ≤ observedScore hk N z i := Scores.nonneg _ _

theorem score_mean (hk : 0 ≤ k) (N : ℕ) :
    Mean (observedScore hk N) (C hk N / 10^8) := by
  rw [C,charge,mul_div_cancel_left₀ _ (by norm_num : (10:ℝ)^8 ≠ 0)]
  exact observed k (Scores.integrable _)

theorem visit_peak (h : Visit k z a b e i p q u) (hk : 0 ≤ k) :
    1 ≤ seg (peaks k z) a b := by
  have h₁ := h.left
  have h₂ := h.right
  have h₃ := h.lo
  have h₄ := h.hi
  apply le_trans _ (seg_point (peaks_nn k z) (by omega : a ≤ i) (by omega : i < b))
  rw [peaks,observe,Set.indicator_of_mem (h.at_peak hk),Pi.one_apply]

theorem visit_price (h : Visit k z a b e i p q u) (hk : 10000 ≤ K k) :
    price k p q (torusIter k i z) ≤
      (0.46*seg (rowWeight 5 k z) a b + 0.363*seg (steps (productDistance k z)) a b +
        0.017*((b:ℝ)-a))/2 := by
  have hl := h.left
  have hr := h.right
  have he : (p:ℝ) + q - 1 = (b:ℝ)-a := by
    exact_mod_cast (show (p:ℤ)+q-1 = b-a by omega)
  have hw := high_rows hk z
  have hs := h.rows (rowWeight 5 k) (weight_shift _ _ _ _)
    (fun j => (by norm_num : (0:ℝ) ≤ 0.825).trans (hw.floor j))
  have ht : rowSum (rowNorm k) p q (torusIter k i z) ≤ seg (steps (productDistance k z)) a b :=
    h.rows (rowNorm k) (steps_shift k z i)
      (fun j => (rowNorm_bounds (kick_pos (k := k) (by linarith only [hk])).le z j).1)
  rw [price,he]
  gcongr

theorem visit_bound (h : Visit k z a b e i p q u) (hk : 10000 ≤ K k)
    (hk' : 0 ≤ k) (hN : b ≤ a+N) :
    2*productDistance k z a e ≤ 2*productDistance k z a b + 0.2 +
      2*seg (observedScore hk' N z) a b + 0.46*seg (rowWeight 5 k z) a b +
        0.363*seg (steps (productDistance k z)) a b + 0.017*((b:ℝ)-a) := by
  have h₁ := h.left
  have h₂ := h.right
  have h₃ := h.lo
  have h₄ := h.hi
  have hc : height k p q u - price k p q (torusIter k i z) ≤ observedScore hk' N z i :=
    h.field.le_score (continuous_price hk') (h.window hN) (by omega) (by omega)
  have hs := hc.trans (seg_point (score_nn hk' N z) (by omega : a ≤ i) (by omega : i < b))
  linarith only [hs,h.gain,visit_price h hk]

def chargeAt (hk : 0 ≤ k) (N : ℕ) (z : Torus) (y₁ y₂ : ℤ → ℝ) (i : ℤ) :=
  0.024*y₁ i + 0.322*y₂ i + 1.4*observedScore hk N z i + 1750*peaks k z i

theorem chargeAt_nn (hk : 0 ≤ k) (N : ℕ) {y₁ y₂ : ℤ → ℝ} (h : Debts k z y₁ y₂) (i : ℤ) :
    0 ≤ chargeAt hk N z y₁ y₂ i := by
  have := h.ypos i
  have := h.zpos i
  have := score_nn hk N z i
  have := peaks_nn k z i
  unfold chargeAt
  positivity

theorem chargeAt_sum (hk : 0 ≤ k) (N : ℕ) (z : Torus) (y₁ y₂ : ℤ → ℝ) (a b : ℤ) :
    seg (chargeAt hk N z y₁ y₂) a b =
      0.024*seg y₁ a b + 0.322*seg y₂ a b + 1.4*seg (observedScore hk N z) a b +
      1750*seg (peaks k z) a b := by
  unfold chargeAt
  simp only [seg_add,seg_mul]

theorem chargeAt_mean (hk : 0 ≤ k) (N : ℕ) (h : Errors k) :
    Mean (fun z => chargeAt hk N z (h.y z) (h.z z))
      (0.024*h.my + 0.322*h.mz + 1.4*(C hk N/10^8) +
        1750*OAI.StandardMapEntropy.area.real (chi k)) :=
  (((h.ym.mul _).add (h.zm.mul _)).add ((score_mean hk N).mul _)).add ((peaks_mean k).mul _)

private theorem tally {S L A B D T H J l F W C P : ℝ}
    (ha : 0.89*l-36-A ≤ S) (ha' : 0 ≤ A)
    (hb : L ≤ S+0.0282*l+36+B) (hl : 1500 ≤ l)
    (hd : D ≤ 4.3+l/150000) (ht : T ≤ 200+l/30000)
    (hh : 2*H ≤ 2*D+0.2+2*C+0.46*L+0.363*S+0.017*l)
    (hj : J ≤ H+D) (hp : 1 ≤ P)
    (h : 0.70*(S-H-J) ≤ F+0.70*W+1314+1.40*D+2*T) :
    0.10*(S+D) ≤ F+0.70*W+(0.024*A+0.322*B+1.4*C+1750*P) := by
  linarith only [ha,ha',hb,hl,hd,ht,hh,hj,hp,h]

variable {D : ℝ} {T : ℤ} {y₁ y₂ f : ℤ → ℝ}

theorem Summit.transfer (h : Summit (log (M k)) (productDistance k z) (rowWeight 5 k z) f
    0 N a b D T e) (hk : 10000 ≤ K k) (hk' : 0 ≤ k)
    (hc : Debts k z y₁ y₂) (ht : D+16 < productDistance k z a e) :
    0.10*(seg (steps (productDistance k z)) a b+D) ≤ seg f a b +
      0.70*combined (log (M k)) (productDistance k z) a b e +
      seg (chargeAt hk' N z y₁ y₂) a b := by
  have hl : 1550 ≤ K k := by linarith only [hk]
  have hab := h.first.le.trans h.last.le
  obtain ⟨i,p,q,u,hu⟩ := excursion hl h.first.le h.last.le
    (by linarith only [h.close,ht])
  have h₁ := visit_bound hu hk hk' (by have := h.left; have := h.right; omega : b ≤ a+N)
  have h₂ := h.path.tri e a b
  rw [h.path.symm e a] at h₂
  have h₃ := h.arms
  unfold excess at h₃
  rw [show ∀ s t h j : ℝ, s-h+(t-j) = s+t-h-j by intros; abel,
    seg_join _ h.first.le h.last.le] at h₃
  have hv := hc.regular hk
  rw [chargeAt_sum]
  refine tally (H := productDistance k z a e) (J := productDistance k z e b)
    (hv.lower hab) (seg_nn hc.ypos _ _) (hv.upper hab) h.bounds.1 h.depth h.width
    ?_ ?_ (visit_peak hu hk') h₃
  · linarith only [h₁,h.close]
  exact h₂.trans (add_le_add_right h.close _)

theorem Span.remove (h : Span (log (M k)) (productDistance k z) (rowWeight 5 k z) f
    0 N a b D T) (hk : 10000 ≤ K k) (hk' : 0 ≤ k) (hc : Debts k z y₁ y₂) :
    ∃ e, a ≤ e ∧ e ≤ b ∧
      0.10*(seg (steps (productDistance k z)) a b+D) ≤ seg f a b +
        0.70*combined (log (M k)) (productDistance k z) a b e +
        seg (chargeAt hk' N z y₁ y₂) a b := by
  rcases h.cases with h₀|⟨e,he,ht⟩
  · exact ⟨a,le_rfl,by have := h.long; omega,h₀.trans ((le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (combined_nn h.path a b a))).trans
        (le_add_of_nonneg_right (seg_nn (chargeAt_nn hk' N hc) _ _)))⟩
  exact ⟨e,he.first.le,he.last.le,he.transfer hk hk' hc ht⟩

end StandardMapModerateThreshold.High
