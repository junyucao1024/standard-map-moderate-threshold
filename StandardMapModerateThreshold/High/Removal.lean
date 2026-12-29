module

public import StandardMapModerateThreshold.High.Excursion
public import StandardMapModerateThreshold.Long.Shared

/-!
# Removing long returns and charging the remaining single steps
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long

variable {Λ : ℝ} {d : ℤ → ℤ → ℝ} {a b t e : ℤ}

theorem combined_le (p : Path Λ d) (ha : a ≤ e) (hb : e ≤ b) :
    combined Λ d a b e ≤ seg (sharedFee Λ d 900) a b := by
  have hs (p' : Path Λ d) (i j : ℤ) : part Λ d i j ≤ seg (sharedFee Λ d 900) i j := by
    have ht := cost_shared p' (by decide : 0 < 900) i j
    rw [show i+(↑(900:ℕ):ℤ)-1 = i+899 by omega] at ht
    exact ht
  have ht := cost_shared (d := flipPath d) p.reverse (by decide : 0 < 900) (-b) (-e)
  rw [sharedFee_rev p,seg_rev,neg_neg,neg_neg,show -b+(↑(900:ℕ):ℤ)-1 = -b+899 by omega] at ht
  rw [combined,← seg_join _ ha hb]
  exact add_le_add (hs p _ _) ht

def baseFee (Λ : ℝ) (d : ℤ → ℤ → ℝ) (i : ℤ) :=
  0.70*sharedFee Λ d 900 i + 0.10*windowFee Λ d 1500 i

theorem sharedFee_nn (p : Path Λ d) (R : ℕ) (i : ℤ) : 0 ≤ sharedFee Λ d R i :=
  add_nonneg (shared_nn p R i) (error_nn p.pos R)

theorem baseFee_nn (p : Path Λ d) (i : ℤ) : 0 ≤ baseFee Λ d i :=
  add_nonneg (mul_nonneg (by norm_num) (sharedFee_nn p _ _))
    (mul_nonneg (by norm_num) (fee_nn p _ _))

theorem baseFee_long (p : Path Λ d) (ha : a ≤ e) (hb : e ≤ b) :
    0.70*combined Λ d a b e ≤ seg (baseFee Λ d) a b := by
  unfold baseFee
  rw [seg_add,seg_mul]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (combined_le p ha hb) (by norm_num))
    (seg_nn (fun _ => mul_nonneg (by norm_num) (fee_nn p _ _)) _ _)

theorem single (p : Path Λ d) (ht : 3000 ≤ t) (hd : Clear d Λ t 1500 t.toNat) :
    0.10*(excess d 0 t - excess d 0 (t-1)) ≤ baseFee Λ d (t-1) := by
  have he := p.excess_step (by omega : 0 ≤ t-1)
  rw [sub_add_cancel] at he
  have hs := fee_at p (by decide : 0 < 1500) (by omega : 0+↑(1500:ℕ) ≤ t)
    (by rw [show max (1500+1500-1) (t-0).toNat = t.toNat by omega]; exact hd)
  rw [he,add_sub_cancel_left]
  exact le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (sharedFee_nn p _ _))
    (mul_le_mul_of_nonneg_left hs (by norm_num))

variable {k : ℝ} {N : ℕ} {z : Torus} {y₁ y₂ : ℤ → ℝ}

def rowTotal (hk : 0 ≤ k) (N : ℕ) (z : Torus) (y₁ y₂ : ℤ → ℝ) (i : ℤ) :=
  baseFee (log (M k)) (productDistance k z) i + chargeAt hk N z y₁ y₂ i

theorem Debts.remove_step (h : Debts k z y₁ y₂) (hk : 10000 ≤ K k) (hk' : 0 ≤ k)
    (ht : 3000 ≤ t) (ht' : t ≤ N) :
    ∃ a, 0 ≤ a ∧ a < t ∧
      0.10*(excess (productDistance k z) 0 t - excess (productDistance k z) 0 a) ≤
        seg (levy k z N y₂) a t + seg (rowTotal hk' N z y₁ y₂) a t := by
  have hp := (h.regular hk).path
  have hs := h.strings hk N
  by_cases hd : Clear (productDistance k z) (log (M k)) t 1500 t.toNat
  · refine ⟨t-1,by omega,by omega,?_⟩
    have hf : seg (rowTotal hk' N z y₁ y₂) (t-1) t = rowTotal hk' N z y₁ y₂ (t-1) := by
      simpa only [sub_add_cancel] using seg_one (rowTotal hk' N z y₁ y₂) (t-1)
    rw [hf]
    exact le_add_of_nonneg_of_le (seg_nn hs.nn _ _)
      (le_add_of_le_of_nonneg (single hp ht hd) (chargeAt_nn hk' N h _))
  unfold Clear at hd
  push Not at hd
  obtain ⟨j,hj,hj',hret⟩ := hd
  let a : ℤ := t-j
  have ha : 0 ≤ a := by unfold a; omega
  have hl : a+1500 ≤ t := by unfold a; omega
  refine ⟨a,ha,by omega,?_⟩
  have hh := span_of_return hp (high_log hk) (high_rows hk z) hs ha ht' hl
    (by rw [show (t-a).toNat = j by unfold a; omega]; exact hret)
  obtain ⟨e,he,he',hc⟩ := hh.remove hk hk' h
  have hv := (hp.decrease ha (show a ≤ t by omega)).trans (add_le_add_right hh.close _)
  unfold rowTotal
  rw [seg_add]
  linarith only [hv,hc,baseFee_long hp he he']

theorem Debts.remove_prefix (h : Debts k z y₁ y₂) (hk : 10000 ≤ K k) (hk' : 0 ≤ k) (N : ℕ) :
    0.10*excess (productDistance k z) 0 N ≤
      0.10*excess (productDistance k z) 0 3000 +
      seg (levy k z N y₂) 0 N + seg (rowTotal hk' N z y₁ y₂) 0 N := by
  let d := productDistance k z
  let F := levy k z N y₂
  let G := rowTotal hk' N z y₁ y₂
  have hp := (h.regular hk).path
  have hf : ∀ i, 0 ≤ F i := (h.strings hk N).nn
  have hg : ∀ i, 0 ≤ G i := fun i => add_nonneg (baseFee_nn hp i) (chargeAt_nn hk' N h i)
  refine induct_down_to 2999
    (fun t => 0 ≤ t → 0.10*excess d 0 t ≤ 0.10*excess d 0 3000 + seg F 0 t + seg G 0 t)
    ?_ ?_ (by omega)
  · intro t ht ht'
    have hh : excess d 0 t ≤ excess d 0 3000 := hp.loss.sub le_rfl ht' (by omega)
    linarith only [hh,seg_nn hf 0 t,seg_nn hg 0 t]
  intro t ht ht' ih _
  obtain ⟨a,ha,hat,hc⟩ := h.remove_step hk hk' (by omega : 3000 ≤ t) ht'
  change 0.10*(excess d 0 t - excess d 0 a) ≤ seg F a t + seg G a t at hc
  rw [← seg_join F ha hat.le,← seg_join G ha hat.le]
  linarith only [ih a hat ha,hc]

end StandardMapModerateThreshold.High
