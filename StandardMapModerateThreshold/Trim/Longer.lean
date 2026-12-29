module

public import StandardMapModerateThreshold.Trim.Cost

/-!
# A bounded endpoint surcharge beyond the short horizon
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Trim

open Real MeasureTheory Set Filter Det
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k δ : ℝ} {i j n : ℕ} {Z : Torus} {c : ℤ}

open Long Bridge
open Bond (bit)

def surcharge (n j : ℕ) : ℝ :=
  (if j = 1 then 2.095 else 0) + (if j = n-2 then 2.095 else 0)

theorem surcharge_nn (n j : ℕ) : 0 ≤ surcharge n j := by
  unfold surcharge
  split_ifs <;> norm_num

theorem surcharge_sum (n : ℕ) : ∑ j ∈ Finset.range n, surcharge n j ≤ 4.19 := by
  unfold surcharge
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq']
  split_ifs <;> norm_num

theorem longer (hk : 1550 ≤ K k) (Z : Torus) (hn : 0 < n) (hn' : n ≤ 580000) :
    Short.orbitSum k n (ell k) Z - Short.orbitSum k n (physical k) Z -
      Short.penalty k n (chi k) Z ≤ Short.detLog k (productDistance k Z 0 n) + 4.19 := by
  have hm := zero_lt_one.trans (base_one hk)
  let g := fun j => target k Z n j - surcharge n j
  have hg : Bond.Rows 1.4 (torusSegmentCoefficient k Z 0) g n (log (M k)) := by
    intro j hj hx
    have hs : g j ≤ target k Z n j := sub_le_self _ (surcharge_nn ..)
    obtain ⟨h₁,h₂⟩ := target_rows hk Z n j hj (hx.trans_le hs)
    exact ⟨h₁,hs.trans h₂⟩
  have h := Bond.signed_lower deletion hn (Sharp.log_lower hk).le hg
    (show 0 < strength k from exp_pos _) (by rw [strength,log_exp,mul_div_cancel_right₀ _ (log_pos (base_one hk)).ne'])
    (by
      intro i δ c hp hd
      refine sub_le_iff_le_add.mpr (pivot_price hk hp hn' hd (surcharge_nn ..) ?_)
      intro ht
      by_cases hi : i.val = 1
      · right; unfold surcharge; split_ifs <;> norm_num
      by_cases hi' : i.val = n-2
      · right; unfold surcharge; split_ifs; norm_num
      exact .inl (interior_wide hk hp hn' ht hi hi'))
  rw [← zero_add (n:ℤ),detLog_eq (kick_pos hk).le Z 0 hn]
  simp only [Short.orbitSum,Short.penalty,physical,toll_shift,Finset.sum_add_distrib]
  simp only [g,target,Finset.sum_sub_distrib,Bond.charges,bit] at h
  linarith only [h,surcharge_sum n]

theorem longer_clear {U₀ : Torus} {a₀ b₀ : ℤ} (hk : 1550 ≤ K k) (hab : a₀ < b₀)
    (hn : b₀ ≤ a₀+580000) (hp : seg (peaks k U₀) a₀ b₀ < 1) :
    seg (plain k U₀) a₀ b₀ - seg (debit k U₀) a₀ b₀ ≤
      Short.detLog k (productDistance k U₀ a₀ b₀) + ((b₀:ℝ)-a₀)*0.005 + 4.19 := by
  obtain ⟨n,hn',hn'',rfl⟩ : ∃ n : ℕ, 0 < n ∧ n ≤ 580000 ∧ b₀ = a₀+n :=
    ⟨(b₀-a₀).toNat,by omega,by omega,by omega⟩
  have h := longer hk (torusIter k a₀ U₀) hn' hn''
  rw [penalty_zero hp,sub_zero,productDistance_shift,zero_add,add_comm (n:ℤ)] at h
  have hd : seg (observe k (physical k) U₀) a₀ (a₀+n) ≤
      seg (fun i => debit k U₀ i + 0.005) a₀ (a₀+n) := seg_le fun _ _ _ => physical_effective _ _
  rw [seg_observe,seg_add,seg_const _ hab.le] at hd
  rw [plain,seg_observe]
  linarith only [hd,h]

end StandardMapModerateThreshold.Trim
