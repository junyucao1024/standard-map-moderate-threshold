module

public import StandardMapModerateThreshold.Long.Wave

/-!
# An excursion produces a normalized test field
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Long

open Real Finset OAI.StandardMapEntropy

def normalized (k : ℝ) (z : Torus) (a : ℤ) (x : ℂ) (i j : ℤ) :=
  field k z a x (j+i) / field k z a x i

variable {k : ℝ} {z : Torus} {a b i e : ℤ} {x : ℂ} {p q : ℕ}

theorem exact_field (hl : i+1 = a+p) (hr : b = i+q)
    (hp : 0 < |field k z a x i|)
    (hm : ∀ j, a-1 ≤ j → j ≤ b → |field k z a x j| ≤ |field k z a x i|) :
    Admissible k (torusIter k i z) (normalized k z a x i) p q 0 := by
  refine ⟨?_,?_,?_⟩
  · rw [normalized,zero_add,div_self (abs_pos.mp hp)]
  · intro j hj hj'
    rw [normalized,abs_div,div_le_one hp]
    exact hm _ (by omega) (by omega)
  intro j _ _
  rw [residual,v_shift,normalized,normalized,normalized,← mul_div_assoc,← sub_div,
    show j-1+i = j+i-1 by omega,field_step,show j+1+i = j+i+1 by omega,sub_self,abs_zero]
  exact le_rfl

theorem ends (hl : i+1 = a+p) (hr : b = i+q) (hx : ‖x‖ = 1)
    (hp : 0 < |field k z a x i|) :
    endSize p q (normalized k z a x i) ≤ edge k z a b / |field k z a x i| := by
  have h₁ := fields_le k z a x a
  rw [wave_self,hx] at h₁
  have h₂ := (fields_le k z a x b).trans (wave_norm hx k z a b)
  have h₃ := h₁.trans (show 1 ≤ edge k z a b from torusTransfer_one_le_norm ..)
  unfold endSize normalized
  rw [show -(p:ℤ)+i = a-1 by omega,show -(p:ℤ)+1+i = a by omega,
    show (q:ℤ)-1+i = b-1 by omega,show (q:ℤ)+i=b by omega]
  simp only [abs_div,max_le_iff,div_le_div_iff_of_pos_right hp]
  exact ⟨(max_le_iff.mp h₃).symm,(max_le_iff.mp h₂).symm⟩

theorem height_gain (hk : 1550 ≤ K k) (hl : i+1 = a+p) (hr : b = i+q) (hx : ‖x‖ = 1)
    (h : edge k z a e ≤ 2*|field k z a x i|)
    (ha : Admissible k (torusIter k i z) (normalized k z a x i) p q 0) :
    productDistance k z a e - productDistance k z a b - 0.1 ≤
      height k p q (normalized k z a x i) := by
  have ht := field_positive h
  have hu := log_le_log ha.endSize_pos (ends hl hr hx ht)
  have hh := (kick_pos hk).le
  have hab : 0 < edge k z a b := torusTransfer_norm_pos ..
  have he : 0 < edge k z a e := torusTransfer_norm_pos ..
  have hv := log_le_log he h
  rw [log_div hab.ne' ht.ne',edge_log hh] at hu
  rw [log_mul (by norm_num) ht.ne',edge_log hh] at hv
  rw [height,le_div_iff₀ (log_growthBase_pos k hh)]
  linarith only [hu,hv,log_M_gt hk,log_two_lt_d9]

/-- The field seen in coordinates centered at a maximal entry. -/
structure Visit (k : ℝ) (z : Torus) (a b e i : ℤ) (p q : ℕ) (u : Field) : Prop where
  left : i+1 = a+p
  right : b = i+q
  lo : 12 ≤ p
  hi : 12 ≤ q
  field : Admissible k (torusIter k i z) u p q 0
  gain : productDistance k z a e - productDistance k z a b - 0.1 ≤ height k p q u

theorem excursion (hk : 1550 ≤ K k) (ha : a ≤ e) (hb : e ≤ b)
    (ht : productDistance k z a b + 16 < productDistance k z a e) :
    ∃ i p q u, Visit k z a b e i p q u := by
  obtain ⟨x,hx,i,hi,hi',he,hm⟩ := wave_peak k z ha hb
  obtain ⟨h₁,h₂⟩ := room hk hi hi' le_rfl ht (near_peak hk hx he)
  let p := (i+1-a).toNat
  let q := (b-i).toNat
  have hl : i+1 = a+p := by unfold p; omega
  have hr : b = i+q := by unfold q; omega
  have hu := exact_field hl hr (field_positive he) hm
  exact ⟨i,p,q,_,hl,hr,by omega,by omega,hu,height_gain hk hl hr hx he hu⟩

variable {u : Field} {N : ℕ}

theorem Visit.at_peak (h : Visit k z a b e i p q u) (hk : 0 ≤ k) :
    torusIter k i z ∈ chi k := by
  refine ⟨u,h.field.restrict h.lo h.hi ?_⟩
  have hm : 0 < M k := lt_of_lt_of_le (by norm_num) (growthBase_ge_four _ hk)
  intro j _ _
  rw [Pi.zero_apply]
  split <;> positivity

theorem Visit.window (h : Visit k z a b e i p q u) (hN : b ≤ a+N) :
    (p,q) ∈ windows 3 N := by
  have := h.left
  have := h.right
  have := h.lo
  have := h.hi
  rw [mem_windows (by decide : 1 ≤ 3)]
  omega

theorem Visit.rows (h : Visit k z a b e i p q u)
    (f : Torus → ℤ → ℝ) (hs : ∀ j, f (torusIter k i z) j = f z (j+i)) (hp : ∀ j, 0 ≤ f z j) :
    rowSum f p q (torusIter k i z) ≤ seg (f z) a b := by
  have hl := h.left
  have hr := h.right
  unfold rowSum
  simp_rw [hs]
  have hh : seg (f z) a b = seg (fun j => f z (j+i)) (a-i) (b-i) := by
    rw [seg_translate,sub_add_cancel,sub_add_cancel]
  rw [hh]
  apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hp _)
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_Ioo.mp (mem_of_mem_erase hj)
  rw [mem_Ico]
  omega

end StandardMapModerateThreshold.Long
