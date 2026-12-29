module

public import StandardMapModerateThreshold.Long.Allocate

/-!
# Retaining the unused part of a delayed payment

At each date the future deficit lies in [0,C]. Pay the positive part of the
current net demand plus the change in this deficit. This gives the original
interval guarantee, while keeping any excess funding available for other uses.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Long.Delay

open Real

variable {a b t r : ℤ} {u q : ℤ → ℝ} {α C m : ℝ}

def deficits (u q : ℤ → ℝ) (α C : ℝ) (t : ℤ) : Set ℝ :=
  {x | ∃ b, t ≤ b ∧ x = seg u t b - α*((b:ℝ)-t) - seg (payment u q α C) t b}

def buffer (u q : ℤ → ℝ) (α C : ℝ) (t : ℤ) :=
  sSup (deficits u q α C t)

def spend (u q : ℤ → ℝ) (α C : ℝ) (i : ℤ) :=
  max 0 (u i - α + (buffer u q α C (i+1) - buffer u q α C i))

def spare (u q : ℤ → ℝ) (α C : ℝ) (i : ℤ) :=
  payment u q α C i - spend u q α C i

theorem deficit_zero (u q : ℤ → ℝ) (α C : ℝ) (t : ℤ) : 0 ∈ deficits u q α C t :=
  ⟨t,le_rfl,by rw [seg_empty,seg_empty,sub_self,mul_zero,sub_zero,sub_zero]⟩

theorem spend_nn (u q : ℤ → ℝ) (α C : ℝ) (i : ℤ) : 0 ≤ spend u q α C i :=
  le_max_left ..

variable (h : Delay u q α C r)
include h

theorem deficit_le {x : ℝ} (hx : x ∈ deficits u q α C t) : x ≤ C := by
  obtain ⟨b,hb,rfl⟩ := hx
  linarith only [h.local_bound hb]

theorem buffer_ge {x : ℝ} (hx : x ∈ deficits u q α C t) : x ≤ buffer u q α C t :=
  le_csSup ⟨C,fun _ hz => h.deficit_le hz⟩ hx

theorem buffer_nn (t : ℤ) : 0 ≤ buffer u q α C t := h.buffer_ge (deficit_zero ..)

theorem buffer_le (t : ℤ) : buffer u q α C t ≤ C :=
  csSup_le ⟨0,deficit_zero ..⟩ fun _ hx => h.deficit_le hx

theorem spare_nn (i : ℤ) : 0 ≤ spare u q α C i := by
  refine sub_nonneg.mpr (max_le (h.payment_nn i) ?_)
  suffices buffer u q α C (i+1) ≤ payment u q α C i - (u i-α) + buffer u q α C i by
    linarith only [this]
  refine csSup_le ⟨0,deficit_zero ..⟩ ?_
  rintro x ⟨b,hb,rfl⟩
  have hi : i < b := by omega
  have ht := h.buffer_ge (t:=i) (x:=seg u i b - α*((b:ℝ)-i) - seg (payment u q α C) i b)
    ⟨b,hi.le,rfl⟩
  rw [seg_cons u hi,seg_cons _ hi] at ht
  push_cast
  linarith only [ht]

theorem spend_upper (i : ℤ) :
    spend u q α C i ≤ u i + (buffer u q α C (i+1) - buffer u q α C i) := by
  refine max_le ?_ (add_le_add_left (sub_le_self _ h.apos) _)
  suffices buffer u q α C i ≤ u i + buffer u q α C (i+1) by linarith only [this]
  refine csSup_le ⟨0,deficit_zero ..⟩ ?_
  rintro x ⟨b,hb,rfl⟩
  rcases hb.eq_or_lt with rfl|hb
  · rw [seg_empty,seg_empty,sub_self,mul_zero,sub_zero,sub_zero]
    exact add_nonneg (h.upos _) (h.buffer_nn _)
  have ht := h.buffer_ge (t:=i+1) (x:=seg u (i+1) b - α*((b:ℝ)-↑(i+1)) -
    seg (payment u q α C) (i+1) b) ⟨b,by omega,rfl⟩
  rw [seg_cons u hb,seg_cons _ hb]
  push_cast at ht
  linarith only [ht,h.apos,h.payment_nn i]

theorem spend_bound (hab : a ≤ b) :
    seg u a b ≤ α*((b:ℝ)-a)+C + seg (spend u q α C) a b := by
  have ht : seg (fun i => u i - α + (buffer u q α C (i+1) - buffer u q α C i)) a b ≤
      seg (spend u q α C) a b := seg_le fun _ _ _ => le_max_right ..
  rw [seg_add,seg_sub,seg_const _ hab,seg_diff _ hab] at ht
  linarith only [ht,h.buffer_le a,h.buffer_nn b]

theorem spent (hab : a ≤ b) : seg (spend u q α C) a b ≤ seg u a b + C := by
  have ht := seg_le (a:=a) (b:=b) fun i _ _ => h.spend_upper i
  rw [seg_add,seg_diff _ hab] at ht
  linarith only [ht,h.buffer_le b,h.buffer_nn a]

theorem advance (hm : ∀ i, u i ≤ m) (hm' : α ≤ m) (t : ℤ) :
    value u q α C t ≤ cumulative q t + (m-α)*r := by
  have hr : (0:ℝ) ≤ r := by exact_mod_cast h.rpos
  have hh := mul_nonneg (sub_nonneg.mpr hm') hr
  refine max_le (le_add_of_nonneg_right hh) (csSup_le (gains_nonempty ..) ?_)
  rintro x ⟨a,b,hab,hbt,rfl⟩
  rcases le_or_gt (b+r) t with hb|hb
  · exact ((h.balance_le hab).trans (cumulative_mono h.qpos hb)).trans (le_add_of_nonneg_right hh)
  have ht : (b:ℝ) ≤ t := by exact_mod_cast hbt
  have hs : t-r ≤ b := by omega
  have hc : 0 ≤ C := (mul_nonneg h.apos hr).trans h.joinable
  rw [balance]
  rcases le_total a (t-r) with ha|ha
  · have he := h.bound ha
    rw [sub_add_cancel,← cumulative_diff _ (hab.trans hbt)] at he
    rw [← seg_join u ha hs]
    have hu := seg_upper hs (fun i _ _ => hm i)
    push_cast at he hu
    linarith only [he,hu,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hm')]
  have he : (t:ℝ)-r ≤ a := by exact_mod_cast ha
  have hu := seg_upper hab (fun i _ _ => hm i)
  linarith only [hu,cumulative_mono h.qpos (hab.trans hbt),hc,
    mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (by linarith only [he,ht] :
      (b:ℝ) ≤ a + (r:ℝ))) (sub_nonneg.mpr hm')]

omit h in
theorem spare_sum (u q : ℤ → ℝ) (α C : ℝ) (a b : ℤ) :
    seg (spare u q α C) a b = seg (payment u q α C) a b - seg (spend u q α C) a b :=
  seg_sub ..

theorem spare_lower (hm : ∀ i, u i ≤ m) (hm' : α ≤ m) (hab : a ≤ b) :
    seg q a b ≤ seg (spare u q α C) a b + seg u a b + C + (m-α)*r := by
  rw [← cumulative_diff q hab,spare_sum]
  unfold payment
  rw [seg_diff _ hab]
  linarith only [h.advance hm hm' a,h.spent hab,
    show cumulative q b ≤ value u q α C b from le_max_left ..]

end StandardMapModerateThreshold.Long.Delay
