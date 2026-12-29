module

public import StandardMapModerateThreshold.Later.Events

/-!
# A single scan bound for all dates after the prefix
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Later

open Shadow Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k s : ℝ} {p : Plane} {i j n : ℕ} {hk : 10000 ≤ K k}
variable {F G : Point → ℝ} {C R C' R' : ℝ}

theorem add (h : Zoom.Trace s F C R) (g : Zoom.Trace s G C' R') :
    Zoom.Trace s (fun p => F p + G p) (C+C') (R+R') := by
  refine ⟨h.pay.add g.pay,?_,add_nonneg h.mass g.mass,add_nonneg h.rest g.rest⟩
  intro S hw f hf
  rw [integral_add (graph_int hw hf h.pay) (graph_int hw hf g.pay),add_mul,add_add_add_comm]
  exact add_le_add (h.bound _ hw _ hf) (g.bound _ hw _ hf)

def scan (k : ℝ) (n : ℕ) (p : Point) := ∑ i ∈ Finset.range n, event k i p

theorem scan_trace (hk : 10000 ≤ K k) (n : ℕ) :
    Zoom.Trace 0.017 (scan k n) (n*(1.03*0.0000448)) (n*(1.04*0.0000448)) := by
  induction n with
  | zero => simpa [show scan k 0 = fun _ => 0 by ext; simp [scan]] using Zoom.trace_zero 0.017
  | succ n ih =>
    simp only [show scan k (n+1) = fun p => scan k n p + event k n p by ext; simp [scan,Finset.sum_range_succ],Nat.cast_succ,add_mul,one_mul]
    exact add ih (event_trace hk n)

def tail (k : ℝ) (p : Point) :=
  scan k 1499 p + single k 1499 (below 12.01) p

theorem tail_trace (hk : 10000 ≤ K k) : Zoom.Trace 0.017 (tail k) 0.07 0.071 :=
  (add (scan_trace hk 1499) (single_trace hk 1499 (paid_below 12.01)
    (avg_below hk (by norm_num) (by norm_num)))).mono le_rfl (by norm_num) (by norm_num)

def start (k : ℝ) (p : Point) := ∀ i < 9, cutoff i + 0.01 < depth k p i

structure Clear (k : ℝ) (p : Point) : Prop where
  first : start k p
  all : ∀ i < 1499, ¬ fault (depth k p i) (depth k p (i+1))
  last : 12.01 < depth k p 1499

theorem prefix_pass (hs : start k p) (hn : 8 ≤ n)
    (hf : ∀ i < n, ¬ fault (depth k p i) (depth k p (i+1)))
    (ht : depth k p n ≤ 90.0011) : Pass k p n := by
  refine ⟨hn,fun i hi _ => by linarith only [hs i hi],?_,?_,?_⟩
  · intro i hi
    have hu : 0.5611 < depth k p i := lt_of_not_ge fun he => hf i hi (.inl he)
    linarith only [hu]
  · intro i hi hm
    apply lt_of_not_ge
    intro he
    obtain ⟨hu,hv⟩ := max_le_iff.mp he
    apply hf i (by omega)
    rcases min_le_iff.mp hm with h|h
    · exact .inr (.inl ⟨by linarith only [h],by linarith only [hv]⟩)
    exact .inr (.inr ⟨by linarith only [hu],by linarith only [h]⟩)
  intro i he
  subst n
  apply lt_of_not_ge
  intro hu
  exact hf i (by omega) (.inr (.inl ⟨by linarith only [hu],ht⟩))

theorem Clear.pass (h : Clear k p) : Pass k p 1500 := by
  refine ⟨by decide,fun i hi _ => by linarith only [h.first i hi],?_,?_,?_⟩
  · intro i hi
    rcases (show i ≤ 1499 by omega).eq_or_lt with rfl|he
    · linarith only [h.last]
    have hu : 0.5611 < depth k p i := lt_of_not_ge fun hf => h.all i he (.inl hf)
    linarith only [hu]
  · intro i hi hm
    apply lt_of_not_ge
    intro he
    obtain ⟨hu,hv⟩ := max_le_iff.mp he
    apply h.all i (by omega)
    rcases min_le_iff.mp hm with h|h
    · exact .inr (.inl ⟨by linarith only [h],by linarith only [hv]⟩)
    exact .inr (.inr ⟨by linarith only [hu],by linarith only [h]⟩)
  intro i he
  rw [show i = 1499 by omega]
  linarith only [h.last]

theorem no_fault (hs : start k p) (hi : i < 8) :
    ¬ fault (depth k p i) (depth k p (i+1)) := by
  have ht (j : ℕ) (hj : j < 9) : 12.0011 < depth k p j := by
    refine lt_trans ?_ (hs j hj)
    unfold cutoff
    split_ifs <;> norm_num
  rintro (he|⟨he,_⟩|⟨_,he⟩)
  · linarith only [ht i (by omega),he]
  · exact (ht i (by omega)).not_ge he
  exact (ht (i+1) (by omega)).not_ge he

theorem clear_of_lt (hk : 10000 ≤ K k) (hs : start k p) (ht : tail k p < 1) : Clear k p := by
  have hn := (scan_trace hk 1499).pay.nn p
  have hu := (single_trace hk 1499 (paid_below 12.01) (avg_below hk
    (by norm_num) (by norm_num))).pay.nn p
  unfold tail at ht
  have hf (i : ℕ) (hi : i < 1499) : ¬ fault (depth k p i) (depth k p (i+1)) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro he
      have hl : 8 ≤ i := le_of_not_gt fun hl => no_fault hs hl he
      have hd : depth k p i ≤ 90.0011 := by
        rcases he with h|⟨h,_⟩|⟨h,_⟩ <;> linarith only [h]
      have hp := prefix_pass hs hl (fun j hj => ih j hj (hj.trans hi)) hd
      have hb : event k i p ≤ scan k 1499 p :=
        Finset.single_le_sum (f := fun j => event k j p)
          (fun j _ => (event_trace hk j).pay.nn p) (Finset.mem_range.mpr hi)
      rw [event,indicator_of_mem (show Pass k p i ∧ _ from ⟨hp,he⟩)] at hb
      linarith only [ht,hu,hb]
  refine ⟨hs,hf,lt_of_not_ge fun he => ?_⟩
  have hp := prefix_pass hs (by decide) hf (by linarith only [he])
  rw [single,indicator_of_mem hp,one_of_le he] at ht
  linarith only [hn,ht]

end StandardMapModerateThreshold.Later
