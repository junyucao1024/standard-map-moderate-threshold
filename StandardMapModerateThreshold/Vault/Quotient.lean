module

public import StandardMapModerateThreshold.Vault.Rolle
public import StandardMapModerateThreshold.Swing.Window

/-!
# Approximating the common denominator for the shifted tests
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Vault

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z a b B : ℝ}

open Beam Ripple Swing
open Oscillation (cos_cuts)

variable {u v : Arm k B} {P H : Polynomial ℝ} {c w d : ℝ}

def quoted (u v : Arm k B) := 212 + exponent u v / 0.89

theorem head_poly (u v : Arm k B) (hK : K k ≤ 10000) (hx : Centered x) :
    ∃ H : Polynomial ℝ, H.natDegree ≤ 33 ∧ (∀ z ∈ patch x, H.eval z ≠ 0) ∧
      ∀ z ∈ patch x, |H.eval z - u.head z*v.head z| ≤ 5e-12 := by
  have hd : Expansion.Disk (fun z => u.headZ z * v.headZ z) x 13 16 := by
    refine ⟨by norm_num,by norm_num,fun z _ => (u.head_diff z).mul (v.head_diff z),?_⟩
    intro z hz
    rw [norm_mul]
    exact (mul_le_mul (u.head_cap (Arm.norm_center hx hz))
      (v.head_cap (Arm.norm_center hx hz)) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨H,hH,he⟩ := hd.chebyshev (by norm_num : (0:ℝ)<9) (by norm_num)
    (by norm_num : (1:ℝ)≤2.48) (by norm_num) 34
  have hh (z : ℝ) (hz : z ∈ patch x) :
      |H.eval z - u.head z*v.head z| ≤ 5e-12 := by
    have hi := he z hz
    simp only [Arm.head_real,← Complex.ofReal_mul,Complex.ofReal_re] at hi
    exact hi.trans (by norm_num)
  refine ⟨H,hH,?_,hh⟩
  intro z hz h
  have ht := hh z hz
  have hl (u : Arm k B) : 0.012 ≤ |u.head z| := by
    linarith only [(u.head_bounds (hx.bound hz)).1,u.small_lower hK]
  rw [h,zero_sub,abs_neg,abs_mul] at ht
  linarith only [ht,mul_le_mul (hl u) (hl v) (by norm_num) (abs_nonneg _)]

theorem common (u v : Arm k B) (hK : K k ≤ 10000) (hx : Centered x) (w : ℝ) :
    ∃ P H : Polynomial ℝ, (P.natDegree:ℝ) ≤ quoted u v ∧ H.natDegree ≤ 33 ∧
      (∀ z ∈ patch x, H.eval z ≠ 0) ∧
      ∀ c : ℝ, |c| ≤ 64 → TrialSign u v w x c (level P H (c/K k^3)) := by
  obtain ⟨H,hH,hh,h⟩ := head_poly u v hK hx
  let θ := (exponent u v + 98)/0.89
  have he : 0 ≤ exponent u v := add_nonneg u.power_pos.le v.power_pos.le
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hn : exponent u v + 98 ≤ 0.89*(⌈θ⌉₊:ℝ) := by
    rw [mul_comm,← div_le_iff₀ (by norm_num)]
    exact Nat.le_ceil _
  obtain ⟨P,hp,hP⟩ := tight_detector u v hK hx w (d:=0) (by norm_num) hn
  refine ⟨P,H,?_,hH,hh,?_⟩
  · have h₁ : (P.natDegree:ℝ) ≤ 100 + (⌈θ⌉₊:ℝ) := by exact_mod_cast hp
    have hu := Nat.ceil_lt_add_one hθ
    unfold quoted; unfold θ at hu h₁; norm_num at hu h₁ ⊢
    linarith only [h₁,hu]
  intro c hc z hz hu hv hs
  rw [level,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    show P.eval z + c/K k^3*H.eval z - signal u v w c z =
      (P.eval z-signal u v w 0 z)+ c/K k^3*(H.eval z-u.head z*v.head z) by
        rw [signal,signal,free,free,zero_div,zero_mul,mul_sub]; ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (hP _ hz hu hv hs) (le_refl _)).trans
  rw [abs_mul,abs_div,abs_pow,abs_of_pos u.kp]
  have he := mul_le_mul (div_le_div₀ (by norm_num) hc (by norm_num)
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1550) u.hi 3)) (h _ hz)
    (abs_nonneg _) (by norm_num)
  linarith only [he]

def cap (u v : Arm k B) (x : ℝ) := quoted u v + 36 +
    2*(u.phase (x+9)-u.phase (x-9) + (v.phase (x+9)-v.phase (x-9)))

def signTest (u v : Arm k B) (z : ℝ) := u.wave z*v.wave z

theorem points_bound (hx : Centered x)
    (hP : (P.natDegree:ℝ) ≤ quoted u v) (hH : H.natDegree ≤ 33)
    (hn : ∀ z ∈ patch x, H.eval z ≠ 0) (c : ℝ) :
    ((points P H (x-9) (x+9) c (signTest u v)).card:ℝ) ≤ cap u v x := by
  have hh : Span x (x-9) (x+9) :=
    ⟨hx,by linarith only,(patch_endpoints x).1,(patch_endpoints x).2⟩
  obtain ⟨A,hA,ha⟩ := cos_cuts (hh.curve u)
  obtain ⟨B,hB,hb⟩ := cos_cuts (hh.curve v)
  have hg : Continuous (signTest u v) := (wave_cont _).mul (wave_cont _)
  rw [patch_eq] at hn
  have hr (z : ℝ) (hz : z ∈ Ioo (x-9) (x+9)) (he : signTest u v z = 0) :
      z ∈ A ∪ B := Finset.mem_union.mpr
    ((mul_eq_zero.mp he).imp (ha z hz) (hb z hz))
  have ht := (points_size P c hn hg hr).trans
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hH _)
      (Finset.card_union_le A B)) _)
  have hi := Nat.cast_le (α:=ℝ) |>.mpr ht
  push_cast at hi
  unfold cap; linarith only [hi,hP,hA,hB]

theorem index_step (U V : Finset ℝ) (hab : a ≤ b)
    (h : ∀ z ∈ Icc a b, z ∈ U → z ∈ V) :
    index U b-index U a ≤ index V b-index V a := by
  let part (P : Finset ℝ) := (P.filter (· ≤ b)) \ (P.filter (· ≤ a))
  have he (P : Finset ℝ) : index P b-index P a = ((part P).card:ℝ) := by
    have hh : P.filter (· ≤ a) ⊆ P.filter (· ≤ b) :=
      Finset.monotone_filter_right P (fun _ _ hl => hl.trans hab)
    unfold part; rw [Finset.card_sdiff_of_subset hh,Nat.cast_sub (Finset.card_le_card hh)]
    rfl
  rw [he,he]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  simp only [part,Finset.mem_sdiff,Finset.mem_filter] at hz ⊢
  have hn : ¬ z ≤ a := fun hh => hz.2 ⟨hz.1.1,hh⟩
  exact ⟨⟨h z ⟨(lt_of_not_ge hn).le,hz.1.2⟩ hz.1.1,hz.1.2⟩,fun he => hn he.2⟩

end StandardMapModerateThreshold.Vault
