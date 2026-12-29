module

public import StandardMapModerateThreshold.Long.Window

/-!
# Reversible interval estimates for a single orbit
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long

/-- A deterministic collection of bounds used before taking any expectations.
`p` charges peaks and `e` pays for the deletion of rows. -/
structure Regular (Λ : ℝ) (d : ℤ → ℤ → ℝ) (w y z p e : ℤ → ℝ) : Prop where
  path : Path Λ d
  rows : Budget d w 0.825
  ypos : ∀ i, 0 ≤ y i
  zpos : ∀ i, 0 ≤ z i
  ppos : ∀ i, 0 ≤ p i
  epos : ∀ i, 0 ≤ e i
  lower : ∀ {a b : ℤ}, a ≤ b → 0.89*((b:ℝ)-a)-36-seg y a b ≤ seg (steps d) a b
  upper : ∀ {a b : ℤ}, a ≤ b →
    seg w a b ≤ seg (steps d) a b + 0.0282*((b:ℝ)-a)+36+seg z a b
  short : ∀ {a b : ℤ}, a < b → b ≤ a+7999 → seg p a b < 1 →
    seg w a b ≤ d a b + 0.0282*((b:ℝ)-a)+36.1+seg z a b+seg e a b

variable {Λ : ℝ} {d : ℤ → ℤ → ℝ} {w y z p e : ℤ → ℝ} {a b c : ℤ}
variable {l j : ℕ}

theorem reverse_length (a b : ℤ) :
    ((-a:ℤ):ℝ) - ((-b:ℤ):ℝ) = (b:ℝ)-a := by simp [sub_eq_add_neg, add_comm]

theorem Regular.reverse (h : Regular Λ d w y z p e) :
    Regular Λ (flipPath d) (backwards w) (backwards y) (backwards z)
      (backwards p) (backwards e) := by
  refine ⟨h.path.reverse,h.rows.reverse h.path,fun _ => h.ypos _,fun _ => h.zpos _,
    fun _ => h.ppos _,fun _ => h.epos _,?_,?_,?_⟩
  · intro a b hab
    rw [steps_reverse h.path,seg_rev,seg_rev,← reverse_length a b]
    exact h.lower (neg_le_neg hab)
  · intro a b hab
    rw [steps_reverse h.path,seg_rev,seg_rev,seg_rev,← reverse_length a b]
    exact h.upper (neg_le_neg hab)
  intro a b hab hb hp
  rw [seg_rev] at hp
  rw [seg_rev,seg_rev,seg_rev,flipPath,h.path.symm,← reverse_length a b]
  exact h.short (by omega) (by omega) hp

def cut (l : ℕ) := 32 + l/1000

def weak (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (a : ℤ) (l : ℕ) : Prop :=
  d a (a+l) - d a (a+cut l) ≤ 0.61 * seg w (a+cut l) (a+l)

def admits (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (a : ℤ) (j : ℕ) : Prop :=
  ∃ l : ℕ, 200 ≤ l ∧ l ≤ max 7999 j ∧ weak d w a l

theorem cut_small (hl : 200 ≤ l) : (cut l : ℝ) ≤ 0.161*l := by
  have hc : 1000 * cut l ≤ 161*l := by unfold cut; omega
  have hc' : (1000:ℝ)*cut l ≤ 161*l := by exact_mod_cast hc
  linarith only [hc']

theorem cut_large (hl : 8000 ≤ l) : (cut l : ℝ) ≤ 0.005*l := by
  have hc : 1000 * cut l ≤ 5*l := by unfold cut; omega
  have hc' : (1000:ℝ)*cut l ≤ 5*l := by exact_mod_cast hc
  linarith only [hc']

theorem cut_le (hl : 200 ≤ l) : cut l ≤ l := by unfold cut; omega

def surcharge (y z : ℤ → ℝ) (i : ℤ) := y i + 0.61*z i

def overhang (p z e : ℤ → ℝ) (i : ℤ) :=
  8000*p i + (1 / 0.06)*(z i + e i)

theorem Regular.surcharge_nn (h : Regular Λ d w y z p e) (i : ℤ) :
    0 ≤ surcharge y z i := add_nonneg (h.ypos _) (mul_nonneg (by norm_num) (h.zpos _))

theorem Regular.overhang_nn (h : Regular Λ d w y z p e) (i : ℤ) :
    0 ≤ overhang p z e i :=
  add_nonneg (mul_nonneg (by norm_num) (h.ppos _))
    (mul_nonneg (by norm_num) (add_nonneg (h.zpos _) (h.epos _)))

theorem Regular.large (h : Regular Λ d w y z p e) (hl : 8000 ≤ l) (hf : weak d w a l) :
    0.32*(l:ℝ) ≤ excess d a (a+l) + seg (surcharge y z) a (a+l) := by
  let c : ℤ := a+cut l
  let b : ℤ := a+l
  have hl' : (8000:ℝ) ≤ l := by exact_mod_cast hl
  have hc : a ≤ c := by unfold c; omega
  have hb : c ≤ b := by
    have := cut_le (l := l) (by omega)
    unfold b c; omega
  have hr : (b:ℝ) - c = (l:ℝ) - cut l := by unfold b c; push_cast; abel
  have h₁ := h.lower hb
  have h₂ := h.upper hb
  rw [hr] at h₁ h₂
  have h₃ : 0.32*(l:ℝ) ≤ seg (steps d) c b - 0.61*seg w c b +
      (seg y c b + 0.61*seg z c b) := by
    linarith only [h₁,h₂,hl',cut_large hl,seg_nn h.ypos c b]
  apply h₃.trans
  apply add_le_add
  · change _ ≤ excess d a b
    rw [excess,← seg_join _ hc hb]
    change d a b - d a c ≤ 0.61*seg w c b at hf
    linarith only [h.path.across hc,hf]
  calc
    _ = seg (surcharge y z) c b := by unfold surcharge; rw [seg_add,seg_mul]
    _ ≤ _ := seg_mono h.surcharge_nn hc (le_refl b)

theorem Regular.small (h : Regular Λ d w y z p e)
    (hl : 200 ≤ l) (hl' : l ≤ 7999) (hf : weak d w a l) :
    (l:ℝ) ≤ seg (overhang p z e) a (a+l) := by
  let c : ℤ := a+cut l
  let b : ℤ := a+l
  have hc : a ≤ c := by unfold c; omega
  have hb : c ≤ b := by
    have := cut_le hl
    unfold b c; omega
  change _ ≤ seg (overhang p z e) a b
  unfold overhang
  rw [seg_add,seg_mul,seg_mul,seg_add]
  rcases le_or_gt 1 (seg p a b) with hh|hh
  · have hl'' : (l:ℝ) ≤ 7999 := by exact_mod_cast hl'
    linarith only [seg_nn h.zpos a b,seg_nn h.epos a b,hh,hl'']
  have h₁ := h.short (a := a) (b := b) (by unfold b; omega) (by unfold b; omega) hh
  have h₂ := h.rows.lower hb
  have hr : (b:ℝ) - c = (l:ℝ) - cut l := by unfold b c; push_cast; abel
  have hr' : (b:ℝ) - a = l := by unfold b; simp
  rw [hr',← seg_join _ hc hb] at h₁
  rw [hr] at h₂
  have hl'' : (200:ℝ) ≤ l := by exact_mod_cast hl
  change d a b - d a c ≤ 0.61*seg w c b at hf
  linarith only [hl'',cut_small hl,h.rows.dist h.path hc,h₁,h₂,hf,seg_nn h.ppos a b]

end StandardMapModerateThreshold.High
