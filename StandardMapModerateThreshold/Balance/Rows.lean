module

public import StandardMapModerateThreshold.Bridge.Errors

/-!
# A reversible row budget for the moderate range
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Balance

open Real MeasureTheory Set Filter Long OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {Λ : ℝ} {d : ℤ → ℤ → ℝ} {w y z p q : ℤ → ℝ}
variable {i : ℕ} {a b t : ℤ}

/-- The positive part of the length estimate uses the same two sums in both readings. -/
structure Regular (Λ : ℝ) (d : ℤ → ℤ → ℝ) (w y z p q : ℤ → ℝ) : Prop where
  path : Path Λ d
  rows : Budget d w 0.756
  ypos : ∀ i, 0 ≤ y i
  zpos : ∀ i, 0 ≤ z i
  ppos : ∀ i, 0 ≤ p i
  qpos : ∀ i, 0 ≤ q i
  lower : ∀ {a b : ℤ}, a ≤ b →
    0.87*((b:ℝ)-a)-60-seg y a b ≤ seg (steps d) a b
  upper : ∀ {a b : ℤ}, a ≤ b →
    seg w a b ≤ seg (steps d) a b + 0.0323*((b:ℝ)-a)+35.15+seg z a b
  short : ∀ {a b : ℤ}, a < b → b ≤ a+580000 → seg p a b < 1 →
    seg w a b ≤ d a b + 0.0323*((b:ℝ)-a)+35.25+seg q a b

theorem Regular.reverse (h : Regular Λ d w y z p q) :
    Regular Λ (flipPath d) (backwards w) (backwards y) (backwards z)
      (backwards p) (backwards q) := by
  refine ⟨h.path.reverse,h.rows.reverse h.path,fun _ => h.ypos _,fun _ => h.zpos _,
    fun _ => h.ppos _,fun _ => h.qpos _,?_,?_,?_⟩
  · intro a b hab
    rw [steps_reverse h.path,seg_rev,seg_rev,← High.reverse_length a b]
    exact h.lower (neg_le_neg hab)
  · intro a b hab
    rw [steps_reverse h.path,seg_rev,seg_rev,seg_rev,← High.reverse_length a b]
    exact h.upper (neg_le_neg hab)
  intro a b hab hb hp
  rw [seg_rev] at hp
  rw [seg_rev,seg_rev,flipPath,h.path.symm,← High.reverse_length a b]
  exact h.short (by omega) (by omega) hp

def mix (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (i : ℤ) := 0.999*steps d i + 0.001*w i

def bill (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (a b : ℤ) :=
  max (seg (mix d w) a b) (0.756*((b:ℝ)-a))

theorem mix_rev (h : Path Λ d) :
    mix (flipPath d) (backwards w) = backwards (mix d w) := by
  unfold mix
  rw [steps_reverse h]
  rfl

theorem bill_rev (h : Path Λ d) (w : ℤ → ℝ) (a b : ℤ) :
    bill (flipPath d) (backwards w) a b = bill d w (-b) (-a) := by
  rw [bill,bill,mix_rev h,seg_rev,High.reverse_length]

theorem mix_sum (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (a b : ℤ) :
    seg (mix d w) a b = 0.999*seg (steps d) a b + 0.001*seg w a b := by
  unfold mix
  rw [seg_add,seg_mul,seg_mul]

theorem bill_triangle (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (hab : a ≤ b) (hbt : b ≤ t) :
    bill d w a t ≤ bill d w a b + bill d w b t := by
  rw [bill,bill,bill,← seg_join _ hab hbt]
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    ((show (0.756:ℝ)*((t:ℝ)-a) = 0.756*((b:ℝ)-a) + 0.756*((t:ℝ)-b) by ring).trans_le
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

theorem bill_floor (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (a b : ℤ) :
    0.756*((b:ℝ)-a) ≤ bill d w a b := le_max_right _ _

theorem bill_bound (hw : Budget d w 0.756) (hab : a ≤ b) :
    seg (steps d) a b ≤ bill d w a b ∧ bill d w a b ≤ seg w a b := by
  have hs := hw.covers a b
  rw [bill,mix_sum]
  exact ⟨le_max_of_le_left (by linarith only [hs]),max_le (by linarith only [hs]) (hw.lower hab)⟩

theorem mix_floor (hw : Budget d w 0.756) (hd : Path Λ d) : Budget d (mix d w) 0.000756 := by
  constructor
  · intro i
    unfold mix
    linarith only [hw.floor i,hd.unit.floor i]
  · intro i
    unfold mix
    linarith only [hw.ceiling i,hd.unit.ceiling i]
  intro i
  unfold mix
  linarith only [hw.step i]

theorem bill_shift (hw : Budget d w 0.756) (hd : Path Λ d) (ht : t ≤ a) (ha : a ≤ b) :
    bill d w t b + 0.244*((a:ℝ)-t) ≥ bill d w a b + d t a := by
  have hs := ((hd.across ht).trans ((mix_floor hw hd).covers t a))
  have hu := hd.gap ht
  rw [bill,bill,← seg_join _ ht ha]
  conv_rhs => rw [← max_add_add_right]
  have ht' : (t:ℝ) ≤ a := by exact_mod_cast ht
  exact max_le ((show seg (mix d w) a b + d t a ≤ seg (mix d w) t a +
      seg (mix d w) a b + 0.244*((a:ℝ)-t) by linarith only [hs,ht']).trans
      (add_le_add_left (le_max_left _ _) _))
    ((show 0.756*((b:ℝ)-a) + d t a ≤ 0.756*((b:ℝ)-t) + 0.244*((a:ℝ)-t)
      by linarith only [hu]).trans (add_le_add_left (le_max_right _ _) _))

end StandardMapModerateThreshold.Balance
