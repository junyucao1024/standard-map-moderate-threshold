module

public import StandardMapModerateThreshold.Certificate.Taylor

/-!
# The two first coordinates and the central phase equation

The coordinates and signs vary across the three tables. In particular,
the two opposite-sign odd sectors use different signs on their arms.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Cert

def Mode.leftSign : Mode → Bool
  | .same => true
  | .opposite a => a
  | .even _ i _ => i

def Mode.rightSign : Mode → Bool
  | .opposite a => !a
  | _ => true

def Ordered (y z : ℝ) : Prop := 1 ≤ B*y ∧ y ≤ z ∧ z ≤ 600

def Geometry (m : Mode) (g : ℝ → ℝ) (d x y a b : ℝ) : Prop :=
  match m with
  | .same => a = y + max (d-g x) 0 ∧ b = y + max (g x-d) 0
  | .opposite i => ∃ z, Ordered y z ∧ y+z = sgn i*(d-g x) ∧
      a = sgn i*y ∧ b = sgn (!i)*z
  | .even t true _ => Ordered y b ∧ y+b = sgn t*(g x-d) ∧ a = y
  | .even t false w => a = -y ∧ b = y+sgn t*(g x-d) ∧
      (w = true → 1 ≤ B*b ∧ b ≤ 600)

structure Pair.Holds (p : Pair) (m : Mode) (y a b : ℝ) : Prop where
  Y : Fits p.Y y
  Z : p.Z.empty = false
  left : Fits p.left a
  right : Fits p.right b
  i : p.i = m.leftSign
  j : p.j = m.rightSign

variable {m : Mode} {g v : ℝ → ℝ} {D X Y I : Iv} {d x y a b z : ℝ}

private theorem split_bounds (hy : Fits Y y) (hI : Fits I (y+z)) (hz : Ordered y z)
    (i j : Bool) :
    Fits (splitSum Y I i j).Y y ∧ Fits (splitSum Y I i j).Z z := by
  obtain ⟨hp,hq,hr⟩ := hz
  have hh := mul_le_mul_of_nonneg_left hq B_pos.le
  have h₁ : Fits (Y.inter ⟨1,up I.hi 2⟩) y := by
    apply hy.inter
    constructor
    · simpa only [Int.cast_one] using hp
    have ht := le_up I.hi 2 (by decide)
    rw [Int.cast_ofNat] at ht
    linarith only [hh,hI.2,ht]
  refine ⟨h₁,?_⟩
  apply Fits.inter
  · simpa only [add_sub_cancel_left] using hI.diff h₁
  constructor
  · simp only [Int.cast_max,max_le_iff]
    have ht := down_le I.lo 2 (by decide)
    rw [Int.cast_ofNat] at ht
    exact ⟨h₁.1.trans hh, by linarith only [hh,hI.1,ht]⟩
  simp only [Int.cast_mul,Int.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left hr B_pos.le]

theorem Geometry.holds (p : Geometry m g d x y a b) (taylor : Taylor m g v) (hd : Fits D d)
    (hx : Fits X x) (hy : Fits Y y) : (pair m D X Y).Holds m y a b := by
  have hg := taylor.phase hx
  cases m with
  | same =>
    obtain ⟨rfl,rfl⟩ := p
    exact ⟨hy,hy.nonempty,hy.plus (hd.diff hg).pos,hy.plus (hg.diff hd).pos,rfl,rfl⟩
  | opposite i =>
    obtain ⟨z,hz,he,rfl,rfl⟩ := p
    have he' := (hd.diff hg).scale (sgn i)
    rw [← he] at he'
    obtain ⟨h₁,h₂⟩ := split_bounds hy he' hz i (!i)
    exact ⟨h₁,h₂.nonempty,h₁.scale _,h₂.scale _,rfl,rfl⟩
  | even t i w =>
    have he' := (hd.diff hg).scale (-sgn t)
    rw [Int.cast_neg,neg_mul,← mul_neg,neg_sub] at he'
    cases i
    · obtain ⟨rfl,rfl,hb⟩ := p
      have ha : Fits (Y.scale (-1)) (-y) := by simpa using hy.scale (-1)
      have hb' := hy.plus he'
      cases w
      · exact ⟨hy,hb'.nonempty,ha,hb',rfl,rfl⟩
      have hj : Fits ⟨1,600*B⟩ (y + sgn t*(g x-d)) := by
        simp only [Fits, Box, Int.cast_one, Int.cast_mul, Int.cast_ofNat]
        exact ⟨(hb rfl).1,by linarith only [mul_le_mul_of_nonneg_left (hb rfl).2 B_pos.le]⟩
      exact ⟨hy,(hb'.inter hj).nonempty,ha,hb'.inter hj,rfl,rfl⟩
    · obtain ⟨hz,he,rfl⟩ := p
      rw [← he] at he'
      obtain ⟨h₁,h₂⟩ := split_bounds hy he' hz true true
      have h₃ := h₁.scale (sgn true)
      have h₄ := h₂.scale (sgn true)
      rw [show (sgn true:ℝ) = 1 by norm_num [sgn], one_mul] at h₃ h₄
      exact ⟨h₁,h₂.nonempty,h₃,h₄,rfl,rfl⟩

theorem Geometry.even_eq {t i w : Bool} (h : Geometry (.even t i w) g d x y a b) :
    a = sgn i*y ∧ b = sgn t*(g x-d) - sgn i*y := by
  cases i
  · obtain ⟨rfl,rfl,_⟩ := h
    simp [sgn,add_comm]
  obtain ⟨_,he,rfl⟩ := h
  rw [← he]
  simp [sgn]

theorem Geometry.odd_eq (h : Geometry m g d x y a b)
    (hm : m = .same ∨ ∃ i, m = .opposite i) : b = a + (g x - d) := by
  rcases hm with rfl|⟨i,rfl⟩
  · obtain ⟨rfl,rfl⟩ := h
    rcases le_total (g x) d with hl|hl
    · rw [max_eq_left (sub_nonneg.mpr hl),max_eq_right (sub_nonpos.mpr hl)]
      ring
    rw [max_eq_right (sub_nonpos.mpr hl),max_eq_left (sub_nonneg.mpr hl)]
    ring
  obtain ⟨z,_,he,rfl,rfl⟩ := h
  cases i <;> norm_num [sgn] at * <;> linarith

end StandardMapModerateThreshold.Cert
