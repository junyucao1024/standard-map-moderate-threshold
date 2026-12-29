module

public import StandardMapModerateThreshold.Certificate.Sound
public import StandardMapModerateThreshold.Certificate.Trig
public import StandardMapModerateThreshold.Certificate.Integral

/-!
# From tree payments to trigonometric sector areas

A sector is an arbitrary measurable family of feasible points in one
chart. Its height is restricted only where there is a separate tail
or where the choice of first neighbor gives a uniform cutoff.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Cert

open Set MeasureTheory

def cutoff (d : ℝ) := if d ≤ 2 then (4:ℝ) else if d ≤ 5 then 5 else 6

def Mode.X : Mode → Iv
  | .same | .even _ true _ => ⟨0,20001⟩
  | _ => ⟨-10001,10001⟩

def Mode.top (D : Iv) : Mode → ℤ
  | .same => if D.hi ≤ 20000 then 40000 else if D.hi ≤ 50000 then 50000 else 60000
  | .opposite true => up (D.hi+1) 2
  | .opposite false => up (5002-D.lo) 2
  | .even true true _ => up (20001-D.lo) 2
  | .even false true _ => up (D.hi+1) 2
  | .even _ false true => if D.lo < 5010 then 125100 else 120100
  | .even _ false false => 120100

def Mode.Y (m : Mode) (D : Iv) : Iv := ⟨1,m.top D⟩

def Mode.horizontal (x : ℝ) : Mode → Prop
  | .same | .even _ true _ => x ∈ Icc (0:ℝ) 2
  | _ => |x| ≤ 1.0001

def Mode.vertical (d y : ℝ) : Mode → Prop
  | .same => y ≤ cutoff d
  | .even _ false true => y ≤ 12.51 ∧ (0.501 ≤ d → y ≤ 12.01)
  | .even _ false false => y ≤ 12.01
  | _ => True

structure Sector (m : Mode) (K c d : ℝ) (S : Set (ℝ × ℝ)) : Prop where
  center : |c| ≤ 2
  measurable : MeasurableSet S
  feasible : S ⊆ region m (phase K c) (potential K c) d
  horizontal : ∀ p ∈ S, m.horizontal p.1
  bottom : ∀ p ∈ S, 1 ≤ B*p.2
  vertical : ∀ p ∈ S, m.vertical d p.2

variable {m : Mode} {K c d x y : ℝ} {D : Iv} {S : Set (ℝ × ℝ)}

theorem Mode.fitX (h : m.horizontal x) : Fits m.X x := by
  cases m with
  | same => norm_num [horizontal,mem_Icc,X,Fits,Box,B] at *; constructor <;> linarith [h.1,h.2]
  | opposite => norm_num [horizontal,abs_le,X,Fits,Box,B] at *; constructor <;> linarith [h.1,h.2]
  | even _ i _ =>
    cases i <;> norm_num [horizontal,abs_le,mem_Icc,X,Fits,Box,B] at * <;>
      constructor <;> linarith [h.1,h.2]

theorem Mode.small (h : m.horizontal x) : |x| ≤ 2 := by
  cases m with
  | same => exact abs_le.mpr ⟨by linarith [h.1],h.2⟩
  | opposite => exact le_trans h (by norm_num)
  | even _ i _ =>
    cases i
    · exact le_trans h (by norm_num)
    exact abs_le.mpr ⟨by linarith [h.1],h.2⟩

theorem phase_close (hK : 1550 ≤ K) (hc : |c| ≤ 2) (hx : |x| ≤ 2) :
    x^2/2 - 0.000005 ≤ phase K c x := by
  have he : (x-c)^4 ≤ (4:ℝ)^4 := by
    rw [← Even.pow_abs (by decide : Even 4)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub x c).trans (by linarith)) _
  have hp : 0 < K := by linarith
  have hl := (phase_lower hp c x).trans he
  have hq : 1550^2 ≤ K^2 := by nlinarith
  have hn := sub_nonneg.mpr (phase_upper hp c x)
  linarith only [hl,mul_le_mul_of_nonneg_left hq hn]

private theorem half_top {n : ℤ} (h : 2*(B*y) ≤ (n:ℝ)) : B*y ≤ (up n 2:ℝ) := by
  have ht := le_up n 2 (by decide)
  rw [Int.cast_ofNat] at ht
  linarith only [h,ht]

theorem Sector.top (h : Sector m K c d S) (hK : 1550 ≤ K) (hd : Fits D d)
    (hp : (x,y) ∈ S) : B*y ≤ (m.top D:ℝ) := by
  obtain ⟨p⟩ := h.feasible hp
  have hg := p.geometry
  have hx : m.horizontal x := h.horizontal _ hp
  have hy : m.vertical d y := h.vertical _ hp
  have hs := Mode.small hx
  have h₁ := phase_close hK h.center hs
  have h₂ := phase_upper (by linarith : 0 < K) c x
  have h₃ := hd.1
  have h₄ := hd.2
  cases m with
  | same =>
    simp only [Mode.top,Mode.vertical,cutoff] at hy ⊢
    norm_num [B] at h₄ ⊢
    split
    · next hl =>
      have he : (D.hi:ℝ) ≤ 20000 := by exact_mod_cast hl
      rw [ite_eq_left (by linarith : d ≤ 2)] at hy
      linarith
    split
    · next hl =>
      have he : (D.hi:ℝ) ≤ 50000 := by exact_mod_cast hl
      rw [ite_eq_left (by linarith : d ≤ 5)] at hy
      split at hy <;> linarith
    split_ifs at hy <;> linarith
  | opposite i =>
    obtain ⟨z,hz,he,_⟩ := hg
    have hle := hz.2.1
    change |x| ≤ 1.0001 at hx
    have hv := abs_le.mp hx
    cases i <;> apply half_top <;> norm_num [B,sgn] at h₃ h₄ he ⊢ <;>
      nlinarith [hv.1,hv.2]
  | even t i w =>
    cases i
    · cases w
      · change y ≤ 12.01 at hy
        norm_num [Mode.top,B]
        linarith
      change y ≤ 12.51 ∧ (0.501 ≤ d → y ≤ 12.01) at hy
      rw [Mode.top]
      split
      · norm_num [B]
        linarith [hy.1]
      next hl =>
        have he : (5010:ℝ) ≤ D.lo := by exact_mod_cast not_lt.mp hl
        norm_num [B] at h₃ ⊢
        linarith [hy.2 (by linarith)]
    obtain ⟨hz,he,_⟩ := hg
    have hle := hz.2.1
    cases t <;> apply half_top <;> norm_num [B,sgn] at h₃ h₄ he ⊢ <;>
      nlinarith [(abs_le.mp hs).1,(abs_le.mp hs).2]

theorem Sector.fitY (h : Sector m K c d S) (hK : 1550 ≤ K) (hd : Fits D d) :
    ∀ p ∈ S, Fits (m.Y D) p.2 :=
  fun p hp => ⟨by simpa only [Mode.Y,Int.cast_one] using h.bottom p hp,h.top hK hd hp⟩

theorem Paid.real {m : Mode} {D X Y : Iv} {n : ℕ} {K c d : ℝ} {S : Set (ℝ × ℝ)}
    (h : Paid m D X Y n) (hK : 1550 ≤ K) (hc : |c| ≤ 2)
    (hd : Fits D d) (hS : MeasurableSet S)
    (hs : S ⊆ region m (phase K c) (potential K c) d)
    (hx : ∀ p ∈ S, Fits X p.1) (hy : ∀ p ∈ S, Fits Y p.2) :
    volume.real S ≤ n/(B:ℝ) := by
  have he := h (trig_model _ hK hc) hd hS hs hx hy
  have hb := B_pos
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

theorem Sector.area (h : Sector m K c d S) (hK : 1550 ≤ K)
    (hd : Fits D d) {n : ℕ} (ht : Paid m D m.X (m.Y D) n) :
    volume.real S ≤ n / (B:ℝ) := by
  exact ht.real hK h.center hd h.measurable h.feasible
    (fun p hp => Mode.fitX (h.horizontal p hp)) (h.fitY hK hd)

end StandardMapModerateThreshold.Cert
