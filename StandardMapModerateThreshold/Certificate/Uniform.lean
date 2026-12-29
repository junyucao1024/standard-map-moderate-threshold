module

public import StandardMapModerateThreshold.Certificate.Sectors

/-!
# A common interface for the full strip certificate

In each cell one estimate applies to every real detuning in the closed
interval. The second even-label chart is translated by eight. All
combinations of prices and all changes of chart are checked in integers.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Cert.Uniform

def tall (m : Mode) (D : Iv) := match m with
  | .same => (⟨1,120100⟩ : Iv)
  | _ => m.Y D

def Receipt (m : Mode) (D : Iv) (n : ℕ) := Paid m D m.X (tall m D) n

def odd (D : Iv) :=
  ∃ p a b, Receipt .same D p ∧ Receipt (.opposite true) D a ∧
    Receipt (.opposite false) D b ∧ p+a+b ≤ 27600

/-- Direct negative-pair integral rounded up at the indicated left endpoints. -/
def supplement (w : Bool) (D : Iv) : ℕ :=
  if w then
    if 11250 ≤ D.lo then 1146 else if 5000 ≤ D.lo then 3334 else
    if 1250 ≤ D.lo then 5626 else 6667
  else 0

def valid (t w : Bool) (D : Iv) : Bool :=
  decide (-140000 ≤ D.lo ∧ D.hi ≤ 240000) &&
    (if w then !t && decide (0 ≤ D.lo) else if t then decide (D.hi ≤ 0) else decide (20000 ≤ D.lo))

def twin (D : Iv) (n : ℕ) :=
  ∃ t w a b, valid t w D = true ∧ Receipt (.even t true w) D a ∧
    Receipt (.even t false w) D b ∧ n = a+b+supplement w D

def other (D : Iv) : Iv := ⟨D.lo+80000,D.hi+80000⟩

def even (D : Iv) :=
  ∃ a b, twin D a ∧ twin (other D) b ∧ a+b ≤ 55200

def Cover (P : Iv → Prop) (l r : ℤ) :=
  ∀ d, Fits ⟨l,r⟩ d → ∃ D, Fits D d ∧ P D

variable {m : Mode} {D : Iv} {n : ℕ} {l r c : ℤ} {P : Iv → Prop}

theorem receipt {t : Tree} (h : total m D t m.X (tall m D) = n) : Receipt m D n :=
  paid_of_total h

theorem odd_row {p a b : ℕ} (hp : Receipt .same D p) (ha : Receipt (.opposite true) D a)
    (hb : Receipt (.opposite false) D b) (hn : p+a+b ≤ 27600) : odd D :=
  ⟨p,a,b,hp,ha,hb,hn⟩

theorem twin_row {t w : Bool} {a b : ℕ} (hp : Receipt (.even t true w) D a)
    (hq : Receipt (.even t false w) D b) (hv : valid t w D = true) :
    twin D (a+b+supplement w D) :=
  ⟨t,w,a,b,hv,hp,hq,rfl⟩

theorem even_row {a b : ℕ} (h : twin D a) (g : twin (other D) b)
    (hn : a+b ≤ 55200) : even D := ⟨a,b,h,g,hn⟩

theorem single (p : P ⟨l,r⟩) : Cover P l r := fun _ h => ⟨_,h,p⟩

theorem join (h : Cover P l c) (g : Cover P c r) : Cover P l r := by
  intro d hd
  rcases le_total (B*d) (c:ℝ) with hc|hc
  · exact h d ⟨hd.1,hc⟩
  exact g d ⟨hc,hd.2⟩

theorem other_fits {d : ℝ} (h : Fits D d) : Fits (other D) (d+8) := by
  simp only [Fits,Box,other,Int.cast_add,Int.cast_ofNat,B] at h ⊢
  constructor <;> linarith only [h.1,h.2]

end StandardMapModerateThreshold.Cert.Uniform
