module

public import StandardMapModerateThreshold.Certificate.Area

/-!
# The rectangle theorem

There are no assumptions about the location of the cuts of a tree and
no trusted payments. Each cut covers its parent, including the common
edge, and the evaluator computes the integer used in the conclusion.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Cert

open Set MeasureTheory

variable {m : Mode} {g v : ℝ → ℝ} {d : ℝ} {D X Y : Iv} {S : Set (ℝ × ℝ)}

theorem price_sound (h : Model m g v) (hd : Fits D d) (hS : MeasurableSet S)
    (hs : S ⊆ region m g v d) (plan : Plan)
    (hx : ∀ p ∈ S, Fits X p.1) (hy : ∀ p ∈ S, Fits Y p.2) :
    volume S ≤ cost (price m D plan X Y) := by
  rcases S.eq_empty_or_nonempty with he|⟨q,hq⟩
  · simp [he]
  obtain ⟨u⟩ := hs hq
  induction plan generalizing X Y with
  | stop => exact area_rectangle hS hx hy
  | trim l r next ih =>
    have hu := u.holds h.toTaylor hd (hx q hq) (hy q hq)
    rw [price]
    dsimp only
    rw [hu.Y.nonempty,hu.Z]
    apply ih
    · intro p hp
      obtain ⟨w⟩ := hs hp
      exact w.trim h.toTaylor hd (hx p hp) (hy p hp) _ _
    intro p hp
    obtain ⟨w⟩ := hs hp
    exact (w.holds h.toTaylor hd (hx p hp) (hy p hp)).Y
  | discard left rule =>
    have hl := (u.feasibleL h.toTaylor hd (hx q hq) (hy q hq)).discard rule
    have hr := (u.feasibleR h.toTaylor hd (hx q hq) (hy q hq)).discard rule
    rw [price]
    cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true,hl,hr] <;>
      exact area_rectangle hS hx hy
  | cross left l r =>
    have hl := (u.feasibleL h.toTaylor hd (hx q hq) (hy q hq)).not_cross l r
    have hr := (u.feasibleR h.toTaylor hd (hx q hq) (hy q hq)).not_cross l r
    rw [price]
    cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true,ite_eq_right hl,ite_eq_right hr] <;>
      exact area_rectangle hS hx hy
  | secant l r =>
    rw [price]
    dsimp only
    apply area_by_width hS
    · intro p hp
      obtain ⟨a⟩ := hs hp
      exact (a.holds h.toTaylor hd (hx p hp) (hy p hp)).Y
    intro x y z ha hb
    obtain ⟨a⟩ := hs ha
    obtain ⟨b⟩ := hs hb
    exact a.diameter b h hd (hx _ ha) (hx _ hb) (hy _ ha) l r

theorem cut_area (S : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (c : ℤ) (n k : ℕ)
    (hl : volume (S ∩ {p | B*f p ≤ c}) ≤ cost n)
    (hr : volume (S ∩ {p | (c:ℝ) ≤ B*f p}) ≤ cost k) :
    volume S ≤ cost (n+k) := by
  rw [cost_add]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add hl hr))
  intro p hp
  rcases le_total (B*f p) (c:ℝ) with h|h
  · exact .inl ⟨hp,h⟩
  exact .inr ⟨hp,h⟩

theorem total_sound (h : Model m g v) (hd : Fits D d) (hS : MeasurableSet S)
    (hs : S ⊆ region m g v d) (t : Tree)
    (hx : ∀ p ∈ S, Fits X p.1) (hy : ∀ p ∈ S, Fits Y p.2) :
    volume S ≤ cost (total m D t X Y) := by
  induction t generalizing S X Y with
  | leaf p => exact price_sound h hd hS hs p hx hy
  | x c l r ihl ihr =>
    rw [total]
    apply cut_area S Prod.fst c
    · apply ihl (hS.inter (isClosed_le (continuous_const.mul continuous_fst)
        continuous_const).measurableSet) (fun _ hp => hs hp.1)
      · exact fun p hp => ⟨(hx p hp.1).1,hp.2⟩
      exact fun p hp => hy p hp.1
    apply ihr (hS.inter (isClosed_le continuous_const (continuous_const.mul
      continuous_fst)).measurableSet) (fun _ hp => hs hp.1)
    · exact fun p hp => ⟨hp.2,(hx p hp.1).2⟩
    exact fun p hp => hy p hp.1
  | y c l r ihl ihr =>
    rw [total]
    apply cut_area S Prod.snd c
    · apply ihl (hS.inter (isClosed_le (continuous_const.mul continuous_snd)
        continuous_const).measurableSet) (fun _ hp => hs hp.1)
      · exact fun p hp => hx p hp.1
      exact fun p hp => ⟨(hy p hp.1).1,hp.2⟩
    apply ihr (hS.inter (isClosed_le continuous_const (continuous_const.mul
      continuous_snd)).measurableSet) (fun _ hp => hs hp.1)
    · exact fun p hp => hx p hp.1
    exact fun p hp => ⟨hp.2,(hy p hp.1).2⟩

/-- A sector bound for every fixed real detuning in the stored interval. -/
def Paid (m : Mode) (D X Y : Iv) (n : ℕ) : Prop :=
  ∀ {g v : ℝ → ℝ} {d : ℝ} {S : Set (ℝ × ℝ)}, Model m g v → Fits D d →
    MeasurableSet S → S ⊆ region m g v d →
    (∀ p ∈ S, Fits X p.1) → (∀ p ∈ S, Fits Y p.2) → volume S ≤ cost n

theorem paid_of_total {t : Tree} {n : ℕ} (h : total m D t X Y = n) : Paid m D X Y n := by
  subst n
  exact fun hm hd hS hs hx hy => total_sound hm hd hS hs t hx hy

end StandardMapModerateThreshold.Cert
