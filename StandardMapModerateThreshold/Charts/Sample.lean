module

public import StandardMapModerateThreshold.Certificate.Trig
public import StandardMapModerateThreshold.Fields.Peak

/-!
# Signed quarters

Use a single normalized coordinate for both orientations. The sign `s`
is the sine at the reference quarter and `u` selects the orientation
of the real phase variable. The sign of the next reference changes on
odd labels. The equality of phases below is in the circle of period one.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Low

/-- Signed distance to the j-th multiple of π in units of 2/K. -/
def detuning (j : ℕ) (k : ℝ) := K k * (K k - j * Real.pi) / 2

end StandardMapModerateThreshold.Low

namespace StandardMapModerateThreshold.Charts

open Real OAI.StandardMapEntropy Cert Low

def Sign (u : ℝ) : Prop := u = 1 ∨ u = -1

variable {u s r k : ℝ} {j : ℕ}

theorem Sign.one : Sign 1 := .inl rfl
theorem Sign.negOne : Sign (-1) := .inr rfl
theorem Sign.sq (h : Sign u) : u^2 = 1 := by rcases h with rfl|rfl <;> norm_num
theorem Sign.abs (h : Sign u) : |u| = 1 := by rcases h with rfl|rfl <;> norm_num
theorem Sign.neg (h : Sign u) : Sign (-u) := by rcases h with rfl|rfl <;> norm_num [Sign]
theorem Sign.mul (h : Sign u) (h' : Sign s) : Sign (u*s) := by
  rcases h with rfl|rfl <;> rcases h' with rfl|rfl <;> norm_num [Sign]
theorem Sign.cancel (h : Sign u) (x : ℝ) : u*(u*x) = x := by rw [← mul_assoc,← _root_.sq,h.sq,one_mul]
theorem Sign.sign (i : Bool) : Sign (sgn i) := by cases i <;> norm_num [sgn,Sign]

def parity (j : ℕ) : ℝ := if j % 2 = 0 then 1 else -1

theorem parity_sign (j : ℕ) : Sign (parity j) := by
  unfold parity
  split
  · exact Sign.one
  exact Sign.negOne

def Γ (k : ℝ) := 2*π*K k

def lift (k u s x : ℝ) := s*(1/4 + (2-u*x)/Γ k)

def pt (k u s x : ℝ) : OAI.StandardMapEntropy.Circle := (lift k u s x : ℝ)

theorem Γ_pos (hk : 0 < K k) : 0 < Γ k := by unfold Γ; positivity

theorem real_angle (hk : 0 < K k) (hu : Sign u) (s x : ℝ) :
    2*π*lift k u s x = s * (-(u*((x-2*u)/K k)) + π/2) := by
  unfold lift Γ
  field_simp
  linear_combination -16*s*hu.sq

theorem potential_at (hk : 0 < K k) (hu : Sign u) (hs : Sign s) (x : ℝ) :
    torusPotential k (pt k u s x) = u*potential (K k) (2*u) x := by
  unfold pt torusPotential
  rw [cosine_coe,real_angle hk hu]
  change 2 + K k * _ = _
  have cos_s (y : ℝ) : cos (s*y) = cos y := by rcases hs with rfl|rfl <;> simp
  rw [cos_s,cos_add_pi_div_two,sin_neg,neg_neg]
  rcases hu with rfl|rfl <;> simp [Cert.potential]
  ring

theorem phi_at (hk : 0 < K k) (hu : Sign u) (hs : Sign s) (j : ℕ) (x : ℝ) :
    OAI.StandardMapEntropy.phi k (lift k u s x) =
      s*(1+(j:ℝ))/2 + s*(2+2*detuning j k-phase (K k) (2*u) x)/Γ k := by
  unfold OAI.StandardMapEntropy.phi
  rw [real_angle hk hu]
  have he : sin (s * (-(u*((x-2*u)/K k)) + π/2)) = s*cos ((x-2*u)/K k) := by
    have sin_s (y : ℝ) : sin (s*y) = s*sin y := by rcases hs with rfl|rfl <;> simp
    rw [sin_s,sin_add_pi_div_two,cos_neg]
    rcases hu with rfl|rfl <;> simp
  rw [he]
  have ht : 2*π*k = K k := rfl
  have hg : 0 < Γ k := Γ_pos hk
  rw [lift,detuning,phase]
  field_simp
  unfold Γ
  linear_combination -16*s*hu.sq + 8*s*K k*cos ((x-2*u)/K k)*ht

theorem integer_zero (n : ℤ) :
    ((n:ℝ) : OAI.StandardMapEntropy.Circle) = 0 := by
  have he : (n:ℝ) = n • (1:ℝ) := by simp
  rw [he,AddCircle.coe_zsmul, AddCircle.coe_period,smul_zero]

theorem quarter_carry (hs : Sign s) (hr : Sign r) (j : ℕ) :
    ∃ n : ℤ, s*(1+(j:ℝ))/2 - r/4 - parity j*r/4 = n := by
  have hj : (j:ℝ) = 2*(↑(j/2):ℝ) + ↑(j%2) := by
    exact_mod_cast (show j = 2*(j/2) + j%2 by omega)
  rcases Nat.mod_two_eq_zero_or_one j with hp|hp
  · rw [parity,ite_eq_left hp,hj,hp]
    rcases hs with rfl|rfl <;> rcases hr with rfl|rfl
    use (↑(j/2 : ℕ) : ℤ); rotate_left
    use (↑(j/2 : ℕ) : ℤ)+1; rotate_left
    use -(↑(j/2 : ℕ) : ℤ)-1; rotate_left
    use -(↑(j/2 : ℕ) : ℤ); rotate_left
    all_goals push_cast only [Int.cast_natCast, Int.cast_neg, Int.cast_sub, Int.cast_add,
      Int.cast_one, Nat.cast_zero]; ring
  rw [parity,ite_eq_right (by omega : ¬ j%2 = 0),hj,hp]
  rcases hs with rfl|rfl
  use (↑(j/2 : ℕ) : ℤ)+1; rotate_left
  use -(↑(j/2 : ℕ) : ℤ)-1; rotate_left
  all_goals push_cast only [Int.cast_natCast, Int.cast_neg, Int.cast_sub, Int.cast_add,
    Int.cast_one, Nat.cast_one]; ring

theorem transition (hk : 0 < K k) (hu : Sign u) (hs : Sign s) (hr : Sign r)
    {x a b : ℝ} (h : parity j*r*(2-u*b) + r*(2-u*a) =
      s*(2+2*detuning j k-phase (K k) (2*u) x)) :
    2 • pt k u s x + kick k (pt k u s x) - pt k u r a =
      pt k u (parity j*r) b := by
  obtain ⟨n,hn⟩ := quarter_carry hs hr j
  have he : OAI.StandardMapEntropy.phi k (lift k u s x) - lift k u r a =
      lift k u (parity j*r) b + (n:ℝ) := by
    rw [phi_at hk hu hs j, ← hn]
    unfold lift
    linear_combination -(Γ k)⁻¹*h
  unfold pt
  rw [← coe_phi,← AddCircle.coe_sub,he,AddCircle.coe_add,integer_zero,add_zero]

end StandardMapModerateThreshold.Charts

/-!
## Propagating the signed coordinate equation

A turn records the center and preceding reference signs in the order
of reading. Both directions use the same `d`. The multiplier changes
by the parity of the label after a single step.
-/

namespace StandardMapModerateThreshold.Charts

open Cert Low OAI.StandardMapEntropy

structure Turn (k : ℝ) (j : ℕ) (u s r d b : ℝ) : Prop where
  K_pos : 0 < K k
  orientation : Sign u
  center : Sign s
  previous : Sign r
  offset : d = 2+2*detuning j k-2*(1+parity j)*s*r
  multiplier : b = u*parity j*r*s

variable {k u s r d b x a y : ℝ} {j : ℕ}

namespace Turn

theorem swap (h : Turn k j u s r d b) : Turn k j u r s d b :=
  ⟨h.K_pos,h.orientation,h.previous,h.center,by rw [h.offset]; ring,by rw [h.multiplier]; ring⟩

theorem next (h : Turn k j u s r d b) : Turn k j u (parity j*r) s d (parity j*b) := by
  refine ⟨h.K_pos,h.orientation,(parity_sign _).mul h.previous,h.center,?_,?_⟩
  · rw [h.offset]
    linear_combination 2*s*r*(parity_sign j).sq
  rw [h.multiplier]
  ring

theorem next_step (h : Turn k j u s r d b)
    (he : y+parity j*a = b*(phase (K k) (2*u) x - d)) :
    2 • pt k u s x + kick k (pt k u s x) - pt k u r a = pt k u (parity j*r) y := by
  apply transition h.K_pos h.orientation h.center h.previous
  have hp := parity_sign j
  have hs := h.center
  have hr := h.previous
  have hu := h.orientation
  rw [h.multiplier,h.offset] at he
  have hp' := hp.sq
  have hs' := hs.sq
  let v := phase (K k) (2*u) x
  have hc : (u*parity j*r)^2 = 1 := ((hu.mul hp).mul hr).sq
  calc
    _ = 2*(parity j+1)*r-u*parity j*r*(y+parity j*a) := by
      linear_combination u*r*a*hp'
    _ = 2*(parity j+1)*r-(u*parity j*r)^2*s*(v-(2+2*detuning j k-2*(1+parity j)*s*r)) := by
      rw [he]
      unfold v
      ring
    _ = _ := by
      rw [hc]
      unfold v
      linear_combination -2*(parity j+1)*r*hs'

end Turn

abbrev Direction (i : ℤ) : Prop := i = 1 ∨ i = -1

theorem directed_step (k : ℝ) (z : Torus) {i : ℤ} (hi : Direction i) (n : ℤ) :
    q k z (i*(n+1)) = 2 • q k z (i*n) + kick k (q k z (i*n)) - q k z (i*(n-1)) := by
  rcases hi with rfl|rfl
  · simpa using q_step k z n
  simp only [neg_one_mul,neg_add,neg_sub]
  have h := q_step k z (-n)
  rw [show 1-n = -n+1 by omega,show -n + -1 = -n-1 by omega]
  rw [h,sub_sub_cancel]

theorem directed_potential (k : ℝ) (z : Torus) (i : ℤ) (n : ℤ)
    (hk : 0 < K k) (hu : Sign u) (hs : Sign s)
    (h : q k z (i*n) = pt k u s x) :
    v k z (i*n) = u*Cert.potential (K k) (2*u) x := by
  rw [v,h,potential_at hk hu hs]

/-- One complete arm, from positions zero and one through all four
potential values used by the five-entry field test. -/
structure Tracks (k u : ℝ) (z : Torus) (i : ℤ) (p : Path) : Prop where
  fst : v k z (i*1) = u*Cert.potential (K k) (2*u) p.a
  snd : v k z (i*2) = u*Cert.potential (K k) (2*u) p.h
  third : v k z (i*3) = u*Cert.potential (K k) (2*u) p.r
  last : v k z (i*4) = u*Cert.potential (K k) (2*u) p.l

theorem Turn.tracks (h : Turn k j u s r d b) {z : Torus} {i : ℤ} (hi : Direction i)
    (p : Path) (hx : q k z 0 = pt k u r x) (ha : q k z i = pt k u s p.a)
    (h₁ : p.h + parity j*x = b*(phase (K k) (2*u) p.a-d))
    (h₂ : p.r + parity j*p.a = parity j*b*(phase (K k) (2*u) p.h-d))
    (h₃ : p.l + parity j*p.h = b*(phase (K k) (2*u) p.r-d)) :
    Tracks k u z i p := by
  have he₁ : q k z (i*2) = pt k u (parity j*r) p.h := by
    have hd := directed_step k z hi 1
    norm_num only [Int.reduceAdd,Int.reduceSub,mul_zero,mul_one] at hd
    rw [hd,ha,hx,h.next_step h₁]
  have he₂ : q k z (i*3) = pt k u (parity j*s) p.r := by
    have hd := directed_step k z hi 2
    norm_num only [Int.reduceAdd,Int.reduceSub,mul_one] at hd
    rw [hd,he₁,ha,h.next.next_step h₂]
  have he₃ : q k z (i*4) = pt k u (parity j*(parity j*r)) p.l := by
    have hd := directed_step k z hi 3
    norm_num only [Int.reduceAdd,Int.reduceSub] at hd
    rw [hd,he₂,he₁,h.next.next.next_step (by rw [(parity_sign j).cancel]; exact h₃)]
  exact ⟨directed_potential k z i 1 h.K_pos h.orientation h.center (by simpa using ha),
    directed_potential k z i 2 h.K_pos h.orientation h.next.center he₁,
    directed_potential k z i 3 h.K_pos h.orientation h.next.next.center he₂,
    directed_potential k z i 4 h.K_pos h.orientation h.next.next.next.center he₃⟩

end StandardMapModerateThreshold.Charts

/-!
## Converting the torus peak to signed entries

The orientation sign and the sign of the first coordinate are applied
together at odd distances. All even-distance entries are unchanged.
-/

namespace StandardMapModerateThreshold.Charts

open Cert OAI.StandardMapEntropy

def PeakField (k : ℝ) (z : Torus) (f : Field) :=
  Admissible k z f 5 5 (fun _ => (M k^4)⁻¹)

def entries (u : ℝ) (i : ℤ) (f : Field) (j : Bool) : Entries :=
  let a := (sgn j:ℝ)*u
  ⟨a*f (i*1), f (i*2), a*f (i*3), f (i*4), a*f (i*5)⟩

variable {k u x : ℝ} {z : Torus} {f : Field} {i : ℤ} {j : Bool}

theorem PeakField.bound (h : PeakField k z f) (hi : Direction i) {n : ℤ}
    (hl : 0 ≤ n) (hu : n ≤ 5) : |f (i*n)| ≤ 1 := by
  apply h.2.1 <;> rcases hi with rfl|rfl <;> simp <;> omega

theorem resid_le (hk : 1550 ≤ K k) : (M k ^ 4)⁻¹ ≤ ε := by
  rw [M_eq,ε,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith) 4)

theorem PeakField.precise (h : PeakField k z f) (hi : Direction i)
    {n : ℤ} (hl : 1 ≤ n) (hu : n ≤ 4) :
    |v k z (i*n)*f (i*n)-f (i*(n-1))-f (i*(n+1))| ≤ (M k ^ 4)⁻¹ := by
  have he := (h.2.2 (i*n) (by rcases hi with rfl|rfl <;> simp <;> omega)
    (by rcases hi with rfl|rfl <;> simp <;> omega))
  unfold residual at he
  rcases hi with rfl|rfl
  · simpa using he
  rw [show -1*(n-1) = -1*n+1 by ring,show -1*(n+1) = -1*n-1 by ring,sub_right_comm]
  exact he

theorem PeakField.error (h : PeakField k z f) (hk : 1550 ≤ K k) (hi : Direction i)
    {n : ℤ} (hl : 1 ≤ n) (hu : n ≤ 4) :
    |v k z (i*n)*f (i*n)-f (i*(n-1))-f (i*(n+1))| ≤ ε :=
  (h.precise hi hl hu).trans (resid_le hk)

theorem potential_diff (hk : 1550 ≤ K k) (hu : Sign u) {w : ℝ} (hx : |x| ≤ w) :
    |Cert.potential (K k) (2*u) x - x| * 14415000 ≤ (w+2)^3 := by
  have hd : (14415000:ℝ) ≤ 6*K k^2 := by nlinarith
  have hb : |x-2*u| ≤ w+2 := (abs_sub _ _).trans
    (add_le_add hx (by rw [abs_mul,hu.abs]; norm_num))
  exact (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans
    ((potential_error (by linarith : 0 < K k) _ _).trans (pow_le_pow_left₀ (abs_nonneg _) hb 3))

theorem potential_pos (hk : 1550 ≤ K k) (hu : Sign u) (hx : |x| ≤ 600)
    (hx' : 0.0001 ≤ sgn j*x) : 0.00009 ≤ sgn j*Cert.potential (K k) (2*u) x := by
  have he : |sgn j * Cert.potential (K k) (2*u) x - sgn j*x| =
      |Cert.potential (K k) (2*u) x-x| := by rw [← mul_sub,abs_mul,abs_sgn,one_mul]
  have h₁ := (abs_le.mp (le_refl _ : |sgn j * Cert.potential (K k) (2*u) x - sgn j*x| ≤ _)).1
  rw [he] at h₁
  rcases le_total |x| 1 with h|h
  · linarith only [h₁,hx',potential_diff hk hu h]
  have hl : |x| = sgn j*x := by
    have hp := abs_of_pos (show 0 < sgn j*x by linarith)
    rwa [abs_mul,abs_sgn,one_mul] at hp
  rcases le_total |x| 20 with h'|h'
  · linarith only [h₁,hl,h,potential_diff hk hu h']
  linarith only [h₁,hl,h',potential_diff hk hu hx]

theorem signed_entry (f : Field) (u : ℝ) (i : ℤ) (j : Bool) :
    sgn j * (entries u i f j).t = u*f i := by
  simp only [entries,mul_one]
  linear_combination u*f i*sgn_sq j

variable {r : ℝ}

private theorem even_residual {a x p q : ℝ} (hs : Sign u) (he : |u*a*x-p-q| ≤ r)
    (i : Bool) :
    |sgn i*a*x-(sgn i*u)*p-(sgn i*u)*q| ≤ r := by
  have ht := (Sign.sign i).mul hs
  rw [show sgn i*a*x-(sgn i*u)*p-(sgn i*u)*q =
      (sgn i*u)*(u*a*x-p-q) by linear_combination -(sgn i:ℝ)*a*x*hs.sq,abs_mul,ht.abs,one_mul]
  exact he

private theorem odd_residual {a x p q : ℝ} (he : |u*a*x-p-q| ≤ r) (i : Bool) :
    |sgn i*a*((sgn i*u)*x)-p-q| ≤ r := by
  rw [show sgn i*a*((sgn i*u)*x) = u*a*x by linear_combination u*a*x*sgn_sq i]
  exact he

theorem coeff_cap (hk : 1550 ≤ K k) (hu : Sign u) (x : ℝ) (b : Bool) :
    |sgn b * Cert.potential (K k) (2*u) x| ≤ M k - 2 := by
  have hp : 0 < K k := by linarith
  rw [abs_mul,abs_sgn,one_mul,M_eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,hu.abs,abs_mul,abs_of_pos hp]
  norm_num
  linarith only [mul_le_of_le_one_right hp.le (Real.abs_sin_le_one ((x-2*u)/K k))]

theorem Tracks.solution {p : Path} (t : Tracks k u z i p) (h : PeakField k z f)
    (hk : 1550 ≤ K k) (hu : Sign u) (hi : Direction i) (hx : |p.a| ≤ 600)
    (hx' : 0.0001 ≤ sgn j*p.a) :
    Cert.Solution (p.coeff (Cert.potential (K k) (2*u)) j) (entries u i f j) := by
  have he₁ := h.precise hi (n := 1) le_rfl (by decide)
  have he₂ := h.precise hi (n := 2) (by decide) (by decide)
  have he₃ := h.precise hi (n := 3) (by decide) (by decide)
  have he₄ := h.precise hi (n := 4) (by decide) le_rfl
  rw [t.fst,sub_self,mul_zero,h.1] at he₁
  rw [t.snd] at he₂
  rw [t.third] at he₃
  rw [t.last] at he₄
  have hm := (odd_residual he₁ j).trans (resid_le hk)
  have h₂' := even_residual hu he₂ j
  have h₃' := odd_residual he₃ j
  have h₄' := even_residual hu he₄ j
  refine ⟨?_,h.bound hi (by decide) (by decide),?_,h.bound hi (by decide) (by decide),
    ?_,hm,h₂'.trans (resid_le hk),h₃'.trans (resid_le hk),h₄'.trans (resid_le hk),?_,
    M k,by rw [M_eq]; linarith only [hk],coeff_cap hk hu _ _,coeff_cap hk hu _ _,
    coeff_cap hk hu _ _,odd_residual he₁ j,h₂',h₃'⟩
  · simp only [entries,abs_mul,abs_sgn,hu.abs,one_mul]
    simpa using h.bound hi (n := 1) (by decide) (by decide)
  · simp only [entries,abs_mul,abs_sgn,hu.abs,one_mul]
    exact h.bound hi (by decide) (by decide)
  · simp only [entries,abs_mul,abs_sgn,hu.abs,one_mul]
    exact h.bound hi (by decide) (by decide)
  have hlow := (abs_le.mp hm).1
  have h₂ := (abs_le.mp (h.bound hi (n := 2) (by decide) (by decide))).1
  have hp := potential_pos hk hu hx hx'
  by_contra! hr
  norm_num only [B,Int.cast_ofNat,entries] at hr
  norm_num only [ε,Int.reduceAdd] at hlow
  nlinarith only [hr,hlow,h₂,hp]

end StandardMapModerateThreshold.Charts

/-!
## From a physical peak to the common real certificate

The initial chart is read at times 0 and -1. The first positive-time
phase is forced by the geometry. Each arm then uses the same recurrence
and the same field estimate, including the cap at distance five.
-/

namespace StandardMapModerateThreshold.Charts

open Cert OAI.StandardMapEntropy

def loc (k u s r x a : ℝ) : Torus := (pt k u s x, pt k u r a)

def Matches (m : Mode) (δ b : ℝ) : Prop := match m with
  | .even t _ _ => δ = 1 ∧ b = sgn t
  | _ => δ = -1 ∧ b = 1

def armPath (g : ℝ → ℝ) (d x a δ b : ℝ) : Path :=
  let h := b*(g a-d)-δ*x
  let r := δ*b*(g h-d)-δ*a
  ⟨a,h,r,b*(g r-d)-δ*h⟩

variable {k u s r d b x a y c δ : ℝ} {j : ℕ} {g : ℝ → ℝ} {m : Mode} {f : Field}

theorem Matches.link (h : Matches m δ b) (hg : Geometry m g d x y a c) :
    c + δ*a = b*(g x-d) := by
  have ht := hg.links.1
  cases m <;> simp only [Matches,Link,sgn] at h ht <;> rw [h.1,h.2] <;>
    norm_num at ht ⊢ <;> linarith

theorem Matches.follows (h : Matches m δ b) (g : ℝ → ℝ) (d x a : ℝ) (l : Bool) :
    (armPath g d x a δ (if l then b else δ*b)).Follows m g d x l := by
  cases m <;> simp only [Matches] at h <;> rw [h.1,h.2] <;> cases l <;>
    simp [armPath,Path.Follows,sgn,sub_eq_add_neg,add_comm]

theorem prev (k : ℝ) (z : Torus) : q k z (-1) = z.2 := by
  simpa using q_pred k z 0

theorem Turn.forward (t : Turn k j u s r d b)
    (he : c+parity j*a = b*(phase (K k) (2*u) x-d)) :
    q k (loc k u s r x a) 1 = pt k u (parity j*r) c := by
  simpa [prev,loc] using (q_step k (loc k u s r x a) 0).trans (by
    rw [q_zero,show (0:ℤ)-1 = -1 by decide,prev]
    exact t.next_step he : _ = pt k u (parity j*r) c)

theorem Turn.arm (t : Turn k j u s r d b) {z : Torus} {i : ℤ} (hi : Direction i)
    (hx : q k z 0 = pt k u r x) (ha : q k z i = pt k u s a) :
    Tracks k u z i (armPath (phase (K k) (2*u)) d x a (parity j) b) :=
  t.tracks hi _ hx ha (sub_add_cancel _ _) (sub_add_cancel _ _) (sub_add_cancel _ _)

theorem PeakField.center {z : Torus} (h : PeakField k z f) (hk : 1550 ≤ K k)
    (hu : Sign u) (hs : Sign s) (hx : q k z 0 = pt k u s x) :
    |Cert.potential (K k) (2*u) x-u*f (-1)-u*f 1| ≤ ε := by
  have he := (h.2.2 0 (by decide) (by decide)).trans (resid_le hk)
  rw [residual,h.1,mul_one,v,hx,potential_at (by linarith : 0 < K k) hu hs,
    zero_sub,zero_add] at he
  rwa [← hu.cancel (Cert.potential _ _ _),← mul_sub,← mul_sub,abs_mul,hu.abs,one_mul]

theorem center_close (hk : 1550 ≤ K k) (hu : Sign u) (hx : |x| ≤ 2.0001) {w z : ℝ}
    (he : |Cert.potential (K k) (2*u) x-w-z| ≤ ε) :
    |x-w-z| ≤ 0.000006 := by
  have hd := potential_diff hk hu hx
  norm_num [ε] at he
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he,hd,le_abs_self (Cert.potential (K k) (2*u) x-x),
    neg_le_abs (Cert.potential (K k) (2*u) x-x)]

theorem center_scaled {i l : Bool} {w z : ℝ}
    (he : |x-sgn i*w-sgn l*z| ≤ 0.000006) :
    |B*x - sgn i*(B*w) - sgn l*(B*z)| ≤ 1 := by
  rw [mul_left_comm (sgn i:ℝ),mul_left_comm (sgn l:ℝ),← mul_sub,← mul_sub,
    abs_mul,abs_of_pos B_pos]
  exact (mul_le_mul_of_nonneg_left he B_pos.le).trans (by norm_num [B])

theorem Turn.sign (t : Turn k j u s r d b) : Sign b := by
  rw [t.multiplier]
  exact ((t.orientation.mul (parity_sign j)).mul t.previous).mul t.center

theorem phase_size (hk : 0 < K k) (hu : Sign u) {w : ℝ} (ha : |a| ≤ w) :
    |phase (K k) (2*u) a| ≤ (w+2)^2/2 := by
  have h' : |a-2*u| ≤ w+2 := (abs_sub _ _).trans
    (add_le_add ha (by rw [abs_mul,hu.abs]; norm_num))
  rw [abs_le]
  constructor
  · have hl := pow_le_pow_left₀ (abs_nonneg _) h' 2
    rw [sq_abs] at hl
    unfold phase
    linarith only [hl,sq_nonneg a,mul_nonneg (sq_nonneg (K k))
      (sub_nonneg.mpr (Real.cos_le_one ((a-2*u)/K k)))]
  apply (phase_upper hk _ _).trans
  have hl := pow_le_pow_left₀ (abs_nonneg a) (ha.trans
    (show w ≤ w+2 by linarith only)) 2
  rw [sq_abs] at hl
  linarith only [hl]

theorem Turn.early (t : Turn k j u s r d b) (hx : |x| ≤ 2.0001)
    (ha : |a| ≤ 600) (hd : |d| ≤ 1250) (i : Bool) :
    let p := armPath (phase (K k) (2*u)) d x a (parity j) b
    let c := p.coeff (Cert.potential (K k) (2*u)) i
    |c.w| ≤ 1602 ∧ |c.h| ≤ 190000 := by
  have hc (z : ℝ) : |Cert.potential (K k) (2*u) z| ≤ |z|+4 := by
    apply (abs_add_le _ _).trans
    have hm := mul_le_mul_of_nonneg_left (@Real.abs_sin_le_abs ((z-2*u)/K k)) t.K_pos.le
    rw [abs_div,abs_of_pos t.K_pos,mul_div_cancel₀ _ t.K_pos.ne'] at hm
    rw [abs_mul,t.orientation.abs,abs_mul,abs_of_pos t.K_pos]
    have hs := abs_sub z (2*u)
    rw [abs_mul,t.orientation.abs] at hs
    norm_num at hs ⊢
    linarith only [hs,hm]
  simp only [armPath,Path.coeff,abs_mul,abs_sgn,one_mul]
  refine ⟨(hc a).trans (by linarith only [ha]),(hc _).trans ?_⟩
  have hg := abs_sub (b*(phase (K k) (2*u) a-d)) (parity j*x)
  rw [abs_mul,t.sign.abs,one_mul,abs_mul,(parity_sign j).abs,one_mul] at hg
  linarith only [hg,abs_sub (phase (K k) (2*u) a) d,hd,hx,phase_size t.K_pos t.orientation ha]

theorem Turn.in_region (t : Turn k j u s r d b) (hk : 1550 ≤ K k)
    (hm : Matches m (parity j) b) (hx : |x| ≤ 2.0001)
    (hg : Geometry m (phase (K k) (2*u)) d x y a c)
    (ha : |a| ≤ 600) (hc : |c| ≤ 600)
    (hal : 0.0001 ≤ sgn m.leftSign*a) (hcl : 0.0001 ≤ sgn m.rightSign*c)
    (hz : loc k u s r x a ∈ R5 k) :
    (x,y) ∈ region m (phase (K k) (2*u)) (Cert.potential (K k) (2*u)) d := by
  obtain ⟨f,hf⟩ := hz
  change PeakField k _ f at hf
  have h₀ : q k (loc k u s r x a) 0 = pt k u s x := q_zero _ _
  have h₁ : q k (loc k u s r x a) (-1) = pt k u r a := prev _ _
  have h₂ := t.forward (hm.link hg)
  have hL := t.swap.arm (.inr rfl) h₀ h₁
  have hR := t.next.arm (.inl rfl) h₀ h₂
  have h : |Cert.potential (K k) (2*u) x - sgn m.leftSign*(entries u (-1) f m.leftSign).t -
      sgn m.rightSign*(entries u 1 f m.rightSign).t| ≤ ε := by
    rw [signed_entry,signed_entry]
    exact hf.center hk t.orientation t.center h₀
  have hd : |d| ≤ 1250 := by
    have he := abs_add_le c (parity j*a)
    rw [hm.link hg,abs_mul,t.sign.abs,one_mul,abs_mul,(parity_sign j).abs,one_mul] at he
    have hi := abs_sub (phase (K k) (2*u) x) (phase (K k) (2*u) x-d)
    rw [sub_sub_cancel] at hi
    linarith only [hi,he,phase_size t.K_pos t.orientation hx,ha,hc]
  exact ⟨⟨_,_,_,_,hx,hg,hm.follows _ _ _ _ true,hm.follows _ _ _ _ false,
    hL.solution hf hk t.orientation (.inr rfl) ha hal,
    hR.solution hf hk t.orientation (.inl rfl) hc hcl,
    t.swap.early hx ha hd _,t.next.early hx hc hd _,h,
    center_scaled (center_close hk t.orientation hx h)⟩⟩

end StandardMapModerateThreshold.Charts
