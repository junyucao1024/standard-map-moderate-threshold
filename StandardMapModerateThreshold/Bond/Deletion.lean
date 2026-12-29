module

public import StandardMapModerateThreshold.Bond.Basic

/-!
# A signed complex pivot controls the next inverse diagonal
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Bond

open Real Det MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x y z t a b L g w : ℝ}
variable {P Q : ℂ}

/-- The real part is controlled in units of the original diagonal,
including the sign. The imaginary endpoint terms are allowed. -/
structure Good (P : ℂ) (x a : ℝ) : Prop where
  nz : x ≠ 0
  prop : a ∈ Icc (0:ℝ) 1
  part : 0.8 - 0.6*a ≤ P.re / x

theorem Good.normal (hx : x ≠ 0) (hp : P.re = x) : Good P x 0 := by
  refine ⟨hx, ⟨le_rfl,zero_le_one⟩,?_⟩
  rw [hp, div_self hx]
  norm_num

theorem Good.pos (h : Good P x a) : 0 < P.re / x :=
  lt_of_lt_of_le (by linarith only [h.prop.2]) h.part

theorem Good.ne (h : Good P x a) : P ≠ 0 := by
  intro he
  have ht := h.pos
  rw [he,Complex.zero_re,zero_div] at ht
  exact lt_irrefl _ ht

theorem Good.inverse (h : Good P x a) :
    0 ≤ P⁻¹.re * x ∧ P⁻¹.re * x * (0.8-0.6*a) ≤ 1 := by
  have hx : 0 < P.re * x := by
    simpa [div_eq_mul_inv, sq, mul_assoc,h.nz] using mul_pos h.pos (sq_pos_of_ne_zero h.nz)
  have he : 0 < Complex.normSq P := Complex.normSq_pos.mpr h.ne
  rw [Complex.inv_re,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_one he]
  refine ⟨div_nonneg hx.le he.le, (mul_le_mul_of_nonneg_left h.part hx.le).trans ?_⟩
  rw [show P.re*x*(P.re/x)=P.re*P.re by field_simp [h.nz],Complex.normSq_apply]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

theorem Good.loss (h : Good P x a) (hz : z ≠ 0) (hq : Q.re = z - P⁻¹.re) :
    (1 - Q.re / z) * (0.8 - 0.6*a) ≤ max 0 (x*z)⁻¹ := by
  have he : 1 - Q.re / z = (x*z)⁻¹ * (P⁻¹.re*x) := by
    rw [hq]; field_simp [h.nz]; ring
  rw [he,mul_assoc]
  have hi := h.inverse
  by_cases hp : 0 ≤ (x*z)⁻¹
  · exact (mul_le_of_le_one_right hp hi.2).trans (le_max_right ..)
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp)
    (mul_nonneg hi.1 (by linarith only [h.prop.2]))).trans (le_max_left ..)

theorem Good.price (h : Good P x a) (hL : 7.3485 ≤ L) :
    log |x| / L ≤ log ‖P‖ / L + max 0 (-log (1-(1-P.re/x))/L) := by
  have hx : 0 < |x| := abs_pos.mpr h.nz
  have hi := log_le_log (mul_pos h.pos hx)
    (show P.re/x * |x| ≤ ‖P‖ by
      rw [← abs_of_pos h.pos, ← abs_mul, div_mul_cancel₀ _ h.nz]
      exact Complex.abs_re_le_norm P)
  rw [log_mul h.pos.ne' hx.ne'] at hi
  rw [sub_sub_cancel]
  refine le_trans ?_ (add_le_add_right (le_max_right ..) _)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hi]) (by linarith only [hL])

theorem small (hr : 0.125 < max 0 (x*z)⁻¹) : |x| ≤ 3 ∨ |z| ≤ 3 := by
  have hp : 0.125 < (x*z)⁻¹ := (lt_max_iff.mp hr).resolve_left (by norm_num)
  have hp' := inv_pos.mp (lt_trans (by norm_num : (0:ℝ)<0.125) hp)
  rw [← one_div,lt_div_iff₀ hp',← abs_of_pos hp',abs_mul] at hp
  by_contra! h
  have hi := mul_le_mul h.1.le h.2.le (by norm_num) (abs_nonneg _)
  linarith only [hi,hp]

theorem erase_cost (hL : 7.3485 ≤ L) (hx : x ≠ 0) (hx' : |x| ≤ 3) :
    log |x| / L ≤ 0.15 := by
  rw [div_le_iff₀ (show 0 < L by linarith only [hL])]
  linarith only [hL,log_le_log (abs_pos.mpr hx) hx',log_three_lt_d9]

/-- A deletion rule charges δ per row and reserves at most C at a pivot.
The same prefix argument applies to the full and truncated products. -/
structure Deletion (δ C : ℝ) (charge : ℝ → ℝ → ℝ) : Prop where
  nonneg (x z : ℝ) : 0 ≤ charge x z
  cap : 0 ≤ C
  erase : δ + 0.15 ≤ C
  step {x z a L y : ℝ} (hL : 7.3485 ≤ L) (ha : a ∈ Icc (0:ℝ) 1)
      (ht : y * (0.8 - 0.6*a) ≤ max 0 (x*z)⁻¹) :
      (0.125 < max 0 (x*z)⁻¹ ∧ C ≤ C*a+charge x z) ∨
      (y ≤ 0.8 ∧ C*ramp y + max 0 (-log (1-y)/L) ≤ C*a+charge x z)

variable {δ C : ℝ} {charge : ℝ → ℝ → ℝ}

/-- The first alternative permits erasing either the last or the new
diagonal. In the second alternative any excess in norm is left unused. -/
theorem advance (R : Deletion δ C charge) (hL : 7.3485 ≤ L) (h : Good P x a) (hz : z ≠ 0)
    (hq : Q.re = z - P⁻¹.re) (hg : g ≤ log |x| / L) (hw : w ≤ log |z| / L) :
    (C ≤ C*a+charge x z ∧ (g ≤ 0.15 ∨ w ≤ 0.15)) ∨
    (∃ b, Good Q z b ∧ C*b ≤ C*a + charge x z ∧
      w + C*b ≤ log ‖Q‖ / L + (C*a + charge x z)) := by
  rcases R.step hL h.prop (h.loss hz hq) with h'|⟨ht,h'⟩
  · exact .inl ⟨h'.2,(small h'.1).imp (fun t => hg.trans (erase_cost hL h.nz t))
      (fun t => hw.trans (erase_cost hL hz t))⟩
  have hf : Good Q z (ramp (1-Q.re/z)) := by
    refine ⟨hz,⟨ramp_nn,ramp_le ht⟩,?_⟩
    have hs : 1-Q.re/z-0.2 ≤ ramp (1-Q.re/z) * 0.6 :=
      (div_le_iff₀ (by norm_num : (0:ℝ)<0.6)).mp (le_max_right ..)
    linarith only [hs]
  refine .inr ⟨_,hf,(le_add_of_nonneg_right (le_max_left ..)).trans h',?_⟩
  linarith only [hw.trans (hf.price hL),h']

end StandardMapModerateThreshold.Bond

/-!
## Continuants of a variable principal minor
-/

namespace StandardMapModerateThreshold.Bond

open Real Det MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x t a L : ℝ} {i j m n : ℕ}
variable {S T : Finset (Fin n)} {u : ℕ → ℝ}

def cont (u : ℕ → ℝ) (T : Finset (Fin n)) (m : ℕ) :=
  (tri (kept T (diag u n)) (link T) m).det

theorem cont_insert {i : Fin n} (hi : m ≤ i.val) :
    cont u (insert i T) m = cont u T m := by
  unfold cont
  congr 1
  ext j k
  have hj : j.val ≠ i.val := (j.isLt.trans_le hi).ne
  have hk : k.val ≠ i.val := (k.isLt.trans_le hi).ne
  simp only [tri,Matrix.of_apply,kept,link,rows,Finset.image_insert,Finset.mem_insert,hj,hk,
    false_or]
  split
  · rfl
  split
  · next he => simp only [he,hj,false_or]
  split
  · next he => simp only [he,hk,false_or]
  rfl

theorem cont_idle (hi : m ∉ rows T) : cont u T (m+1) = cont u T m := by
  cases m with
  | zero => unfold cont; rw [tri_one,tri_zero,kept,ite_eq_right hi]
  | succ m => simp [cont,tri_step,kept,link,hi]

theorem cont_start {i : Fin n} (he : i.val = m)
    (hi : ∀ j, m = j+1 → j ∉ rows T) :
    cont u (insert i T) (m+1) = diag u n m * cont u T m := by
  have hp : m ∈ rows (insert i T) := he ▸ (mem_rows i).mpr (Finset.mem_insert_self ..)
  cases m with
  | zero => unfold cont; rw [tri_one,tri_zero,kept,ite_eq_left hp,mul_one]
  | succ m =>
    have ht : m ∉ rows (insert i T) := by
      rw [rows, Finset.image_insert, Finset.mem_insert, he]
      exact not_or.mpr ⟨by omega,hi m rfl⟩
    rw [← cont_insert he.ge]
    simp [cont,tri_step,link,kept,hp,ht]

theorem cont_pair {i : Fin n} (he : i.val = m+1) (hi : m ∈ rows T) :
    cont u (insert i T) (m+2) = diag u n (m+1) * cont u T (m+1) - cont u T m := by
  have hp : m+1 ∈ rows (insert i T) := he ▸ (mem_rows i).mpr (Finset.mem_insert_self ..)
  have ht : m ∈ rows (insert i T) := by rw [rows,Finset.image_insert]; exact Finset.mem_insert_of_mem hi
  rw [← cont_insert (u := u) (T := T) (m := m) (i := i) (by omega),← cont_insert he.ge]
  simp [cont,tri_step,link,kept,hp,ht]

/-- A feasible prefix. At the right boundary we retain a second prefix,
one place shorter, as an alternative when the next pivot is small. -/
structure Pack (u : ℕ → ℝ) (S : Finset (Fin n)) (m : ℕ) where
  T : Finset (Fin n)
  sub : T ⊆ S
  lt : ∀ i ∈ T, i.val < m
  nz : cont u T m ≠ 0

namespace Pack

variable {δ : ℝ}

def D (A : Pack u S m) := cont u A.T m
def score (A : Pack u S m) (δ L : ℝ) := δ * (A.T.card : ℝ) + log ‖A.D‖ / L

theorem out (A : Pack u S m) : m ∉ rows A.T := by
  intro hm
  obtain ⟨i,hi,h⟩ := Finset.mem_image.mp hm
  exact (A.lt i hi).ne h

def skip (A : Pack u S m) : Pack u S (m+1) where
  T := A.T
  sub := A.sub
  lt i hi := (A.lt i hi).trans (Nat.lt_succ_self _)
  nz := by rw [cont_idle A.out]; exact A.nz

theorem skip_value (A : Pack u S m) : A.skip.score δ L = A.score δ L := by
  unfold score D skip
  exact congrArg (fun x : ℂ => δ * (A.T.card : ℝ) + log ‖x‖ / L) (cont_idle A.out)

def append (A : Pack u S m) (i : Fin n) (hi : i ∈ S) (he : i.val = m)
    {P : ℂ} (hp : P ≠ 0) (h : cont u (insert i A.T) (m+1) = P * A.D) :
    Pack u S (m+1) where
  T := insert i A.T
  sub := Finset.insert_subset hi A.sub
  lt j hj := by
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact he ▸ Nat.lt_succ_self _
    exact (A.lt j hj).trans (Nat.lt_succ_self _)
  nz := h ▸ mul_ne_zero hp A.nz

theorem append_value (A : Pack u S m) (i : Fin n) (hi : i ∈ S) (he : i.val = m)
    {P : ℂ} (hp : P ≠ 0) (h : cont u (insert i A.T) (m+1) = P * A.D) :
    (A.append i hi he hp h).score δ L = A.score δ L + δ + log ‖P‖ / L := by
  have hn : i ∉ A.T := fun t => (A.lt i t).ne he
  change δ * ((insert i A.T).card : ℝ) + log ‖cont u (insert i A.T) (m+1)‖ / L = _
  rw [Finset.card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,h,norm_mul,
    log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr (show A.D ≠ 0 from A.nz)),score]
  ring

end Pack

end StandardMapModerateThreshold.Bond

/-!
## One-row backup for adaptive deletion
-/

namespace StandardMapModerateThreshold.Bond

open Real Det MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {a b L : ℝ} {i j m n : ℕ}
variable {S T : Finset (Fin n)} {u f : ℕ → ℝ} {F : ℝ} {P : ℂ}
variable {δ C : ℝ} {charge : ℝ → ℝ → ℝ}

inductive Ready (δ C : ℝ) (u f : ℕ → ℝ) (S : Finset (Fin n)) (L : ℝ) : ℕ → ℝ → Prop
| idle {m : ℕ} {F : ℝ} (A : Pack u S m) (off : ∀ j, m = j+1 → j ∉ rows A.T)
    (credit : F ≤ A.score δ L) : Ready δ C u f S L m F
| busy {m : ℕ} {F a : ℝ} {P : ℂ} (A : Pack u S (m+1)) (R : Pack u S m)
    (onRow : m ∈ rows A.T) (pivot : A.D = P * R.D) (prev : cont u A.T m = R.D)
    (good : Good P (u (m+1)) a) (paid : f m ≤ log |u (m+1)| / L)
    (credit : F+C*a ≤ A.score δ L) (reserve : F+C*a ≤ R.score δ L + δ + f m) :
    Ready δ C u f S L (m+1) F

theorem Ready.outcome (h : Ready δ C u f S L m F) (hc : 0 ≤ C) : ∃ A : Pack u S m, F ≤ A.score δ L := by
  cases h with
  | idle A _ c => exact ⟨A,c⟩
  | busy A _ _ _ _ good _ c _ => exact ⟨A,le_trans (le_add_of_nonneg_right
      (mul_nonneg hc good.prop.1)) c⟩

theorem Ready.drop (A : Pack u S m) (h : F ≤ A.score δ L) : Ready δ C u f S L (m+1) F := by
  refine .idle A.skip ?_ ((A.skip_value (δ:=δ) (L:=L)).symm ▸ h)
  intro j hj
  cases Nat.succ.inj hj
  exact A.out

theorem Ready.extend (A : Pack u S m) (i : Fin n) (hi : i ∈ S) (he : i.val = m)
    (hp : Good P (u (m+1)) a)
    (h : cont u (insert i A.T) (m+1) = P * A.D)
    (hpay : f m ≤ log |u (m+1)| / L)
    (hc : F+C*a ≤ A.score δ L + δ + log ‖P‖ / L)
    (hr : F+C*a ≤ A.score δ L + δ + f m) : Ready δ C u f S L (m+1) F := by
  refine .busy (A.append i hi he hp.ne h) A ?_ h (cont_insert he.ge) hp hpay ?_ hr
  · exact he ▸ (mem_rows i (T := insert i A.T)).mpr (Finset.mem_insert_self ..)
  rw [Pack.append_value]
  exact hc

theorem diag_re : (diag u n m).re = u (m+1) := by
  unfold diag leftDiag
  split <;> split <;> simp

theorem Ready.start (hL : 7.3485 ≤ L) (A : Pack u S m)
    (i : Fin n) (hi : i ∈ S) (he : i.val = m) (off : ∀ j, m = j+1 → j ∉ rows A.T)
    (hu : u (m+1) ≠ 0) (hpay : f m ≤ log |u (m+1)| / L)
    (hc : F ≤ A.score δ L + δ + f m) : Ready δ C u f S L (m+1) F := by
  refine .extend A i hi he (Good.normal hu diag_re) (cont_start he off) hpay ?_ (by simpa using hc)
  rw [mul_zero, add_zero]
  exact hc.trans (add_le_add_right (hpay.trans (div_le_div_of_nonneg_right
    (log_le_log (abs_pos.mpr hu)
      (by rw [← diag_re (n := n) (u := u) (m := m)]; exact Complex.abs_re_le_norm _)) (by linarith only [hL]))) _)

theorem Ready.restart (hL : 7.3485 ≤ L) (R : Pack u S m)
    (i : Fin n) (hi : i ∈ S) (he : i.val = m+1)
    (hu : u (m+2) ≠ 0) (hpay : f (m+1) ≤ log |u (m+2)| / L)
    (hc : F ≤ R.score δ L + δ + f (m+1)) : Ready δ C u f S L (m+2) F := by
  refine .start hL R.skip i hi he ?_ hu hpay ?_
  · intro j hj
    cases Nat.succ.inj hj
    exact R.out
  rwa [Pack.skip_value]

private theorem pair_eq (A : Pack u S (m+1)) (R : Pack u S m) (i : Fin n)
    (he : i.val = m+1) (hi : m ∈ rows A.T) (hp : A.D = P * R.D)
    (hq : cont u A.T m = R.D) (hn : P ≠ 0) :
    cont u (insert i A.T) (m+2) = (diag u n (m+1) - P⁻¹) * A.D := by
  rw [cont_pair he hi,hq,sub_mul]
  change diag u n (m+1) * A.D - R.D = _
  rw [hp,inv_mul_cancel_left₀ hn]

theorem Ready.next (h : Ready δ C u f S L m F) (rule : Deletion δ C charge) (hL : 7.3485 ≤ L) (i : Fin n)
    (hi : i ∈ S) (he : i.val = m) (hu : u (m+1) ≠ 0)
    (hw : f m ≤ log |u (m+1)| / L) :
    Ready δ C u f S L (m+1) (F + (δ + f m) - charge (u m) (u (m+1))) := by
  cases h with
  | idle A off hc =>
    exact .start hL A i hi he off hu hw (by linarith only [hc, rule.nonneg (u m) (u (m+1))])
  | @busy m F a P A R onRow pivot prev good paid credit reserve =>
    have hr : (diag u n (m+1) - P⁻¹).re = u (m+2) - P⁻¹.re := by rw [Complex.sub_re,diag_re]
    rcases advance rule hL good hu hr paid hw with ⟨ht,hg|hg⟩ | ⟨b,good',hb,hc⟩
    · exact .restart hL R i hi he hu hw (by linarith only [reserve,hg,ht,rule.erase])
    · exact .drop A (by linarith only [credit,hg,ht,rule.erase])
    exact .extend A i hi he good' (pair_eq A R i he onRow pivot prev good.ne) hw
      (by linarith only [credit,hc]) (by linarith only [credit,hb])

end StandardMapModerateThreshold.Bond

/-!
## Signed bond estimate on all stable column sets
-/

namespace StandardMapModerateThreshold.Bond

open Real Det MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {r L g d : ℝ} {i j m n : ℕ}
variable {S T : Finset (Fin n)} {u f : ℕ → ℝ}
variable {δ C : ℝ} {charge : ℝ → ℝ → ℝ}

def charges (charge : ℝ → ℝ → ℝ) (u : ℕ → ℝ) (m : ℕ) :=
  ∑ j ∈ Finset.range m, charge (u j) (u (j+1))

def Rows (δ : ℝ) (u f : ℕ → ℝ) (n : ℕ) (L : ℝ) : Prop :=
  ∀ j < n, -δ < f j → u (j+1) ≠ 0 ∧ f j ≤ log |u (j+1)| / L

theorem generate (R : Deletion δ C charge) (hL : 7.3485 ≤ L) (hf : Rows δ u f n L) (hm : m ≤ n) :
    Ready δ C u f S L m ((∑ j ∈ Finset.range m, amount S (fun i => δ+f i) j) - charges charge u m) := by
  induction m with
  | zero =>
    let A : Pack u S 0 := ⟨∅, Finset.empty_subset _, by simp, by simp [cont]⟩
    refine .idle A (by omega) ?_
    simp [A,Pack.score,Pack.D,cont,charges]
  | succ m ih =>
    have h := ih (by omega)
    rw [Finset.sum_range_succ,charges,Finset.sum_range_succ,
      show ∀ c d e g : ℝ, c + d - (e + g) = c - e + d - g by intros; ring]
    let i : Fin n := ⟨m,hm⟩
    by_cases hi : m ∈ rows S
    · rw [amount,ite_eq_left hi]
      rcases le_or_gt (f m) (-δ) with hw|hw
      · obtain ⟨A,hc⟩ := h.outcome R.cap
        unfold charges at hc
        exact .drop A (by linarith only [hc,hw,R.nonneg (u m) (u (m+1))])
      obtain ⟨hu,hp⟩ := hf m hm hw
      exact h.next R hL i ((mem_rows i).mp hi) rfl hu hp
    rw [amount,ite_eq_right hi,add_zero]
    obtain ⟨A,hc⟩ := h.outcome R.cap
    exact .drop A ((sub_le_self _ (R.nonneg _ _)).trans hc)

theorem selected (R : Deletion δ C charge) (hL : 7.3485 ≤ L) (hf : Rows δ u f n L) (S : Finset (Fin n)) :
    ∃ A : Pack u S n, (∑ i ∈ S, f i.val) + δ * (S.card : ℝ) - charges charge u n ≤ A.score δ L := by
  have h := generate R hL hf (S := S) le_rfl
  rw [amount_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm,add_comm] at h
  exact h.outcome R.cap

theorem stable (R : Deletion δ C charge) (hL : 7.3485 ≤ L) (hf : Rows δ u f n L)
    (hc : IsUnit (segment u n)) (hr : 0 < r) (he : log r / L = -δ)
    (hs : Stable (segment u n) S r) :
    ∑ i ∈ S, f i.val ≤ log (vol (segment u n) S) / L + charges charge u n := by
  obtain ⟨A,ha⟩ := selected R hL hf S
  have hL' : 0 < L := by linarith only [hL]
  have h := delete_more hc hr hL' hs A.sub
  rw [he,Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset A.sub,
    Nat.cast_sub (Finset.card_le_card A.sub)] at h
  have hd : ‖A.D‖ ≤ vol (segment u n) A.T := by
    have ht := principal_le hc A.T
    rw [cut_segment] at ht
    exact ht
  have ht := div_le_div_of_nonneg_right (log_le_log (norm_pos_iff.mpr
    (show A.D ≠ 0 from A.nz)) hd) hL'.le
  unfold Pack.score at ha
  linarith only [h,ht,ha]

theorem signed_lower (R : Deletion δ C charge) (hn : 0 < n) (hL : 7.3485 ≤ L) (hf : Rows δ u f n L)
    (hr : 0 < r) (he : log r / L = -δ)
    (hd : ∀ (i : Fin n) δ c, Pivot (segment u n) i δ c → δ < r → f i.val ≤ log δ / L) :
    ∑ j ∈ Finset.range n, f j ≤ log ‖(segment u n).det‖ / L + charges charge u n := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hc := segment_unit u hn
  exact delete_small hc (fun i => f i.val) hd (fun _ => stable R hL hf hc hr he)

end StandardMapModerateThreshold.Bond

/-!
## Conjugate cancellation at a nearby endpoint
-/

namespace StandardMapModerateThreshold.Bond

open Real Det MeasureTheory Set Filter
open scoped Topology ENNReal

variable {x y L d : ℝ}

open scoped ComplexConjugate
open Complex

private theorem bound_im (x y : ℝ) (P : ℂ) (hx : ‖P‖ ≤ 1)
    (h : ‖((x:ℂ) - y*I)*P - 1‖ ≤ d) :
    |P.im| ≤ |y| * ‖P‖^2 + d := by
  have hb := Complex.abs_im_le_norm ((((x:ℂ) - y*I)*P - 1) * conj P)
  rw [norm_mul, Complex.norm_conj] at hb
  have hi := hb.trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans h)
  rw [sub_mul,mul_assoc,mul_conj,one_mul,sub_im,mul_im,ofReal_im,mul_zero,zero_add,
    sub_im,ofReal_im,mul_im,ofReal_re,I_im,mul_one,ofReal_im,zero_mul,add_zero,
    zero_sub,ofReal_re,conj_im,neg_mul,sub_neg_eq_add,neg_add_eq_sub] at hi
  have hm := abs_sub_le P.im (y*normSq P) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (Complex.normSq_nonneg _)] at hm
  rw [Complex.sq_norm,add_comm]
  exact hm.trans (add_le_add hi le_rfl)

theorem im_first {P : ℂ} (hx : ‖P‖ ≤ 1) (he : ‖P‖^2 ≤ 762*d)
    (h : ‖(x : ℂ)*P - I*P - 1‖ ≤ d) : |P.im| ≤ 763*d := by
  have ht := bound_im x 1 P hx (d := d) (by simpa [sub_mul] using h)
  rw [abs_one,one_mul] at ht
  linarith only [he,ht]

theorem im_second {P Q : ℂ} (hx : ‖P‖ ≤ 1) (he : ‖P‖^2 ≤ 762*d)
    (h : ‖(x:ℂ)*P - I*P - Q‖ ≤ d) (h' : ‖(y:ℂ)*Q - P - 1‖ ≤ d)
    (hy : |y| ≤ L) (hL : 1 ≤ L) : |P.im| ≤ 764*L*d := by
  have hd : 0 ≤ d := (norm_nonneg _).trans h
  have ht : ‖((((y*x-1:ℝ) : ℂ) - y*I)*P - 1)‖ ≤ L*d+d := by
    rw [ofReal_sub,ofReal_one,ofReal_mul,
      show ((y:ℂ)*x-1-y*I)*P-1 = y*((x:ℂ)*P-I*P-Q) + ((y:ℂ)*Q-P-1) by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_real,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul hy h (norm_nonneg _) ((abs_nonneg _).trans hy)) h'
  apply (bound_im _ _ P hx ht).trans
  linarith only [mul_le_mul hy he (sq_nonneg _) ((abs_nonneg _).trans hy),
    mul_le_mul_of_nonneg_right hL hd]

end StandardMapModerateThreshold.Bond
