module

public import StandardMapModerateThreshold.Long.Window

/-!
# First moments of nonstationary quantities
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Long

open Real Finset OAI.StandardMapEntropy
open MeasureTheory
local notation "μ₀" => OAI.StandardMapEntropy.area

structure Expectation (f : Torus → ℝ) (m : ℝ) : Prop where
  int : Integrable f μ₀
  value : (∫ z, f z ∂μ₀) = m

variable {X : Torus → ℤ → ℝ} {f g : Torus → ℝ} {m m' k : ℝ} {a b : ℤ}

theorem Expectation.add (h : Expectation f m) (h' : Expectation g m') :
    Expectation (fun z => f z + g z) (m+m') :=
  ⟨h.int.add h'.int, by rw [integral_add h.int h'.int,h.value,h'.value]⟩

theorem Expectation.sub (h : Expectation f m) (h' : Expectation g m') :
    Expectation (fun z => f z - g z) (m-m') :=
  ⟨h.int.sub h'.int, by rw [integral_sub h.int h'.int,h.value,h'.value]⟩

theorem Expectation.mul (h : Expectation f m) (r : ℝ) :
    Expectation (fun z => r*f z) (r*m) :=
  ⟨h.int.const_mul _,by rw [integral_const_mul,h.value]⟩

theorem Expectation.const (r : ℝ) : Expectation (fun _ => r) r :=
  ⟨integrable_const _,by simp⟩

theorem Expectation.le (h : Expectation f m) (h' : Expectation g m') (he : f ≤ᵐ[μ₀] g) :
    m ≤ m' := h.value.symm.le.trans ((integral_mono_ae h.int h'.int he).trans h'.value.le)

theorem Expectation.nn (h : Expectation f m) (he : ∀ᵐ z ∂μ₀, 0 ≤ f z) : 0 ≤ m :=
  (integral_nonneg_of_ae he).trans h.value.le

theorem Mean.on (h : Mean X m) (hab : a ≤ b) :
    Expectation (fun z => seg (X z) a b) (((b:ℝ)-a)*m) :=
  ⟨h.seg_int _ _,h.seg_value hab⟩

theorem Mean.start (h : Mean X m) (n : ℕ) :
    Expectation (fun z => seg (X z) 0 n) (n*m) := by
  simpa only [Int.cast_natCast,Int.cast_zero,sub_zero] using h.on (by omega : 0 ≤ (n:ℤ))

theorem Mean.at_date (h : Mean X m) (a : ℤ) : Expectation (fun z => X z a) m :=
  ⟨h.int a,h.value a⟩

theorem loss_exp (hk : 0 ≤ k) (n : ℕ) :
    Expectation (fun z => excess (productDistance k z) 0 n) (totalLoss k n) :=
  ⟨excess_zero_int hk n,excess_zero_mean hk n⟩

theorem total_nn (hk : 0 ≤ k) (n : ℕ) : 0 ≤ totalLoss k n :=
  mul_nonneg (Nat.cast_nonneg _) (beta_bounds hk n).1

theorem total_mono (hk : 1550 ≤ K k) : Monotone (totalLoss k) := by
  have hl := (kick_pos hk).le
  intro i j hij
  exact (loss_exp hl i).le (loss_exp hl j) (Filter.Eventually.of_forall
    (fun z => (forward hk z).loss.sub le_rfl (by omega) (by omega)))

end StandardMapModerateThreshold.Long
