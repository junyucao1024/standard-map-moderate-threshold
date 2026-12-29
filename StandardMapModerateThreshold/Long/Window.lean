module

public import StandardMapModerateThreshold.Long.Greedy
public import StandardMapModerateThreshold.Comparison.Short

/-!
# Stationarity on half-open integer intervals
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Long

open Real Finset OAI.StandardMapEntropy
open MeasureTheory
local notation "μ₀" => OAI.StandardMapEntropy.area

def observe (k : ℝ) (f : Torus → ℝ) (z : Torus) (i : ℤ) := f (torusIter k i z)

variable {k : ℝ} {f : Torus → ℝ} {z : Torus} {a b : ℤ} {n : ℕ}

theorem obs_shift (k : ℝ) (f : Torus → ℝ) (z : Torus) (a i : ℤ) :
    observe k f (torusIter k a z) i = observe k f z (i+a) := by
  rw [observe,observe,torusIter_add]

theorem seg_observe (k : ℝ) (f : Torus → ℝ) (z : Torus) (a : ℤ) (n : ℕ) :
    seg (observe k f z) a (a+n) = Short.orbitSum k n f (torusIter k a z) := by
  rw [seg_range]
  refine sum_congr rfl fun i _ => ?_
  rw [add_comm,← obs_shift]
  rfl

theorem weight_shift (w k : ℝ) (z : Torus) (a i : ℤ) :
    rowWeight w k (torusIter k a z) i = rowWeight w k z (i+a) := by
  rw [rowWeight,rowWeight,v_shift]

theorem steps_shift (k : ℝ) (z : Torus) (a i : ℤ) :
    steps (productDistance k (torusIter k a z)) i = steps (productDistance k z) (i+a) := by
  rw [steps,steps,productDistance_shift,add_right_comm i]

theorem excess_eq_loss (k : ℝ) (z : Torus) (a : ℤ) (n : ℕ) :
    excess (productDistance k z) a (a+n) = loss k n (torusIter k a z) := by
  rw [excess,seg_range,loss,productDistance_shift,zero_add,add_comm (n:ℤ) a]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [steps,productDistance_shift,add_comm a,add_right_comm (i:ℤ)]

theorem excess_int (hk : 0 ≤ k) (a : ℤ) (n : ℕ) :
    Integrable (fun z => excess (productDistance k z) a (a+n)) μ₀ := by
  simp_rw [excess_eq_loss]
  exact (measurePreserving_torusIter k a).integrable_comp_of_integrable (loss_integrable hk n)

theorem excess_integral (hk : 0 ≤ k) (a : ℤ) (n : ℕ) :
    (∫ z, excess (productDistance k z) a (a+n) ∂μ₀) = (n:ℝ) * beta k n := by
  simp_rw [excess_eq_loss]
  rw [integral_torusIter,integrated_loss hk,beta_mul_length hk]

theorem excess_zero_int (hk : 0 ≤ k) (n : ℕ) :
    Integrable (fun z => excess (productDistance k z) 0 n) μ₀ := by
  simpa only [zero_add] using excess_int hk 0 n

theorem excess_zero_mean (hk : 0 ≤ k) (n : ℕ) :
    (∫ z, excess (productDistance k z) 0 n ∂μ₀) = (n:ℝ) * beta k n := by
  simpa only [zero_add] using excess_integral hk 0 n

/-- Integrability and the same first moment at every integer shift.
The index may be a row or a date between two consecutive rows. -/
structure Mean (X : Torus → ℤ → ℝ) (m : ℝ) : Prop where
  int : ∀ i, Integrable (fun z => X z i) μ₀
  value : ∀ i, (∫ z, X z i ∂μ₀) = m

variable {X Y : Torus → ℤ → ℝ} {m m' : ℝ}

theorem observed (k : ℝ) (hf : Integrable f μ₀) :
    Mean (observe k f) (∫ z, f z ∂μ₀) :=
  ⟨fun i => (measurePreserving_torusIter k i).integrable_comp_of_integrable hf,
   fun i => integral_torusIter k i f⟩

theorem Mean.translate (h : Mean X m) (a : ℤ) :
    Mean (fun z i => X z (i+a)) m := ⟨fun _ => h.int _,fun _ => h.value _⟩

theorem Mean.reverse (h : Mean X m) : Mean (fun z => backwards (X z)) m :=
  ⟨fun _ => h.int _,fun _ => h.value _⟩

theorem Mean.constant (w : ℝ) : Mean (fun _ _ => w) w := by
  exact ⟨fun _ => integrable_const _, fun _ => by simp⟩

theorem Mean.add (h : Mean X m) (g : Mean Y m') :
    Mean (fun z i => X z i + Y z i) (m+m') := by
  refine ⟨fun _ => (h.int _).add (g.int _),?_⟩
  intro i
  rw [integral_add (h.int _) (g.int _),h.value,g.value]

theorem Mean.sub (h : Mean X m) (g : Mean Y m') :
    Mean (fun z i => X z i - Y z i) (m-m') := by
  refine ⟨fun _ => (h.int _).sub (g.int _),?_⟩
  intro i
  rw [integral_sub (h.int _) (g.int _),h.value,g.value]

theorem Mean.mul (h : Mean X m) (w : ℝ) :
    Mean (fun z i => w*X z i) (w*m) := by
  refine ⟨fun i => (h.int i).const_mul _,?_⟩
  intro i
  rw [integral_const_mul,h.value]

theorem Mean.seg_int (h : Mean X m) (a b : ℤ) :
    Integrable (fun z => seg (X z) a b) μ₀ :=
  integrable_finsetSum (Ico a b) (f := fun i z => X z i) fun i _ => h.int i

theorem Mean.seg_value (h : Mean X m) (hab : a ≤ b) :
    (∫ z, seg (X z) a b ∂μ₀) = ((b:ℝ)-a)*m := by
  unfold seg
  rw [integral_finsetSum (Ico a b) (f := fun i z => X z i) (fun i _ => h.int i)]
  simp only [h.value]
  exact seg_const _ hab

theorem Mean.block (h : Mean X m) (n : ℕ) :
    Mean (fun z i => seg (X z) i (i+n)) (n*m) := by
  refine ⟨fun _ => h.seg_int _ _,?_⟩
  intro i
  rw [h.seg_value (show i ≤ i+n by omega)]
  simp

theorem excess_mean (hk : 0 ≤ k) (n : ℕ) :
    Mean (fun z i => excess (productDistance k z) i (i+n)) (n*beta k n) :=
  ⟨fun i => excess_int hk i n,fun i => excess_integral hk i n⟩

end StandardMapModerateThreshold.Long

/-!
## The exact expectation of a local arrival average
-/

namespace StandardMapModerateThreshold.Long

open Real Finset OAI.StandardMapEntropy
open MeasureTheory
local notation "μ₀" => OAI.StandardMapEntropy.area

def totalLoss (k : ℝ) (n : ℕ) := (n:ℝ)*beta k n

variable {k : ℝ} {d : Torus → ℤ → ℤ → ℝ} {R w : ℕ}
variable {X : Torus → ℤ → ℝ} {m : ℝ}

structure Process (k : ℝ) (d : Torus → ℤ → ℤ → ℝ) : Prop where
  path : ∀ z, Path (log (M k)) (d z)
  moment : ∀ n : ℕ, Mean (fun z i => excess (d z) i (i+n)) (totalLoss k n)

theorem process (hk : 1550 ≤ K k) : Process k (productDistance k) :=
  ⟨forward hk,excess_mean (kick_pos hk).le⟩

theorem Mean.reindex (h : Mean X m) (f : ℤ → ℤ) :
    Mean (fun z i => X z (f i)) m :=
  ⟨fun _ => h.int _,fun _ => h.value _⟩

theorem Process.reverse (h : Process k d) : Process k (fun z => flipPath (d z)) := by
  refine ⟨fun z => (h.path z).reverse,?_⟩
  intro n
  have he (z : Torus) (i : ℤ) :
      excess (flipPath (d z)) i (i+n) = excess (d z) (-(i+n)) (-(i+n)+n) := by
    rw [excess_reverse (h.path z),show -(i+n)+(n:ℤ) = -i by omega]
  simp_rw [he]
  exact (h.moment n).reindex (fun i => -(i+n))

theorem Process.arrival (h : Process k d) (j : ℕ) :
    Mean (fun z i => Long.recent (d z) i (j+1)) (totalLoss k (j+1) - totalLoss k j) := by
  have he (z : Torus) (i : ℤ) :
      Long.recent (d z) i (j+1) = excess (d z) (i-((j+1:ℕ):ℤ)) (i-((j+1:ℕ):ℤ)+((j+1:ℕ):ℤ)) -
        excess (d z) (i-((j+1:ℕ):ℤ)) (i-((j+1:ℕ):ℤ)+↑j) := by
    let a : ℤ := i - ((j+1:ℕ):ℤ)
    have ha : i = a + (j:ℤ) + 1 := by unfold a; omega
    rw [Long.recent,sub_add_cancel]
    change incoming (d z) a i = excess (d z) a i - excess (d z) a (a+j)
    nth_rw 1 2 [ha]
    rw [(h.path z).excess_step (show a ≤ a+j by omega)]
    abel
  simp_rw [he]
  exact ((h.moment (j+1)).sub (h.moment j)).reindex (fun i => i-((j+1:ℕ):ℤ))

theorem Process.window (h : Process k d) (R w : ℕ) :
    Mean (fun z i => localMean (d z) i (R+1) w)
      ((totalLoss k (R+w) - totalLoss k R) / w) := by
  have hr (j : ℕ) := h.arrival (R+j)
  have hi (i : ℤ) (j : ℕ) (_ : j ∈ range w) :
      Integrable (fun z => recent (d z) i (R+1+j)) μ₀ := by
    rw [add_right_comm R 1]
    exact (hr j).int i
  refine ⟨fun i => (integrable_finsetSum (range w) (hi i)).div_const _,?_⟩
  intro i
  unfold localMean
  rw [integral_div,integral_finsetSum (range w) (hi i)]
  congr 1
  have ha (j : ℕ) : (∫ z, recent (d z) i (R+1+j) ∂μ₀) =
      totalLoss k (R+(j+1)) - totalLoss k (R+j) := by
    rw [add_right_comm R 1,← add_assoc]
    exact (hr j).value i
  simp_rw [ha]
  simpa only [add_zero] using sum_range_sub (fun j => totalLoss k (R+j)) w

end StandardMapModerateThreshold.Long
