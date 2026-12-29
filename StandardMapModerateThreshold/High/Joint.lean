module

public import StandardMapModerateThreshold.High.Tally
public import StandardMapModerateThreshold.High.Observer

/-!
# Two stationary readings of the same rows
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long
open MeasureTheory
local notation "μ₀" => OAI.StandardMapEntropy.area

structure Rates where
  y : ℝ
  z : ℝ
  p : ℝ
  e : ℝ

def Rates.extra (m : Rates) := m.y + 0.61*m.z
def Rates.endCost (m : Rates) := 8000*m.p + (1 / 0.06)*(m.z+m.e)
def Rates.adequate (m : Rates) (c : ℝ) : Prop :=
  10^8*m.extra + 0.32*1.027*(10^8*m.endCost) ≤ c

structure Sample (k : ℝ) (d : Torus → ℤ → ℤ → ℝ) (w y z p e : Torus → ℤ → ℝ)
    (m : Rates) : Prop where
  law : Process k d
  reg : ∀ᵐ x ∂μ₀, Regular (log (M k)) (d x) (w x) (y x) (z x) (p x) (e x)
  ym : Mean y m.y
  zm : Mean z m.z
  pm : Mean p m.p
  em : Mean e m.e

variable {k c : ℝ} {d : Torus → ℤ → ℤ → ℝ} {w y z p e : Torus → ℤ → ℝ}
variable {m : Rates} {N : ℕ}

theorem Sample.reverse (h : Sample k d w y z p e m) :
    Sample k (fun x => flipPath (d x)) (fun x => backwards (w x))
      (fun x => backwards (y x)) (fun x => backwards (z x)) (fun x => backwards (p x))
      (fun x => backwards (e x)) m :=
  ⟨h.law.reverse,h.reg.mono (fun _ hx => hx.reverse),h.ym.reverse,h.zm.reverse,
    h.pm.reverse,h.em.reverse⟩

theorem Sample.endMean (h : Sample k d w y z p e m) :
    Mean (fun x => overhang (p x) (z x) (e x)) m.endCost :=
  (h.pm.mul _).add ((h.zm.add h.em).mul _)

theorem Sample.nonneg (h : Sample k d w y z p e m) : 0 ≤ m.endCost := by
  rw [← h.endMean.value 0]
  exact integral_nonneg_of_ae (h.reg.mono fun _ hx => hx.overhang_nn _)

def Rates.cost (m : Rates) (N : ℕ) := N*m.extra + 0.32*((N+8000:ℝ)*m.endCost)

theorem Sample.costMean (h : Sample k d w y z p e m) (N : ℕ) :
    Mean (fun x a => readCost (y x) (z x) (p x) (e x) a N) (m.cost N) := by
  have hs : Mean (fun x => surcharge (y x) (z x)) m.extra := h.ym.add (h.zm.mul _)
  have ht := (hs.block N).add ((h.endMean.block (N+8000)).mul 0.32)
  simp only [Nat.cast_add,Nat.cast_ofNat,← add_assoc] at ht
  exact ht

theorem Rates.cost_le (h : m.adequate c) (hp : 0 ≤ m.endCost) (hn : 300000 < N) :
    10^8*m.cost N ≤ N*c := by
  have hn' : (300000:ℝ) < N := by exact_mod_cast hn
  have he : (N+8000:ℝ)*m.endCost ≤ 1.027*N*m.endCost :=
    mul_le_mul_of_nonneg_right (by linarith only [hn']) hp
  have hf := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) N)
  unfold Rates.cost
  linarith only [he,hf]

def test (d : Torus → ℤ → ℤ → ℝ) (w : Torus → ℤ → ℝ) (a : ℤ) (j : ℕ) : Set Torus :=
  {x | admits (d x) (w x) a j}

def freq (d : Torus → ℤ → ℤ → ℝ) (w : Torus → ℤ → ℝ) (j : ℕ) := OAI.StandardMapEntropy.area.real (test d w 0 j)

theorem freq_mono (d : Torus → ℤ → ℤ → ℝ) (w : Torus → ℤ → ℝ) : Monotone (freq d w) := by
  intro i j hij
  refine measureReal_mono ?_
  rintro x ⟨l,hl,hl',hh⟩
  exact ⟨l,hl,hl'.trans (max_le_max le_rfl hij),hh⟩

structure Stationary (d : Torus → ℤ → ℤ → ℝ) (w : Torus → ℤ → ℝ) : Prop where
  meas : ∀ a j, MeasurableSet (test d w a j)
  eq : ∀ a j, OAI.StandardMapEntropy.area.real (test d w a j) = freq d w j

theorem Sample.marginal (h : Sample k d w y z p e m) (hs : Stationary d w)
    (hc : m.adequate c) (hn : 300000 < N) :
    10^8 * (∑ i ∈ range N, freq d w (N-i)) ≤ N*((x k N+c)/0.32) := by
  let A (i : ℕ) := test d w (0+i) (N-i)
  let f (i : ℕ) := (A i).indicator (1 : Torus → ℝ)
  have hi (i : ℕ) (_ : i ∈ range N) : Integrable (f i) μ₀ :=
    (integrable_const (1 : ℝ)).indicator (hs.meas _ _)
  have hi' := (h.law.moment N).add (h.costMean N)
  have hb : ∀ᵐ u ∂μ₀, 0.32 * (∑ i ∈ range N, f i u) ≤
      excess (d u) 0 (0+N) + readCost (y u) (z u) (p u) (e u) 0 N := by
    filter_upwards [h.reg] with u hu
    refine hu.tally 0 N (F := fun i => f i u) ?_ ?_
    · intro i
      by_cases hm : u ∈ A i <;> simp [f,hm]
    intro i _ hp
    by_contra hm
    have hh : u ∉ A i := hm
    simp [f,hh] at hp
  have hh := integral_mono_ae ((integrable_finsetSum (range N) hi).const_mul 0.32)
    (hi'.int 0) hb
  rw [integral_const_mul,integral_finsetSum _ hi,hi'.value] at hh
  have he (i : ℕ) : (∫ u, f i u ∂μ₀) = freq d w (N-i) :=
    (integral_indicator_one (hs.meas _ _)).trans (hs.eq _ _)
  simp_rw [he] at hh
  unfold x
  unfold totalLoss at hh
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 0.32)]
  linarith only [hh,Rates.cost_le hc h.nonneg hn]

end StandardMapModerateThreshold.High

/-!
## Translation invariance for the two stopped-length tests
-/

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long
open MeasureTheory

variable {k : ℝ} {d : Torus → ℤ → ℤ → ℝ} {w : Torus → ℤ → ℝ}

theorem stationary_of_shift (hd : ∀ a b, Continuous (fun x => d x a b))
    (hw : ∀ i, Continuous (fun x => w x i))
    (s : ℤ → ℤ)
    (hd' : ∀ a x i j, d (torusIter k (s a) x) i j = d x (i+a) (j+a))
    (hw' : ∀ a x i, w (torusIter k (s a) x) i = w x (i+a)) :
    Stationary d w := by
  have hm (a : ℤ) (j : ℕ) : MeasurableSet (test d w a j) := by
    have he : test d w a j = ⋃ l : ℕ, ⋃ (_ : 200 ≤ l ∧ l ≤ max 7999 j),
        {x | weak (d x) (w x) a l} := by
      ext x
      simp only [test,Set.mem_ofPred_eq,admits,Set.mem_iUnion,exists_prop,and_assoc]
    rw [he]
    refine MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => ?_
    exact (isClosed_le ((hd a _).sub (hd a _)) (continuous_const.mul
      (continuous_finsetSum (Ico (a+cut l) (a+l)) (fun i _ => hw i)))).measurableSet
  refine ⟨hm,?_⟩
  intro a j
  have he : test d w a j = torusIter k (s a) ⁻¹' test d w 0 j := by
    ext x
    have he' : w (torusIter k (s a) x) = fun i => w x (i+a) := funext (hw' a x)
    simp only [test,Set.mem_ofPred_eq,Set.mem_preimage,admits,weak,he',hd',seg_translate,
      zero_add,add_comm a]
  rw [he]
  exact (measurePreserving_torusIter k _).measureReal_preimage (hm _ _).nullMeasurableSet

def revDist (k : ℝ) (u : Torus) := flipPath (productDistance k u)
def revWeight (k : ℝ) (u : Torus) := backwards (rowWeight 5 k u)

theorem stationary (hk : 0 ≤ k) : Stationary (productDistance k) (rowWeight 5 k) :=
  stationary_of_shift (k := k) (continuous_productDistance k hk) (continuous_rowWeight 5 k)
    id (fun _ _ _ _ => productDistance_shift ..) (fun _ _ _ => weight_shift ..)

theorem stationary_rev (hk : 0 ≤ k) : Stationary (revDist k) (revWeight k) := by
  refine stationary_of_shift (k := k) (fun _ _ => continuous_productDistance k hk _ _)
    (fun _ => continuous_rowWeight 5 k _) Neg.neg ?_ ?_
  · intro a u i j
    rw [revDist,flipPath,productDistance_shift,revDist,flipPath,neg_add,neg_add]
  intro a u i
  rw [revWeight,backwards,weight_shift,revWeight,backwards]
  congr 1
  omega

end StandardMapModerateThreshold.High

/-!
## Independent stopping limits in the two readings
-/

namespace StandardMapModerateThreshold.High

open Real Finset OAI.StandardMapEntropy Long
open MeasureTheory

def good (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (a : ℤ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ 200 → 0.77*seg w a (a+i) ≤ d a (a+i)

def bad (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) (a : ℤ) (j : ℕ) : Prop :=
  ∃ l : ℕ, 200 ≤ l ∧ l ≤ max 7999 j ∧ d a (a+l) ≤ 0.60*seg w a (a+l)

def stop (d : Torus → ℤ → ℤ → ℝ) (w : Torus → ℤ → ℝ) (j : ℕ) : Set Torus :=
  {u | good (d u) (w u) 0 ∧ bad (d u) (w u) 0 j}

def joint (k : ℝ) (i j : ℕ) :=
  stop (productDistance k) (rowWeight 5 k) i ∩ stop (revDist k) (revWeight k) j

def Coupling (k : ℝ) : Prop :=
  ∀ i j, OAI.StandardMapEntropy.area.real (joint k i j) ≤
    1.04 * freq (revDist k) (revWeight k) j * freq (productDistance k) (rowWeight 5 k) i

variable {k : ℝ} {N t : ℕ} {u : Torus}

theorem stop_meas {d : Torus → ℤ → ℤ → ℝ} {w : Torus → ℤ → ℝ}
    (hd : ∀ a b, Continuous (fun x => d x a b))
    (hw : ∀ i, Continuous (fun x => w x i)) (j : ℕ) : MeasurableSet (stop d w j) := by
  have he : stop d w j =
      (⋂ i : ℕ, ⋂ (_ : 1 ≤ i ∧ i ≤ 200),
        {x | 0.77*seg (w x) 0 (0+i) ≤ d x 0 (0+i)}) ∩
      ⋃ l : ℕ, ⋃ (_ : 200 ≤ l ∧ l ≤ max 7999 j),
        {x | d x 0 (0+l) ≤ 0.60*seg (w x) 0 (0+l)} := by
    ext x
    simp only [stop,Set.mem_ofPred_eq,Set.mem_inter_iff,good,bad,Set.mem_iInter,
      Set.mem_iUnion,exists_prop,and_imp,and_assoc]
  rw [he]
  have hc (i : ℤ) : Continuous (fun x => seg (w x) 0 i) :=
    continuous_finsetSum _ (fun i _ => hw i)
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (isClosed_le (continuous_const.mul (hc _)) (hd 0 _)).measurableSet).inter
      (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
        (isClosed_le (hd 0 _) (continuous_const.mul (hc _))).measurableSet)

theorem joint_meas (hk : 0 ≤ k) (i j : ℕ) : MeasurableSet (joint k i j) :=
  (stop_meas (continuous_productDistance k hk) (continuous_rowWeight 5 k) i).inter
    (stop_meas (d := revDist k) (w := revWeight k)
      (fun _ _ => continuous_productDistance k hk _ _) (fun _ => continuous_rowWeight 5 k _) j)

theorem L_right (k : ℝ) (u : Torus) (a : ℤ) (i : ℕ) :
    L k u a (a+1*i) = seg (rowWeight 5 k (torusIter k a u)) 0 (0+i) := by
  have he : rowWeight 5 k (torusIter k a u) = fun j => rowWeight 5 k u (j+a) :=
    funext (weight_shift _ _ _ _)
  rw [he,seg_translate,zero_add,zero_add,add_comm (i:ℤ),L,one_mul,min_eq_left (by omega),
    max_eq_right (by omega)]
  rfl

theorem L_left (k : ℝ) (u : Torus) (a : ℤ) (i : ℕ) :
    L k u a (a+ -1*i) = seg (revWeight k (torusIter k a u)) 0 (0+i) := by
  have he : rowWeight 5 k (torusIter k a u) = fun j => rowWeight 5 k u (j+a) :=
    funext (weight_shift _ _ _ _)
  rw [revWeight,seg_rev,he,seg_translate,zero_add,neg_zero,zero_add,add_comm (-(i:ℤ)),L,
    neg_one_mul,min_eq_right (by omega),max_eq_left (by omega)]
  rfl

theorem d_right (k : ℝ) (u : Torus) (a : ℤ) (i : ℕ) :
    productDistance k u a (a+1*i) =
      productDistance k (torusIter k a u) 0 (0+i) := by
  rw [productDistance_shift,zero_add,zero_add,one_mul,add_comm a]

theorem d_left (k : ℝ) (u : Torus) (a : ℤ) (i : ℕ) :
    productDistance k u a (a+ -1*i) =
      revDist k (torusIter k a u) 0 (0+i) := by
  rw [revDist,flipPath,productDistance_shift,neg_zero,zero_add,zero_add,neg_one_mul,add_comm a]

theorem failure_subset (ht : t ≤ N) :
    doubleFailure k N t ⊆ torusIter k t ⁻¹' joint k (N-t) t := by
  rintro u ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  simp only [qualified,Set.mem_iInter,Set.mem_Icc,Set.mem_ofPred_eq] at h₁ h₃
  simp only [fails,Set.mem_iUnion,Set.mem_ofPred_eq,Set.mem_Icc,exists_prop] at h₂ h₄
  obtain ⟨r,⟨hr,hr'⟩,hr''⟩ := h₂
  obtain ⟨l,⟨hl,hl'⟩,hl''⟩ := h₄
  refine ⟨⟨?_,r,hr,?_,?_⟩,?_,l,hl,?_,?_⟩
  · intro i hi hi'
    rw [← d_right,← L_right]
    exact h₁ i ⟨hi,hi'⟩
  · rw [one_mul] at hr'
    omega
  · rw [← d_right,← L_right]
    exact hr''
  · intro i hi hi'
    rw [← d_left,← L_left]
    exact h₃ i ⟨hi,hi'⟩
  · rw [neg_one_mul] at hl'
    omega
  rw [← d_left,← L_left]
  exact hl''

theorem Coupling.at_date (h : Coupling k) (hk : 0 ≤ k) (ht : t ≤ N) :
    OAI.StandardMapEntropy.area.real (doubleFailure k N t) ≤
      1.04 * freq (revDist k) (revWeight k) t * freq (productDistance k) (rowWeight 5 k) (N-t) := by
  apply (measureReal_mono (failure_subset ht)).trans
  rw [(measurePreserving_torusIter k t).measureReal_preimage
    (joint_meas hk _ _).nullMeasurableSet]
  exact h _ _

end StandardMapModerateThreshold.High
