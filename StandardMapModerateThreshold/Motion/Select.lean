module

public import StandardMapModerateThreshold.Motion.Reading

/-!
# Borel restrictions for the parameter choices
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy
open Complex (I)
open High MeasureTheory
local notation "μ₀" => OAI.StandardMapEntropy.area

def clear (k : ℝ) (j : ℕ) (τ : ℝ) :=
  {u | Selected (base k) (tape k u) (max 7999 j) τ}

def kept (k : ℝ) (j : ℕ) (τ t : ℝ) :=
  {u | ∃ n, n ≤ max 7999 j ∧ First (base k) (tape k u) τ n ∧ Retained (tape k u) t n}

structure Params where
  j : ℕ
  τ : ℝ
  t : ℝ
  range : τ ∈ Set.Icc (0.605:ℝ) 0.609

def valid (k : ℝ) (p : Params) := start k p.j ∩ clear k p.j p.τ ∩ kept k p.j p.τ p.t

def piece (k : ℝ) (p : Params) (n : ℕ) :=
  valid k p ∩ {u | First (base k) (tape k u) p.τ n}

variable {k τ t : ℝ} {u : Torus} {p : Params} {j n : ℕ}

theorem target_reverse (hk : 10000 ≤ K k) (j : ℕ) :
    freq (revDist k) (revWeight k) j = (μ₀).real (target k j) := by
  rw [freq,target_eq hk]
  exact (Measure.measurePreserving_swap (μ := volume) (ν := volume)).measureReal_preimage
    (target_meas hk j).nullMeasurableSet

theorem start_meas (hk : 10000 ≤ K k) (j : ℕ) : MeasurableSet (start k j) := by
  have he : start k j = stop (productDistance k) (rowWeight 5 k) j := by
    ext u; exact (forward hk u).begins
  rw [he]
  exact stop_meas (continuous_productDistance k (kick_pos (by linarith only [hk])).le)
    (continuous_rowWeight 5 k) j

theorem score_cont (k τ : ℝ) (i : ℕ) :
    Continuous (fun u => score (base k) (tape k u) τ i) :=
  ((spanSize_cont (tape_cont k) _ _).sub (spanSize_cont (tape_cont k) _ _)).sub
    (continuous_const.mul ((acc_cont (clip_cont (tape_cont k) _ ) _).sub
      (acc_cont (clip_cont (tape_cont k) _) _)))

theorem clear_meas (k : ℝ) (j : ℕ) (τ : ℝ) : MeasurableSet (clear k j τ) := by
  unfold clear Selected
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (isOpen_lt continuous_const (score_cont k τ l).abs).measurableSet

theorem first_meas (k τ : ℝ) (n : ℕ) :
    MeasurableSet {u | First (base k) (tape k u) τ n} := by
  by_cases hn : 200 ≤ n
  · have he : {u | First (base k) (tape k u) τ n} =
        {u | score (base k) (tape k u) τ n ≤ 0} ∩
          {u | ∀ j, 200 ≤ j → j < n → 0 < score (base k) (tape k u) τ j} :=
      Set.ext fun _ => ⟨fun h => ⟨h.hit,h.prior⟩,fun h => ⟨hn,h.1,h.2⟩⟩
    rw [he]
    simp only [Set.ofPred_forall]
    exact (isClosed_le (score_cont k τ n) continuous_const).measurableSet.inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        (isOpen_lt continuous_const (score_cont k τ i)).measurableSet)
  rw [show {u | First (base k) (tape k u) τ n} = ∅ from Set.eq_empty_of_forall_notMem (fun _ h => hn (First.long h))]
  exact MeasurableSet.empty

theorem retained_meas (k t : ℝ) (n : ℕ) :
    MeasurableSet {u | Retained (tape k u) t n} := by
  by_cases ht : |t| ≤ 1
  · have he : {u | Retained (tape k u) t n} =
        {u | 0.00099 * ‖A (tape k u) n‖ ≤ |B (tape k u) t n|} :=
      Set.ext fun _ => ⟨fun h => Retained.lower h,fun h => ⟨ht,h⟩⟩
    rw [he]
    have h₁ := rows_cont (tape_cont k) n
    exact (isClosed_le (continuous_const.mul
      (h₁.1.sub ((continuous_const (y := I)).mul h₁.2)).norm)
      (B_cont (tape_cont k) t n).abs).measurableSet
  rw [show {u | Retained (tape k u) t n} = ∅ from Set.eq_empty_of_forall_notMem (fun _ h => ht (Retained.unit h))]
  exact MeasurableSet.empty

theorem kept_meas (k : ℝ) (j : ℕ) (τ t : ℝ) : MeasurableSet (kept k j τ t) := by
  have he : kept k j τ t = ⋃ n : ℕ, ⋃ (_ : n ≤ max 7999 j),
      {u | First (base k) (tape k u) τ n} ∩ {u | Retained (tape k u) t n} := by
    ext
    simp only [kept,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,exists_prop]
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (first_meas _ _ _).inter (retained_meas _ _ _)

theorem valid_meas (hk : 10000 ≤ K k) (p : Params) : MeasurableSet (valid k p) :=
  ((start_meas hk _).inter (clear_meas _ _ _)).inter (kept_meas _ _ _ _)

theorem in_piece (h : u ∈ valid k p) : ∃ n, n ≤ max 7999 p.j ∧ u ∈ piece k p n := by
  obtain ⟨n,hn,hf,_⟩ := h.2
  exact ⟨n,hn,h,hf⟩

theorem piece_spec (h : u ∈ piece k p n) :
    n ≤ max 7999 p.j ∧ Retained (tape k u) p.t n := by
  obtain ⟨l,hl,hf,ht⟩ := h.1.2
  rw [First.unique h.2 hf]
  exact ⟨hl,ht⟩

theorem piece_growth (hk : 10000 ≤ K k) (h : u ∈ piece k p n) :
    Growth (base k) (tape k u) (clip (base k) (tape k u)) n :=
  Begins.growth h.1.1.1 (reading_rows hk u) p.range.1 h.2

theorem piece_system (hk : 10000 ≤ K k) (h : u ∈ piece k p n) :
    System k (base k) (tape k u) (clip (base k) (tape k u)) p.t n :=
  ⟨piece_growth hk h,(piece_spec h).2,(kick_pos (by linarith only [hk])).le,(exp_base hk).symm⟩

theorem branch (hk : 10000 ≤ K k) {z : Plane} (h : liftProjection z ∈ piece k p n) :
    Branch k (base k) z p.t n := by
  have he := piece_system hk h
  rw [tape_lift] at he
  exact he

theorem same_first (hk : 10000 ≤ K k) {z : Plane} (h : liftProjection z ∈ piece k p n)
    {s : ℝ} (hs : |s| ≤ 0.5) :
    First (base k) (tape k (liftProjection (moved k (base k) z p.t n s))) p.τ n := by
  have hp := (branch hk h).perturbed hs
  rw [tape_lift]
  rw [← tape_lift] at hp
  exact First.stable h.2 h.1.1.2 (piece_spec h).1 p.range hp

theorem reaches (hk : 10000 ≤ K k) {z : Plane} (h : liftProjection z ∈ piece k p n)
    {s : ℝ} (hs : |s| ≤ 0.5) :
    liftProjection (moved k (base k) z p.t n s) ∈ target k p.j :=
  (forward hk _).admits.mpr ⟨n,(same_first hk h hs).long,(piece_spec h).1,
    (same_first hk h hs).weak (reading_rows hk _) p.range.2⟩

end StandardMapModerateThreshold.Motion

/-!
## Simultaneous choice for two independent stopping limits
-/

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy
open High MeasureTheory
open scoped Classical
local notation "μ₀" => OAI.StandardMapEntropy.area

variable {k d : ℝ} {m i j : ℕ} {E : Set Torus}

theorem choose_average (hE : MeasurableSet E) (S : ℕ → Set Torus) (hS : ∀ i, MeasurableSet (S i))
    (hm : 0 < m) (h : ∀ u ∈ E, (#{i ∈ range m | u ∉ S i}:ℝ) ≤ d*m) :
    ∃ i ∈ range m, (1-d)*(μ₀).real E ≤ (μ₀).real (E ∩ S i) := by
  have := areaProbability
  let f := fun i => (S i).indicator (1 : Torus → ℝ)
  have hf (i : ℕ) : Integrable (f i) ((μ₀).restrict E) :=
    (integrable_const (1:ℝ)).indicator (hS i)
  have hh : ∫ _ in E, (1-d)*m ∂μ₀ ≤ ∫ u in E, ∑ i ∈ range m, f i u ∂μ₀ := by
    apply setIntegral_mono_on (integrable_const _) (integrable_finsetSum _ (fun i _ => hf i)) hE
    intro u hu
    have he := card_filter_add_card_filter_not (s := range m) (fun i => u ∈ S i)
    rw [card_range] at he
    have he' := congrArg (Nat.cast (R := ℝ)) he
    rw [Nat.cast_add] at he'
    simp only [f,Set.indicator,Pi.one_apply,sum_boole]
    linarith only [he',h u hu]
  rw [setIntegral_const,smul_eq_mul,integral_finsetSum _ (fun i _ => hf i)] at hh
  have he (i : ℕ) : ∫ u in E, f i u ∂μ₀ = (μ₀).real (E ∩ S i) := by
    rw [show f i = (S i).indicator (1 : Torus → ℝ) from rfl,integral_indicator_one (hS i),
      measureReal_restrict_apply (hS i),Set.inter_comm]
  simp_rw [he] at hh
  apply exists_le_of_sum_le (nonempty_range_iff.mpr hm.ne')
  rw [sum_const,card_range,nsmul_eq_mul]
  linarith only [hh]

theorem choose_clear (hk : 10000 ≤ K k) (hE : MeasurableSet E)
    {Z : Torus → Torus} (hZ : Measurable Z) (j : ℕ) :
    ∃ τ ∈ Set.Icc (0.605:ℝ) 0.609,
      0.999 * (μ₀).real E ≤ (μ₀).real (E ∩ Z ⁻¹' clear k j τ) := by
  let m := max 7999 j
  obtain ⟨i,hi,he⟩ := choose_average (d := 0.001) hE
    (fun i => Z ⁻¹' clear k j (theta m i))
    (fun _ => (clear_meas _ _ _).preimage hZ) (ticks_pos m)
    (fun u _ => (reading_rows hk (Z u)).rejected m)
  exact ⟨_,theta_mem hi,by linarith only [he]⟩

theorem choose_terminal (hk : 10000 ≤ K k) (hE : MeasurableSet E)
    {Z : Torus → Torus} (hZ : Measurable Z) {τ : ℝ} (ht : 0.605 ≤ τ)
    (hj : E ⊆ Z ⁻¹' start k j) :
    ∃ t, 0.998 * (μ₀).real E ≤ (μ₀).real (E ∩ Z ⁻¹' kept k j τ t) := by
  have hbad (u : Torus) (hu : u ∈ E) :
      (#{i ∈ range 501 | u ∉ Z ⁻¹' kept k j τ (terminal i)}:ℝ) ≤ 0.002*(501:ℕ) := by
    have hb : Begins (base k) (tape k (Z u)) (max 7999 j) := hj hu
    obtain ⟨n,hn,hf⟩ := hb.first (reading_rows hk _) ht
    have hg := hb.growth (reading_rows hk _) ht hf
    have he : {i ∈ range 501 | u ∉ Z ⁻¹' kept k j τ (terminal i)} ⊆
        {i ∈ range 501 | ¬ Retained (tape k (Z u)) (terminal i) n} := by
      intro i hi
      rw [mem_filter] at hi ⊢
      exact ⟨hi.1,fun hr => hi.2 ⟨n,hn,hf,hr⟩⟩
    exact (Nat.cast_le (α := ℝ) |>.mpr ((card_le_card he).trans hg.rejection)).trans
      (by norm_num)
  obtain ⟨i,_,he⟩ := choose_average (d := 0.002) hE
    (fun i => Z ⁻¹' kept k j τ (terminal i))
    (fun _ => (kept_meas _ _ _ _).preimage hZ) (show 0 < 501 by decide) hbad
  exact ⟨terminal i,by linarith only [he]⟩

theorem select (hk : 10000 ≤ K k) (hE : MeasurableSet E)
    {Z : Torus → Torus} (hZ : Measurable Z) (hj : E ⊆ Z ⁻¹' start k j) :
    ∃ p : Params, p.j = j ∧ 0.997 * (μ₀).real E ≤ (μ₀).real (E ∩ Z ⁻¹' valid k p) := by
  obtain ⟨τ,hτ,h₁⟩ := choose_clear hk hE hZ j
  obtain ⟨t,h₂⟩ := choose_terminal hk (hE.inter ((clear_meas k j τ).preimage hZ)) hZ hτ.1
    (Set.Subset.trans Set.inter_subset_left hj)
  refine ⟨⟨j,τ,t,hτ⟩,rfl,?_⟩
  have := areaProbability
  refine le_trans ?_ (measureReal_mono (s₁ := (E ∩ Z ⁻¹' clear k j τ) ∩ Z ⁻¹' kept k j τ t)
    (fun _ h => ⟨h.1.1,⟨hj h.1.1,h.1.2⟩,h.2⟩))
  linarith only [h₁,h₂,measureReal_nonneg (μ := μ₀) (s := E)]

def both (k : ℝ) (p q : Params) := valid k p ∩ Prod.swap ⁻¹' valid k q

theorem both_meas (hk : 10000 ≤ K k) (p q : Params) : MeasurableSet (both k p q) :=
  (valid_meas hk _).inter ((valid_meas hk _).preimage measurable_swap)

theorem select_both (hk : 10000 ≤ K k) (i j : ℕ) :
    ∃ p q : Params, p.j = i ∧ q.j = j ∧
      0.994*(μ₀).real (joint k i j) ≤ (μ₀).real (both k p q) := by
  have := areaProbability
  have he := joint_meas (kick_pos (by linarith only [hk])).le i j
  obtain ⟨p,hp,h₁⟩ := select hk he measurable_id
    (show joint k i j ⊆ id ⁻¹' start k i by rw [joint_eq hk]; exact Set.inter_subset_left)
  obtain ⟨q,hq,h₂⟩ := select hk (he.inter (valid_meas hk p)) measurable_swap
    (show joint k i j ∩ valid k p ⊆ Prod.swap ⁻¹' start k j by
      rw [joint_eq hk]; exact fun _ h => h.1.2)
  refine ⟨p,q,hp,hq,?_⟩
  refine le_trans ?_ (measureReal_mono
    (s₁ := joint k i j ∩ valid k p ∩ Prod.swap ⁻¹' valid k q) (fun _ h => ⟨h.1.2,h.2⟩))
  change _ ≤ (μ₀).real (joint k i j ∩ valid k p) at h₁
  linarith only [h₁,h₂,measureReal_nonneg (μ := μ₀) (s := joint k i j)]

end StandardMapModerateThreshold.Motion
