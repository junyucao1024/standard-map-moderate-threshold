module

public import StandardMapModerateThreshold.Motion.Grid
public import StandardMapModerateThreshold.High.Joint
public import StandardMapModerateThreshold.High.Weights

/-!
# Identification of the two readings in companion coordinates
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Motion

open Real Finset OAI.StandardMapEntropy
open High

def base (k : ℝ) := log (M k)
def tape (k : ℝ) (u : Torus) (i : ℕ) := v k u i

variable {k : ℝ} {u : Torus} {j n : ℕ}

theorem tape_lift (k : ℝ) (p : Plane) : tape k (liftProjection p) = vals k p := by
  funext i
  rw [tape,v,q,← liftProjection_iter,liftIter_nat]
  rfl

theorem tape_cont (k : ℝ) (i : ℕ) : Continuous (fun u => tape k u i) :=
  continuous_v k i

theorem forward_T (k : ℝ) (u : Torus) (n : ℕ) :
    T (tape k u) n = torusSegmentTransfer k u 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [T_step,ih]
    have he : tape k u n = torusSegmentCoefficient k u 0 (n+1) := by
      simp [tape,v,q,torusSegmentCoefficient]
    rw [he]
    rfl

theorem exp_base (hk : 10000 ≤ K k) : exp (base k) = M k :=
  exp_log (by rw [M_eq]; linarith only [hk])

theorem regime (hk : 10000 ≤ K k) : Regime (base k) :=
  ⟨by rw [exp_base hk,M_eq]; linarith only [hk],high_log hk⟩

theorem reading_cost (hk : 10000 ≤ K k) (u : Torus) (i : ℕ) :
    clip (base k) (tape k u) i = rowWeight 5 k u i := by
  rw [clip,exp_base hk]; rfl

theorem reading_rows (hk : 10000 ≤ K k) (u : Torus) :
    Rows (base k) (tape k u) (clip (base k) (tape k u)) := by
  have hr := regime hk
  have hw := high_rows hk u
  refine ⟨hr,⟨?_,?_⟩,?_⟩
  · intro i; rw [reading_cost hk]; exact hw.floor _
  · intro i; rw [reading_cost hk]; exact hw.ceiling _
  intro i
  rw [hr.pw_clip]
  exact le_max_of_le_right (by linarith)

structure Reading (k : ℝ) (u : Torus) (d : ℤ → ℤ → ℝ) (w : ℤ → ℝ) : Prop where
  dist : ∀ i : ℕ, height (base k) (tape k u) i = d 0 (0+i)
  cost : ∀ i : ℕ, clip (base k) (tape k u) i = w i

theorem forward (hk : 10000 ≤ K k) (u : Torus) :
    Reading k u (productDistance k u) (rowWeight 5 k u) := by
  refine ⟨fun i => ?_,reading_cost hk u⟩
  rw [productDistance_forward,height,forward_T]; rfl

theorem reverse (hk : 10000 ≤ K k) (u : Torus) :
    Reading k u.swap (revDist k u) (revWeight k u) := by
  constructor
  · intro i
    rw [revDist,Long.flipPath,neg_zero,zero_add,height,forward_T,torusSegmentTransfer_reverse_norm,
      productDistance_symm]
    simpa only [neg_add_cancel,base] using (productDistance_forward k u (-i) i).symm
  intro i
  rw [reading_cost hk,revWeight,Long.backwards,rowWeight,rowWeight,v,v,q,q,
    torus_backward_pair_coordinate]

def start (k : ℝ) (j : ℕ) :=
  {u : Torus | Begins (base k) (tape k u) (max 7999 j)}

def target (k : ℝ) (j : ℕ) := test (productDistance k) (rowWeight 5 k) 0 j

variable {d : ℤ → ℤ → ℝ} {w : ℤ → ℝ}

theorem Reading.sum (h : Reading k u d w) (i : ℕ) :
    acc (clip (base k) (tape k u)) i = Long.seg w 0 (0+i) := by
  rw [Long.seg_range,acc]
  exact sum_congr rfl fun l _ => by rw [h.cost,zero_add]

theorem Reading.begins (h : Reading k u d w) :
    u ∈ start k j ↔ good d w 0 ∧ bad d w 0 j := by
  change Begins _ _ _ ↔ _
  constructor
  · intro hi
    refine ⟨?_,?_⟩
    · intro i h₁ h₂
      rw [← h.sum,← h.dist]
      exact hi.early _ h₁ h₂
    obtain ⟨l,hl,hm,hb⟩ := hi.bad
    exact ⟨l,hl,hm,by rw [← h.sum,← h.dist]; exact hb⟩
  rintro ⟨hg,l,hl,hm,hb⟩
  refine ⟨fun i h₁ h₂ => ?_,l,hl,hm,?_⟩
  · rw [h.sum,h.dist]; exact hg _ h₁ h₂
  rw [h.sum,h.dist]; exact hb

theorem Reading.diff (h : Reading k u d w) (hl : 200 ≤ n) :
    length (base k) (tape k u) n = Long.seg w (0+cut n) (0+n) := by
  have hc := cut_le hl
  rw [length,h.sum,h.sum,← Long.seg_join w (b := (0+cut n:ℤ)) (by omega) (by omega)]
  abel

theorem Reading.admits (h : Reading k u d w) :
    High.admits d w 0 j ↔
    ∃ l : ℕ, 200 ≤ l ∧ l ≤ max 7999 j ∧ height (base k) (tape k u) l -
      height (base k) (tape k u) (cut l) ≤ 0.61 * length (base k) (tape k u) l := by
  unfold High.admits
  apply exists_congr
  intro l
  apply and_congr_right
  intro hl
  rw [h.dist,h.dist,h.diff hl]
  rfl

theorem joint_eq (hk : 10000 ≤ K k) (i j : ℕ) :
    joint k i j = start k i ∩ Prod.swap ⁻¹' start k j := by
  ext u
  rw [Set.mem_inter_iff,Set.mem_preimage,(forward hk u).begins,(reverse hk u).begins]
  rfl

theorem target_eq (hk : 10000 ≤ K k) (j : ℕ) :
    test (revDist k) (revWeight k) 0 j = Prod.swap ⁻¹' target k j := by
  ext u
  change High.admits _ _ _ _ ↔ High.admits _ _ _ _
  rw [(reverse hk u).admits,(forward hk u.swap).admits]

theorem target_meas (hk : 10000 ≤ K k) (j : ℕ) : MeasurableSet (target k j) :=
  (stationary (kick_pos (by linarith only [hk])).le).meas 0 j

end StandardMapModerateThreshold.Motion
