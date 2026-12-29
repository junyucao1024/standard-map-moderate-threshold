module

public import StandardMapModerateThreshold.Long.Segment
public import StandardMapModerateThreshold.Flow.Daily

/-!
# Decomposing an arbitrary interval at its marked dates
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal
open Long

variable {f R L Z : ℤ → ℝ} {a b : ℤ} {m : ℤ → Prop}

def Clear (m : ℤ → Prop) (a b : ℤ) := ∀ i, a ≤ i → i < b → ¬ m i

theorem Clear.sub {x y : ℤ} (h : Clear m a b) (hx : a ≤ x) (hy : y ≤ b) : Clear m x y :=
  fun i hi hj => h i (hx.trans hi) (hj.trans_le hy)

theorem first_or_clear (m : ℤ → Prop) (a b : ℤ) :
    Clear m a b ∨ ∃ t, a ≤ t ∧ t < b ∧ m t ∧ Clear m a t := by
  classical
  let S := (Finset.Ico a b).filter m
  by_cases he : S.Nonempty
  · have ht := Finset.mem_filter.mp (S.min'_mem he)
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp ht.1
    refine .inr ⟨_,hl,hu,ht.2,?_⟩
    exact fun i hi hj hm => hj.not_ge (S.min'_le _
      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi,hj.trans hu⟩,hm⟩))
  exact .inl (fun i hi hj hm => he ⟨i,Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hi,hj⟩,hm⟩⟩)

structure Covers (m : ℤ → Prop) (f R L Z : ℤ → ℝ) : Prop where
  nr : ∀ i, 0 ≤ R i
  nl : ∀ i, 0 ≤ L i
  nz : ∀ i, 0 ≤ Z i
  empty : ∀ a b, a ≤ b → Clear m a b → seg f a b ≤ 36 + Z a
  right : ∀ a b, a < b → m a → Clear m (a+1) b → f a/2 + seg f (a+1) b ≤ 18 + R a
  left : ∀ a b, a ≤ b → m b → Clear m a b → seg f a b + f b/2 ≤ 18 + L b
  gap : ∀ a b, a < b → m a → m b → Clear m (a+1) b →
    f a/2 + seg f (a+1) b + f b/2 ≤ R a + L b

theorem Covers.suffix {a b : ℤ} (h : Covers m f R L Z) (ha : m a) (hab : a < b) :
    f a/2 + seg f (a+1) b ≤ 18 + seg R a b + seg L (a+1) b := by
  rcases first_or_clear m (a+1) b with he|⟨t,hl,hu,ht,hc⟩
  · exact (h.right a b hab ha he).trans (le_add_of_le_of_nonneg
      (add_le_add le_rfl (seg_point h.nr le_rfl hab)) (seg_nn h.nl _ _))
  have hi := h.suffix ht hu
  have hg := h.gap a t hl ha ht hc
  have h₁ := seg_point h.nr le_rfl (show a < t by omega)
  have h₂ := seg_point h.nl hl (show t < t+1 by omega)
  rw [← seg_join f hl hu.le,seg_cons f hu,← seg_join R (show a ≤ t by omega) hu.le,
    ← seg_join L (show a+1 ≤ t+1 by omega) (show t+1 ≤ b by omega)]
  linarith only [hi,hg,h₁,h₂]
termination_by (b-a).toNat
decreasing_by omega

theorem Covers.interval (h : Covers m f R L Z) (hab : a ≤ b) :
    seg f a b ≤ 36 + seg (fun i => R i + L i + Z i) a b := by
  rw [seg_add,seg_add]
  rcases hab.eq_or_lt with rfl|hab
  · simp
  rcases first_or_clear m a b with he|⟨t,hl,hu,ht,hc⟩
  · linarith only [h.empty _ _ hab.le he,seg_point h.nz le_rfl hab,
      seg_nn h.nr a b,seg_nn h.nl a b]
  rw [← seg_join f hl hu.le,seg_cons f hu,← seg_join L (show a ≤ t+1 by omega)
    (show t+1 ≤ b by omega)]
  linarith only [h.left _ _ hl ht hc,h.suffix ht hu,seg_point h.nl hl (show t < t+1 by omega),
    seg_mono h.nr hl (le_refl b),seg_nn h.nz a b]

end StandardMapModerateThreshold.Flow

/-!
## Two-sided itineraries in lifted and companion coordinates
-/

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal
open Long

def node (k : ℝ) (z : Torus) (i : ℤ) := lift (torusIter k i z)
def level (k r : ℝ) (z : Torus) (i : ℤ) := |v k z i|/r

variable {p : Row} {k r : ℝ} {G : ℝ → ℝ} {z : Torus} {f : ℤ → ℝ}
variable {a b i : ℤ} {F : Point → ℝ}

theorem projected_level (k r : ℝ) (u : Point) :
    rad k r u.1 = level k r (liftProjection u) 0 := by
  rw [level,v,q_zero,torusPotential]
  simp only [liftProjection,cosine_coe]
  rfl

theorem node_first (k r : ℝ) (z : Torus) (i : ℤ) :
    rad k r (node k z i).1 = level k r z i := by
  rw [projected_level,node,lift_proj,level,v_shift,zero_add]; rfl

theorem node_second (k r : ℝ) (z : Torus) (i : ℤ) :
    rad k r (node k z (i+1)).2 = level k r z i := by
  have he (u : Point) : rad k r u.2 = level k r (liftProjection u) (-1) := by
    rw [level,v,q,← liftProjection_iter,liftIter,zpow_neg_one,torusPotential]
    change _ = |2+2*π*k*cosine (u.2 : Circle)| / r
    rw [cosine_coe]; rfl
  rw [he,node,lift_proj,level,v_shift,show -1+(i+1)=i by omega]; rfl

theorem node_prior (k r : ℝ) (z : Torus) (i : ℤ) :
    node k z (i+1) ∈ p.past k r ↔ level k r z (i-1) ≤ p.l := by
  have he (u : Point) : rad k r (phi k u.2-u.1) = level k r (liftProjection u) (-1 + -1) := by
    rw [level,v,q,torusIter_add,← liftProjection_iter,← liftProjection_iter,liftIter,zpow_neg_one,
      torusPotential]
    change _ = |2+2*π*k*cosine ((phi k u.2-u.1 : ℝ) : Circle)| / r
    rw [cosine_coe]; rfl
  rw [Row.past,mem_ofPred_eq,he,node,lift_proj,level,v_shift,
    show (-1 + -1)+(i+1)=i-1 by omega]; rfl

theorem Cyclic.next (h : Cyclic F) (k : ℝ) (z : Torus) (i : ℤ) :
    F (advancePoint k (node k z i)) = F (node k z (i+1)) := by
  rw [← h.lift_eq (advancePoint k _),advance_proj,node,lift_proj,← torusIter_add,
    add_comm 1]
  rfl

theorem send_eq (hp : Cyclic F) (k r : ℝ) (z : Torus) (i : ℤ) {P : Set ℝ}
    (hi : level k r z i ∈ P) :
    send k r P G F (node k z i) = G (level k r z i)*F (node k z (i+1)) := by
  change P.indicator G (rad k r (node k z i).1) * F (advancePoint k (node k z i)) = _
  rw [node_first,hp.next,indicator_of_mem hi]

structure Track (k r : ℝ) (z : Torus) (G : ℝ → ℝ) (f : ℤ → ℝ) : Prop where
  pos : ∀ i, 0 < level k r z i
  fit : ∀ i, exp (γ * f i) ≤ G (level k r z i)

theorem Track.half (ht : Track k r z G f) (i : ℤ) :
    exp (γ * (f i/2)) ≤ √(G (level k r z i)) := by
  apply le_root
  rw [sq,← exp_add,show γ*(f i/2)+γ*(f i/2)=γ*f i by ring]
  exact ht.fit i

theorem level_rev (k r : ℝ) (z : Torus) (i : ℤ) :
    level k r (Charts.rev k z) i = level k r z (-i) := by
  rw [level,Charts.rev_v]; rfl

theorem Track.rev (ht : Track k r z G f) :
    Track k r (Charts.rev k z) G (fun i => f (-i)) :=
  ⟨fun i => (level_rev _ _ _ _).symm ▸ ht.pos (-i),
    fun i => by rw [level_rev]; exact ht.fit _⟩

namespace Row

def label (p : Row) (k r : ℝ) (z : Torus) (i : ℤ) (h : Bool) : Prop :=
  if h then level k r z i ≤ p.w else
    level k r z i ∈ p.Wd ∧ (level k r z (i-1) ≤ p.l ∨ level k r z (i+1) ≤ p.l)

def alarm (p : Row) (k r : ℝ) (z : Torus) (i : ℤ) :=
  p.label k r z i true ∨ p.label k r z i false

theorem label_rev (p : Row) (k r : ℝ) (z : Torus) (i : ℤ) (h : Bool) :
    p.label k r (Charts.rev k z) i h ↔ p.label k r z (-i) h := by
  cases h
  · simp only [label,level_rev,show -(i-1) = -i+1 by omega,show -(i+1) = -i-1 by omega]
    rw [or_comm]
  simp [label,level_rev]

theorem clear_rev (hc : Clear (p.alarm k r z) a b) :
    Clear (p.alarm k r (Charts.rev k z)) (-b+1) (-a+1) := by
  intro i hi hj
  rw [alarm,label_rev,label_rev]
  exact hc (-i) (by omega) (by omega)

theorem ordinary (hm : ¬ p.alarm k r z i) :
    level k r z i ∈ p.H ∨ level k r z i ∈ p.D ∨
      (level k r z i ∈ p.Wd ∧ p.l < level k r z (i-1) ∧ p.l < level k r z (i+1)) := by
  have hw : p.w < level k r z i := lt_of_not_ge fun h => hm (.inl h)
  rcases lt_or_ge p.l (level k r z i) with h|h
  · exact .inl h
  rcases lt_or_ge p.j (level k r z i) with hj|hj
  · exact .inr (.inl ⟨hj,h⟩)
  have hw' : level k r z i ∈ p.Wd := ⟨hw,hj⟩
  have hh : ¬(level k r z (i-1) ≤ p.l ∨ level k r z (i+1) ≤ p.l) :=
    fun he => hm (.inr (show p.label k r z i false from And.intro hw' he))
  exact .inr (.inr ⟨hw',lt_of_not_ge (fun h => hh (.inl h)),
    lt_of_not_ge (fun h => hh (.inr h))⟩)

theorem seg_reverse (f : ℤ → ℝ) (a b : ℤ) :
    seg (fun i => f (-i)) (-b+1) (-a+1) = seg f a b := by
  have he : (fun i => f (-i)) = fun i => backwards f (i + (-1)) := by
    ext i
    rw [backwards,show -(i+ -1)-1 = -i by omega]
  rw [he,seg_translate,seg_rev,show -(-b+1+ -1)=b by omega,show -(-a+1+ -1)=a by omega]

end Row

end StandardMapModerateThreshold.Flow
