module

public import StandardMapModerateThreshold.Trail.Walk

/-!
# Four ways to price a complete excursion
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Trail

open Flow hiding level
open Long Runs Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x z : ℝ} {h : ℝ → ℝ} {F G : Point → ℝ}
variable {p : Policy} {W : ℝ → ℝ}
variable {i j : ℕ} {u : Torus} {X : ℤ → ℝ} {a b d t l : ℤ}

structure Span (k : ℝ) (u : Torus) (a b : ℤ) : Prop where
  left : alert k u a
  right : alert k u b
  lt : a < b
  clear : Clear (alert k u) (a+1) b

theorem Span.front (h : Span k u a b) (ha : a < t) (hb : t < b)
    (ht : high k u t) : Piece k u a t :=
  ⟨h.left,ha,h.clear.sub le_rfl (by omega),ht⟩

theorem Span.back (h : Span k u a b) : Span k (Charts.rev k u) (-b) (-a) := by
  refine ⟨by rw [reverse_alert,neg_neg]; exact h.right,by rw [reverse_alert,neg_neg]; exact h.left,
    neg_lt_neg h.lt,?_⟩
  simpa only [show -(a+1)+1=-a by omega]
    using reverse_clear h.clear

theorem Span.endPiece (h : Span k u a b) (ha : a < t) (hb : t < b)
    (ht : high k u t) : Piece k (Charts.rev k u) (-b) (-t) :=
  h.back.front (neg_lt_neg hb) (neg_lt_neg ha) (by rwa [high,reversed,neg_neg])

def sumPrice (X : ℤ → ℝ) (a b : ℤ) := face X a b * half X b

theorem Paid.finish (h : Paid k u X a t F) (ha : a < t) (hb : t ≤ b)
    (hf : exp (seg X t b) * half X b ≤ G (node k u t)) :
    sumPrice X a b ≤ (F*G) (node k u t) := by
  have he : sumPrice X a b = face X a t * (exp (seg X t b)*half X b) := by
    rw [sumPrice,face,face,← seg_join X (show a+1 ≤ t by omega) hb,exp_add,← mul_assoc,← mul_assoc]
  rw [he]
  exact mul_le_mul h.price hf (mul_nonneg (exp_pos _).le (half_pos _ _).le) (h.live.nn _)

theorem Paid.paired (h : Paid k u X a t F) (ha : a < t) (hb : t ≤ b)
    (hf : Paid k (Charts.rev k u) (fun i => X (-i)) (-b) (-t+1) G) :
    sumPrice X a b ≤ (F*rev G) (node k u t) := by
  apply h.finish ha hb
  have he := hf.price
  rw [face,Row.seg_reverse,half,neg_neg,exchange k u t G,mul_comm] at he
  exact he

def Priced (p : Policy) (k : ℝ) (W : ℝ → ℝ) (i : ℕ) (z : Point) (x : ℝ) :=
  x ≤ (start k i * rest p k W i i) z ∨
  x ≤ (single p k W i true i * rest p k W i i) z ∨
  x ≤ (batch p k W i false i * rev (single p k W i true i)) z ∨
  x ≤ (lastPair p k W i i * rev (three p k W (single p k W i false i))) z

theorem Priced.bound {z : Point} (h : Priced p k W i z (1550^2 * exp x)) (l : Law p k W) :
    1550^2 * 2.718 * x ≤ gaps p k W i z := by
  have hr := (rest_cost l i (by norm_num) (by norm_num : (0.2:ℝ) ≤ 0.2) i).live
  have hs := (single_cost l i true i).toLive
  have ht := single_cost l i false i
  have a₁ := (front_live l i).nn z
  have a₂ := (hs.mul hr).nn z
  have a₃ := ((batch_cost l ht).toLive.mul hs.flip).nn z
  have a₄ := (((walks_live l i i).1.high l).mul (three_cost l ht).toLive.flip).nn z
  unfold gaps
  rw [Pi.add_apply,Pi.add_apply,Pi.add_apply]
  rcases h with h|h|h|h
  · exact ((front_paid l _ _ h).trans (le_add_of_nonneg_right a₂)).trans (le_add_of_nonneg_right (add_nonneg a₃ a₄))
  · exact ((exp_price h).trans (le_add_of_nonneg_left a₁)).trans (le_add_of_nonneg_right (add_nonneg a₃ a₄))
  · exact ((exp_price h).trans (le_add_of_nonneg_right a₄)).trans (le_add_of_nonneg_left (add_nonneg a₁ a₂))
  exact ((exp_price h).trans (le_add_of_nonneg_left a₃)).trans (le_add_of_nonneg_left (add_nonneg a₁ a₂))

def Cut (p : Policy) (k : ℝ) (u : Torus) (W : ℝ → ℝ) (X : ℤ → ℝ) (a b : ℤ) :=
  ∃ t, a < t ∧ t ≤ b ∧ ∀ i : ℕ, b-a ≤ (i:ℤ) → half X a ≤ (i:ℝ) → half X b ≤ (i:ℝ) →
    Priced p k W i (node k u t) (sumPrice X a b)

theorem runs_or_clear (k : ℝ) (u : Torus) (a b d : ℤ) :
    NoRun k u a b d ∨ ∃ t, a ≤ t ∧ t+d ≤ b ∧ (∀ j, t ≤ j → j < t+d → high k u j) ∧
    NoRun k u (t+1) b d := by
  rcases last_or_clear (fun t => ∀ j, t ≤ j → j < t+d → high k u j) a (b-d+1) with
    he|⟨t,ha,hb,hh,he⟩
  · exact .inl (fun j hj hj' => he _ hj (by omega))
  exact .inr ⟨_,ha,by omega,hh,fun j hj hj' => he _ hj (by omega)⟩

end StandardMapModerateThreshold.Trail

/-!
## Canonical cut at the last long run, pair, singleton or initial date
-/

namespace StandardMapModerateThreshold.Trail

open Flow hiding level
open Long Runs Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x : ℝ} {h : ℝ → ℝ}
variable {p : Policy} {W : ℝ → ℝ}
variable {i j e : ℕ} {u : Torus} {X : ℤ → ℝ} {a b c t l : ℤ}

theorem half_back (X : ℤ → ℝ) (a : ℤ) : half (fun i => X (-i)) (-a) = half X a := by
  rw [half,neg_neg]; rfl

theorem Span.noPair (h : Span k u a b) (l : Law p k W) (hw : Weight k u W X)
    (hn : NoRun k u (a+1) b 2) : Cut p k u W X a b := by
  have hab := h.lt
  rcases last_or_clear (high k u) (a+1) b with he|⟨c,hc,ht,hg,he⟩
  · have hm := only_middle h.clear he (.inr (alert_low h.right))
    refine ⟨a+1,by omega,hab,fun i hi ha hb => .inl ?_⟩
    exact (started l hw h.left ha).finish (by omega) hab
      (rest_fit l hw h.right hb hm hab (by omega))
  have hm := only_middle (h.clear.sub (by omega : a+1 ≤ c+1) le_rfl) he
    (.inr (alert_low h.right))
  refine ⟨c+1,by omega,by omega,fun i hi ha hb => .inr (.inl ?_)⟩
  have hh := (h.front hc ht hg).short (b₀:=true) l hw ha (by omega) (e:=i) (by omega)
    (hn.sub le_rfl (by omega))
  exact hh.finish (by omega) (by omega) (rest_fit l hw h.right hb hm (by omega) (by omega))

theorem Span.noFive (h : Span k u a b) (l : Law p k W) (hw : Weight k u W X)
    (hn : NoRun k u (a+1) b 5) : Cut p k u W X a b := by
  rcases runs_or_clear k u (a+1) b 2 with he|⟨c,hc,ht,hg,he⟩
  · exact h.noPair l hw he
  have hp := h.front hc (by omega) (hg c le_rfl (by omega))
  have hq := h.endPiece (by omega) (by omega) (hg (c+1) (by omega) (by omega))
  refine ⟨c+1,by omega,by omega,fun i hi ha hb => .inr (.inr (.inl ?_))⟩
  have hh := hp.short (b₀:=false) l hw ha (by omega) (e:=i) (by omega)
    (hn.sub le_rfl (by omega))
  rw [← half_back] at hb
  exact hh.paired (by omega) (by omega)
    (hq.short (b₀:=true) l hw.back hb (by omega) (by omega) he.back)

theorem Span.cut (h : Span k u a b) (l : Law p k W) (hw : Weight k u W X) :
    Cut p k u W X a b := by
  rcases runs_or_clear k u (a+1) b 5 with he|⟨c,hc,ht,hg,he⟩
  · exact h.noFive l hw he
  have hi₀ := hg c le_rfl (by omega)
  have hi₁ := hg (c+1) (by omega) (by omega)
  have hr := h.endPiece (by omega) (by omega) (hg (c+2) (by omega) (by omega))
  have hs : high k (Charts.rev k u) (-(c+2)-1) := by
    rw [high,reversed]; exact hg _ (by omega) (by omega)
  have hu : high k (Charts.rev k u) (-(c+2)-1-1) := by
    rw [high,reversed]; exact hg _ (by omega) (by omega)
  have hv : ¬ high k (Charts.rev k u) (-(c+2)-1-1-1) := by
    rw [high,reversed,show -(-(c+2)-1-1-1) = c+5 by omega]
    intro hx
    rcases ht.eq_or_lt with hz|hz
    · exact alert_low h.right (hz ▸ hx)
    apply he (c+1) le_rfl (by omega)
    intro j hj hj'
    by_cases hy : j=c+5
    · exact hy.symm ▸ hx
    exact hg _ (by omega) (by omega)
  refine ⟨c+2,by omega,by omega,fun i hi ha hb => .inr (.inr (.inr ?_))⟩
  have hf := (walk_fit l hw h.left ha (h.clear.sub le_rfl (show c+1 ≤ b by omega))
    (by omega) (e:=i) (by omega)).1 (by rw [add_sub_cancel_right]; exact hi₀)
  have hf' : Paid k u X a (c+2) (lastPair p k W i i) := by
    rw [show c+2=c+1+1 by omega]; exact hf.high l hw hi₁ (by omega)
  apply hf'.paired (by omega) (by omega)
  apply hr.consume l hw.back
  apply (hr.before hs).consume l hw.back
  rw [← half_back] at hb
  exact ((hr.before hs).before hu).singleton l hw.back hb (by omega) (by omega)
    (he.back.sub le_rfl (by omega)) hv

theorem Span.total (h : Span k u a b) (l : Law p k W) (hw : Weight k u W X)
    (hg : Guard k (gaps p k W) u) (hx : sumPrice X a b = 1550^2 * exp x) :
    ∃ t, a < t ∧ t ≤ b ∧ 1550^2 * 2.718 * x ≤ Runs.limit (gaps p k W) (torusIter k t u) := by
  obtain ⟨t,hl,hr,hf⟩ := h.cut l hw
  refine ⟨t,hl,hr,hg t _ ?_⟩
  filter_upwards [eventually_ge_atTop (b-a).toNat,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (half X a)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (half X b))] with i hi ha hb
  have hh := hf i (by omega) ha hb
  rw [hx] at hh
  exact hh.bound l

end StandardMapModerateThreshold.Trail

/-!
## A uniform finite truncation for both exposed ends
-/

namespace StandardMapModerateThreshold.Trail

open Flow hiding level
open Long Runs Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k : ℝ} {S : Set ℝ} {h : ℝ → ℝ} {F : Point → ℝ}
variable {p : Policy} {W : ℝ → ℝ}
variable {i e : ℕ} {u : Torus} {X : ℤ → ℝ} {a b l : ℤ}

def bill (X : ℤ → ℝ) (a b : ℤ) := coin * exp (seg X a b)

theorem bill_push (hw : Weight k u W X) (hf : Live F) (ha : scale k u a ∈ S) (hab : a < b)
    (he : bill X (a+1) b ≤ F (node k u (a+1))) :
    bill X a b ≤ send k (unit k) S W F (node k u a) := by
  rw [send_eq hf.period _ _ _ _ ha,bill,seg_cons _ hab,exp_add,mul_left_comm]
  exact mul_le_mul (hw.fit _) he (mul_nonneg coin_pos.le (exp_pos _).le)
    ((exp_pos _).le.trans (hw.fit _))

theorem purse_fit (l : Law p k W) (hw : Weight k u W X)
    (hc : Clear (alert k u) a b) (hab : a ≤ b) (he : b-a < (e:ℤ)) :
    bill X a b ≤ (purse p k W e).1 (node k u a) ∧
    (¬high k u (a-1) → bill X a b ≤ (purse p k W e).2 (node k u a)) := by
  induction e generalizing a with
  | zero => omega
  | succ e ih =>
    obtain ⟨hf,hg⟩ := purse_live l e
    have hh := (live_move l hf hg).nn (node k u a)
    have hl := (hf.weak l).nn (node k u a)
    have hu := (cash_live l).nn (node k u a)
    change bill X a b ≤ cash p k W (node k u a)+p.spend k W (purse p k W e).1
      (purse p k W e).2 (node k u a) ∧
      (¬high k u (a-1) → bill X a b ≤ coin+p.move k W (purse p k W e).1
        (purse p k W e).2 (node k u a))
    rw [Policy.spend]
    rcases hab.eq_or_lt with hz|hab
    · subst b; rw [bill,seg_empty,exp_zero,mul_one]
      exact ⟨(le_add_of_nonneg_right (mul_nonneg coin_pos.le ((pref_live l.low k).nn _))).trans
        (le_add_of_nonneg_right (add_nonneg hh hl)),fun _ => le_add_of_nonneg_right hh⟩
    have hm : bill X a b ≤ p.move k W (purse p k W e).1 (purse p k W e).2 (node k u a) ∨
        Small k u a := by
      have hj := ih (hc.sub (show a ≤ a+1 by omega) le_rfl) hab (by omega)
      rcases ordinary (hc a le_rfl hab) with h|h|h
      · exact .inl ((bill_push hw hf (h.mem l) hab hj.1).trans
          (le_add_of_nonneg_right ((hg.send l.mid k).nn _)))
      · exact .inl ((bill_push hw hg (h.mem l) hab
          (hj.2 (by rw [add_sub_cancel_right]; exact not_lt.mpr h.2))).trans
          (le_add_of_nonneg_left ((hf.send l.top k).nn _)))
      exact .inr h
    rcases hm with hm|hs
    · exact ⟨le_add_of_nonneg_of_le hu (hm.trans (le_add_of_nonneg_right hl)),
        fun _ => le_add_of_nonneg_of_le coin_pos.le hm⟩
    refine ⟨?_,fun hn => (hn hs.left).elim⟩
    by_cases hz : a+1=b
    · refine le_add_of_le_of_nonneg ?_ (add_nonneg hh hl)
      rw [← hz,bill,seg_one,cash,pref,now,indicator_of_mem (hs.mem l)]
      exact le_add_of_nonneg_of_le coin_pos.le (mul_le_mul_of_nonneg_left (hw.fit _) coin_pos.le)
    refine le_add_of_nonneg_of_le hu (le_add_of_nonneg_of_le hh ?_)
    rw [Policy.liftW,weak,indicator_of_mem (pass_at l hs)]
    exact bill_push hw (hf.send l.top k) (hs.mem l) hab
      (bill_push hw hf (hs.right.mem l) (by omega)
        (ih (hc.sub (by omega) le_rfl) (by omega) (by omega)).1)

theorem lone_bound (l : Law p k W) (hw : Weight k u W X) (hg : Guard k (lone p k W) u)
    (hc : Clear (alert k u) a b) (hab : a ≤ b) :
    bill X a b ≤ Runs.limit (lone p k W) (torusIter k a u) := by
  apply hg
  filter_upwards [eventually_gt_atTop (b-a).toNat] with i hi
  exact (purse_fit l hw hc hab (e:=i) (by omega)).1

theorem marked_bound (l : Law p k W) (hw : Weight k u W X) (hg : Guard k (marked p k W) u)
    (ha : alert k u a) (hc : Clear (alert k u) (a+1) b) (hab : a < b) :
    coin * face X a b ≤ Runs.limit (marked p k W) (torusIter k (a+1) u) := by
  apply hg
  filter_upwards [eventually_ge_atTop (b-a).toNat,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (half X a))] with i hi hh
  rw [marked,Pi.mul_apply,face,mul_left_comm]
  have hp := (purse_fit l hw hc hab (e:=i) (by omega)).2
    (by rw [add_sub_cancel_right]; exact alert_low ha)
  exact mul_le_mul (start_fit l hw ha hh) hp (mul_nonneg coin_pos.le (exp_pos _).le)
    ((start_live k i).nn _)

theorem reverse_bound (l : Law p k W) (hw : Weight k u W X)
    (hg : Guard k (marked p k W) (Charts.rev k u)) (hb : alert k u b)
    (hc : Clear (alert k u) a b) (hab : a ≤ b) :
    coin * (half X b * exp (seg X a b)) ≤
      Runs.limit (marked p k W) (torusIter k (-b+1) (Charts.rev k u)) := by
  have hh := marked_bound l hw.back hg (a:=-b) (by rw [reverse_alert,neg_neg]; exact hb)
    (reverse_clear hc) (by omega)
  rwa [face,Row.seg_reverse,half_back] at hh

end StandardMapModerateThreshold.Trail

/-!
## Combining disjoint intervals and one charge per internal cut
-/

namespace StandardMapModerateThreshold.Trail

open Flow hiding level
open Long Runs Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {h : ℝ → ℝ} {Z : Point → ℝ}
variable {i : ℕ} {a b t : ℤ}
variable {A D R₀ L₀ Z : ℤ → ℝ} {ρ : ℝ} {mark : ℤ → Prop}

structure Cover (mark : ℤ → Prop) (A D R₀ L₀ Z : ℤ → ℝ) (ρ : ℝ) : Prop where
  nd : ∀ i, 0 ≤ D i
  nr : ∀ i, 0 ≤ R₀ i
  nl : ∀ i, 0 ≤ L₀ i
  nz : ∀ i, 0 ≤ Z i
  empty : ∀ a b, a ≤ b → Clear mark a b → seg A a b ≤ ρ + Z a
  right : ∀ a b, a < b → mark a → Clear mark (a+1) b → A a/2 + seg A (a+1) b ≤ ρ/2 + R₀ a
  left : ∀ a b, a ≤ b → mark b → Clear mark a b → seg A a b + A b/2 ≤ ρ/2 + L₀ b
  gap : ∀ a b, a < b → mark a → mark b → Clear mark (a+1) b →
    A a/2 + seg A (a+1) b + A b/2 ≤ seg D (a+1) (b+1)

theorem Cover.suffix {a b : ℤ} (h : Cover mark A D R₀ L₀ Z ρ) (ha : mark a) (hab : a < b) :
    A a/2 + seg A (a+1) b ≤ ρ/2 + seg D (a+1) b + seg R₀ a b := by
  rcases first_or_clear mark (a+1) b with he|⟨t,hl,hu,ht,hc⟩
  · linarith only [h.right a b hab ha he,seg_point h.nr le_rfl hab,seg_nn h.nd (a+1) b]
  have hi := h.suffix ht hu
  have hg := h.gap a t hl ha ht hc
  rw [← seg_join A hl hu.le,seg_cons A hu,← seg_join D (show a+1 ≤ t+1 by omega) hu]
  linarith only [hi,hg,seg_mono h.nr (show a ≤ t by omega) (le_refl b)]
termination_by (b-a).toNat
decreasing_by omega

theorem Cover.all (h : Cover mark A D R₀ L₀ Z ρ) (hr : 0 ≤ ρ) (hab : a ≤ b) :
    seg A a b ≤ ρ + seg (fun i => D i + (R₀ i + L₀ i) + Z i) a b := by
  rw [seg_add,seg_add,seg_add]
  rcases hab.eq_or_lt with rfl|hab
  · simpa using hr
  rcases first_or_clear mark a b with he|⟨t,hl,hu,ht,hc⟩
  · linarith only [h.empty _ _ hab.le he,seg_point h.nz le_rfl hab,
      seg_nn h.nd a b,seg_nn h.nr a b,seg_nn h.nl a b]
  rw [← seg_join A hl hu.le,seg_cons A hu]
  linarith only [h.left _ _ hl ht hc,h.suffix ht hu,seg_point h.nl hl hu,
    seg_mono h.nr hl (le_refl b),seg_mono h.nd (show a ≤ t+1 by omega) (le_refl b),seg_nn h.nz a b]

end StandardMapModerateThreshold.Trail

/-!
## From exponential weights to additive costs
-/

namespace StandardMapModerateThreshold.Trail

open Flow hiding level
open Long Runs Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x y L B : ℝ} {h : ℝ → ℝ}
variable {i : ℕ} {a b t : ℤ}
variable {γ ρ δ : ℝ} {A : ℤ → ℝ}

def rate (γ : ℝ) := 1/(1550^2 * (2.718 * γ))
theorem rate_pos (hγ : 0 < γ) : 0 < rate γ := by unfold rate; positivity

theorem pay (hγ : 0 < γ) (hh : 1550^2 * exp (γ*x) ≤ y) : x ≤ rate γ * y := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (rate_pos hγ).le)
  unfold rate
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  rcases le_total x 0 with hx|hx
  · exact (mul_nonpos_of_nonpos_of_nonneg hx (by positivity)).trans (by positivity)
  have ht := mul_le_mul_of_nonneg_left (by linarith only [exp_one_gt_d9] : (2.718:ℝ) ≤ exp 1)
    (mul_nonneg hγ.le hx)
  have hv := mul_le_mul_of_nonneg_right (add_one_le_exp (γ*x-1)) (exp_pos 1).le
  rw [← exp_add,sub_add_cancel] at hv
  linarith only [ht,hv]

structure Discount (γ ρ δ : ℝ) : Prop where
  pos : 0 < γ
  nn : 0 ≤ ρ
  bound : 1550 * exp (-(γ*(ρ/2))) ≤ δ

theorem Discount.nonneg (h : Discount γ ρ δ) : 0 ≤ δ := le_trans (by positivity) h.bound

theorem reduce {A B L H : ℝ} (ha : 0 ≤ A) (hb : A ≤ B) (hl : 0 ≤ L)
    (he : coin * L ≤ H) : A*L ≤ B/coin * H := by
  refine (mul_le_mul_of_nonneg_right hb hl).trans ?_
  have hm := mul_le_mul_of_nonneg_left he (div_nonneg (ha.trans hb) coin_pos.le)
  rwa [← mul_assoc,div_mul_cancel₀ _ coin_pos.ne'] at hm

theorem Discount.end_cost (h : Discount γ ρ δ)
    (he : coin * (1550 * exp (γ*x)) ≤ y) :
    x ≤ ρ/2 + rate γ * (δ/coin * y) := by
  have hx := reduce (by positivity) h.bound (by positivity) he
  rw [mul_mul_mul_comm,← exp_add,neg_add_eq_sub,← mul_sub,← sq] at hx
  exact sub_le_iff_le_add'.mp (pay h.pos hx)

theorem Discount.free_cost (h : Discount γ ρ δ) (he : coin * exp (γ*x) ≤ y) :
    x ≤ ρ + rate γ * (δ^2/coin * y) := by
  have ht := pow_le_pow_left₀ (by positivity) h.bound 2
  have hx := reduce (by positivity) ht (exp_pos _).le he
  rw [mul_pow,sq (exp _),← exp_add] at hx
  rw [mul_assoc,← exp_add,show -(γ*(ρ/2))+-(γ*(ρ/2))+γ*x = γ*(x-ρ) by ring] at hx
  exact sub_le_iff_le_add'.mp (pay h.pos hx)

theorem sumPrice_eq (γ : ℝ) (A : ℤ → ℝ) (a b : ℤ) :
    sumPrice (fun i => γ*A i) a b = 1550^2 * exp (γ*(A a/2+seg A (a+1) b+A b/2)) := by
  simp only [sumPrice,face,half,seg_mul,mul_add,exp_add,mul_div_assoc,sq]
  ac_rfl

theorem face_eq (γ : ℝ) (A : ℤ → ℝ) (a b : ℤ) :
    half (fun i => γ*A i) a * exp (seg (fun i => γ*A i) b t) =
      1550 * exp (γ*(A a/2+seg A b t)) := by
  rw [half,seg_mul,mul_add,exp_add,mul_div_assoc,mul_assoc]

end StandardMapModerateThreshold.Trail

/-!
## A single shift-invariant price bound from the four accounts
-/

namespace StandardMapModerateThreshold.Trail

open Flow hiding level
open Long Runs Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k z B : ℝ} {f h : ℝ → ℝ}
variable {p : Policy} {W : ℝ → ℝ}
variable {i e : ℕ} {u : Torus} {a b t l : ℤ}
variable {γ ρ δ : ℝ} {A : ℤ → ℝ}
local notation "μ₀" => OAI.StandardMapEntropy.area

def middleDay (p : Policy) (k : ℝ) (W : ℝ → ℝ) (γ : ℝ) (z : Torus) :=
  rate γ * Runs.limit (gaps p k W) z
def endDay (p : Policy) (k : ℝ) (W : ℝ → ℝ) (γ δ : ℝ) (z : Torus) :=
  rate γ * (δ/coin * Runs.limit (marked p k W) (torusIter k 1 z))
def freeDay (p : Policy) (k : ℝ) (W : ℝ → ℝ) (γ δ : ℝ) (z : Torus) :=
  rate γ * (δ^2/coin * Runs.limit (lone p k W) z)
def day (p : Policy) (k : ℝ) (W : ℝ → ℝ) (γ δ : ℝ) (z : Torus) :=
  middleDay p k W γ z + (endDay p k W γ δ z + endDay p k W γ δ (Charts.rev k z)) +
    freeDay p k W γ δ z

theorem mid_nn (p : Policy) (k : ℝ) (W : ℝ → ℝ) (hγ : 0 < γ) (z : Torus) :
    0 ≤ middleDay p k W γ z := mul_nonneg (rate_pos hγ).le (envelope_nn _ _)
theorem end_nn (p : Policy) (k : ℝ) (W : ℝ → ℝ) (hγ : 0 < γ) (hd : 0 ≤ δ) (z : Torus) :
    0 ≤ endDay p k W γ δ z :=
  mul_nonneg (rate_pos hγ).le (mul_nonneg (div_nonneg hd coin_pos.le) (envelope_nn _ _))
theorem free_nn (p : Policy) (k : ℝ) (W : ℝ → ℝ) (hγ : 0 < γ) (δ : ℝ) (z : Torus) :
    0 ≤ freeDay p k W γ δ z :=
  mul_nonneg (rate_pos hγ).le (mul_nonneg (div_nonneg (sq_nonneg _) coin_pos.le) (envelope_nn _ _))
theorem day_nn (p : Policy) (k : ℝ) (W : ℝ → ℝ) (hγ : 0 < γ) (hd : 0 ≤ δ) (z : Torus) :
    0 ≤ day p k W γ δ z :=
  add_nonneg (add_nonneg (mid_nn _ _ _ hγ _)
    (add_nonneg (end_nn _ _ _ hγ hd _) (end_nn _ _ _ hγ hd _))) (free_nn _ _ _ hγ _ _)

def daily (J : ℝ) (B γ δ : ℝ) :=
  rate γ * gapPrice J B + (rate γ * (δ/coin * 0.391) + rate γ * (δ/coin * 0.391)) +
    rate γ * (δ^2/coin * 1.005)

theorem quote_using {J : ℝ} (l : Law p k W)
    (hJ : Funded p k W J) (he₀ : ∀ i e, pair (start k i) (returnCost p k W i e) ≤ B) (hγ : 0 < γ) (hd : 0 ≤ δ) :
    Flow.Quote (day p k W γ δ) (daily J B γ δ) := by
  have h := (marked_family l).quote
  have he : Flow.Quote (fun z => Runs.limit (marked p k W) (torusIter k 1 z)) 0.391 :=
    ⟨(measurePreserving_torusIter k 1).integrable_comp_of_integrable h.int,
      by rw [integral_torusIter]; exact h.le⟩
  have rr := (rate_pos hγ).le
  have hr := (he.mul (div_nonneg hd coin_pos.le)).mul rr
  exact (((gap_family l hJ he₀).quote.mul rr).add (hr.add (hr.reverse k))).add
    (((lone_family l).quote.mul (div_nonneg (sq_nonneg δ) coin_pos.le)).mul rr)

theorem quote (l : Law p k W)
    (he₀ : ∀ i e, pair (start k i) (returnCost p k W i e) ≤ B) (hγ : 0 < γ) (hd : 0 ≤ δ) :
    Flow.Quote (day p k W γ δ) (daily 102 B γ δ) :=
  quote_using l (deposit_rate l) he₀ hγ hd

theorem covered (l : Law p k W) (h : Discount γ ρ δ)
    (hw : Weight k u W (fun i => γ*A i))
    (hg : Guard k (gaps p k W) u) (hl : Guard k (lone p k W) u)
    (he : Guard k (marked p k W) u) (hr : Guard k (marked p k W) (Charts.rev k u)) :
    Cover (alert k u) A (observe k (middleDay p k W γ) u) (observe k (endDay p k W γ δ) u)
      (observe k (fun z => endDay p k W γ δ (Charts.rev k z)) u) (observe k (freeDay p k W γ δ) u)
      ρ := by
  refine ⟨fun _ => mid_nn _ _ _ h.pos _,fun _ => end_nn _ _ _ h.pos h.nonneg _,
    fun _ => end_nn _ _ _ h.pos h.nonneg _,fun _ => free_nn _ _ _ h.pos _ _,?_,?_,?_,?_⟩
  · intro a b hab hc
    have H := lone_bound l hw hl hc hab
    rw [bill,seg_mul] at H
    exact h.free_cost H
  · intro a b hab ha hc
    have H := marked_bound l hw he ha hc hab
    rw [face,face_eq,add_comm a,torusIter_add,add_comm (1:ℤ)] at H
    exact h.end_cost H
  · intro a b hab hb hc
    have H := reverse_bound l hw hr hb hc hab
    rw [face_eq,add_comm (A b/2),add_comm (-b),torusIter_add,Row.reversed_reading] at H
    exact h.end_cost H
  intro a b hab ha hb hc
  obtain ⟨t,ht,hu,hh⟩ := (Span.total (a:=a) (b:=b) ⟨ha,hb,hab,hc⟩ l hw hg
    (sumPrice_eq γ A a b))
  refine le_trans ?_ (seg_point (f:=observe k (middleDay p k W γ) u)
    (fun _ => mid_nn _ _ _ h.pos _) ht (by omega))
  change _ ≤ rate γ * _
  unfold rate
  have := h.pos
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  linarith only [hh]

theorem paid {A : Torus → ℤ → ℝ} (l : Law p k W) (h : Discount γ ρ δ)
    (hw : ∀ᵐ u ∂μ₀, Weight k u W (fun i => γ*A u i)) :
    ∀ᵐ u ∂μ₀, ∀ a b : ℤ, a ≤ b →
      seg (A u) a b ≤ ρ + seg (observe k (day p k W γ δ) u) a b := by
  have he := (marked_family l).guard k
  filter_upwards [hw,(gap_family l (deposit_rate l) (return_cost l)).guard k,(lone_family l).guard k,he,
    (Charts.rev_preserving k).quasiMeasurePreserving.ae he] with u h₁ h₂ h₃ h₄ h₅
  exact fun _ _ hab => (covered l h h₁ h₂ h₃ h₄ h₅).all h.nn hab

end StandardMapModerateThreshold.Trail
