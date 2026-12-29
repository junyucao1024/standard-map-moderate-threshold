module

public import StandardMapModerateThreshold.Runs.Prefix

/-!
# Symmetric marks in the two readings of a path
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Trail

open Flow hiding level
open Long Runs Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z w : ℝ} {h : ℝ → ℝ} {F : Point → ℝ}
variable {p : Policy} {W : ℝ → ℝ}
variable {i j e : ℕ} {u : Torus} {X : ℤ → ℝ} {a b t l : ℤ}

def scale (k : ℝ) (u : Torus) : ℤ → ℝ := Flow.level k (unit k) u

def alert (k : ℝ) (u : Torus) (a : ℤ) :=
  scale k u a ≤ 5.65 ∧ seam (scale k u (a-1)) (scale k u a) (scale k u (a+1))

def high (k : ℝ) (u : Torus) (a : ℤ) := 54 < scale k u a
def middle (k : ℝ) (u : Torus) (a : ℤ) := scale k u a ∈ Ioc 5.65 54

structure Weight (k : ℝ) (u : Torus) (W : ℝ → ℝ) (X : ℤ → ℝ) : Prop where
  pos : ∀ t, 0 < scale k u t
  fit : ∀ t, exp (X t) ≤ W (scale k u t)

theorem Weight.half (h : Weight k u W X) (t : ℤ) : exp (X t/2) ≤ √(W (scale k u t)) := by
  apply le_root
  rw [sq,← exp_add,add_halves]
  exact h.fit _

theorem now (k : ℝ) (u : Torus) (a : ℤ) :
    level k (node k u a).1 = scale k u a := node_first _ _ _ _

theorem then_left (k : ℝ) (u : Torus) (a : ℤ) :
    level k (node k u a).2 = scale k u (a-1) := by
  simpa only [sub_add_cancel] using! node_second k (unit k) u (a-1)

theorem left_value (hF : Cyclic F) (k : ℝ) (u : Torus) (a : ℤ) :
    F (prior k (node k u (a+1))) = F (node k u a) := by
  have hh := (prior_period hF k).next k u a
  rwa [Function.comp_apply,prior_left,Function.comp_apply,eq_comm] at hh

theorem next_level (k : ℝ) (u : Torus) (a : ℤ) :
    level k (phi k (node k u a).1-(node k u a).2) = scale k u (a+1) := by
  have hc : Cyclic (fun z => level k z.1) := fun x _ i _ => rad_period k (unit k) x i
  exact (hc.next k u a).trans (now _ _ _)

theorem left_level (k : ℝ) (u : Torus) (a : ℤ) :
    level k (phi k (node k u (a+1)).2-(node k u (a+1)).1) = scale k u (a-1) := by
  have hc : Cyclic (fun z => level k z.2) := fun _ y _ i => rad_period k (unit k) y i
  exact (left_value hc k u a).trans (then_left _ _ _)

theorem reversed (k : ℝ) (u : Torus) (a : ℤ) :
    scale k (Charts.rev k u) a = scale k u (-a) := level_rev _ _ _ _

theorem Weight.back (h : Weight k u W X) :
    Weight k (Charts.rev k u) W (fun a => X (-a)) :=
  ⟨fun a => by rw [reversed]; exact h.pos _,fun a => by rw [reversed]; exact h.fit _⟩

theorem reverse_alert (k : ℝ) (u : Torus) (a : ℤ) :
    alert k (Charts.rev k u) a ↔ alert k u (-a) := by
  simp only [alert,reversed,show -(a+1) = -a-1 by omega,show -(a-1) = -a+1 by omega]
  exact and_congr_right (fun _ => seam_swap)

theorem reverse_clear (hc : Clear (alert k u) a b) :
    Clear (alert k (Charts.rev k u)) (-b+1) (-a+1) := by
  intro i hi hj
  rw [reverse_alert]
  exact hc (-i) (by omega) (by omega)

theorem exchange (k : ℝ) (u : Torus) (t : ℤ) (F : Point → ℝ) :
    F (node k (Charts.rev k u) (-t+1)) = rev F (node k u t) := by
  have he : torusIter k (-t+1) (Charts.rev k u) =
      ((torusIter k t u).2,(torusIter k t u).1) := by
    rw [Charts.rev_iter,show -(-t+1) = -1+t by omega,torusIter_add]
    simp [Charts.rev,torusIter]
  rw [node,he]; rfl

structure Small (k : ℝ) (u : Torus) (a : ℤ) : Prop where
  range : scale k u a ∈ Ioc 0.05 5.65
  left : high k u (a-1)
  right : high k u (a+1)
  prodL : 36 ≤ scale k u a * scale k u (a-1)
  prodR : 36 ≤ scale k u a * scale k u (a+1)

theorem ordinary (hn : ¬ alert k u a) : high k u a ∨ middle k u a ∨ Small k u a := by
  by_cases hh : 54 < scale k u a
  · exact .inl hh
  by_cases hj : 5.65 < scale k u a
  · exact .inr (.inl ⟨hj,le_of_not_gt hh⟩)
  have h : ¬ seam (scale k u (a-1)) (scale k u a) (scale k u (a+1)) :=
    fun e => hn ⟨le_of_not_gt hj,e⟩
  simp only [seam,not_or,not_le,not_lt] at h
  exact .inr (.inr ⟨⟨h.1,le_of_not_gt hj⟩,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩)

theorem alert_low (h : alert k u a) : ¬ high k u a := not_lt.mpr
  (h.1.trans (by norm_num))

theorem pass_at (l : Law p k W) (h : Small k u a) : node k u a ∈ pass k p.l := by
  rw [pass,mem_ofPred_eq,now,then_left,next_level,l.shared.l]
  exact ⟨h.right,h.prodL,h.prodR⟩

theorem high.mem (h : high k u a) (l : Law p k W) : scale k u a ∈ p.H := by
  rwa [Policy.H,l.shared.l,mem_Ioi]

theorem middle.mem (h : middle k u a) (l : Law p k W) : scale k u a ∈ p.D := by
  rwa [D,l.shared.j,l.shared.l]

theorem Small.mem (h : Small k u a) (l : Law p k W) : scale k u a ∈ p.Wd := by
  rw [Wd,l.shared.w,l.shared.j]; exact h.range

def half (X : ℤ → ℝ) (a : ℤ) := 1550 * exp (X a/2)

theorem half_pos (X : ℤ → ℝ) (a : ℤ) : 0 < half X a := by unfold half; positivity

theorem stamp_fit (l : Law p k W) (h : Weight k u W X) (ha : alert k u a)
    (hi : half X a ≤ (i:ℝ)) : half X a ≤ stamp k i (node k u a) := by
  have hh := (h.half a).trans (l.root _ ⟨h.pos _,ha.1⟩)
  rw [stamp,ink,now,indicator_of_mem (show scale k u a ∈ Ioc 0 5.65 from ⟨h.pos _,ha.1⟩)]
  exact le_min hi (mul_le_mul_of_nonneg_left hh (by norm_num))

theorem start_fit (l : Law p k W) (h : Weight k u W X) (ha : alert k u a)
    (hi : half X a ≤ (i:ℝ)) : half X a ≤ start k i (node k u (a+1)) := by
  have hz : node k u (a+1) ∈ zone k := by
    rw [zone,mem_ofPred_eq,now,then_left,left_level,add_sub_cancel_right]
    exact ha.2
  rw [start,indicator_of_mem hz,rev,stamp,ink,then_left,add_sub_cancel_right]
  have hh := stamp_fit l h ha hi
  rwa [stamp,ink,now] at hh

end StandardMapModerateThreshold.Trail

/-!
## Pathwise interpretation of the adjoint operators
-/

namespace StandardMapModerateThreshold.Trail

open Flow hiding level
open Long Runs Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k : ℝ} {h : ℝ → ℝ} {F G : Point → ℝ}
variable {p : Policy} {W : ℝ → ℝ}
variable {i : ℕ} {u : Torus} {X : ℤ → ℝ} {a b c t l : ℤ}

def face (X : ℤ → ℝ) (a b : ℤ) := half X a * exp (seg X (a+1) b)

theorem face_add (X : ℤ → ℝ) (ht : a < t) :
    face X a (t+1) = face X a t * exp (X t) := by
  rw [face,face,seg_succ X ht,exp_add,mul_assoc]

structure Paid (k : ℝ) (u : Torus) (X : ℤ → ℝ) (a b : ℤ) (F : Point → ℝ) : Prop where
  live : Live F
  price : face X a b ≤ F (node k u b)

theorem Paid.left (h : Paid k u X a b F) (hg : Live G) : Paid k u X a b (F+G) :=
  ⟨h.live.add hg,h.price.trans (le_add_of_nonneg_right (hg.nn _))⟩

theorem Paid.right (h : Paid k u X a b F) (hg : Live G) : Paid k u X a b (G+F) :=
  ⟨hg.add h.live,h.price.trans (le_add_of_nonneg_left (hg.nn _))⟩

theorem Paid.push (h : Paid k u X a b F) (hg : Live G)
    (he : exp (X b) ≤ G (node k u b)) (hab : a < b) : Paid k u X a (b+1) (Signal.push k G F) := by
  refine ⟨h.live.push hg k,?_⟩
  rw [face_add _ hab,Signal.push,Function.comp_apply,left_value (h.live.mul hg).period]
  exact mul_le_mul h.price he (exp_pos _).le (h.live.nn _)

theorem Paid.high (h : Paid k u X a b F) (l : Law p k W) (hw : Weight k u W X)
    (hb : high k u b) (hab : a < b) : Paid k u X a (b+1) (outH p k W F) := by
  apply h.push (pref_live l.top k) _ hab
  rw [pref,now,indicator_of_mem (hb.mem l)]
  exact hw.fit _

theorem Paid.middle (h : Paid k u X a b F) (l : Law p k W) (hw : Weight k u W X)
    (hb : middle k u b) (hab : a < b) : Paid k u X a (b+1) (outD p k W F) := by
  apply h.push (pref_live l.mid k) _ hab
  rw [pref,now,indicator_of_mem (hb.mem l)]
  exact hw.fit _

theorem Paid.weak (h : Paid k u X a b F) (l : Law p k W) (hw : Weight k u W X)
    (hb : Small k u b) (hab : a < b) : Paid k u X a (b+1+1) (outW p k W F) := by
  refine (h.push (wick_live l) ?_ hab).high l hw hb.right (by omega)
  rw [wick,indicator_of_mem (pass_at l hb),pref,now,indicator_of_mem (hb.mem l)]
  exact hw.fit _

theorem started (l : Law p k W) (h : Weight k u W X) (ha : alert k u a)
    (hi : half X a ≤ (i:ℝ)) : Paid k u X a (a+1) (start k i) := by
  refine ⟨start_live k i,?_⟩
  rw [face,seg_empty,exp_zero,mul_one]; exact start_fit l h ha hi

def Mids (k : ℝ) (u : Torus) (b t : ℤ) := ∀ c, b ≤ c → c < t → middle k u c

theorem Paid.string (h : Paid k u X a b F) (l : Law p k W) (hw : Weight k u W X)
    (hm : Mids k u b t) (ht : Trail.high k u t)
    (hab : a < b) (hbt : b ≤ t) (hi : t-b < (i:ℤ)) :
    Paid k u X a (t+1) (getHigh p k W F i) := by
  induction i generalizing b F with
  | zero => omega
  | succ i ih =>
    rcases hbt.eq_or_lt with rfl|hb
    · exact (h.high l hw ht hab).left ((h.live.mid l).arrive l i)
    exact (ih (h.middle l hw (hm _ le_rfl hb) hab)
      (fun c hc => hm c (by omega)) (by omega) (by omega) (by omega)).right (h.live.high l)

theorem link_live (l : Law p k W) (h : Live F) (i : ℕ) : Live (link p k W i F) :=
  ((h.mid l).arrive l i).add (h.low l)

theorem first_live (l : Law p k W) (i : ℕ) : Live (Runs.first p k W i) := (first_cost l i).toLive

theorem first_paid (l : Law p k W) (hw : Weight k u W X) (ha : alert k u a)
    (hi : half X a ≤ (i:ℝ)) (hm : Mids k u (a+1) t) (ht : high k u t)
    (hat : a < t) (he : t-a ≤ (i:ℤ)) :
    Paid k u X a (t+1) (Runs.first p k W i) := by
  have h := started l hw ha hi
  by_cases hx : t = a+1
  · subst t
    exact (h.high l hw ht (by omega)).left ((h.live.mid l).arrive l i)
  have hg := h.middle l hw (hm _ le_rfl (by omega)) (by omega)
  exact (hg.string l hw (fun c hc => hm c (by omega)) ht
    (by omega) (by omega) (by omega)).right (h.live.high l)

end StandardMapModerateThreshold.Trail

/-!
## Partition of the ordinary letters before a high
-/

namespace StandardMapModerateThreshold.Trail

open Flow hiding level
open Long Runs Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k s : ℝ} {S : Set ℝ} {h : ℝ → ℝ} {F : Point → ℝ}
variable {p : Policy} {W : ℝ → ℝ} {m : ℝ}
variable {i j e : ℕ} {u : Torus} {X : ℤ → ℝ} {a b c d t l : ℤ}

theorem last_or_clear (m : ℤ → Prop) (a b : ℤ) :
    Clear m a b ∨ ∃ t, a ≤ t ∧ t < b ∧ m t ∧ Clear m (t+1) b := by
  classical
  let S := (Finset.Ico a b).filter m
  by_cases he : S.Nonempty
  · have ht := Finset.mem_filter.mp (S.max'_mem he)
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp ht.1
    exact .inr ⟨_,hl,hu,ht.2,fun i hi hj hm => (show S.max' he < i by omega).not_ge
      (S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,hj⟩,hm⟩))⟩
  exact .inl (fun i hi hj hm => he ⟨i,Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hi,hj⟩,hm⟩⟩)

theorem only_middle (hc : Clear (alert k u) a b) (hh : Clear (high k u) a b)
    (he : ¬ high k u (a-1) ∨ ¬ high k u b) : Mids k u a b := by
  intro i hi hj
  rcases ordinary (hc i hi hj) with hu|hu|hu
  · exact (hh _ hi hj hu).elim
  · exact hu
  rcases he with he|he
  · by_cases h : i = a
    · subst i; exact (he hu.left).elim
    exact (hh (i-1) (by omega) (show i-1 < b by omega) hu.left).elim
  by_cases h : i+1 = b
  · subst b; exact (he hu.right).elim
  exact (hh (i+1) (by omega) (by omega) hu.right).elim

structure Piece (k : ℝ) (u : Torus) (a t : ℤ) : Prop where
  first : alert k u a
  lt : a < t
  clear : Clear (alert k u) (a+1) (t+1)
  last : high k u t

theorem Piece.prev (h : Piece k u a t) (hc : a < c) (ht : c ≤ t)
    (hh : high k u c) : Piece k u a c :=
  ⟨h.first,hc,h.clear.sub le_rfl (by omega),hh⟩

def NoRun (k : ℝ) (u : Torus) (a b d : ℤ) :=
  ∀ s, a ≤ s → s+d ≤ b → ¬ ∀ j, s ≤ j → j < s+d → high k u j

theorem NoRun.sub (h : NoRun k u a b d) {s t : ℤ} (ha : a ≤ s) (hb : t ≤ b) :
    NoRun k u s t d := fun _ hx hy => h _ (ha.trans hx) (hy.trans hb)

theorem NoRun.back (h : NoRun k u a b d) :
    NoRun k (Charts.rev k u) (-b+1) (-a+1) d := by
  intro s hs ht hh
  apply h (-s-d+1) (by omega) (by omega)
  intro j hj hj'
  have h' := hh (-j) (by omega) (by omega)
  rwa [high,reversed,neg_neg] at h'

theorem Piece.linked (h : Piece k u a t) (l : Law p k W) (hw : Weight k u W X)
    (ht : ¬ high k u (t-1)) (hc : a < c) (hct : c < t)
    (hc0 : high k u c) (he : Clear (high k u) (c+1) t) (hn : t-a ≤ (i:ℤ))
    (hf : Paid k u X a (c+1) F) : Paid k u X a (t+1) (link p k W i F) := by
  have hh := h.clear
  have hs := (show c < t-1 by
    by_contra! hb
    have he' : c = t-1 := by omega
    exact ht (he' ▸ hc0))
  rcases ordinary (hh (c+1) (by omega) (by omega)) with hu|hu|hu
  · exact (he _ le_rfl (by omega) hu).elim
  · have hm : Mids k u (c+2) t :=
      only_middle (hh.sub (by omega) (by omega)) (he.sub (by omega) le_rfl)
        (.inl (by rw [show c+2-1 = c+1 by omega]; exact not_lt.mpr hu.2))
    have hd := hf.middle l hw hu (by omega)
    refine (hd.string l hw ?_ h.last (by omega) (by omega) (by omega)).left (hf.live.low l)
    exact fun _ hg => hm _ (by omega)
  have ht' : c+1+1=t := by
    by_contra h'
    exact he (c+1+1) (by omega) (by omega) hu.right
  rw [← ht']
  exact (hf.weak l hw hu (by omega)).right ((hf.live.mid l).arrive l i)

def width (b₀ : Bool) : ℤ := if b₀ then 2 else 5

theorem Piece.paid_single (h : Piece k u a t) (l : Law p k W) (hw : Weight k u W X)
    (hi : half X a ≤ (i:ℝ)) (hn : t-a ≤ (i:ℤ)) (hs : ¬high k u (t-1))
    {b₀ : Bool} (ih : ∀ c, c < t → Piece k u a c → Paid k u X a (c+1) (batch p k W i b₀ e)) :
    Paid k u X a (t+1) (single p k W i b₀ (e+1)) := by
  rcases last_or_clear (high k u) (a+1) t with he|⟨c,hc,ht,hg,he⟩
  · have hm := only_middle (h.clear.sub le_rfl (show t ≤ t+1 by omega)) he
      (.inl (by rw [add_sub_cancel_right]; exact alert_low h.first))
    have hf : Live (batch p k W i b₀ e) := by
      cases b₀
      · exact (batch_cost l (single_cost l i false e)).toLive
      exact (single_cost l i true e).toLive
    exact (first_paid l hw h.first hi hm h.last h.lt hn).left (link_live l hf i)
  have hr := h.linked l hw hs hc ht hg he hn (ih c ht (h.prev hc ht.le hg))
  exact hr.right (first_live l i)

theorem Piece.before (h : Piece k u a t) (ha : high k u (t-1)) : Piece k u a (t-1) := by
  have h₀ := h.lt
  have hx : a ≠ t-1 := fun e => alert_low h.first (e.symm ▸ ha)
  exact h.prev (by omega) (by omega) ha

theorem Piece.consume (h : Piece k u a t) (l : Law p k W) (hw : Weight k u W X)
    (he : Paid k u X a (t-1+1) F) : Paid k u X a (t+1) (outH p k W F) := by
  rw [sub_add_cancel] at he
  exact he.high l hw h.last h.lt

theorem Piece.last_only (h : Piece k u a t) (hn : NoRun k u (a+1) (t+1) 2) :
    ¬ high k u (t-1) := by
  intro hs
  have he := (h.before hs).lt
  apply hn (t-1) (by omega) (by omega)
  intro j hj hj'
  rcases (by omega : j=t-1 ∨ j=t) with rfl|rfl
  · exact hs
  exact h.last

end StandardMapModerateThreshold.Trail

/-!
## Reading a final run of up to four high letters
-/

namespace StandardMapModerateThreshold.Trail

open Flow hiding level
open Long Runs Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k : ℝ} {h : ℝ → ℝ} {F : Point → ℝ}
variable {p : Policy} {W : ℝ → ℝ}
variable {i j e : ℕ} {u : Torus} {X : ℤ → ℝ} {a b c t l : ℤ}
variable {b₀ : Bool}

theorem paid_runs (l : Law p k W) (h : Live F) (hh : Paid k u X a b F ∨
    Paid k u X a b (two p k W F) ∨ Paid k u X a b (three p k W F) ∨
    Paid k u X a b (four p k W F)) : Paid k u X a b (runs p k W false F) := by
  have ht := h.high l
  have hu := ht.high l
  have hv := hu.high l
  rcases hh with h₁|h₂|h₃|h₄
  · exact ((h₁.left ht).left hu).left hv
  · exact ((h₂.right h).left hu).left hv
  · exact (h₃.right (h.add ht)).left hv
  exact h₄.right ((h.add ht).add hu)

theorem Piece.runs (h : Piece k u a t) (l : Law p k W) (hw : Weight k u W X)
    (hn : NoRun k u (a+1) (t+1) 5) (hf : Live F)
    (hs : ∀ c, c ≤ t → Piece k u a c → ¬high k u (c-1) → Paid k u X a (c+1) F) :
    Paid k u X a (t+1) (Runs.runs p k W false F) := by
  apply paid_runs l hf
  by_cases h₁ : high k u (t-1)
  · right
    have e₁ := h.before h₁
    by_cases h₂ : high k u (t-1-1)
    · right
      have e₂ := e₁.before h₂
      by_cases h₃ : high k u (t-1-1-1)
      · right
        have e₃ := e₂.before h₃
        apply h.consume l hw
        apply e₁.consume l hw
        apply e₂.consume l hw
        apply hs _ (by omega) e₃
        intro h₄
        have hh := (e₃.before h₄).lt
        apply hn (t-1-1-1-1) (by omega) (by omega)
        intro j hj hj'
        rcases (by omega : j=t ∨ j=t-1 ∨ j=t-1-1 ∨ j=t-1-1-1 ∨ j=t-1-1-1-1)
          with he|he|he|he|he
        · exact he.symm ▸ h.last
        · exact he.symm ▸ h₁
        · exact he.symm ▸ h₂
        · exact he.symm ▸ h₃
        exact he.symm ▸ h₄
      exact .inl (h.consume l hw (e₁.consume l hw (hs _ (by omega) e₂ h₃)))
    exact .inl (h.consume l hw (hs _ (by omega) e₁ h₂))
  exact .inl (hs _ le_rfl h h₁)

theorem Piece.short (h : Piece k u a t) (l : Law p k W) (hw : Weight k u W X)
    (hi : half X a ≤ (i:ℝ)) (hn : t-a ≤ (i:ℤ)) (he : t-a ≤ (e:ℤ))
    (hv : NoRun k u (a+1) (t+1) (width b₀)) :
    Paid k u X a (t+1) (batch p k W i b₀ e) := by
  induction e generalizing t with
  | zero => have := h.lt; omega
  | succ e ih =>
    have hs (c : ℤ) (hc : c ≤ t) (hh : Piece k u a c) (hg : ¬high k u (c-1)) :
        Paid k u X a (c+1) (single p k W i b₀ (e+1)) :=
      hh.paid_single l hw hi (by omega) hg (fun j hj hj' =>
        ih hj' (by omega) (by omega) (hv.sub le_rfl (by omega)))
    cases b₀
    · exact h.runs l hw hv (single_cost l i false _).toLive hs
    exact hs _ le_rfl h (h.last_only hv)

theorem Piece.singleton (h : Piece k u a t) (l : Law p k W) (hw : Weight k u W X)
    (hi : half X a ≤ (i:ℝ)) (hn : t-a ≤ (i:ℤ)) (he : t-a ≤ (e:ℤ))
    (hv : NoRun k u (a+1) (t+1) 5) (hs : ¬high k u (t-1)) :
    Paid k u X a (t+1) (single p k W i false e) := by
  cases e with
  | zero => have := h.lt; omega
  | succ e =>
    exact h.paid_single l hw hi hn hs (fun c hc hh =>
      hh.short l hw hi (by omega) (by omega) (hv.sub le_rfl (by omega)))

end StandardMapModerateThreshold.Trail

/-!
## Long initial words and final strings of middle letters
-/

namespace StandardMapModerateThreshold.Trail

open Flow hiding level
open Long Runs Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k : ℝ} {h : ℝ → ℝ}
variable {p : Policy} {W : ℝ → ℝ}
variable {i e : ℕ} {u : Torus} {X : ℤ → ℝ} {a b c t l : ℤ}

theorem walk_fit (l : Law p k W) (hw : Weight k u W X) (ha : alert k u a)
    (hi : half X a ≤ (i:ℝ)) (hc : Clear (alert k u) (a+1) t) (ht : a < t) (he : t-a ≤ (e:ℤ)) :
    (high k u (t-1) → Paid k u X a t (walks p k W i e).1) ∧
    (t = a+1 ∨ middle k u (t-1) → Paid k u X a t (walks p k W i e).2) := by
  induction e generalizing t with
  | zero => omega
  | succ e ih =>
    obtain ⟨hl,hr⟩ := walks_live l i e
    have hf := hl.add hr
    by_cases hz : t = a+1
    · subst t
      exact ⟨by rw [add_sub_cancel_right]; exact fun h => (alert_low ha h).elim,
        fun _ => (started l hw ha hi).left (hf.mid l)⟩
    obtain ⟨ih₁,ih₂⟩ := ih (hc.sub le_rfl (show t-1 ≤ t by omega)) (by omega) (by omega)
    have hb : a < t-1 := by omega
    have hp : Paid k u X a (t-1) ((walks p k W i e).1+(walks p k W i e).2) ∨
        a < t-1-1 ∧ Small k u (t-1-1) := by
      by_cases h₀ : t-1 = a+1
      · exact .inl ((ih₂ (.inl h₀)).right hl)
      rcases ordinary (hc (t-1-1) (by omega) (by omega)) with h|h|h
      · exact .inl ((ih₁ h).left hr)
      · exact .inl ((ih₂ (.inr h)).right hl)
      exact .inr ⟨by omega,h⟩
    constructor
    · intro h
      rcases hp with hf'|⟨hm,hs⟩
      · simpa only [sub_add_cancel] using! (hf'.high l hw h hb).left (hl.low l)
      have ht' := (ih (hc.sub le_rfl (show t-1-1 ≤ t by omega)) hm (by omega)).1 hs.left
      simpa only [sub_add_cancel] using! (ht'.weak l hw hs hm).right (hf.high l)
    intro h
    have hd := h.resolve_left hz
    rcases hp with hf'|⟨hm,hs⟩
    · simpa only [sub_add_cancel] using! (hf'.middle l hw hd hb).right (start_live k i)
    have hg := hs.right
    rw [sub_add_cancel] at hg
    exact (not_lt.mpr hd.2 hg).elim

theorem rest_fit (l : Law p k W) (hw : Weight k u W X) (hb : alert k u b)
    (hi : half X b ≤ (i:ℝ)) (hm : Mids k u t b) (ht : t ≤ b) (he : b-t < (e:ℤ)) :
    exp (seg X t b) * half X b ≤ rest p k W i e (node k u t) := by
  induction e generalizing t with
  | zero => omega
  | succ e ih =>
    rw [rest,Pi.add_apply]
    have hr := (rest_cost l i (by norm_num) (by norm_num : (0.2:ℝ) ≤ 0.2) e).live
    rcases ht.eq_or_lt with rfl|ht
    · rw [seg_empty,exp_zero,one_mul]
      exact (stamp_fit l hw hb hi).trans (le_add_of_nonneg_right ((hr.send l.mid k).nn _))
    refine le_add_of_nonneg_of_le ((stamp_live k i).nn _) ?_
    rw [Policy.liftD,send_eq hr.period _ _ _ _ ((hm _ le_rfl ht).mem l),seg_cons _ ht,exp_add,
      mul_assoc]
    exact mul_le_mul (hw.fit _) (ih (fun c hc => hm _ (by omega)) (by omega) (by omega))
      (mul_nonneg (exp_pos _).le (half_pos _ _).le) ((exp_pos _).le.trans (hw.fit _))

end StandardMapModerateThreshold.Trail
