module

public import StandardMapModerateThreshold.Long.Segment

/-!
# Interval losses and additive majorants
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Long

open Real Finset OAI.StandardMapEntropy

def steps (d : ℤ → ℤ → ℝ) (i : ℤ) := d i (i+1)
def excess (d : ℤ → ℤ → ℝ) (a b : ℤ) := seg (steps d) a b - d a b

structure Account (C : ℤ → ℤ → ℝ) : Prop where
  pos : ∀ a b, a ≤ b → 0 ≤ C a b
  join : ∀ {a b c}, a ≤ b → b ≤ c → C a b + C b c ≤ C a c

structure Budget (d : ℤ → ℤ → ℝ) (f : ℤ → ℝ) (σ : ℝ) : Prop where
  floor : ∀ i, σ ≤ f i
  ceiling : ∀ i, f i ≤ 1
  step : ∀ i, steps d i ≤ f i

variable {L σ : ℝ} {a b c i l r : ℤ} {f g : ℤ → ℝ} {d : ℤ → ℤ → ℝ}

theorem steps_reverse (p : Path L d) : steps (flipPath d) = backwards (steps d) := by
  ext t
  simp only [steps,backwards,flipPath,neg_add,sub_add_cancel]
  rw [← sub_eq_add_neg,p.symm]

theorem excess_reverse (p : Path L d) (a b : ℤ) :
    excess (flipPath d) a b = excess d (-b) (-a) := by
  rw [excess,steps_reverse p,seg_rev,flipPath,p.symm]
  rfl

theorem Budget.reverse (h : Budget d f σ) (p : Path L d) :
    Budget (flipPath d) (backwards f) σ := by
  refine ⟨fun _ => h.floor _,fun _ => h.ceiling _,?_⟩
  rw [steps_reverse p]
  exact fun _ => h.step _

theorem Budget.lower (h : Budget d f σ) (hab : a ≤ b) : σ*((b:ℝ)-a) ≤ seg f a b :=
  seg_lower hab (fun i _ _ => h.floor i)

theorem Budget.upper (h : Budget d f σ) (hab : a ≤ b) : seg f a b ≤ (b:ℝ)-a :=
  (seg_upper hab (fun i _ _ => h.ceiling i)).trans_eq (one_mul _)

theorem Budget.covers (h : Budget d f σ) (a b : ℤ) : seg (steps d) a b ≤ seg f a b :=
  seg_le fun i _ _ => h.step i

theorem Path.unit (p : Path L d) : Budget d (steps d) 0 :=
  ⟨fun _ => p.nonneg _ _,p.step,fun _ => le_rfl⟩

theorem Path.across (p : Path L d) (hab : a ≤ b) : d a b ≤ seg (steps d) a b := by
  refine advance hab (fun i => d a i ≤ seg (steps d) a i) (by simp [p.self]) ?_
  intro i hi _ ih
  rw [seg_succ _ hi]
  exact (p.tri _ _ _).trans (add_le_add_left ih _)

theorem Budget.dist (h : Budget d f σ) (p : Path L d) (hab : a ≤ b) :
    d a b ≤ seg f a b := (p.across hab).trans (h.covers a b)

theorem Path.gap (p : Path L d) (hab : a ≤ b) : d a b ≤ (b:ℝ)-a :=
  (p.across hab).trans (p.unit.upper hab)

theorem Account.seg (h : ∀ i, 0 ≤ f i) : Account (Long.seg f) :=
  ⟨fun _ _ _ => seg_nn h _ _, fun ha hb => (seg_join _ ha hb).le⟩

variable {C D : ℤ → ℤ → ℝ}

theorem Account.add (h : Account C) (g : Account D) :
    Account (fun a b => C a b + D a b) :=
  ⟨fun a b hab => add_nonneg (h.pos a b hab) (g.pos a b hab),fun ha hb => by
    rw [add_add_add_comm]
    exact add_le_add (h.join ha hb) (g.join ha hb)⟩

theorem Account.mul (h : Account C) {w : ℝ} (hw : 0 ≤ w) : Account (fun a b => w*C a b) :=
  ⟨fun a b hab => mul_nonneg hw (h.pos a b hab),fun ha hb => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h.join ha hb) hw⟩

theorem Account.sub (h : Account C) (hl : a ≤ l) (hlr : l ≤ r) (hr : r ≤ b) :
    C l r ≤ C a b := by
  have hs := h.join (hl.trans hlr) hr
  linarith only [hs,h.join hl hlr,h.pos a l hl,h.pos r b hr]

theorem Path.loss (p : Path L d) : Account (excess d) := by
  refine ⟨fun _ _ h => sub_nonneg.mpr (p.across h),?_⟩
  intro a b c hab hbc
  unfold excess
  rw [← seg_join _ hab hbc]
  linarith only [p.tri a b c]

theorem Path.decrease (p : Path L d) (h₁ : a ≤ b) (h₂ : b ≤ c) :
    excess d a c - excess d a b ≤ seg (steps d) b c + d b c := by
  have h := p.tri a c b
  rw [p.symm c b] at h
  unfold excess
  rw [← seg_join _ h₁ h₂]
  linarith only [h]

theorem Path.drift_rows (p : Path L d) (w : Budget d f σ) (hσ : 0.00075 ≤ σ)
    (has : a ≤ b) (hbc : b ≤ c) {ρ κ : ℝ}
    (hr : 0.5 ≤ ρ) (hr' : ρ ≤ 1) (hκ : κ*(1+ρ) ≤ 3*ρ-1)
    (h : ∀ i, a ≤ i → i ≤ b → ρ*seg f i c ≤ d i c) :
    κ*seg f b c - 3 ≤ d a c - d a b := by
  apply p.drift has (fun i => seg f i b) _ (w.dist p hbc) (fun i _ h => w.dist p h) hr hr' hκ
  · intro i hi hi'
    rw [add_comm,seg_join f hi' hbc]
    exact h i hi hi'
  intro i _ hi
  rw [seg_cons f hi,add_comm]
  exact add_le_add_left (hσ.trans (w.floor i)) _

theorem incoming_sum (d : ℤ → ℤ → ℝ) (a : ℤ) (h : b ≤ c) :
    seg (fun i => incoming d a (i+1)) b c = seg (steps d) b c + d a b - d a c := by
  have he : (fun i => incoming d a (i+1)) = fun i => steps d i - (d a (i+1)-d a i) := by
    ext i
    rw [incoming,add_sub_cancel_right,steps]
    abel
  rw [he,seg_sub,seg_diff _ h]
  abel

@[simp] theorem excess_empty (p : Path L d) (a : ℤ) : excess d a a = 0 := by
  simp [excess,p.self]

theorem Path.increments (p : Path L d) (h : a ≤ b) :
    seg (fun i => incoming d a (i+1)) a b = excess d a b := by
  rw [incoming_sum _ _ h,p.self,add_zero,excess]

theorem Path.excess_step (p : Path L d) (h : a ≤ b) :
    excess d a (b+1) = excess d a b + incoming d a (b+1) := by
  rw [← p.increments (show a ≤ b+1 by omega),seg_succ _ h,p.increments h]

end StandardMapModerateThreshold.Long
