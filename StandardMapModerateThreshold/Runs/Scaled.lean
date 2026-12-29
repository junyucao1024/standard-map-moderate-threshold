module

public import StandardMapModerateThreshold.Runs.Adjacent

/-!
# Using the unscaled derivative on moderate rows
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Runs

open Flow hiding level
open Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x s t a r d C : ℝ} {S T : Set ℝ} {g h : ℝ → ℝ} {F G : Point → ℝ}
variable {p : Policy} {W : ℝ → ℝ} {m : ℝ}
variable {i j e : ℕ}

private theorem middle_section (l : Law p k W) (h : Test k 0.2 F m r)
    (ws : Window S) (hg : State k s S g) (hu : s ≤ 0.2) (hm : Fine.Mono k S)
    (hc : 0 ≤ C) (hr : p.V ≤ C*(p.j*unit k-s)) :
    (∫ x in S, Residue k s p.D W F (fun _ => m) g x) ≤ C*r := by
  have hk := l.large
  let G : Point → ℝ := fun _ => m
  have hh : Pay G := pay_const h.pos
  have hi := Residue.int ws hg.toGraph l.mid h.pay hh k
  refine restrict_piece hk ws hm l.mid.span hi (fun _ _ hx => (Residue.zero hx).le) ?_
  intro T ht wt hp
  have hd := hg.sub ht
  have hs : s ≤ 0.21 := by linarith only [hu]
  have hj := l.shared.j
  have ha : s < p.j := by linarith only [hu,hj]
  have hl (x : ℝ) (hx : x ∈ T) := (l.mid.low _ (hp _ hx)).trans (rad_le (unit_large hk) k x)
  have hv : 1/(p.j-s) ≤ 0.2 := by
    rw [div_le_iff₀ (sub_pos.mpr ha)]; linarith only [hu,hj]
  obtain ⟨h₁,h₂⟩ := hd.direct wt hk hs l.toValid.jpos hl hv
  have H := ratios hk wt hd hs (hm.sub ht) l.mid ha hp
  have hb (x : ℝ) (hx : x ∈ T) : densityRatio k s g W x ∈ Icc 0 C := by
    have hu' := denom_low hd.toGraph k hx
    have h₃ : p.j*unit k ≤ Large.A k x :=
      (mul_le_mul_of_nonneg_right (l.mid.low _ (hp _ hx)) (unit_pos hk).le).trans_eq (from_level hk x)
    refine ⟨(H.bdd x hx).1,(div_le_iff₀ (lt_of_lt_of_le (sub_pos.mpr
      (ha.trans_le (hl x hx))) hu')).mpr ?_⟩
    exact (l.mid.price _ (hp _ hx)).2.trans (hr.trans (mul_le_mul_of_nonneg_left
      ((sub_le_sub_right h₃ _).trans hu') hc))
  apply ArcStep.transport wt hd.toGraph h₁ (F := F-G) _
    (h.owes.local_cost h.pay hh h₂) H.meas H.ord hc hb (hi.mono_set ht)
  · intro x hx
    exact (Residue.value (hp _ hx)).le.trans
      (uncapped (h.pay.nn (advance k g x,x)) (hh.nn (advance k g x,x)) (H.low _ hx) (H.high _ hx))
  exact Integrable.sub (graph_int h₁.image h₂.toGraph h.pay) (graph_int h₁.image h₂.toGraph hh)

theorem scaled_middle (l : Law p k W) (h : Test k 0.2 F m r)
    (ws : Window S) (hg : State k s S g) (hu : s ≤ 0.2)
    (hc : 0 ≤ C) (hr : p.V ≤ C*(p.j*unit k-s)) {δ : ℝ}
    (hd : 0 ≤ δ) (hcst : Cost k S δ) :
    (∫ x in S, p.liftD k W F (x,g x)) ≤ (0.0242*m + 4*C*r)*span S δ := by
  have hi := graph_int ws hg.toGraph (l.mid.pay h.pay k (unit k))
  have hj := graph_int ws hg.toGraph (l.mid.pay (pay_const h.pos) k (unit k))
  have hs := l.shared.j
  have hh := hcst _ (mul_nonneg hc h.fee)
    (Residue.int ws hg.toGraph l.mid h.pay (pay_const h.pos) k)
    (fun T ht wt hm => middle_section l h wt (hg.sub ht) hu hm hc hr)
  unfold Residue at hh
  rw [integral_sub hi (Integrable.const_mul hj _),integral_const_mul] at hh
  have hv : (∫ x in S, send k (unit k) p.D W (fun _ => m) (x,g x)) =
      (∫ x in S, baseCost k (unit k) p.D W x) * m := integral_mul_const _ _
  rw [hv] at hh
  have hq := (l.mid.low_mass (density l.large) l.large (by linarith only [hs]) l.l₂ ws hcst).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l.id (by norm_num)) (span_nn S hd))
  have hn := setIntegral_nonneg (μ := volume) ws.op.measurableSet
    (fun x _ => (l.mid.base_pay k (unit k)).nn x)
  rw [add_mul,mul_assoc 4 C r]
  apply (sub_le_iff_le_add'.mp hh).trans
  apply add_le_add_left
  refine (mul_le_mul (show ArcStep.price s ≤ 1.00034 by
    unfold ArcStep.price; linarith only [hu]) (mul_le_mul_of_nonneg_right hq h.pos)
    (mul_nonneg hn h.pos) (by norm_num)).trans ?_
  have he := mul_nonneg (span_nn S hd) h.pos
  linarith only [he,mul_le_mul_of_nonneg_right l.shared.ID he]

/-- One bound for recurrent rows and a separate one for the horizontal initial slice. -/
structure ReturnBudget (k d : ℝ) : Prop where
  bound : ∃ C D m : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ m ∧
    1.383 ≤ C*(5.65*unit k-0.2) ∧ 1.383 ≤ D*(5.65*unit k) ∧
    4.46+(0.0242*m+4*C*(0.502*m)) ≤ m ∧
    4.46*(0.0242*m+4*D*(0.502*m)) ≤ d

private theorem scaled_rest (l : Law p k W) (i : ℕ) (hc : 0 ≤ C) (hM : 0 ≤ m)
    (hv : 1.383 ≤ C*(5.65*unit k-0.2)) (hr : 4.46+(0.0242*m+4*C*(0.502*m)) ≤ m)
    (e : ℕ) : Test k 0.2 (rest p k W i e) m (0.502*m) := by
  induction e with
  | zero => exact (test_zero k 0.2).weaken hM (by positivity)
  | succ e ih =>
    let a := 0.0242*m+4*C*(0.502*m)
    have ha : 0 ≤ a := by unfold a; positivity
    have he : Test k 0.2 (p.liftD k W (rest p k W i e)) a (0.502*a) := by
      have hi := ih.live.send l.mid k
      refine ⟨hi.toPay,hi.period,ha,by positivity,?_⟩
      intro S ws g hg
      have hv' : p.V ≤ C * (p.j*unit k - 0.2) := by rw [l.shared.j]; exact l.shared.V.trans hv
      apply (scaled_middle l ih ws hg le_rfl hc hv' (by norm_num) (Flow.cost l.large ws le_rfl)).trans
      change a*_ ≤ _
      unfold span
      linarith only
    exact ((stamp_test l.large 0.2 i).add he).weaken hr (by unfold a; linarith only [hr])

theorem ReturnBudget.price (h : ReturnBudget k d) (l : Law p k W) (i e : ℕ) :
    pair (start k i) (returnCost p k W i e) ≤ d := by
  obtain ⟨C,D,m,hc,hd,hm,hv,hx,hr,hs⟩ := h.bound
  have he := scaled_rest l i hc hm hv hr e
  have hb : p.V ≤ D*(p.j*unit k-0) := by rw [l.shared.j,sub_zero]; exact l.shared.V.trans hx
  refine le_trans (start_price l.large i (return_live l i e)
    (show 0 ≤ 0.0242*m+4*D*(0.502*m) by positivity) ?_) hs
  intro x
  have hi := scaled_middle l he (window_Ioo _ _) (constant (by linarith only [l.large])
    (le_refl (0:ℝ)) x _) (by norm_num) hd hb le_rfl (cost_period l.large)
  rwa [span_period,mul_one] at hi

theorem ReturnBudget.of_lower {K₀ C D t : ℝ} (hl : K₀ ≤ K k) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hm : 0 ≤ t) (hv : 1.383 ≤ C*(5.65*((K₀+4)/1554)-0.2))
    (hx : 1.383 ≤ D*(5.65*((K₀+4)/1554)))
    (hr : 4.46+(0.0242*t+4*C*(0.502*t)) ≤ t)
    (hs : 4.46*(0.0242*t+4*D*(0.502*t)) ≤ d) : ReturnBudget k d := by
  refine ⟨C,D,t,hc,hd,hm,hv.trans ?_,hx.trans ?_,hr,hs⟩ <;> rw [unit,M_eq] <;> gcongr

end StandardMapModerateThreshold.Runs
