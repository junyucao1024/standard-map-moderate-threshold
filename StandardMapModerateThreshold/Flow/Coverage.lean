module

public import StandardMapModerateThreshold.Flow.Itinerary

/-!
# Payment for an arbitrary ordinary word
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal
open Long

namespace Row

variable {p : Row} {k r E P : ℝ} {G : ℝ → ℝ} {z : Torus} {f : ℤ → ℝ}
variable {a b i : ℤ} {T F : Point → ℝ} {n : ℕ} {h : Bool}

structure Port (p : Row) (k r : ℝ) (z : Torus) (f : ℤ → ℝ) (b : ℤ)
    (T : Point → ℝ) (E : ℝ) : Prop where
  nn : 0 ≤ E
  end_le : E ≤ T (node k z b)
  last : ∀ i, b = i+1 → level k r z i ∈ p.Wd → p.l < level k r z b →
    exp (γ*f i)*E ≤ T (node k z i)

theorem Weights.series_components (hw : p.Weights G) (ht : Pay T)
    (k r : ℝ) (n : ℕ) (h : Bool) (u : Point) :
    let f := p.series k r G T n true
    let g := p.series k r G T n false
    let S := p.series k r G T (n+1) h u
    T u ≤ S ∧ p.liftH k r G f u ≤ S ∧ p.liftD k r G g u ≤ S ∧
      p.optionW k r G h (p.liftH k r G f) u ≤ S := by
  intro f g S
  have hh : 0 ≤ p.liftH k r G f u :=
    (hw.high.pay (hw.series_pay ht _ _ n true) _ _).nn _
  have hd : 0 ≤ p.liftD k r G g u :=
    (hw.mid.pay (hw.series_pay ht _ _ n false) _ _).nn _
  have ho : 0 ≤ p.optionW k r G h (p.liftH k r G f) u :=
    (hw.option_pay (hw.high.pay (hw.series_pay ht _ _ n true) _ _) _ _ _).nn _
  have hs : S = T u + p.liftH k r G f u + p.liftD k r G g u +
      p.optionW k r G h (p.liftH k r G f) u := rfl
  rw [hs]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ht.nn u,hh,hd,ho]

theorem lead {P : Set ℝ} (ht : Track k r z G f) (hp : Cyclic F)
    (hm : level k r z a ∈ P) (ha : a < b) (he : 0 ≤ E)
    (hh : exp (γ*seg f (a+1) b) * E ≤ F (node k z (a+1))) :
    exp (γ*seg f a b) * E ≤ send k r P G F (node k z a) := by
  rw [send_eq hp k r z _ hm,seg_cons f ha,mul_add,exp_add,mul_assoc]
  exact mul_le_mul (ht.fit _) hh (mul_nonneg (exp_pos _).le he) ((exp_pos _).le.trans (ht.fit _))

theorem Weights.word (hw : p.Weights G) (hT : Pay T) (hc : Cyclic T)
    (ht : Track k r z G f) (hp : p.Port k r z f b T E)
    (ha : a ≤ b) (hclear : Clear (p.alarm k r z) a b)
    (hh : p.l < level k r z (a-1) → h = true) (hn : b-a < (n:ℤ)) :
    exp (γ*seg f a b)*E ≤ p.series k r G T n h (node k z a) := by
  induction n generalizing a h with
  | zero => omega
  | succ n ih =>
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hw.series_components hT k r n h (node k z a)
    rcases ha.eq_or_lt with he|he
    · rw [he,seg_empty,mul_zero,exp_zero,one_mul]
      exact hp.end_le.trans (he ▸ h₀)
    have had : a+1 ≤ b := by omega
    have hs := hclear.sub (show a ≤ a+1 by omega) (le_refl b)
    have hn' : b-(a+1) < (n:ℤ) := by omega
    rcases ordinary (hclear a le_rfl he) with hH|hD|⟨hW,hl,hr⟩
    · apply le_trans _ h₁
      exact lead ht (series_cyclic hc p k r G n true) hH he hp.nn
        (ih had hs (fun _ => rfl) hn')
    · apply le_trans _ h₂
      exact lead ht (series_cyclic hc p k r G n false) hD he hp.nn
        (ih had hs (fun h => False.elim (h.not_ge (by rw [add_sub_cancel_right]; exact hD.2))) hn')
    rcases had.eq_or_lt with he'|he'
    · rw [← he',seg_one]
      exact (hp.last a he'.symm hW (by rwa [← he'])).trans h₀
    have hh' := hh hl
    subst h
    apply le_trans _ h₃
    change _ ≤ send k r p.Wd G (send k r p.H G (p.series k r G T n true)) (node k z a)
    apply lead ht ((series_cyclic hc p k r G n true).step _ _ _ _) hW he hp.nn
    exact lead ht (series_cyclic hc p k r G n true) (show level k r z (a+1) ∈ p.H from hr)
      he' hp.nn (ih (by omega) (hs.sub (by omega) le_rfl) (fun _ => rfl) (by omega))

theorem Weights.start_components (hw : p.Weights G) (hT : Pay T)
    (k r : ℝ) (n : ℕ) (u : Point) :
    let f := p.series k r G T n true
    let g := p.series k r G T n false
    let A := p.launch k r G T n false u
    T u ≤ A ∧ p.liftD k r G g u ≤ A ∧ (u ∈ p.past k r → p.liftH k r G f u ≤ A) := by
  intro f g A
  have hd : Pay (p.liftD k r G g) := hw.mid.pay (hw.series_pay hT _ _ n false) _ _
  have hh : Pay (p.liftH k r G f) := hw.high.pay (hw.series_pay hT _ _ n true) _ _
  have hp := (hh.ind (p.past_meas k r)).nn u
  have he : A = T u + p.liftD k r G g u + (p.past k r).indicator (p.liftH k r G f) u := rfl
  rw [he]
  refine ⟨(le_add_of_nonneg_right (hd.nn _)).trans (le_add_of_nonneg_right hp),
    (le_add_of_nonneg_left (hT.nn _)).trans (le_add_of_nonneg_right hp),fun h => ?_⟩
  rw [indicator_of_mem h]
  exact le_add_of_nonneg_left (add_nonneg (hT.nn _) (hd.nn _))

theorem Weights.marked_word (hw : p.Weights G) (hb : p.Budget) (hT : Pay T) (hc : Cyclic T)
    (ht : Track k r z G f) (hp : p.Port k r z f b T E)
    (ha : a < b) (hclear : Clear (p.alarm k r z) (a+1) b)
    (hm : p.label k r z a h) (hn : b-a < (n:ℤ)) :
    exp (γ*seg f (a+1) b)*E ≤ p.launch k r G T n h (node k z (a+1)) := by
  cases h
  · obtain ⟨h₀,h₁,h₂⟩ := hw.start_components hT k r n (node k z (a+1))
    rcases (show a+1 ≤ b by omega).eq_or_lt with he|he
    · rw [he,seg_empty,mul_zero,exp_zero,one_mul]
      exact hp.end_le.trans (he ▸ h₀)
    have hh : level k r z a ∈ p.Wd ∧
        (level k r z (a-1) ≤ p.l ∨ level k r z (a+1) ≤ p.l) := hm
    have hs := hclear.sub (show a+1 ≤ a+1+1 by omega) (le_refl b)
    have ht' (s : Bool) (had : p.l < level k r z (a+1) → s = true) :=
      hw.word (n := n) (h := s) hT hc ht hp (show a+1+1 ≤ b by omega) hs
        (by rw [add_sub_cancel_right]; exact had) (by omega)
    rcases ordinary (hclear (a+1) le_rfl he) with hH|hD|⟨_,hl,_⟩
    · have hr : level k r z (a-1) ≤ p.l := hh.2.resolve_right (not_le_of_gt hH)
      exact (lead ht (series_cyclic hc p k r G n true) hH he hp.nn (ht' _ (fun _ => rfl))).trans
        (h₂ ((node_prior _ _ _ _).mpr hr))
    · exact (lead ht (series_cyclic hc p k r G n false) hD he hp.nn
        (ht' _ (fun he => False.elim (he.not_ge hD.2)))).trans h₁
    rw [add_sub_cancel_right] at hl
    exact False.elim (hl.not_ge (hh.1.2.trans hb.jl))
  exact hw.word hT hc ht hp (by omega) hclear (fun _ => rfl) (by omega : b-(a+1) < ↑(n+1))

end Row

end StandardMapModerateThreshold.Flow

/-!
## Paying terminal factors and the possible last weak letter
-/

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal
open Long

namespace Row

variable {p : Row} {k r E P x y e : ℝ} {G : ℝ → ℝ} {z : Torus} {f : ℤ → ℝ}
variable {a b i : ℤ} {n : ℕ} {h : Bool}

theorem free_port (hw : p.Weights G) (ht : Track k r z G f) (b : ℤ) (n : ℕ) :
    p.Port k r z f b (p.finalFree k r G n) 1 := by
  refine ⟨zero_le_one,le_add_of_nonneg_right ((hw.low.base_pay k r).nn _),?_⟩
  intro i _ hi _
  change exp (γ*f i)*1 ≤ 1 + p.Wd.indicator G (rad k r (node k z i).1)
  rw [mul_one,node_first,indicator_of_mem hi]
  exact (ht.fit i).trans (le_add_of_nonneg_left zero_le_one)

theorem half_eq (G : ℝ → ℝ) {a b x : ℝ} (hx : rad k r x ∈ Ioc a b)
    (hn : √(G (rad k r x)) ≤ n) : half k r G a b n x = √(G (rad k r x)) := by
  rw [half,indicator_of_mem hx,min_eq_right hn]

theorem half_port (hb : p.Budget) (ht : Track k r z G f)
    (hl : level k r z b ≤ if h then p.j else p.w)
    (hn : √(G (level k r z b)) ≤ n) :
    p.Port k r z f b (p.finalHalf k r G h n) (exp (γ*(f b/2))) := by
  have hh : level k r z b ≤ p.l := by
    apply hl.trans
    cases h
    · exact hb.wj.trans hb.jl
    exact hb.jl
  refine ⟨(exp_pos _).le,?_,fun _ _ _ he => False.elim (he.not_ge hh)⟩
  change _ ≤ half k r G 0 (if h then p.j else p.w) n (node k z b).1
  have hx : rad k r (node k z b).1 ∈ Ioc 0 (if h then p.j else p.w) := by
    rw [node_first]; exact ⟨ht.pos _,hl⟩
  rw [half_eq G hx (by rwa [node_first]),node_first]
  exact ht.half b

theorem at_mark (ht : Track k r z G f) (hm : p.label k r z a h)
    (hn : √(G (level k r z a)) ≤ n) :
    p.pick k r G h n (node k z (a+1)).2 = √(G (level k r z a)) := by
  cases h
  · have hu : level k r z a ∈ p.Wd ∧ _ := hm
    have hx : rad k r (node k z (a+1)).2 ∈ Ioc p.w p.j := by rw [node_second]; exact hu.1
    change half k r G p.w p.j n (node k z (a+1)).2 = _
    rw [half_eq G hx (by rwa [node_second]),node_second]
  have hx : rad k r (node k z (a+1)).2 ∈ Ioc 0 p.w := by
    rw [node_second]; exact ⟨ht.pos _,hm⟩
  change half k r G 0 p.w n (node k z (a+1)).2 = _
  rw [half_eq G hx (by rwa [node_second]),node_second]

theorem charge_le {D : ℕ → Point → ℝ} (hw : p.Weights G) (hb : p.Budget)
    {U : ℝ} (hd : p.Terminal U D) (ht : Track k r z G f)
    (hp : p.Port k r z f b (D n) E) (ha : a < b) (hc : Clear (p.alarm k r z) (a+1) b)
    (hm : p.label k r z a h) (hn : b-a < (n:ℤ)) (hn' : √(G (level k r z a)) ≤ n) :
    exp (γ*(f a/2 + seg f (a+1) b))*E ≤
      p.charged k r G h (p.pick k r G h) D n (torusIter k a z) := by
  rw [charged,pairPay,← torusIter_add,add_comm (1:ℤ)]
  change _ ≤ p.pick k r G h n (node k z (a+1)).2 * p.launch k r G (D n) n h (node k z (a+1))
  rw [at_mark ht hm hn', mul_add,exp_add,mul_assoc]
  exact mul_le_mul (ht.half a)
    (hw.marked_word hb (hd.pay n) (hd.cyc n) ht hp ha hc hm hn)
    (mul_nonneg (exp_pos _).le hp.nn) (sqrt_nonneg _)

theorem choose_length (a b : ℤ) (x y : ℝ) :
    ∃ n : ℕ, b-a < (n:ℤ) ∧ x ≤ n ∧ y ≤ n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((b:ℝ)-a) (max x y))
  obtain ⟨hl,hr⟩ := max_lt_iff.mp hn
  exact ⟨n,by exact_mod_cast hl,(max_le_iff.mp hr.le).1,(max_le_iff.mp hr.le).2⟩

local notation "μ₀" => OAI.StandardMapEntropy.area

def Available (k : ℝ) (H : ℕ → Torus → ℝ) (z : Torus) :=
  ∀ i n, H n (torusIter k i z) ≤ envelope H (torusIter k i z)

theorem available {H : ℕ → Torus → ℝ} {c : ℝ} (h : Major H c) (k : ℝ) :
    ∀ᵐ z ∂μ₀, Available k H z := by
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_torusIter k i).quasiMeasurePreserving.ae h.dominates.holds

structure Ready (p : Row) (k r : ℝ) (G : ℝ → ℝ) (z : Torus) : Prop where
  gap : ∀ i j, Available k (p.gapPart k r G i j) z
  stop : ∀ i, Available k (p.endPart k r G i) z
  free : Available k (p.restPart k r G) z

theorem Market.ready (hm : p.Market k r G) (hb : p.Budget) (hs : p.Schedule G P x y e) :
    ∀ᵐ z ∂μ₀, p.Ready k r G z := by
  have ha : ∀ᵐ z ∂μ₀, ∀ i j, Available k (p.gapPart k r G i j) z :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => available (hm.gaps hb hs i j) _
  have he : ∀ᵐ z ∂μ₀, ∀ i, Available k (p.endPart k r G i) z :=
    ae_all_iff.mpr fun i => available (hm.ends hb hs i) _
  filter_upwards [ha,he,available (hm.rests hb hs) k] with z hz hz' hh
  exact ⟨hz,hz',hh⟩

theorem Ready.gap_exp (hv : p.Ready k r G z) (hm : p.Market k r G)
    (hb : p.Budget) (hs : p.Schedule G P x y e)
    (ht : Track k r z G f) (ha : a < b) (hc : Clear (p.alarm k r z) (a+1) b)
    (hl : p.label k r z a h) {j : Bool} (hr : level k r z b ≤ if j then p.j else p.w) :
    exp (γ*(f a/2 + seg f (a+1) b + f b/2)) ≤
      envelope (p.gapPart k r G h j) (torusIter k a z) := by
  obtain ⟨n,hn,h₁,h₂⟩ := choose_length a b (√(G (level k r z a))) (√(G (level k r z b)))
  rw [mul_add,exp_add]
  exact (charge_le hm.toWeights hb (hm.finishes hb hs j) ht
    (half_port hb ht hr h₂) ha hc hl hn h₁).trans (hv.gap h j a n)

theorem Ready.edge_exp (hv : p.Ready k r G z) (hm : p.Market k r G)
    (hb : p.Budget) (hs : p.Schedule G P x y e)
    (ht : Track k r z G f) (ha : a < b) (hc : Clear (p.alarm k r z) (a+1) b)
    (hl : p.alarm k r z a) :
    exp (γ*(f a/2 + seg f (a+1) b)) ≤
      envelope (p.endPart k r G true) (torusIter k a z) +
      envelope (p.endPart k r G false) (torusIter k a z) := by
  obtain ⟨n,hn,h₁,_⟩ := choose_length a b (√(G (level k r z a))) 0
  have he (i : Bool) (h : p.label k r z a i) := (charge_le hm.toWeights hb
    (hm.unmarked hb hs) ht (free_port hm.toWeights ht b n) ha hc h hn h₁).trans (hv.stop i a n)
  rw [← mul_one (exp _)]
  rcases hl with hl|hl
  · exact (he true hl).trans (le_add_of_nonneg_right (envelope_nn _ _))
  exact (he false hl).trans (le_add_of_nonneg_left (envelope_nn _ _))

theorem Ready.free_exp (hv : p.Ready k r G z) (hm : p.Market k r G)
    (hb : p.Budget) (hs : p.Schedule G P x y e)
    (ht : Track k r z G f) (ha : a ≤ b) (hc : Clear (p.alarm k r z) a b) :
    exp (γ*seg f a b) ≤ envelope (p.restPart k r G) (torusIter k a z) := by
  obtain ⟨n,hn,_⟩ := choose_length a b 0 0
  have hd := hm.unmarked hb hs
  rw [← mul_one (exp _)]
  exact (hm.word (hd.pay n) (hd.cyc n) ht (free_port hm.toWeights ht b n)
    ha hc (fun _ => rfl) (by omega : b-a < ↑(n+1))).trans (hv.free a n)

end Row

end StandardMapModerateThreshold.Flow

/-!
## Deterministic coverage in both directions on a common full-measure set
-/

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal
open Long

namespace Row

variable {p : Row} {k r P x y e : ℝ} {G : ℝ → ℝ} {z : Torus} {f : ℤ → ℝ}
variable {a b i : ℤ} {h : Bool}

theorem score_le (x : ℝ) : x ≤ 1/1.87 * exp (γ*x) := by
  rcases le_total x 0 with hx|hx
  · exact hx.trans (by positivity)
  have ht : 1.87 ≤ γ * exp 1 :=
    (by norm_num : (1.87:ℝ) ≤ 0.69075*2.718).trans
      (mul_le_mul γ_lower (by linarith only [exp_one_gt_d9]) (by norm_num) gamma_pos.le)
  have hv := mul_le_mul_of_nonneg_right (add_one_le_exp (γ*x-1)) (exp_pos 1).le
  rw [← exp_add,sub_add_cancel] at hv
  linarith only [hv,mul_le_mul_of_nonneg_right ht hx]

theorem score_pay {x y : ℝ} (hh : exp (γ*x) ≤ y) :
    x ≤ 1/1.87*y :=
  (score_le _).trans (mul_le_mul_of_nonneg_left hh (by norm_num))

theorem after_shift {x y : ℝ} (hh : exp (γ*x) ≤ y) :
    x ≤ 18 + 1/1.87*(η*y) := by
  have ht := mul_le_mul end_discount hh (exp_pos _).le eta_nn
  rw [← exp_add,← mul_add,add_comm (-(18:ℝ)),← sub_eq_add_neg] at ht
  exact sub_le_iff_le_add'.mp (score_pay ht)

theorem twice_shift {x y : ℝ} (hh : exp (γ*x) ≤ y) :
    x ≤ 36 + 1/1.87*(η^2*y) := by
  have he : exp (γ*(-36)) ≤ η^2 := by
    rw [show γ*(-36) = γ*(-18)+γ*(-18) by ring,exp_add,sq]
    exact mul_le_mul end_discount end_discount (exp_pos _).le eta_nn
  have ht := mul_le_mul he hh (exp_pos _).le (sq_nonneg _)
  rw [← exp_add,← mul_add,add_comm (-(36:ℝ)),← sub_eq_add_neg] at ht
  exact sub_le_iff_le_add'.mp (score_pay ht)

theorem reversed_reading (k : ℝ) (z : Torus) (b : ℤ) :
    torusIter k (-b) (Charts.rev k z) = Charts.rev k (torusIter k b z) := by
  rw [Charts.rev_iter,neg_neg]

theorem Ready.right (hv : p.Ready k r G z) (hm : p.Market k r G) (hb : p.Budget)
    (hs : p.Schedule G P x y e) (ht : Track k r z G f) (ha : a < b) (hl : p.alarm k r z a)
    (hc : Clear (p.alarm k r z) (a+1) b) :
    f a/2 + seg f (a+1) b ≤ 18 + 1/1.87 * p.forward k r G (torusIter k a z) := by
  apply (after_shift (hv.edge_exp hm hb hs ht ha hc hl)).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (add_nonneg (envelope_nn _ _) (envelope_nn _ _))) (by norm_num))

theorem Ready.left (hv : p.Ready k r G (Charts.rev k z)) (hm : p.Market k r G)
    (hb : p.Budget) (hs : p.Schedule G P x y e) (ht : Track k r z G f) (ha : a ≤ b)
    (hl : p.alarm k r z b) (hc : Clear (p.alarm k r z) a b) :
    seg f a b + f b/2 ≤ 18 + 1/1.87*p.backward k r G (Charts.rev k (torusIter k b z)) := by
  have hl' : p.alarm k r (Charts.rev k z) (-b) := by
    rw [alarm,label_rev,label_rev,neg_neg]; exact hl
  have he := hv.edge_exp hm hb hs ht.rev (show -b < -a+1 by omega) (clear_rev hc) hl'
  rw [neg_neg,seg_reverse,reversed_reading] at he
  rw [add_comm]
  apply (after_shift he).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (envelope_nn _ _))
    (by norm_num))

theorem covers_fwd {u v x : ℝ} (hx : exp (γ*x) ≤ u) (hv : 0 ≤ v) :
    x ≤ 1/1.87*u + 1/1.87*v :=
  (score_pay hx).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hv))

theorem Ready.gap_bound (hv : p.Ready k r G z) (hr : p.Ready k r G (Charts.rev k z))
    (hm : p.Market k r G) (hb : p.Budget) (hs : p.Schedule G P x y e)
    (ht : Track k r z G f) (ha : a < b) (hl : p.alarm k r z a) (hh : p.alarm k r z b)
    (hc : Clear (p.alarm k r z) (a+1) b) :
    f a/2 + seg f (a+1) b + f b/2 ≤ 1/1.87 * p.forward k r G (torusIter k a z)
      + 1/1.87*p.backward k r G (Charts.rev k (torusIter k b z)) := by
  rcases hl with hl|hl
  · rcases hh with hh|hh
    · have he := hv.gap_exp (j := false) hm hb hs ht ha hc hl hh
      exact covers_fwd (he.trans ((le_add_of_nonneg_right (envelope_nn _ _)).trans
        (le_add_of_nonneg_right (ends_nn _ _ _ _ _)))) (backward_nn _ _ _ _ _)
    have hh' : p.label k r (Charts.rev k z) (-b) false := by
      rw [label_rev,neg_neg]; exact hh
    have hl' : level k r (Charts.rev k z) (-a) ≤ p.w := by
      rw [level_rev,neg_neg]; exact hl
    have hc' := clear_rev hc
    have he := hr.gap_exp (j := false) hm hb hs ht.rev
      (show -b < -a by omega) (by simpa using hc') hh' hl'
    have hs' := seg_reverse f (a+1) b
    rw [show -(a+1)+1 = -a by omega] at hs'
    simp only [neg_neg,hs',reversed_reading] at he
    rw [show f a/2+seg f (a+1) b+f b/2 = f b/2+seg f (a+1) b+f a/2 by ring,
      add_comm (1/1.87 * p.forward _ _ _ _)]
    exact covers_fwd (he.trans (le_add_of_nonneg_right (ends_nn _ _ _ _ _)))
      (forward_nn _ _ _ _ _)
  have hj : level k r z b ≤ p.j := by
    rcases hh with hh|hh
    · exact (show level k r z b ≤ p.w from hh).trans hb.wj
    exact (show level k r z b ∈ p.Wd ∧ _ from hh).1.2
  have he := hv.gap_exp (j := true) hm hb hs ht ha hc hl hj
  exact covers_fwd (he.trans ((le_add_of_nonneg_left (envelope_nn _ _)).trans
    (le_add_of_nonneg_right (ends_nn _ _ _ _ _)))) (backward_nn _ _ _ _ _)

theorem Ready.covers (hv : p.Ready k r G z) (hr : p.Ready k r G (Charts.rev k z))
    (hm : p.Market k r G) (hb : p.Budget) (hs : p.Schedule G P x y e)
    (ht : Track k r z G f) :
    Covers (p.alarm k r z) f
      (fun i => 1/1.87 * p.forward k r G (torusIter k i z))
      (fun i => 1/1.87 * p.backward k r G (Charts.rev k (torusIter k i z)))
      (fun i => 1/1.87 * p.free k r G (torusIter k i z)) :=
  ⟨fun _ => mul_nonneg (by norm_num) (forward_nn _ _ _ _ _),
   fun _ => mul_nonneg (by norm_num) (backward_nn _ _ _ _ _),
   fun _ => mul_nonneg (by norm_num) (free_nn _ _ _ _ _),
   fun _ _ ha hc => twice_shift (hv.free_exp hm hb hs ht ha hc),
   fun _ _ => hv.right hm hb hs ht,
   fun _ _ => hr.left hm hb hs ht,
   fun _ _ => hv.gap_bound hr hm hb hs ht⟩

theorem Ready.paid (hv : p.Ready k r G z) (hr : p.Ready k r G (Charts.rev k z))
    (hm : p.Market k r G) (hb : p.Budget) (hs : p.Schedule G P x y e)
    (ht : Track k r z G f) (ha : a ≤ b) :
    seg f a b ≤ 36 + seg (fun i => p.day k r G (torusIter k i z)) a b := by
  apply (hv.covers hr hm hb hs ht).interval ha |>.trans
  exact add_le_add le_rfl (seg_le fun _ _ _ => by rw [day,mul_add,mul_add])

local notation "μ₀" => OAI.StandardMapEntropy.area

theorem level_pos (hk : 1550 ≤ K k) (hr : 0 < r) :
    ∀ᵐ z ∂μ₀, ∀ i, 0 < level k r z i := by
  have h₀ : ∀ᵐ z ∂μ₀, 0 < level k r z 0 := by
    rw [← lift_measure.map_eq]
    apply ae_map_iff lift_measure.measurable.aemeasurable
      (show MeasurableSet {z | 0 < level k r z 0} from
        (isOpen_lt continuous_const ((continuous_v k 0).abs.div_const r)).measurableSet) |>.mpr
    simp_rw [← projected_level]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae (rad_pos hk hr))
  apply ae_all_iff.mpr
  intro i
  have h := (measurePreserving_torusIter k i).quasiMeasurePreserving.ae h₀
  filter_upwards [h] with z hz
  rwa [level,v_shift,zero_add] at hz

theorem Market.paid (hm : p.Market k r G) (hb : p.Budget) (hs : p.Schedule G P x y e)
    {f : Torus → ℤ → ℝ} (ht : ∀ᵐ u ∂μ₀, Track k r u G (f u)) :
    ∀ᵐ u ∂μ₀, ∀ a b, a ≤ b → seg (f u) a b ≤
      36 + seg (fun i => p.day k r G (torusIter k i u)) a b := by
  have hh := hm.ready hb hs
  have hh' := (Charts.rev_preserving k).quasiMeasurePreserving.ae hh
  filter_upwards [hh,hh',ht] with u hv hr ht'
  exact fun _ _ ha => hv.paid hr hm hb hs ht' ha

end Row

end StandardMapModerateThreshold.Flow
