module

public import StandardMapModerateThreshold.Comparable.Waves

/-!
# Time and phase on one complete half-period
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Comparable

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter Motion Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z s t a b B d : ℝ} {j l : ℕ} {u v : Arm k B}
variable {F : Fit u x} {G : Fit v x} {j : ℤ}

def localY (F : Fit u x) (j : ℤ) (z : ℝ) := F.phase z-(j:ℝ)/2

def localX (G : Fit v x) (j l : ℤ) (z : ℝ) := G.phase z-(j:ℝ)/2+0.5-(l:ℝ)

structure Half (F : Fit u x) (j : ℤ) (s t : ℝ) : Prop where
  left : s ∈ patch k x
  right : t ∈ patch k x
  ab : s ≤ t
  start : F.phase s = (j:ℝ)/2 - 0.25
  finish : F.phase t = (j:ℝ)/2 + 0.25

namespace Half

variable (H : Half F j s t)
include H

theorem subset : Icc s t ⊆ patch k x := between H.left H.right

theorem curve : Curve F.phase F.speed s t := F.curve H.left H.right H.ab

theorem Y : Curve (localY F j) F.speed s t :=
  ⟨H.ab,fun _ _ => (F.der _).sub_const _,F.cont.continuousOn,fun _ h => F.pos (H.subset h)⟩

theorem X (G : Fit v x) (l : ℤ) : Curve (localX G j l) G.speed s t :=
  ⟨H.ab,fun _ _ => (((G.der _).sub_const _).add_const _).sub_const _,
    G.cont.continuousOn,fun _ h => G.pos (H.subset h)⟩

theorem endpoints : localY F j s = -0.25 ∧ localY F j t = 0.25 := by
  unfold localY; rw [H.start,H.finish]; constructor <;> ring

theorem span : F.phase t - F.phase s = 0.5 := by rw [H.start,H.finish]; ring

theorem pos : 0 < t-s := by
  apply sub_pos.mpr
  exact H.ab.lt_of_ne fun he => by have hi := H.span; rw [he,sub_self] at hi; norm_num at hi

theorem scaled : u.ρ*(t-s) ≤ 0.764 := by
  have hi := H.curve.lower (fun z hz => (F.bounds (H.subset (Ioo_subset_Icc_self hz))).1)
  linarith only [hi,H.span]

omit H in
theorem difference (ha : a ∈ Icc s t) (hb : b ∈ Icc s t) : |a-b| ≤ t-s :=
  abs_le.mpr ⟨by linarith only [ha.1,hb.2],by linarith only [ha.2,hb.1]⟩

theorem rate_diff (ha : a ∈ Icc s t) (hb : b ∈ Icc s t) :
    |F.speed a-F.speed b| ≤ 0.00261*u.ρ := by
  have he := F.variation (H.subset hb) (H.subset ha)
  have hl := mul_le_mul_of_nonneg_right (difference ha hb) (sq_nonneg u.ρ)
  linarith only [he,hl,mul_le_mul_of_nonneg_right H.scaled u.posρ.le,u.posρ]

theorem clock (ha : a ∈ Icc s t) : 0.498 ≤ (t-s)*F.speed a ∧ (t-s)*F.speed a ≤ 0.502 := by
  have hl := H.curve.lower (a:=F.speed a-0.00261*u.ρ) (fun z hz => by
    linarith only [(abs_le.mp (H.rate_diff ha (Ioo_subset_Icc_self hz))).2])
  have hr := H.curve.upper (a:=F.speed a+0.00261*u.ρ) (fun z hz => by
    linarith only [(abs_le.mp (H.rate_diff ha (Ioo_subset_Icc_self hz))).1])
  constructor <;> linarith only [hl,hr,H.scaled,H.span]

theorem middle (ha : -0.25 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.25) :
    ∃ c ∈ Icc s t, ∃ d ∈ Icc s t, c ≤ d ∧ localY F j c = a ∧ localY F j d = b := by
  obtain ⟨c,hc,he⟩ := H.Y.surject (z:=a) (by rw [H.endpoints.1,H.endpoints.2]; exact ⟨ha,hab.trans hb⟩)
  obtain ⟨d,hd,hf⟩ := H.Y.surject (z:=b) (by rw [H.endpoints.1,H.endpoints.2]; exact ⟨ha.trans hab,hb⟩)
  exact ⟨c,hc,d,hd,(H.Y.rise.le_iff_le hc hd).mp (by rw [he,hf]; exact hab),he,hf⟩

end Half

def OrderOn (F : Fit u x) (G : Fit v x) (s t : ℝ) :=
  ∀ z ∈ Icc s t, F.speed z ≤ G.speed z

structure Tested (F : Fit u x) (G : Fit v x) (j : ℤ) (s t a : ℝ) : Prop extends Half F j s t where
  order : OrderOn F G s t
  test : ∀ z ∈ Icc s t, |localY F j z| ≤ 0.245 → z ∉ free u v a x → ∀ l : ℤ,
    Restriction u v z (parity j) (cosine (localY F j z)) (cosine (localX G j l z)) (ratio F G z)

theorem Half.tested {P : Polynomial ℝ} (H : Half F j s t)
    (h : Proxy u v a x P) (ho : OrderOn F G s t)
    (hn : ¬∃ z ∈ Ioo s t, 0 < parity j * P.eval z) : Tested F G j s t a := by
  refine ⟨H,ho,?_⟩
  intro z hz he hu l
  obtain ⟨y,hy,hh,hd⟩ := near_hit hu
  have hb := H.subset hz
  have hc := abs_le.mp (F.near_phase hb hy hd)
  unfold localY at he
  have h₁ : s < y := by
    by_contra! hl
    have hw := (F.curve hy H.left hl).ends
    linarith only [hw,hc.2,H.start,(abs_le.mp he).1]
  have h₂ : y < t := by
    by_contra! hl
    have hw := (F.curve H.right hy hl).ends
    linarith only [hw,hc.1,H.finish,(abs_le.mp he).2]
  exact normalized F G h hb hy hd (ho z hz) (parity_sign j) hh
    (le_of_not_gt fun h' => hn ⟨y,⟨h₁,h₂⟩,h'⟩) (cos_shift _ _) (cos_other _ _ _) (core_cos he)

end StandardMapModerateThreshold.Comparable

/-!
## Converting phase gaps to free length
-/

namespace StandardMapModerateThreshold.Comparable

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter Motion Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z s t a b r B g p q d : ℝ} {j l : ℕ} {u v : Arm k B}
variable {F : Fit u x} {G : Fit v x} {j l : ℤ}

def kept (F : Fit u x) (v : Arm k B) (j : ℤ) (a : ℝ) :=
  {z | |localY F j z| ≤ 0.245} ∩ (free u v a x)ᶜ

theorem kept_meas (F : Fit u x) (v : Arm k B) (j : ℤ) (a : ℝ) :
    MeasurableSet (kept F v j a) := by
  have he : Continuous F.phase := continuous_iff_continuousAt.mpr fun z => (F.der z).continuousAt
  exact (measurableSet_le ((he.sub continuous_const).abs.measurable)
    measurable_const).inter (free_meas _ _ _ _).compl

theorem Curve.length_band {f g : ℝ → ℝ} {S : Set ℝ} (H : Curve f g s t)
    (hS : MeasurableSet S) (hp : p ≤ q)
    (ha : ∀ z ∈ Ioo s t, a ≤ g z) (hb : ∀ z ∈ Ioo s t, z ∈ S → f z ∈ Icc p q) :
    a * len S s t ≤ q-p := by
  refine (H.band hS measurableSet_Icc ha hb).trans ?_
  exact (measureReal_mono inter_subset_right measure_Icc_lt_top.ne).trans_eq
    (volume_real_Icc.trans (max_eq_left (sub_nonneg.mpr hp)))

namespace Half

variable (H : Half F j s t)
include H

theorem omission {S : Set ℝ} (hp : -0.245 ≤ p) (hpq : p ≤ q) (hq : q ≤ 0.245)
    (he : ∀ z ∈ Icc s t, z ∈ kept F v j a → localY F j z ∈ Icc p q → z ∈ S) :
    (q-p)*(t-s) ≤ 0.502*(len (free u v a x) s t + len S s t) := by
  obtain ⟨c,hc,d,hd,hcd,h₁,h₂⟩ := H.middle (a:=p) (b:=q)
    (by linarith only [hp]) hpq (by linarith only [hq])
  have hi := (H.Y.sub hc.1 hd.2 hcd).upper (a:=0.502/(t-s)) fun z hz =>
    (le_div_iff₀ H.pos).mpr (by linarith only [(H.clock
      (Icc_subset_Icc hc.1 hd.2 (Ioo_subset_Icc_self hz))).2])
  rw [div_mul_eq_mul_div,le_div_iff₀ H.pos,h₁,h₂] at hi
  have hsub := Ioo_subset_Ioo hc.1 hd.2
  have hh : d-c ≤ len (free u v a x) c d + len S c d := by
    refine len_cover hcd (fun z hz hn => ?_)
    have hy := H.Y.rise.monotoneOn
    have hz' := Ioo_subset_Icc_self (hsub hz)
    have h₃ := h₁ ▸ hy hc hz' hz.1.le
    have h₄ := h₂ ▸ hy hz' hd hz.2.le
    exact he z hz' ⟨abs_le.mpr ⟨hp.trans h₃,h₄.trans hq⟩,hn⟩ ⟨h₃,h₄⟩
  linarith only [hi,hh,len_subset (free u v a x) hsub,len_subset S hsub]

theorem retained (v : Arm k B) (a : ℝ) :
    0.97*(t-s) ≤ len (free u v a x) s t + len (kept F v j a) s t := by
  have h := H.omission (v:=v) (a:=a) (S:=kept F v j a)
    le_rfl (by norm_num) le_rfl (fun _ _ hz _ => hz)
  linarith only [h,H.pos]

end Half

def Full (u v : Arm k B) := u.ρ = 1 ∨ v.ρ = 1
def Small (F : Fit u x) (G : Fit v x) (s t r : ℝ) :=
  ∀ z ∈ Icc s t, F.speed z ≤ r * G.speed z

theorem OrderOn.sub (h : OrderOn F G s t) (ha : s ≤ a) (hb : b ≤ t) :
    OrderOn F G a b := fun z hz => h z (Icc_subset_Icc ha hb hz)

theorem Small.sub (h : Small F G s t r) (ha : s ≤ a) (hb : b ≤ t) :
    Small F G a b r := fun z hz => h z (Icc_subset_Icc ha hb hz)

theorem full_speed (hp : Full u v) (hz : z ∈ patch k x) (ho : F.speed z ≤ G.speed z) :
    0.655 ≤ G.speed z := by
  rcases hp with h|h
  · linarith only [(F.bounds hz).1,h,ho]
  linarith only [(G.bounds hz).1,h]

namespace Tested

variable (H : Tested F G j s t a)
include H

theorem floor (hz : z ∈ Icc s t) : 0.498/(t-s) ≤ G.speed z :=
  ((div_le_iff₀ H.pos).mpr (by linarith only [(H.clock hz).1] :
    0.498 ≤ F.speed z*(t-s))).trans (H.order z hz)

theorem band (l : ℤ) (hpq : p ≤ q)
    (h : ∀ z ∈ Icc s t, z ∈ kept F v j a → localX G j l z ∈ Icc p q) :
    0.498 * len (kept F v j a) s t ≤ (q-p)*(t-s) := by
  have hi := Curve.length_band (H.X G l) (kept_meas F v j a) hpq
    (fun _ hz => H.floor (Ioo_subset_Icc_self hz)) (fun z hz => h z (Ioo_subset_Icc_self hz))
  rwa [div_mul_eq_mul_div,div_le_iff₀ H.pos] at hi

theorem range (l : ℤ) (hz : z ∈ Icc s t) (he : z ∈ kept F v j a) :
    -0.0005 ≤ cosine (localX G j l z) ∧
    cosine (localX G j l z) ≤ cosine (localY F j z) + 0.0019 := by
  have hh := H.test z hz he.1 he.2 l
  have hr : 0 < ratio F G z := div_pos (F.pos (H.subset hz)) (G.pos (H.subset hz))
  have hm : ratio F G z ≤ 1 := (div_le_one (G.pos (H.subset hz))).mpr (H.order z hz)
  exact ⟨hh.lo,hh.hi.trans (add_le_add_left
    (mul_le_of_le_one_left (by linarith only [core_cos he.1]) (pow_le_one₀ hr.le hm)) _)⟩

end Tested

end StandardMapModerateThreshold.Comparable

/-!
## A periodic arc cost when cancellation is far from resonance
-/

namespace StandardMapModerateThreshold.Comparable

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter Motion Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z s t a r B w p : ℝ} {j : ℕ} {u v : Arm k B}
variable {F : Fit u x} {G : Fit v x} {j : ℤ}

def arcs (r : ℝ) := {z | cosine z ∈ Icc (-0.0005) (r^2 + 0.0019)}

theorem arcs_meas (r : ℝ) : MeasurableSet (arcs r) :=
  measurableSet_Icc.preimage (by unfold cosine; fun_prop : Measurable Oscillation.cosine)

theorem arcs_period (r : ℝ) : periodic (arcs r) 1 := by
  intro z; simp only [arcs,mem_ofPred_eq,cos_turn]

theorem arc_length (hp' : p ≤ 0.251) (hr : r^2+0.0019 < cosine p) :
    len (arcs r) (-0.5) (-0.5+1) ≤ 2*(0.251-p) := by
  have he : Ioo (-0.5) (-0.5+1) ∩ arcs r ⊆ Icc (-0.251) (-p) ∪ Icc p 0.251 := by
    intro z hz
    have hi := hz.1
    have hl : |z| ≤ 0.5 := abs_le.mpr ⟨hi.1.le,by linarith only [hi.2]⟩
    have ha : |z| ≤ 0.251 := le_of_not_gt fun h => (edge_cos h.le hl).not_ge hz.2.1
    have hb : p ≤ |z| := by
      by_contra! hh
      have h := cos_anti (abs_nonneg _) (show p ≤ 0.5 by linarith only [hp']) hh.le
      rw [cos_abs] at h
      exact hr.not_ge (h.trans hz.2.2)
    rcases le_total z 0 with hh|hh
    · rw [abs_of_nonpos hh] at ha hb
      exact Or.inl ⟨by linarith only [ha],by linarith only [hb]⟩
    rw [abs_of_nonneg hh] at ha hb
    exact Or.inr ⟨hb,ha⟩
  refine (measureReal_mono he (measure_union_ne_top measure_Icc_lt_top.ne
    measure_Icc_lt_top.ne)).trans ((measureReal_union_le _ _).trans ?_)
  rw [volume_real_Icc,volume_real_Icc,max_eq_left (by linarith only [hp']),
    max_eq_left (by linarith only [hp'])]
  linarith only

theorem arc_small : len (arcs 0.52) (-0.5) (-0.5+1) ≤ 0.10 :=
  (arc_length (by norm_num) small_cos).trans (by norm_num)

theorem arc_mid : len (arcs 0.96) (-0.5) (-0.5+1) ≤ 0.38 :=
  (arc_length (by norm_num) mid_cos).trans (by norm_num)

namespace Tested

variable (H : Tested F G j s t a)
include H

theorem arc (hr : Small F G s t r) {w : ℝ} (hw : ∀ z ∈ Icc s t, w ≤ G.speed z) :
    w*len (kept F v j a) s t ≤ len (arcs r) (localX G j 0 s) (localX G j 0 t) := by
  refine (H.X G 0).band (kept_meas _ _ _ _) (arcs_meas r)
    (fun _ hz => hw _ (Ioo_subset_Icc_self hz)) ?_
  intro z hz he
  have hi := Ioo_subset_Icc_self hz
  have hh := H.test z hi he.1 he.2 0
  have hf : 0 < ratio F G z := div_pos (F.pos (H.subset hi)) (G.pos (H.subset hi))
  have hg : ratio F G z ≤ r := (div_le_iff₀ (G.pos (H.subset hi))).mpr (hr z hi)
  refine ⟨hh.lo,hh.hi.trans (add_le_add_left ?_ _)⟩
  exact (mul_le_of_le_one_right (sq_nonneg _) (cos_le_one _)).trans (pow_le_pow_left₀ hf.le hg 2)

theorem small (hp : Full u v) (hr : Small F G s t 0.52) :
    0.48*(t-s) ≤ len (free u v a x) s t := by
  have h := (arcs_period _).whole (arcs_meas _) arc_small (H.X G 0).ends
  have hl := H.arc hr (fun z hz => full_speed hp (H.subset hz) (H.order z hz))
  have hm := H.arc hr (fun _ hz => H.floor hz)
  rw [div_mul_eq_mul_div,div_le_iff₀ H.pos] at hm
  have he := (H.X G 0).upper (fun _ hz => G.upper (H.subset (Ioo_subset_Icc_self hz)))
  rcases le_total 0.76 (t-s) with hs|hs
  · linarith only [H.retained v a,hl,h,he,hs]
  have hc : localX G j 0 t-localX G j 0 s ≤ 1.03 := by linarith only [he,hs]
  have hh : len (arcs 0.52) (localX G j 0 s) (localX G j 0 t) ≤ 0.204 := by
    linarith only [h,hc]
  linarith only [H.retained v a,hm,mul_le_mul_of_nonneg_right hh H.pos.le,H.pos]

theorem short (hp : Full u v) (hr : ¬ Small F G s t 0.52) :
    localX G j 0 t-localX G j 0 s ≤ 1 := by
  unfold Small at hr
  push Not at hr
  obtain ⟨z,hz,hh⟩ := hr
  have he := full_speed hp (H.subset hz) (H.order z hz)
  have hl : t-s ≤ 1.48 := by
    linarith only [mul_le_mul_of_nonneg_left he H.pos.le,
      mul_le_mul_of_nonneg_left hh.le H.pos.le,(H.clock hz).2,H.pos]
  have hg := (H.X G 0).upper (a:=G.speed z+0.006) (fun y hy => by
    have hy' := Ioo_subset_Icc_self hy
    linarith only [(abs_le.mp (G.lip (H.subset hz) (H.subset hy'))).2,
      Half.difference hy' hz,hl])
  linarith only [hg,hl,mul_le_mul_of_nonneg_left hh.le H.pos.le,(H.clock hz).2]

theorem mid (hp : Full u v) (hr : Small F G s t 0.96) :
    0.17*(t-s) ≤ len (free u v a x) s t := by
  by_cases h : Small F G s t 0.52
  · linarith only [H.small hp h,H.pos]
  have he := (arcs_period _).sub (arcs_meas _) arc_mid (H.short hp h)
  have hm := (H.arc hr (fun _ hz => H.floor hz)).trans he
  rw [div_mul_eq_mul_div,div_le_iff₀ H.pos] at hm
  linarith only [H.retained v a,hm,H.pos]

end Tested

end StandardMapModerateThreshold.Comparable

/-!
## Half-periods close to equal speed
-/

namespace StandardMapModerateThreshold.Comparable

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter Motion Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z s t B : ℝ} {j l : ℕ} {u v : Arm k B}
variable {F : Fit u x} {G : Fit v x} {j l : ℤ}

def offset (F : Fit u x) (G : Fit v x) (z : ℝ) := G.phase z - F.phase z + 0.5

theorem offset_local (F : Fit u x) (G : Fit v x) (j l : ℤ) (z : ℝ) :
    localX G j l z - localY F j z = offset F G z - (l:ℝ) := by
  unfold offset localX localY
  ring

theorem offset_der (F : Fit u x) (G : Fit v x) (z : ℝ) :
    HasDerivAt (offset F G) (G.speed z-F.speed z) z :=
  ((G.der z).sub (F.der z)).add_const _

theorem OrderOn.mono (h : OrderOn F G s t) : MonotoneOn (offset F G) (Icc s t) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun z _ => (offset_der F G z).continuousAt.continuousWithinAt)
    (fun z _ => (offset_der F G z).differentiableAt.differentiableWithinAt)
  intro z hz
  rw [(offset_der F G _).deriv]
  exact sub_nonneg.mpr (h _ (interior_subset hz))

structure Near (F : Fit u x) (G : Fit v x) (j : ℤ) (s t : ℝ) : Prop extends Half F j s t where
  order : OrderOn F G s t
  full : Full u v
  large : ¬ Small F G s t 0.96

namespace Near

variable (H : Near F G j s t)
include H

theorem short : t-s ≤ 0.8 := by
  have h := H.large
  unfold Small at h
  push Not at h
  obtain ⟨z,hz,hh⟩ := h
  have he := full_speed H.full (H.subset hz) (H.order z hz)
  linarith only [mul_le_mul_of_nonneg_left he H.pos.le,
    mul_le_mul_of_nonneg_left hh.le H.pos.le,(H.clock hz).2,H.pos]

theorem close (hz : z ∈ Icc s t) : 0.95*G.speed z ≤ F.speed z := by
  have h := H.large
  unfold Small at h
  push Not at h
  obtain ⟨y,hy,hh⟩ := h
  have he := full_speed H.full (H.subset hz) (H.order z hz)
  have hf := F.lip (H.subset hz) (H.subset hy)
  have hg := G.lip (H.subset hz) (H.subset hy)
  linarith only [(abs_le.mp hf).2,(abs_le.mp hg).1,he,hh,Half.difference hy hz,H.short]

theorem fast_clock (hz : z ∈ Icc s t) : (t-s)*G.speed z ≤ 0.529 := by
  linarith only [(H.clock hz).2,mul_le_mul_of_nonneg_left (H.close hz) H.pos.le,H.pos]

theorem span_fast : G.phase t-G.phase s ≤ 0.527 := by
  have H' := G.curve H.left H.right H.ab
  have hi := setIntegral_mono_on (H'.int.const_mul 0.95) H.curve.int measurableSet_Ioo
    (fun z hz => H.close (Ioo_subset_Icc_self hz))
  rw [integral_const_mul,H'.length,H.curve.length] at hi
  linarith only [hi,H.span]

theorem spread (hy : y ∈ Icc s t) (hz : z ∈ Icc s t) : offset F G y - offset F G z ≤ 0.027 := by
  have hl := H.order.mono (left_mem_Icc.mpr H.ab) hz hz.1
  have hr := H.order.mono hy (right_mem_Icc.mpr H.ab) hy.2
  have hu : offset F G t-offset F G s ≤ 0.027 := by
    unfold offset; linarith only [H.span_fast,H.span]
  linarith only [hl,hr,hu]

end Near

theorem Fit.defect_bound (F : Fit u x) (hs : s ∈ patch k x) (ht : t ∈ patch k x)
    (hp : 0 < t-s) (hh : t-s ≤ 0.8)
    (hc : ∀ z ∈ Icc s t, 0.498 ≤ (t-s)*F.speed z ∧ (t-s)*F.speed z ≤ 0.529) :
    len (exceptional u 113) s t ≤ 0.0085*(t-s) := by
  have hst := (sub_pos.mp hp).le
  have he (z : ℝ) (hz : z ∈ Ioo s t) : 0.497/(t-s) ≤ u.rate z ∧ u.rate z ≤ 0.530/(t-s) := by
    rw [div_le_iff₀ hp,le_div_iff₀ hp]
    have hi := Ioo_subset_Icc_self hz
    have hl := hc z hi
    have hr := abs_le.mp (F.err (between hs ht hi))
    constructor <;> linarith only [hl.1,hl.2,mul_le_mul_of_nonneg_left hr.1 hp.le,
      mul_le_mul_of_nonneg_left hr.2 hp.le,mul_le_mul_of_nonneg_left u.maxρ hp.le,hh,hp]
  have h := arm_curve u F.center hs ht hst
  have hi := h.upper (fun z hz => (he z hz).2)
  rw [div_mul_cancel₀ _ hp.ne'] at hi
  have hh' := exceptional_cost h F.center (Ioo_subset_Icc_self.trans (between hs ht))
    (by norm_num : (0:ℝ) ≤ 113) (by norm_num) (fun z hz => (he z hz).1)
  have hn : 0.497/(t-s)*len (exceptional u 113) s t ≤ 0.0041 := by linarith only [hi,hh']
  rw [div_mul_eq_mul_div,div_le_iff₀ hp] at hn
  linarith only [hn,hp]

theorem Near.defects_small (H : Near F G j s t) :
    len (defects u v) s t ≤ 0.017*(t-s) := by
  have hl := F.defect_bound H.left H.right H.pos H.short fun z hz =>
    ⟨(H.clock hz).1,by linarith only [(H.clock hz).2]⟩
  have hr := G.defect_bound H.left H.right H.pos H.short fun z hz =>
    ⟨(H.clock hz).1.trans (mul_le_mul_of_nonneg_left (H.order z hz) H.pos.le),H.fast_clock hz⟩
  exact (len_union _ _ _ _).trans (by linarith only [hl,hr])

end StandardMapModerateThreshold.Comparable
