module

public import StandardMapModerateThreshold.Turn.Middle

/-!
# Choosing the lift between consecutive integer crossings
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Turn

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z t a b r s B : ℝ} {i j n : ℕ}

open Beam Ripple Swing Twist
open Oscillation (cosine)
open Comparable (cos_anti cos_abs)

variable {g f : ℝ → ℝ} {S : Set ℝ} {m w : ℝ}
variable {u v : Arm k B}
variable {l : ℤ} {c : ℝ}
variable {F : Track u x} {G : Track v x}

def offset (F : Track u x) (G : Track v x) (t : ℝ) := G.f t - F.f t + 0.5

def Cross (F : Track u x) (G : Track v x) (a b : ℝ) :=
  ∃ m : ℤ, offset F G a < (m:ℝ) ∧ (m:ℝ) < offset F G b

theorem Pair.mono (H : Pair F G a b) : MonotoneOn (Turn.offset F G) (Icc a b) :=
  fun _ hs _ ht hst => add_le_add_left (H.offset hs ht hst) _

theorem Pair.lift (H : Pair F G a b) (h : ¬ Cross F G a b) :
    ∃ m : ℤ, ∀ z ∈ Icc a b, Turn.offset F G z - (m:ℝ) ∈ Icc 0 1 := by
  let n := ⌊Turn.offset F G a⌋
  have hl : (n:ℝ) ≤ Turn.offset F G a := Int.floor_le _
  have hr : Turn.offset F G b ≤ (n:ℝ)+1 := by
    by_contra! hh
    exact h ⟨n+1,by push_cast; exact Int.lt_floor_add_one _,by push_cast; exact hh⟩
  refine ⟨n,fun z hz => ?_⟩
  have he := H.mono (left_mem_Icc.mpr H.ab) hz hz.1
  have hf := H.mono hz (right_mem_Icc.mpr H.ab) hz.2
  exact ⟨by linarith only [hl,he],by linarith only [hr,hf]⟩

theorem edge_cos (hs : 0.251 ≤ |s|) (ht : |s| ≤ 0.5) : cosine s < -0.002 := by
  rw [← Comparable.cos_abs s]
  apply lt_of_le_of_lt (cos_anti (by norm_num) ht hs)
  rw [cosine,show 2*π*0.251 = π/2 - (-(2*π*0.001)) by ring,cos_pi_div_two_sub,sin_neg]
  have hh := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ 0.006 by linarith only [pi_pos])
    (show 2*π*0.001 ≤ π/2 by linarith only [pi_pos]) (by linarith only [pi_gt_d4])
  linarith only [hh,sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 0.006)]

theorem edges (m : ℤ) (H : Lane F G l S c a b) (hz : z ∈ Ioo a b) (he : z ∉ S) :
    abscissa G l m z ≤ 0.251 ∨ 0.749 ≤ abscissa G l m z := by
  have hh := (H.look hz he).positive
  rw [← Comparable.cos_other _ l m] at hh
  change -0.002 ≤ cosine (abscissa G l m z) at hh
  by_cases h : abscissa G l m z ≤ 0.5
  · left; by_contra! hn
    exact (edge_cos (by rw [abs_of_pos (by linarith only [hn])]; exact hn.le)
      (by rw [abs_of_pos (by linarith only [hn])]; exact h)).not_ge hh
  right; by_contra! hn
  rw [← Comparable.cos_reflect] at hh
  have hp : 0 ≤ 1-abscissa G l m z := by linarith only [hn]
  exact (edge_cos (s:=1-abscissa G l m z) (by rw [abs_of_nonneg hp]; linarith only [hn])
    (by rw [abs_of_nonneg hp]; linarith only [h])).not_ge hh

theorem offset_eq (F : Track u x) (G : Track v x) (l i : ℤ) (t : ℝ) :
    offset F G t - i = abscissa G l i t - ordinate F l t := by
  unfold offset abscissa ordinate; ring

theorem move (G : Track v x) (l i : ℤ) (s t : ℝ) :
    abscissa G l i t - abscissa G l i s = G.f t - G.f s := by unfold abscissa; ring

theorem slide (F : Track u x) (l : ℤ) (s t : ℝ) :
    ordinate F l t - ordinate F l s = F.f t - F.f s := by unfold ordinate; ring

structure Close (F : Track u x) (G : Track v x) (l : ℤ) (S : Set ℝ) (c a b : ℝ)
    : Prop extends Lane F G l S c a b where
  fast_enough : ∀ z ∈ Icc a b, 0.654 * G.g z ≤ F.g z
  shortfall : span F.g S a b < 0.163

namespace Close
variable (H : Close F G l S c a b)
include H

theorem spread (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    0.654*(G.f t-G.f s) ≤ F.f t-F.f s := by
  have J := H.sub hs hst ht
  rw [← J.fast.curve.length,← J.slow.curve.length,← integral_const_mul]
  exact setIntegral_mono_on (J.fast.curve.int.const_mul _) J.slow.curve.int measurableSet_Ioo
    fun z hz => H.fast_enough _ (Icc_subset_Icc hs ht (Ioo_subset_Icc_self hz))

theorem gap (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) (ho : Ioo s t ⊆ S) :
    F.f t-F.f s ≤ span F.g S a b :=
  (SpanWeight.full (H.slow.curve.sub hs ht hst) H.meas ho).trans
    (SpanWeight.sub H.slow.curve H.meas hs ht hst)

theorem single (m : ℤ) :
    (∀ z ∈ Ioo a b, z ∉ S → abscissa G l m z ≤ 0.251) ∨
    (∀ z ∈ Ioo a b, z ∉ S → 0.749 ≤ abscissa G l m z) := by
  by_contra! h
  obtain ⟨⟨s,hs,hs',h₁⟩,⟨t,ht,ht',h₂⟩⟩ := h
  have hu := (edges m H.toLane hs hs').resolve_left h₁.not_ge
  have hv := (edges m H.toLane ht ht').resolve_right h₂.not_ge
  let j := fun y : ℝ => y + (l:ℝ)/2 - 0.5 + m
  have find (y : ℝ) (hy : y ∈ Icc 0.251 0.749) :
      ∃ z ∈ Icc a b, abscissa G l m z = y := by
    have hm := H.fast.curve.rise.monotoneOn
    have ha := hm (left_mem_Icc.mpr H.ab) (Ioo_subset_Icc_self ht) ht.1.le
    have hb := hm (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr H.ab) hs.2.le
    unfold abscissa at hu hv
    obtain ⟨z,hz,hz'⟩ := H.fast.curve.surject (z:=j y)
      ⟨by unfold j; linarith only [ha,hv,hy.1],by unfold j; linarith only [hb,hu,hy.2]⟩
    exact ⟨z,hz,by rw [abscissa,hz']; unfold j; ring⟩
  obtain ⟨r,hr,hr'⟩ := find 0.251 ⟨le_rfl,by norm_num⟩
  obtain ⟨w,hw,hw'⟩ := find 0.749 ⟨by norm_num,le_rfl⟩
  have he := move G l m r w
  have hle := (H.fast.curve.rise.le_iff_le hr hw).mp
    (by linarith only [he,hr',hw'])
  have hi : Ioo r w ⊆ S := by
    intro z hz
    have hz' := Ioo_subset_Ioo hr.1 hw.2 hz
    have hz'' := Ioo_subset_Icc_self hz'
    by_contra h
    rcases edges m H.toLane hz' h with hh|hh
    · linarith only [hh,move G l m r z,H.fast.curve.rise hr hz'' hz.1,hr']
    linarith only [hh,move G l m z w,H.fast.curve.rise hz'' hw hz.2,hw']
  linarith only [H.spread hr.1 hle hw.2,H.gap hr.1 hle hw.2 hi,H.shortfall,he,hr',hw']
end Close

end StandardMapModerateThreshold.Turn

/-!
## Witnesses in subintervals of a selected turn
-/

namespace StandardMapModerateThreshold.Turn

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z t a b s B : ℝ}

open Beam Ripple Swing Twist

variable {g f : ℝ → ℝ} {S T : Set ℝ} {p q w : ℝ}
variable {u v : Arm k B}
variable {l : ℤ} {c : ℝ}
variable {F : Track u x} {G : Track v x}

namespace Close
variable (H : Close F G l S c a b)
include H

theorem order (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ordinate F l s ≤ ordinate F l t ↔ s ≤ t :=
  (sub_le_sub_iff_right _).trans (H.slow.curve.rise.le_iff_le hs ht)

theorem strict_order (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ordinate F l s < ordinate F l t ↔ s < t :=
  (sub_lt_sub_iff_right _).trans (H.slow.curve.rise.lt_iff_lt hs ht)

theorem find (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hp : ordinate F l s ≤ p) (hq : p ≤ ordinate F l t) :
    ∃ z ∈ Icc s t, ordinate F l z = p := by
  have hst := (H.order hs ht).mp (hp.trans hq)
  unfold ordinate at hp hq
  obtain ⟨z,hz,he⟩ := (H.slow.curve.sub hs.1 ht.2 hst).surject
    (z:=p+(l:ℝ)/2) ⟨by linarith only [hp],by linarith only [hq]⟩
  exact ⟨z,hz,by rw [ordinate,he,add_sub_cancel_right]⟩

theorem sample_core (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hp : ordinate F l s ≤ p) (hq : q ≤ ordinate F l t)
    (hT : MeasurableSet T) (hpq : p ≤ q)
    (hg : ∀ y ∈ Icc s t, ∀ w ∈ Icc s t, y ≤ w → F.f w-F.f y = q-p → span F.g T y w < q-p) :
    ∃ z ∈ Ioo s t, z ∉ T ∧ ordinate F l z ∈ Ioo p q := by
  obtain ⟨y,hy,hy'⟩ := H.find hs ht hp (hpq.trans hq)
  obtain ⟨w,hw,hw'⟩ := H.find hs ht (hp.trans hpq) hq
  have hx := Icc_subset_Icc hs.1 ht.2 hy
  have hv := Icc_subset_Icc hs.1 ht.2 hw
  have hyw := (H.order hx hv).mp (by rwa [hy',hw'])
  by_contra! hh
  have hf : Ioo y w ⊆ T := by
    intro z hz
    have he := Ioo_subset_Ioo hy.1 hw.2 hz
    have hz' := Icc_subset_Icc hs.1 ht.2 (Ioo_subset_Icc_self he)
    by_contra hl
    exact hh z he hl ⟨hy' ▸ (H.strict_order hx hz').mpr hz.1,
      hw' ▸ (H.strict_order hz' hv).mpr hz.2⟩
  have hc := SpanWeight.full (H.slow.curve.sub hx.1 hv.2 hyw) hT hf
  have hd : F.f w-F.f y = q-p := by linarith only [slide F l y w,hy',hw']
  exact (hg y hy w hw hyw hd).not_ge (hd ▸ hc)

theorem sample (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hp : ordinate F l s ≤ p) (hq : q ≤ ordinate F l t)
    (hg : span F.g S s t < q-p) :
    ∃ z ∈ Ioo s t, z ∉ S ∧ ordinate F l z ∈ Ioo p q := by
  have hh := H.slow.curve.sub hs.1 ht.2 hst
  apply H.sample_core hs ht hp hq H.meas (by linarith only [SpanWeight.nn hh S,hg])
  exact fun _ hy _ hw hyw _ => (SpanWeight.sub hh H.meas hy.1 hw.2 hyw).trans_lt hg

theorem fresh (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hp : ordinate F l s ≤ p) (hq : q ≤ ordinate F l t)
    (hg : span F.g S s t < 0.964*(q-p)-0.00066) :
    ∃ z ∈ Ioo s t, z ∉ S ∪ faults u v ∧ ordinate F l z ∈ Ioo p q := by
  have hh := H.slow.curve.sub hs.1 ht.2 hst
  apply H.sample_core hs ht hp hq (H.meas.union (faults_meas _ _))
    (by linarith only [SpanWeight.nn hh S,hg])
  intro y hy w hw hyw he
  have ha := hs.1.trans hy.1
  have hb := hw.2.trans ht.2
  have hl := H.sub ha hyw hb
  apply (SpanWeight.union hl.slow.curve H.meas (faults_meas _ _)).trans_lt
  linarith only [SpanWeight.sub hh H.meas hy.1 hw.2 hyw,H.spread ha hyw hb,hl.defects,he,hg,
    hl.slow.curve.ends]

end Close

end StandardMapModerateThreshold.Turn

/-!
## Pairing a strict band with the opposite end of a turn
-/

namespace StandardMapModerateThreshold.Turn

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z t a b s B : ℝ}

open Beam Ripple Swing Twist
open Oscillation (cosine)
open Comparable (parity cos_close)

variable {g : ℝ → ℝ} {S : Set ℝ} {d p q m w : ℝ}
variable {u v : Arm k B}
variable {l : ℤ} {c : ℝ}
variable {F : Track u x} {G : Track v x}

namespace Close
variable (H : Close F G l S c a b)
include H

theorem increase (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) (m : ℤ) :
    ordinate F l t-ordinate F l s ≤ abscissa G l m t-abscissa G l m s := by
  rw [move,slide]
  exact (H.sub hs.1.le hst ht.2.le).ahead

theorem tilted (hz : z ∈ Ioo a b) (hf : z ∉ S ∪ faults u v)
    (hb : Band (-parity l) c (cosine (ordinate F l z))) (m : ℤ) :
    |ordinate F l z| < |abscissa G l m z| := by
  by_contra! h
  have he := H.bound (Ioo_subset_Icc_self hz)
  have hh := cos_close h (he.trans (by norm_num))
  rw [abscissa,Comparable.cos_other] at hh
  have hi := H.safety (Ioo_subset_Icc_self hz) (fun h => hf (Or.inr h)) ((inside he).trans hh)
  rw [← centering] at hb hh
  exact ((H.look hz (fun h => hf (Or.inl h))).strict hi hb).not_ge hh

theorem middle_point :
    ∃ z ∈ Icc a b, ordinate F l z = 0 :=
  H.find (left_mem_Icc.mpr H.ab) (right_mem_Icc.mpr H.ab)
    (by linarith only [H.left]) (by linarith only [H.right])

theorem ahead_left (hp : 0 ≤ p) (hq : q ≤ 0.246)
    (hc : span F.g S a b < 0.964*(q-p)-0.0031)
    (hb : ∀ y : ℝ, |y| ∈ Icc p q → Band (-parity l) c (cosine y))
    (m : ℤ) (hx : ∀ z ∈ Icc a b, ordinate F l z ≤ abscissa G l m z)
    (he : ∀ z ∈ Ioo a b, z ∉ S → abscissa G l m z ≤ 0.251) : False := by
  obtain ⟨w,hw,hw'⟩ := H.middle_point
  let d := span F.g S w b
  have ha := left_mem_Icc.mpr H.ab
  have hm := right_mem_Icc.mpr H.ab
  have hd : 0 ≤ d := SpanWeight.nn (H.slow.curve.sub hw.1 le_rfl hw.2) S
  have hy : span F.g S a w < 0.964*(-(p+0.0025+d)- -q)-0.00066 := by
    have hi := SpanWeight.tiles H.slow.curve H.meas le_rfl hw.1 hw.2 le_rfl
    unfold d at *
    linarith only [hi,hc,hd]
  obtain ⟨z,hz,hs,hl,hr⟩ := H.fresh ha hw hw.1
    (by linarith only [H.left,hq]) (by linarith only [hw',hp,hd]) hy
  have hz' := Ioo_subset_Ioo le_rfl hw.2 hz
  have ht := H.tilted hz' hs (hb _ (by rw [abs_of_neg (by linarith only [hr,hp,hd])]
                                       exact ⟨by linarith only [hr,hd],by linarith only [hl]⟩)) m
  have hu : -ordinate F l z < abscissa G l m z := by
    by_contra! h
    exact ht.not_ge (abs_le.mpr ⟨(neg_le_of_neg_le (neg_le_abs _)).trans
      (hx _ (Ioo_subset_Icc_self hz')),h.trans (neg_le_abs _)⟩)
  obtain ⟨t,ht,ht',htz,_⟩ := H.sample hw hm hw.2 (p:=0.2485+ordinate F l z) (q:=0.246)
    (by linarith only [hw',hl,hq]) (by linarith only [H.right]) (by
      change d < _
      linarith only [hr,hp])
  have hh := Ioo_subset_Ioo hw.1 le_rfl ht
  linarith only [H.increase hz' hh (hz.2.trans ht.1).le m,he _ hh ht',hu,htz,hr,hp,hd]

theorem behind_right (hp : 0 ≤ p) (hq : q ≤ 0.246)
    (hc : span F.g S a b < 0.964*(q-p)-0.0031)
    (hb : ∀ y : ℝ, |y| ∈ Icc p q → Band (-parity l) c (cosine y))
    (m : ℤ) (hx : ∀ z ∈ Icc a b, abscissa G l m z ≤ ordinate F l z)
    (he : ∀ z ∈ Ioo a b, z ∉ S → -0.251 ≤ abscissa G l m z) : False := by
  obtain ⟨w,hw,hw'⟩ := H.middle_point
  let d := span F.g S a w
  have ha := left_mem_Icc.mpr H.ab
  have hm := right_mem_Icc.mpr H.ab
  have hd : 0 ≤ d := SpanWeight.nn (H.slow.curve.sub le_rfl hw.2 hw.1) S
  have hy : span F.g S w b < 0.964*(q-(p+0.0025+d))-0.00066 := by
    have hi := SpanWeight.tiles H.slow.curve H.meas le_rfl hw.1 hw.2 le_rfl
    unfold d at *
    linarith only [hi,hc,hd]
  obtain ⟨z,hz,hs,hl,hr⟩ := H.fresh hw hm hw.2
    (by linarith only [hw',hp,hd]) (by linarith only [H.right,hq]) hy
  have hz' := Ioo_subset_Ioo hw.1 le_rfl hz
  have ht := H.tilted hz' hs (hb _ (by rw [abs_of_pos (by linarith only [hl,hp,hd])]
                                       exact ⟨by linarith only [hl,hd],hr.le⟩)) m
  have hu : abscissa G l m z < -ordinate F l z := by
    by_contra! h
    exact ht.not_ge (abs_le.mpr ⟨(neg_le_neg (le_abs_self _)).trans h,
      (hx _ (Ioo_subset_Icc_self hz')).trans (le_abs_self _)⟩)
  obtain ⟨t,ht,ht',_,htz⟩ := H.sample ha hw hw.1 (p:=-0.246) (q:=ordinate F l z-0.2485)
    (by linarith only [H.left]) (by linarith only [hw',hr,hq]) (by
      change d < _
      linarith only [hl,hp])
  have hh := Ioo_subset_Ioo le_rfl hw.2 ht
  linarith only [H.increase hh hz' (ht.2.trans hz.1).le m,he _ hh ht',hu,htz,hl,hp,hd]

theorem bill (hp : 0 ≤ p) (hq : q ≤ 0.246)
    (hb : ∀ y : ℝ, |y| ∈ Icc p q → Band (-parity l) c (cosine y))
    (hn : ¬ Cross F G a b) :
    0.964*(q-p)-0.0031 ≤ span F.g S a b := by
  by_contra! hc
  obtain ⟨m,h⟩ := H.lift hn
  rcases H.single m with he|he
  · apply H.ahead_left hp hq hc hb m _ he
    intro z hz
    have hi := (h z hz).1
    rw [offset_eq F G l,sub_nonneg] at hi; exact hi
  apply H.behind_right hp hq hc hb (m+1)
  · intro z hz
    have hi := (h z hz).2
    rw [offset_eq F G l,abscissa] at hi
    rw [abscissa,Int.cast_add,Int.cast_one]
    linarith only [hi]
  intro z hz hs
  have hi := he _ hz hs
  rw [abscissa] at hi
  rw [abscissa,Int.cast_add,Int.cast_one]
  linarith only [hi]

end Close

theorem Lane.bill (H : Lane F G l S c a b) (hp : 0 ≤ p) (hq : q ≤ 0.246)
    (hb : ∀ y : ℝ, |y| ∈ Icc p q → Band (-parity l) c (cosine y))
    (hn : ¬ Cross F G a b) (ht : d ≤ 0.964*(q-p)-0.0031) (hu : d ≤ 0.163) :
    d ≤ span F.g S a b := by
  rcases le_or_gt 0.163 (span F.g S a b) with hm|hm
  · exact hu.trans hm
  by_cases he : ∀ z ∈ Icc a b, F.g z ≤ 0.917 * G.g z
  · exact hu.trans (H.relative he)
  push Not at he
  obtain ⟨z,hz,h⟩ := he
  exact ht.trans (Close.bill ⟨H,fun _ => H.tight H.span_le hz h.le,hm⟩ hp hq hb hn)

theorem Lane.large_or_cross (H : Lane F G l S c a b)
    (hp : 0 ≤ p) (hq : q ≤ 0.246)
    (hb : ∀ y : ℝ, |y| ∈ Icc p q → Band (-parity l) c (cosine y))
    (ht : d ≤ 0.964*(q-p)-0.0031) (hu : d ≤ 0.163)
    (hl : span F.g S a b < d) :
    Cross F G a b ∧ ∃ z ∈ Icc a b, 0.917*G.g z < F.g z := by
  refine ⟨by_contra (fun hh => hl.not_ge (H.bill hp hq hb hh ht hu)),?_⟩
  by_contra! he
  exact hl.not_ge (hu.trans (H.relative he))

end StandardMapModerateThreshold.Turn

/-!
## The three shifts and their complementary angular bands
-/

namespace StandardMapModerateThreshold.Turn

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {x z a b : ℝ}

open Beam Ripple Swing Twist
open Oscillation (cosine)
open Comparable (cos_anti cos_abs)

variable {d p q σ : ℝ}
variable {c : ℝ}

def Earn (σ c d : ℝ) :=
  ∃ p q : ℝ, 0 ≤ p ∧ q ≤ 0.246 ∧  d ≤ 0.964*(q-p)-0.0031 ∧
    ∀ z : ℝ, |z| ∈ Icc p q → Band σ c (cosine z)

private theorem edge (hp : 0 ≤ p) (hc : 0 ≤ c)
    (ht : d ≤ 0.964*(0.246-p)-0.0031)
    (ha : 0 ≤ a) (hb : a ≤ 1.57) (he : (0.25-p)*6.284 ≤ a)
    (hg : c * (a-a^3/6+a^5/120)^2 ≤ 3.83) : Earn 1 c d := by
  refine ⟨p,0.246,hp,le_rfl,ht,fun z hz => Or.inl ⟨rfl,?_⟩⟩
  have hi : cosine z ≤ a-a^3/6+a^5/120 := by
    rw [← Comparable.cos_abs z,cosine,← sin_pi_div_two_sub]
    apply le_trans _ (sin_le_sub_cube_add_pow_five ha)
    have hl : 0 ≤ π/2-2*π*|z| := by
      linarith only [mul_le_mul_of_nonneg_left hz.2 pi_pos.le,pi_pos]
    apply sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hl,pi_pos])
      (by linarith only [hb,pi_gt_d4])
    linarith only [mul_le_mul_of_nonneg_left hz.1 pi_pos.le,he,
      mul_le_mul_of_nonneg_right (show π ≤ 3.142 by linarith only [pi_lt_d4]) (show 0 ≤ 0.25-p by linarith only [hz.1,hz.2])]
  have hu : 0 ≤ cosine z := le_trans (by norm_num) (inside hz.2)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hi 2) hc).trans hg

private theorem center (hq : q ≤ 0.246) (hc : 0 ≤ c)
    (ht : d ≤ 0.964*(q-0)-0.0031)
    (ha : 0 ≤ a) (he : a ≤ cosine q)
    (hg : 4.17 ≤ c*a^2) : Earn (-1) c d := by
  refine ⟨0,q,le_rfl,hq,ht,fun z hz => Or.inr ⟨rfl,?_⟩⟩
  have hi : a ≤ cosine z := by
    rw [← Comparable.cos_abs z]
    exact he.trans (cos_anti hz.1 (by linarith only [hq]) hz.2)
  exact hg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hi 2) hc)

private theorem upper (hq : 0 ≤ q) (ha : 2*3.142*q ≤ a) : 1-a^2/2 ≤ cosine q := by
  apply le_trans _ (one_sub_sq_div_two_le_cos (x:=2*π*q))
  have hh : 2*π*q ≤ a := by
    linarith only [ha,mul_le_mul_of_nonneg_right (show π ≤ 3.142 by linarith only [pi_lt_d4]) hq]
  gcongr

theorem edge1 : Earn 1 4.75 0.163 := by
  apply edge (p:=0.0736) (a:=1.1085) <;> norm_num

theorem center1 : Earn (-1) 4.75 0.051 := by
  have hh := upper (q:=0.0562) (a:=0.3532) (by norm_num) (by norm_num)
  exact center (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh (by norm_num)

theorem edge2 : Earn 1 7.5 0.112 := by
  apply edge (p:=0.1265) (a:=0.7761) <;> norm_num

theorem center2 : Earn (-1) 7.5 0.106 := by
  have hh := Comparable.sin_floor (a:=0.858) (b:=0.1132) (by norm_num) (by linarith only [pi_gt_d4]) (by norm_num)
  exact center (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh (by norm_num)

theorem edge3 : Earn 1 21 0.057 := by
  apply edge (p:=0.1835) (a:=0.418) <;> norm_num

theorem center3 : Earn (-1) 21 0.163 := by
  have hh := Comparable.sin_floor (a:=0.487) (b:=0.1724) (by norm_num) (by linarith only [pi_gt_d4]) (by norm_num)
  exact center (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh (by norm_num)

end StandardMapModerateThreshold.Turn
