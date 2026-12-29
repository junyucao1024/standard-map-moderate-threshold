module

public import StandardMapModerateThreshold.Comparable.Near

/-!
# Lifting the relative phase between successive integer crossings
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Comparable

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter Motion Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z s t a B w p q : ℝ} {j n l : ℕ} {u v : Arm k B}
variable {F : Fit u x} {G : Fit v x} {j l : ℤ}

def Cross (F : Fit u x) (G : Fit v x) (s t : ℝ) :=
  ∃ l : ℤ, offset F G s < (l:ℝ) ∧ (l:ℝ) < offset F G t

structure Lift (F : Fit u x) (G : Fit v x) (j l : ℤ) (s t a : ℝ) : Prop
    extends Tested F G j s t a where
  near : Near F G j s t
  limits : ∀ z ∈ Icc s t, offset F G z - (l:ℝ) ∈ Icc 0 1

theorem lift_exists (H : Tested F G j s t a) (N : Near F G j s t)
    (h : ¬ Cross F G s t) : ∃ l : ℤ, Lift F G j l s t a := by
  let n := ⌊offset F G s⌋
  have hl : (n:ℝ) ≤ offset F G s := Int.floor_le _
  have hr : offset F G t ≤ (n:ℝ)+1 := by
    by_contra! hh
    exact h ⟨n+1,by push_cast; exact Int.lt_floor_add_one _,by push_cast; exact hh⟩
  refine ⟨n,H,N,fun z hz => ?_⟩
  have he := H.order.mono (left_mem_Icc.mpr H.ab) hz hz.1
  have hf := H.order.mono hz (right_mem_Icc.mpr H.ab) hz.2
  exact ⟨by linarith only [hl,he],by linarith only [hr,hf]⟩

theorem window (j : ℤ) :
    ∃ p q : ℝ, 0.020 ≤ p ∧ p ≤ q ∧ q ≤ 0.245 ∧ 0.095 ≤ q-p ∧
      ∀ z : ℝ, |z| ∈ Icc p q → sensitive (parity j) (cosine z) := by
  rcases parity_sign j with hj|hj
  · exact ⟨0.020,0.115,by norm_num,by norm_num,by norm_num,by norm_num,
      fun _ h => .inl ⟨hj,high_cos h.2⟩⟩
  exact ⟨0.135,0.245,by norm_num,by norm_num,by norm_num,by norm_num,
    fun _ h => .inr ⟨hj,low_cos h.1 (by linarith only [h.2])⟩⟩

namespace Lift

variable (H : Lift F G j l s t a)
include H

theorem edges (hz : z ∈ Icc s t) (he : z ∈ kept F v j a) :
    localX G j l z ≤ 0.251 ∨ 0.749 ≤ localX G j l z := by
  have hh := (H.range l hz he).1
  by_cases h : localX G j l z ≤ 0.5
  · left; by_contra! hn
    exact (edge_cos (by rw [abs_of_pos (by linarith only [hn])]; exact hn.le)
      (by rw [abs_of_pos (by linarith only [hn])]; exact h)).not_ge hh
  right; by_contra! hn
  rw [← cos_reflect] at hh
  have hp : 0 ≤ 1-localX G j l z := by linarith only [hn]
  exact (edge_cos (s:=1-localX G j l z) (by rw [abs_of_nonneg hp]; linarith only [hn])
    (by rw [abs_of_nonneg hp]; linarith only [h])).not_ge hh

theorem omit_band (hp : -0.245 ≤ p) (hpq : 0.095 ≤ q-p) (hq : q ≤ 0.245)
    (he : ∀ z ∈ Icc s t, z ∈ kept F v j a → localY F j z ∈ Icc p q → z ∈ defects u v) :
    0.17*(t-s) ≤ len (free u v a x) s t := by
  have h := H.omission hp (by linarith only [hpq]) hq he
  linarith only [h,mul_le_mul_of_nonneg_right hpq H.pos.le,H.near.defects_small,H.pos]

end Lift

namespace Lift

variable (H : Lift F G j l s t a)
include H

theorem left_end (hy : y ∈ Icc s t) (he : y ∈ kept F v j a) (hn : localX G j l y ≤ 0) :
    0.17*(t-s) ≤ len (free u v a x) s t := by
  have hh := near_zero (abs_le.mp (show |localY F j y| ≤ 0.245 from he.1)).1
    (sub_nonneg.mp (by rw [offset_local]; exact (H.limits y hy).1)) hn
    (H.range l hy he).2
  obtain ⟨p,q,hp,hpq,hq,hd,hw⟩ := window j
  apply H.omit_band (p:=-q) (q:=-p) (by linarith only [hq]) (by linarith only [hd])
    (by linarith only [hp])
  intro z hz hu hm
  by_contra h
  have hs : localY F j z ≤ -0.020 := by linarith only [hm.2,hp]
  have hi : |localY F j z| ∈ Icc p q := by
    rw [abs_of_nonpos (by linarith only [hs])]
    exact ⟨by linarith only [hm.2],by linarith only [hm.1]⟩
  have hx := (H.test z hz hu.1 hu.2 l).strict h (hw _ hi)
  apply hx.not_ge
  apply cos_close _ (hi.2.trans (by linarith only [hq]))
  rw [abs_le,abs_of_nonpos (by linarith only [hs] : localY F j z ≤ 0)]
  constructor
  · linarith only [(H.limits z hz).1,offset_local F G j l z]
  linarith only [hh,hs,H.near.spread hz hy,offset_local F G j l y,offset_local F G j l z]

theorem right_end (hy : y ∈ Icc s t) (he : y ∈ kept F v j a) (hn : 1 ≤ localX G j l y) :
    0.17*(t-s) ≤ len (free u v a x) s t := by
  have hi := (H.range l hy he).2
  have hneg : cosine (-localY F j y) = cosine (localY F j y) := by
    rw [cosine,mul_neg,cos_neg]; rfl
  have hh := near_zero (s:=-localY F j y) (t:=1-localX G j l y)
    (by linarith only [(abs_le.mp (show |localY F j y| ≤ 0.245 from he.1)).2])
    (by linarith only [(H.limits y hy).2,offset_local F G j l y])
    (by linarith only [hn]) (by rw [cos_reflect,hneg]; exact hi)
  obtain ⟨p,q,hp,hpq,hq,hd,hw⟩ := window j
  apply H.omit_band (p:=p) (q:=q) (by linarith only [hp]) hd hq
  intro z hz hu hm
  by_contra h
  have hs := hp.trans hm.1
  have hp' : 0 ≤ localY F j z := by linarith only [hs]
  have hi : |localY F j z| ∈ Icc p q := by rw [abs_of_nonneg hp']; exact hm
  have hx := (H.test z hz hu.1 hu.2 l).strict h (hw _ hi)
  rw [← cos_reflect] at hx
  apply hx.not_ge
  apply cos_close _ (hi.2.trans (by linarith only [hq]))
  rw [abs_le,abs_of_nonneg hp']
  constructor
  · linarith only [(H.limits z hz).2,offset_local F G j l z]
  linarith only [hh,hs,H.near.spread hy hz,offset_local F G j l y,offset_local F G j l z]

end Lift

theorem Lift.cost (H : Lift F G j l s t a) :
    0.17*(t-s) ≤ len (free u v a x) s t := by
  by_contra! hn
  have he (z : ℝ) (hz : z ∈ Icc s t) (hu : z ∈ kept F v j a) :
      0 ≤ localX G j l z ∧ localX G j l z ≤ 1 :=
    ⟨le_of_not_gt fun h => hn.not_ge (H.left_end hz hu h.le),
      le_of_not_gt fun h => hn.not_ge (H.right_end hz hu h.le)⟩
  have hl : ∃ y ∈ Icc s t, y ∈ kept F v j a ∧ localX G j l y ≤ 0.251 := by
    by_contra! hh
    have ht := H.band l (by norm_num : (0.749:ℝ) ≤ 1)
      (fun z hz hu => ⟨(H.edges hz hu).resolve_left (hh z hz hu).not_ge,(he z hz hu).2⟩)
    linarith only [H.retained v a,ht,hn,H.pos]
  have hr : ∃ y ∈ Icc s t, y ∈ kept F v j a ∧ 0.749 ≤ localX G j l y := by
    by_contra! hh
    have ht := H.band l (by norm_num : (0:ℝ) ≤ 0.251)
      (fun z hz hu => ⟨(he z hz hu).1,(H.edges hz hu).resolve_right (hh z hz hu).not_ge⟩)
    linarith only [H.retained v a,ht,hn,H.pos]
  obtain ⟨y,hy,hu,hl⟩ := hl
  obtain ⟨w,hw,hv,hr⟩ := hr
  apply hn.not_ge
  apply H.omit_band (p:=-0.1) (q:=0.1) (by norm_num) (by norm_num) (by norm_num)
  intro z hz hm hi
  rcases H.edges hz hm with h|h
  · have hb := (abs_le.mp (show |localY F j w| ≤ 0.245 from hv.1)).2
    exfalso
    linarith only [hr,h,hb,hi.1,offset_local F G j l w,offset_local F G j l z,H.near.spread hw hz]
  have hb := (abs_le.mp (show |localY F j y| ≤ 0.245 from hu.1)).1
  exfalso
  linarith only [hl,h,hb,hi.2,offset_local F G j l y,offset_local F G j l z,H.near.spread hz hy]

theorem Tested.alternative (H : Tested F G j s t a) (hp : Full u v) :
    0.17*(t-s) ≤ len (free u v a x) s t ∨ (Near F G j s t ∧ Cross F G s t) := by
  by_cases h : Small F G s t 0.96
  · exact .inl (H.mid hp h)
  have hn : Near F G j s t := ⟨H.toHalf,H.order,hp,h⟩
  by_cases hc : Cross F G s t
  · exact .inr ⟨hn,hc⟩
  obtain ⟨l,hl⟩ := lift_exists H hn hc
  exact .inl hl.cost

end StandardMapModerateThreshold.Comparable

/-!
## Separation from the next integer value of the phase difference
-/

namespace StandardMapModerateThreshold.Comparable

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter Motion Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z s t b r B : ℝ} {j n l : ℕ} {u v : Arm k B}
variable {F : Fit u x} {G : Fit v x} {j l : ℤ}

theorem offset_bound (F : Fit u x) (G : Fit v x) (hs : s ∈ patch k x) (ht : t ∈ patch k x)
    (hst : s ≤ t) :
    offset F G t - offset F G s ≤
    (G.speed s-F.speed s+0.000001)*(t-s) + 0.0034*(t-s)^2 := by
  let c := G.speed s-F.speed s+0.000001
  let f := fun z => offset F G z - (c*(z-s) + 0.0034*(z-s)^2)
  have hd (z : ℝ) : HasDerivAt f
      (G.speed z - F.speed z - (c+0.0068*(z-s))) z := by
    have h := (hasDerivAt_id' z).sub_const s
    convert (offset_der F G z).sub ((h.const_mul c).add ((h.pow 2).const_mul 0.0034)) using 1
    norm_num
    ring
  have ha : AntitoneOn f (Icc s t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    intro z hz
    have hi := interior_subset hz
    have hp := between hs ht hi
    have hf := F.lip hs hp
    have hg := G.lip hs hp
    rw [abs_of_nonneg (sub_nonneg.mpr hi.1)] at hf hg
    rw [(hd z).deriv]
    unfold c
    linarith only [(abs_le.mp hf).1,(abs_le.mp hg).2]
  have hh := ha (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
  unfold f c at hh
  linarith only [hh]

theorem Near.separation (H : Near F G j s t) (hz : z ∈ Icc s t) (hy : y ∈ patch k x)
    (h : z ≤ y) (he : 1 ≤ offset F G y - offset F G z) :
    2*(t-s) ≤ 0.13*(y-z) := by
  by_contra! hn
  have hh := offset_bound F G (H.subset hz) hy h
  have hd : y-z ≤ 12.31 := by linarith only [hn,H.short]
  have hq := pow_le_pow_left₀ (sub_nonneg.mpr h) hd 2
  have hf : G.speed z-F.speed z ≤ 0.053*F.speed z := by
    linarith only [H.close hz,G.pos (H.subset hz)]
  have hi := mul_le_mul_of_nonneg_right hn.le (F.pos (H.subset hz)).le
  linarith only [he,hh,hd,hq,hi,mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr h),(H.clock hz).2]

def marks (F : Fit u x) (G : Fit v x) (b s : ℝ) : Set ℝ :=
  insert (0.13*b+1.6)
    {r | ∃ z ∈ Icc s b, (∃ l : ℤ, offset F G z = (l:ℝ)) ∧ r = 0.13*z}

def reserve (F : Fit u x) (G : Fit v x) (b s : ℝ) := sInf (marks F G b s)

theorem reserve_le (h : r ∈ marks F G b s) : reserve F G b s ≤ r := by
  apply csInf_le _ h
  refine ⟨min (0.13*s) (0.13*b+1.6),?_⟩
  rintro _ (rfl|⟨z,hz,_,rfl⟩)
  · exact min_le_right _ _
  exact (min_le_left _ _).trans (by linarith only [hz.1])

theorem le_reserve (h₁ : r ≤ 0.13*b+1.6)
    (h₂ : ∀ z ∈ Icc s b, ∀ l : ℤ, offset F G z = (l:ℝ) → r ≤ 0.13*z) :
    r ≤ reserve F G b s := by
  apply le_csInf (insert_nonempty _ _)
  rintro _ (rfl|⟨z,hz,⟨l,hl⟩,rfl⟩)
  · exact h₁
  exact h₂ z hz l hl

theorem reserve_mono (F : Fit u x) (G : Fit v x) (b : ℝ) : Monotone (reserve F G b) := by
  intro s t hst
  apply le_reserve (reserve_le (.inl rfl))
  intro z hz l hl
  exact reserve_le (.inr ⟨z,⟨hst.trans hz.1,hz.2⟩,⟨l,hl⟩,rfl⟩)

theorem reserve_bound (F : Fit u x) (G : Fit v x) (hst : s ≤ t) :
    reserve F G t t - reserve F G t s ≤ 0.13*(t-s)+1.6 := by
  have he : 0.13*s ≤ reserve F G t s :=
    le_reserve (by linarith only [hst]) (fun _ hz _ _ => by linarith only [hz.1])
  have hf : reserve F G t t ≤ 0.13*t+1.6 := reserve_le (.inl rfl)
  linarith only [he,hf]

theorem Near.reserve_cost (H : Near F G j s t) (hc : Cross F G s t)
    (hb : b ∈ patch k x) (ht : t ≤ b) (ho : OrderOn F G t b) :
    2*(t-s) ≤ reserve F G b t - reserve F G b s := by
  obtain ⟨n,hl,hr⟩ := hc
  have hh : ContinuousOn (offset F G) (Icc s t) :=
    fun z _ => (offset_der F G z).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc H.ab hh (show (n:ℝ) ∈ _ from ⟨hl.le,hr.le⟩)
  have ha : reserve F G b s ≤ 0.13*z :=
    reserve_le (.inr ⟨z,⟨hz.1,hz.2.trans ht⟩,⟨n,he⟩,rfl⟩)
  rw [le_sub_iff_add_le]
  apply le_reserve (by linarith only [ha,hz.2,ht,H.short])
  intro y hy l hy'
  have hlt : n < l := by
    have hi := ho.mono (left_mem_Icc.mpr ht) hy hy.1
    rw [hy'] at hi
    exact_mod_cast hr.trans_le hi
  have hi : (n:ℝ)+1 ≤ (l:ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
  have hd := H.separation hz (between H.right hb hy) (hz.2.trans hy.1)
    (by rw [hy',he]; linarith only [hi])
  linarith only [ha,hd]

end StandardMapModerateThreshold.Comparable

/-!
## Counting changes of the polynomial sign along half-periods
-/

namespace StandardMapModerateThreshold.Comparable

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter Motion Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z s t a b r B p q d : ℝ} {j l : ℕ} {u : Arm k B}
variable {F : Fit u x} {j l : ℤ}
variable {P : Polynomial ℝ}

def below (P : Polynomial ℝ) (z : ℝ) := (zeros P).filter (· ≤ z)
def count (P : Polynomial ℝ) (z : ℝ) : ℝ := (below P z).card

theorem below_mono (P : Polynomial ℝ) (hst : s ≤ t) : below P s ⊆ below P t :=
  fun _ hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.trans hst⟩

theorem count_mono (P : Polynomial ℝ) : Monotone (count P) := by
  intro s t hst
  exact Nat.cast_le.mpr (Finset.card_le_card (below_mono P hst))

theorem count_max (hp : P.natDegree ≤ 17) (s t : ℝ) : count P t - count P s ≤ 17 := by
  have hm : (below P t).card ≤ 17 :=
    (Finset.card_le_card (Finset.filter_subset _ (zeros P))).trans ((zeros_card P).trans hp)
  have hh : count P t ≤ 17 := by unfold count; exact_mod_cast hm
  exact (sub_le_self _ (by unfold count; positivity)).trans hh

theorem change_cost (hst : s < t) (hs : 0 < parity j * P.eval s)
    (ht : 0 < parity (j+1) * P.eval t) : 1 ≤ count P t-count P s := by
  have hp : P ≠ 0 := fun he => by simp [he] at hs
  let f := fun z => parity j * P.eval z
  have hc : Continuous f := continuous_const.mul (Polynomial.continuous _)
  rw [parity_succ,neg_mul] at ht
  have he : f t < 0 := neg_pos.mp ht
  obtain ⟨z,hz,hf⟩ := intermediate_value_Ioo' hst.le hc.continuousOn
    (show (0:ℝ) ∈ _ from ⟨he,hs⟩)
  have hm : z ∈ zeros P :=
    (zero_mem hp).mpr ((mul_eq_zero.mp hf).resolve_left (left_ne_zero_of_mul hs.ne'))
  have hl : below P s ⊂ below P t := by
    refine ⟨below_mono P hst.le,fun hh => ?_⟩
    exact hz.1.not_ge (Finset.mem_filter.mp (hh (Finset.mem_filter.mpr ⟨hm,hz.2.le⟩))).2
  rw [le_sub_iff_add_le,add_comm]
  unfold count
  exact_mod_cast Nat.succ_le_of_lt (Finset.card_lt_card hl)

theorem Half.ratio_next (H : Half F j s t) (H' : Half F l t b) :
    0.99*(b-t) ≤ 1.01*(t-s) := by
  have h₁ := (H.clock (right_mem_Icc.mpr H.ab)).1
  have h₂ := (H'.clock (left_mem_Icc.mpr H'.ab)).2
  apply le_of_mul_le_mul_right _ (F.pos H.right)
  linarith only [h₁,h₂]

theorem Half.ratio_prev (H : Half F j s t) (H' : Half F l t b) :
    0.99*(t-s) ≤ 1.01*(b-t) := by
  have h₁ := (H.clock (right_mem_Icc.mpr H.ab)).2
  have h₂ := (H'.clock (left_mem_Icc.mpr H'.ab)).1
  apply le_of_mul_le_mul_right _ (F.pos H.right)
  linarith only [h₁,h₂]

variable {D : ℝ → ℝ → ℝ}

structure Bill (F : Fit u x) (P : Polynomial ℝ) (D : ℝ → ℝ → ℝ) (d s t : ℝ) : Prop where
  left : s ∈ patch k x
  right : t ∈ patch k x
  ab : s ≤ t
  dp : 0 < d
  floor : ∀ z ∈ Icc s t, 0.5 ≤ d * F.speed z
  add : ∀ {p q r}, s ≤ p → p ≤ q → q ≤ r → r ≤ t → D p r = D p q + D q r
  cap : ∀ {p q}, s ≤ p → p ≤ q → q ≤ t → D p q ≤ 0.99*(q-p)
  local_bound : ∀ {j : ℤ} {p q}, s ≤ p → q ≤ t → Half F j p q →
    (¬∃ z ∈ Ioo p q, 0 < parity j * P.eval z) → D p q ≤ -1.01*(q-p)

namespace Bill

variable (H : Bill F P D d s t)
include H

theorem subset : Icc s t ⊆ patch k x := between H.left H.right

theorem short (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ t) (he : F.phase b-F.phase a ≤ 0.5) :
    b-a ≤ d := by
  have h := (F.curve (H.subset ⟨ha,hab.trans hb⟩)
    (H.subset ⟨ha.trans hab,hb⟩) hab).lower (a:=0.5/d) fun z hz =>
      (div_le_iff₀ H.dp).mpr (by rw [mul_comm]; exact H.floor z (Icc_subset_Icc ha hb (Ioo_subset_Icc_self hz)))
  rw [div_mul_eq_mul_div,div_le_iff₀ H.dp] at h
  linarith only [h,mul_le_mul_of_nonneg_right he H.dp.le]

theorem evi (ha : s ≤ a) (hb : b ≤ t) (hh : Half F j a b) :
    ∃ z ∈ Ioo a b, D a b ≤ -1.01*(b-a) ∨ 0 < parity j * P.eval z := by
  by_cases he : ∃ z ∈ Ioo a b, 0 < parity j * P.eval z
  · obtain ⟨z,hz,hu⟩ := he
    exact ⟨z,hz,.inr hu⟩
  obtain ⟨z,h₁,h₂⟩ := exists_between (sub_pos.mp hh.pos)
  exact ⟨z,⟨h₁,h₂⟩,.inl (H.local_bound ha hb hh he)⟩

theorem pair (ha : s ≤ a) (hr : r ≤ t) (h₁ : Half F j a b) (h₂ : Half F (j+1) b r)
    (hy : y ∈ Ioo a b) (hz : z ∈ Ioo b r)
    (he : D a b ≤ -1.01*(b-a) ∨ 0 < parity j * P.eval y)
    (hf : D b r ≤ -1.01*(r-b) ∨ 0 < parity (j+1) * P.eval z) :
    D a b + D b r ≤ 2*d*(count P z-count P y) := by
  have hlt := hy.2.trans hz.1
  have hnn := mul_nonneg H.dp.le (sub_nonneg.mpr (count_mono P hlt.le))
  have hb := h₂.ab.trans hr
  have hb' := ha.trans h₁.ab
  have hl := H.cap ha h₁.ab hb
  have hu := H.cap hb' h₂.ab hr
  rcases he with he|he
  · linarith only [he,hu,h₁.ratio_next h₂,hnn]
  rcases hf with hf|hf
  · linarith only [hf,hl,h₁.ratio_prev h₂,hnn]
  linarith only [hl,hu,H.short ha h₁.ab hb h₁.span.le,H.short hb' h₂.ab hr h₂.span.le,
    mul_le_mul_of_nonneg_left (change_cost hlt he hf) H.dp.le,H.dp]

end Bill

end StandardMapModerateThreshold.Comparable
