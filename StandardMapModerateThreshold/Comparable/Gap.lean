module

public import StandardMapModerateThreshold.Comparable.Roots

/-!
# Telescoping the paired estimates
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Comparable

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter Motion Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z s t a b B p d : ℝ} {i j n : ℕ} {u : Arm k B}
variable {F : Fit u x} {j : ℤ}
variable {P : Polynomial ℝ} {D : ℝ → ℝ → ℝ}

namespace Bill

variable (H : Bill F P D d s t)
include H

theorem run (n : ℕ) (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ t)
    (he : F.phase a = (j:ℝ)/2-0.25)
    (hf : F.phase b = ((j:ℝ)+n)/2+0.25) :
    ∃ p ∈ Icc a b, ∃ z ∈ Ioo p b, Half F (j+n) p b ∧
      (D p b ≤ -1.01*(b-p) ∨ 0 < parity (j+n) * P.eval z) ∧
      2*D a b ≤ d + 2*d*(count P z-count P a) + D p b := by
  induction n generalizing b with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at hf ⊢
    have h : Half F j a b := ⟨H.subset ⟨ha,hab.trans hb⟩,H.subset ⟨ha.trans hab,hb⟩,hab,he,hf⟩
    obtain ⟨z,hz,hu⟩ := H.evi ha hb h
    refine ⟨a,left_mem_Icc.mpr hab,z,hz,h,hu,?_⟩
    linarith only [H.cap ha hab hb,H.short ha hab hb h.span.le,H.dp,
      mul_nonneg H.dp.le (sub_nonneg.mpr (count_mono P hz.1.le))]
  | succ n ih =>
    have hc := F.curve (H.subset ⟨ha,hab.trans hb⟩) (H.subset ⟨ha.trans hab,hb⟩) hab
    rw [Nat.cast_succ] at hf
    obtain ⟨e,h₁,h₂⟩ := hc.surject (z:=((j:ℝ)+n)/2+0.25)
      ⟨by linarith only [he,Nat.cast_nonneg (α:=ℝ) n],by linarith only [hf]⟩
    have h₃ : Half F (j+n+1) e b :=
      ⟨H.subset (Icc_subset_Icc ha hb h₁),H.subset ⟨ha.trans hab,hb⟩,h₁.2,
        by push_cast; linarith only [h₂],by push_cast; linarith only [hf]⟩
    obtain ⟨p,hp,y,hy,h₄,h₅,h₆⟩ := ih h₁.1 (h₁.2.trans hb) h₂
    obtain ⟨z,hz,hz'⟩ := H.evi (ha.trans h₁.1) hb h₃
    have hp' := H.pair (ha.trans hp.1) hb h₄ h₃ hy hz h₅ hz'
    rw [Nat.cast_succ,← add_assoc]
    refine ⟨e,h₁,z,hz,h₃,hz',?_⟩
    linarith only [H.add ha h₁.1 h₁.2 hb,hp',h₆]

theorem complete (n : ℕ) (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ t)
    (he : F.phase a = (j:ℝ)/2-0.25)
    (hf : F.phase b = ((j:ℝ)+n)/2+0.25) :
    D a b ≤ d + d*(count P t-count P s) := by
  obtain ⟨p,hp,z,hz,hh,_,hu⟩ := H.run n ha hab hb he hf
  have hm := ha.trans hp.1
  have hn := sub_le_sub (count_mono P (hz.2.le.trans hb)) (count_mono P ha)
  linarith only [hu,H.short hm hh.ab hb hh.span.le,H.cap hm hh.ab hb,H.dp,
    mul_le_mul_of_nonneg_left hn H.dp.le]

end Bill

theorem Bill.total (H : Bill F P D d s t) : D s t ≤ 3*d + d*(count P t-count P s) := by
  let i := ⌈2*F.phase s+0.5⌉
  let j := ⌊2*F.phase t-0.5⌋
  have hi : 2*F.phase s+0.5 ≤ (i:ℝ) := Int.le_ceil _
  have hi' : (i:ℝ) < 2*F.phase s+0.5+1 := Int.ceil_lt_add_one _
  have hj : (j:ℝ) ≤ 2*F.phase t-0.5 := Int.floor_le _
  have hj' : 2*F.phase t-0.5 < (j:ℝ)+1 := Int.lt_floor_add_one _
  have hc := F.curve H.left H.right H.ab
  by_cases h : j < i
  · have h' : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast Int.add_one_le_of_lt h
    have he : F.phase t-F.phase s ≤ 1 := by linarith only [hi',hj',h']
    have hh := hc.lower (a:=0.5/d) fun z hz => (div_le_iff₀ H.dp).mpr
      (by rw [mul_comm]; exact H.floor z (Ioo_subset_Icc_self hz))
    rw [div_mul_eq_mul_div,div_le_iff₀ H.dp] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right he H.dp.le,H.cap le_rfl H.ab le_rfl,
      H.dp,mul_nonneg H.dp.le (sub_nonneg.mpr (count_mono P H.ab))]
  have hh : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast le_of_not_gt h
  obtain ⟨a,ha,he⟩ := hc.surject (z:=(i:ℝ)/2-0.25)
    ⟨by linarith only [hi],by linarith only [hh,hj]⟩
  obtain ⟨b,hb,hf⟩ := hc.surject (z:=(j:ℝ)/2+0.25)
    ⟨by linarith only [hi,hh],by linarith only [hj]⟩
  have hab := (hc.rise.le_iff_le ha hb).mp (by linarith only [he,hf,hh])
  have hn : ((j-i).toNat:ℝ) = (j:ℝ)-(i:ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]
    push_cast; rfl
  have hm := H.complete (j-i).toNat ha.1 hab hb.2 he (by linarith only [hf,hn])
  have hl := H.short le_rfl ha.1 ha.2 (by linarith only [he,hi'])
  have hr := H.short hb.1 hb.2 le_rfl (by linarith only [hf,hj'])
  linarith only [H.add le_rfl ha.1 ha.2 le_rfl,H.add ha.1 hab hb.2 le_rfl,hm,hl,hr,
    H.cap le_rfl ha.1 ha.2,H.cap hb.1 hb.2 le_rfl,H.dp]

end StandardMapModerateThreshold.Comparable

/-!
## Bounds on intervals with a fixed velocity order
-/

namespace StandardMapModerateThreshold.Comparable

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter Motion Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z s t a r B w p q d : ℝ} {j : ℕ} {u v : Arm k B}
variable {F : Fit u x} {G : Fit v x} {j : ℤ}
variable {P : Polynomial ℝ}

structure Piece (F : Fit u x) (G : Fit v x) (P : Polynomial ℝ) (d s t a : ℝ) : Prop where
  proxy : Proxy u v a x P
  left : s ∈ patch k x
  right : t ∈ patch k x
  ab : s ≤ t
  dp : 0 < d
  floor : ∀ z ∈ Icc s t, 0.5 ≤ d * F.speed z
  full : Full u v
  order : OrderOn F G s t

namespace Piece

variable (H : Piece F G P d s t a)
include H

theorem bound {R : ℝ → ℝ} (hw : 0 ≤ w) (hr : Monotone R)
    (he : ∀ {j : ℤ} {p q}, s ≤ p → q ≤ t → Tested F G j p q a →
      2*(q-p) ≤ w*len (free u v a x) p q + (R q-R p)) :
    0.99*(t-s) - w*len (free u v a x) s t - (R t-R s) ≤
      3*d+d*(count P t-count P s) := by
  let D := fun p q => 0.99*(q-p) - w*len (free u v a x) p q - (R q-R p)
  suffices h : Bill F P D d s t from h.total
  refine ⟨H.left,H.right,H.ab,H.dp,H.floor,?_,?_,?_⟩
  · intro p q r _ hp hq _
    unfold D
    rw [len_add (free_meas _ _ _ _) hp hq]
    ring
  · intro p q _ hp _
    unfold D
    exact (sub_le_self _ (sub_nonneg.mpr (hr hp))).trans
      (sub_le_self _ (mul_nonneg hw (len_nn _ _ _)))
  intro j p q hp hq hh hn
  have ht := hh.tested H.proxy (H.order.sub hp hq) hn
  unfold D
  linarith only [he hp hq ht]

theorem small (hr : Small F G s t 0.52) :
    0.99*(t-s) - 4.2*len (free u v a x) s t ≤ 20*d := by
  have hh := H.bound (by norm_num : (0:ℝ) ≤ 4.2) (monotone_const (c:=(0:ℝ))) (by
    intro j p q hp hq ht
    linarith only [ht.small H.full (hr.sub hp hq),ht.pos])
  linarith only [hh,mul_le_mul_of_nonneg_left (count_max H.proxy.deg s t) H.dp.le]

theorem mid (hr : Small F G s t 0.96) :
    0.99*(t-s) - 12*len (free u v a x) s t ≤ 20*d := by
  have hh := H.bound (by norm_num : (0:ℝ) ≤ 12) (monotone_const (c:=(0:ℝ))) (by
    intro j p q hp hq ht
    linarith only [ht.mid H.full (hr.sub hp hq),ht.pos])
  linarith only [hh,mul_le_mul_of_nonneg_left (count_max H.proxy.deg s t) H.dp.le]

theorem all :
    0.86*(t-s) - 12*len (free u v a x) s t - d*(count P t-count P s) ≤ 3*d+1.6 := by
  have hh := H.bound (by norm_num : (0:ℝ) ≤ 12) (reserve_mono F G t) (by
    intro j p q hp hq ht
    rcases ht.alternative H.full with he|⟨hn,hc⟩
    · linarith only [he,ht.pos,reserve_mono F G t ht.ab]
    have ho := H.order.sub (hp.trans ht.ab) le_rfl
    linarith only [hn.reserve_cost hc H.right hq ho,len_nn (free u v a x) p q])
  linarith only [hh,reserve_bound F G H.ab]

end Piece

end StandardMapModerateThreshold.Comparable

/-!
## At most six intervals of fixed speed order
-/

namespace StandardMapModerateThreshold.Comparable

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter Motion Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z s t a r B p q : ℝ} {u v : Arm k B}
variable {F : Fit u x} {G : Fit v x}

theorem Fit.floor (F : Fit u x) (hz : z ∈ patch k x) (hr : r ≤ u.ρ) :
    r - 0.343*r^2 - 0.000000003 ≤ F.speed z := by
  have h := mul_nonneg (sub_nonneg.mpr hr)
    (show 0 ≤ 1-0.343*(u.ρ+r) by linarith only [hr,u.maxρ])
  linarith only [h,(abs_le.mp (F.err hz)).1,(abs_le.mp
    (u.real_coarse (F.center.bound hz))).1,u.maxρ]

theorem Fit.ceiling (F : Fit u x) (hz : z ∈ patch k x) (hr : u.ρ ≤ r) :
    F.speed z ≤ r + 0.343*r^2 + 0.000000003 := by
  linarith only [hr,(abs_le.mp (F.err hz)).2,(abs_le.mp
    (u.real_coarse (F.center.bound hz))).2,u.maxρ,pow_le_pow_left₀ u.posρ.le hr 2]

theorem order_close (h : s ≠ t) (ho : ∀ z ∈ Ioo s t, F.speed z ≤ G.speed z) :
    OrderOn F G s t := by
  have hh := closure_minimal (show Ioo s t ⊆ {z | F.speed z ≤ G.speed z} from fun z => ho z)
    (isClosed_le F.cont G.cont)
  rw [closure_Ioo h] at hh
  exact fun _ hz => hh hz

theorem order_sign (h : s ≤ t) (he : ∀ z ∈ Ioo s t, z ∉ zeros (F.poly-G.poly)) :
    OrderOn F G s t ∨ OrderOn G F s t := by
  rcases h.eq_or_lt with rfl|h
  · rcases le_total (F.speed s) (G.speed s) with h|h
    · exact .inl fun _ hz => (le_antisymm hz.1 hz.2) ▸ h
    exact .inr fun _ hz => (le_antisymm hz.1 hz.2) ▸ h
  by_cases hp : F.poly-G.poly = 0
  · left
    exact fun _ _ => le_of_eq (by rw [Fit.speed,Fit.speed,sub_eq_zero.mp hp])
  have hn (z : ℝ) (hz : z ∈ Ioo s t) : F.speed z - G.speed z ≠ 0 := by
    rw [Fit.speed,Fit.speed,← Polynomial.eval_sub]
    exact mt (zero_mem hp).mpr (he z hz)
  obtain ⟨z,h₁,h₂⟩ := exists_between h
  have hi {y : ℝ} (hy : y ∈ Ioo s t) := sign_fixed (F.cont.sub G.cont).continuousOn hn (show z ∈ Ioo s t from ⟨h₁,h₂⟩) hy
  rcases le_total (F.speed z) (G.speed z) with hh|hh
  · left; apply order_close h.ne
    intro y hy
    exact le_of_not_gt fun he' => (hi hy).not_ge (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hh) (sub_nonneg.mpr he'.le))
  right; apply order_close h.ne
  intro y hy
  exact le_of_not_gt fun he' => (hi hy).not_ge (mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr hh) (sub_nonpos.mpr he'.le))

theorem comparable {P : Polynomial ℝ} (F : Fit u x) (G : Fit v x)
    (hp : Proxy u v a x P) (hu : 0.6 ≤ u.ρ) (hv : v.ρ = 1)
    (hs : s ∈ patch k x) (ht : t ∈ patch k x) (hst : s ≤ t) :
    0.86*(t-s) - 12*len (free u v a x) s t ≤ 6*(3*1.06+1.6)+1.06*17 := by
  let D := fun p q => 0.86*(q-p)-12*len (free u v a x) p q-1.06*(count P q-count P p)
  have hc : (zeros (F.poly-G.poly)).card ≤ 5 :=
    (zeros_card _).trans ((Polynomial.natDegree_sub_le _ _).trans (max_le F.deg G.deg))
  have hh : D s t ≤ (((zeros (F.poly-G.poly)).card:ℝ)+1)*(3*1.06+1.6) := by
    apply divide (zeros (F.poly-G.poly)) hst (by norm_num)
    · intro p q z _ h₁ h₂ _
      unfold D
      rw [len_add (free_meas _ _ _ _) h₁ h₂]
      ring
    intro p q h₁ h₂ h₃ he
    have h₄ := between hs ht (show p ∈ Icc s t from ⟨h₁,h₂.trans h₃⟩)
    have h₅ := between hs ht (show q ∈ Icc s t from ⟨h₁.trans h₂,h₃⟩)
    rcases order_sign h₂ he with ho|ho
    · have H : Piece F G P 1.06 p q a := ⟨hp,h₄,h₅,h₂,by norm_num,
        fun _ hz => by linarith only [F.floor (between h₄ h₅ hz) hu],.inr hv,ho⟩
      exact H.all
    have H : Piece G F P 1.06 p q a := ⟨hp.swap,h₄,h₅,h₂,by norm_num,
      fun _ hz => by linarith only [(G.bounds (between h₄ h₅ hz)).1,hv],.inl hv,ho⟩
    unfold D; rw [free_swap]; exact H.all
  unfold D at hh
  have hn : ((zeros (F.poly-G.poly)).card:ℝ) ≤ 5 := by exact_mod_cast hc
  linarith only [hh,hn,count_max hp.deg s t]

end StandardMapModerateThreshold.Comparable

/-!
## Uniform exclusion with comparable speeds
-/

namespace StandardMapModerateThreshold.Comparable

open Expansion Oscillation Later Zoom Decay Real MeasureTheory Set Filter Motion Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z s t a r B : ℝ} {u v : Arm k B}
variable {F : Fit u x} {G : Fit v x}
variable {P : Polynomial ℝ}

theorem central_part (hk : 10000 ≤ K k) (hx : Centered k x) :
    ∃ s ∈ patch k x, ∃ t ∈ patch k x, 0.699*turns k ≤ t-s ∧
    ∀ z ∈ Icc s t, |z| ≤ 0.7*turns k := by
  have hm := turns_pos hk
  obtain ⟨hl,hr⟩ := patch_endpoints hk x
  unfold Centered at hx
  rcases le_total x 0 with h|h
  · refine ⟨x-0.199*turns k,?_,_,hr,by linarith only,?_⟩
    · rw [patch_eq]; constructor <;> linarith only [hm]
    intro z hz
    rw [abs_le]; constructor <;> linarith only [hz.1,hz.2,hm,h,(abs_le.mp hx).1]
  refine ⟨_,hl,x+0.199*turns k,?_,by linarith only,?_⟩
  · rw [patch_eq]; constructor <;> linarith only [hm]
  intro z hz
  rw [abs_le]; constructor <;> linarith only [hz.1,hz.2,hm,h,(abs_le.mp hx).2]

theorem Small.order (h : Small F G s t r) (hs : s ∈ patch k x) (ht : t ∈ patch k x)
    (hr : r ≤ 1) : OrderOn F G s t :=
  fun z hz => (h z hz).trans (mul_le_of_le_one_left (G.pos (between hs ht hz)).le hr)

theorem central (F : Fit u x) (G : Fit v x) (hp : Proxy u v a x P) (hv : v.ρ = 1)
    (hl : 0.5 ≤ u.ρ) (hr : u.ρ ≤ 0.6) : Gap u v a x := by
  obtain ⟨s,hs,t,ht,hw,hc⟩ := central_part u.hi F.center
  have hst : s ≤ t := by linarith only [hw,turns_min u.hi]
  have h : Small F G s t 0.96 := by
    intro z hz
    have hi := between hs ht hz
    have hf := (abs_le.mp (F.speed_range (by norm_num) hi (hc z hz))).2
    have hg := (abs_le.mp (G.speed_range (by norm_num) hi (hc z hz))).1
    rw [hv] at hg
    linarith only [hf,hg,hr,pow_le_pow_left₀ u.posρ.le hr 2]
  have hh : Piece F G P 1.23 s t a := ⟨hp,hs,ht,hst,by norm_num,
    fun z hz => by linarith only [F.floor (between hs ht hz) hl],.inr hv,
    h.order hs ht (by norm_num)⟩
  apply gap_of_len u v a x (Ioo_subset_Icc_self.trans (between hs ht))
  linarith only [hh.mid h,hw,turns_min u.hi]

theorem fixed (F : Fit u x) (G : Fit v x) (hp : Proxy u v a x P) (hv : v.ρ = 1)
    (hl : 0.125 ≤ u.ρ) (hr : u.ρ ≤ 0.5) : Gap u v a x := by
  obtain ⟨hs,ht⟩ := patch_endpoints u.hi x
  let s := x-turns k/2
  let t := x+turns k/2
  have hst : s ≤ t := by unfold s t; linarith only [turns_min u.hi]
  apply gap_of_len u v a x (Ioo_subset_Icc_self.trans (between hs ht))
  rcases le_total u.ρ 0.2 with h|h
  · have hh : Small F G s t 0.52 := by
      intro z hz
      have hi := between hs ht hz
      linarith only [F.ceiling hi h,(G.bounds hi).1,hv]
    have H : Piece F G P 4.25 s t a := ⟨hp,hs,ht,hst,by norm_num,
      fun _ hz => by linarith only [F.floor (between hs ht hz) hl],.inr hv,
      hh.order hs ht (by norm_num)⟩
    have he := H.small hh; unfold s t at he
    linarith only [he,turns_min u.hi]
  have hh : Small F G s t 0.96 := by
    intro z hz
    have hi := between hs ht hz
    linarith only [F.ceiling hi hr,(G.bounds hi).1,hv]
  have H : Piece F G P 2.7 s t a := ⟨hp,hs,ht,hst,by norm_num,
    fun _ hz => by linarith only [F.floor (between hs ht hz) h],.inr hv,
    hh.order hs ht (by norm_num)⟩
  have he := H.mid hh; unfold s t at he
  linarith only [he,turns_min u.hi]

theorem exclusion (hu : 0.125 ≤ u.ρ) (hv : v.ρ = 1) (a : ℝ) (hx : Centered k x) :
    Gap u v a x := by
  obtain ⟨F⟩ := has_fit u hx
  obtain ⟨G⟩ := has_fit v hx
  obtain ⟨P,hP,he⟩ := u.signed_approx v a hx
  have hp : Proxy u v a x P := ⟨hP,he⟩
  rcases le_total u.ρ 0.5 with h|h
  · exact fixed F G hp hv hu h
  rcases le_total u.ρ 0.6 with h'|h'
  · exact central F G hp hv h h'
  obtain ⟨hs,ht⟩ := patch_endpoints u.hi x
  have hst : x-turns k/2 ≤ x+turns k/2 := by linarith only [turns_pos u.hi]
  apply gap_of_len u v a x (Ioo_subset_Icc_self.trans (between hs ht))
  linarith only [comparable F G hp h' hv hs ht hst,turns_min u.hi]

theorem uniform (k : ℝ) : Exclusion k := by
  intro B u v a x hu hx
  rcases le_total v.ρ 0.125 with h|h
  · exact Slow.exclusion hu ⟨h⟩ a hx
  exact (exclusion h hu a hx).swap

end StandardMapModerateThreshold.Comparable
