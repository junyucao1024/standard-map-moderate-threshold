module

public import StandardMapModerateThreshold.Beam.Floor
public import StandardMapModerateThreshold.Ripple.Clamp
public import StandardMapModerateThreshold.Comparable.Waves

/-!
# Cutting a phase at the zeros and extrema of its cosine
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Swing

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {z t a b s J : ℝ} {i n : ℕ}

open Beam Ripple
open Oscillation (Curve cosine)
open Comparable (parity parity_sign cos_shift cos_anti cos_close)

variable {g f : ℝ → ℝ} {H : ℝ}
variable {P : Polynomial ℝ}

def Quarter (f : ℝ → ℝ) (a b : ℝ) :=
  MonotoneOn (fun z => |cosine (f z)|) (Icc a b) ∨
    AntitoneOn (fun z => |cosine (f z)|) (Icc a b)

theorem Quarter.sub (h : Quarter f a b) (ha : a ≤ s) (hb : t ≤ b) : Quarter f s t :=
  h.imp (fun h => h.mono (Icc_subset_Icc ha hb)) (fun h => h.mono (Icc_subset_Icc ha hb))

theorem extrema (H : Curve f g s t) :
    ∃ P : Finset ℝ, (P.card:ℝ) ≤ 4*(f t-f s)+1 ∧
      ∀ z ∈ Ioo s t, ∀ i : ℤ, 4*f z = i → z ∈ P := by
  let a := 4*f s
  let b := 4*f t
  let J := Finset.Icc ⌈a⌉ ⌊b⌋
  let h := fun i : ℤ => Function.invFunOn f (Icc s t) (i/4)
  have hi : a ≤ b := by unfold a b; linarith only [H.ends]
  refine ⟨J.image h,?_,?_⟩
  · apply (Nat.cast_le.mpr Finset.card_image_le).trans
    apply (Oscillation.int_grid hi).trans
    unfold a b; linarith only
  intro z hz i he
  have hw := Ioo_subset_Icc_self hz
  have ha := H.rise.monotoneOn (left_mem_Icc.mpr H.ab) hw hz.1.le
  have hb := H.rise.monotoneOn hw (right_mem_Icc.mpr H.ab) hz.2.le
  apply Finset.mem_image.mpr
  refine ⟨i,Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_,Int.le_floor.mpr ?_⟩,?_⟩
  · unfold a; linarith only [ha,he]
  · unfold b; linarith only [hb,he]
  unfold h
  rw [show (i:ℝ)/4 = f z by linarith only [he]]
  exact H.rise.injOn.leftInvOn_invFunOn hw

theorem double (t : ℝ) : cosine (2*t) = 2*|cosine t|^2 - 1 := by
  rw [cosine,cosine,sq_abs,mul_left_comm _ (2:ℝ),cos_two_mul]

theorem quarter_of_no_turn (H : Curve f g a b)
    (hf : ∀ z ∈ Ioo a b, ∀ n : ℤ, 4*f z ≠ n) : Quarter f a b := by
  let n := ⌊4*f a⌋
  have ha : (n:ℝ) ≤ 4*f a := Int.floor_le _
  have hb : 4*f b ≤ (n:ℝ)+1 := by
    by_contra! hn
    have hi : 4*f a < (n:ℝ)+1 := Int.lt_floor_add_one _
    have ht : ((n:ℝ)+1)/4 ∈ Ioo (f a) (f b) :=
      ⟨by linarith only [hi],by linarith only [hn]⟩
    rw [← H.starts] at ht
    obtain ⟨z,hz,he⟩ := ht
    exact hf z hz (n+1) (by push_cast; linarith only [he])
  have hh {s t} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      parity n * (2*|cosine (f t)|^2-1) ≤ parity n * (2*|cosine (f s)|^2-1) := by
    rw [← double,← double,← cos_shift,← cos_shift]
    exact cos_anti
      (by linarith only [ha,H.rise.monotoneOn (left_mem_Icc.mpr H.ab) hs hs.1])
      (by linarith only [hb,H.rise.monotoneOn ht (right_mem_Icc.mpr H.ab) ht.2])
      (by linarith only [H.rise.monotoneOn hs ht hst])
  rcases parity_sign n with hn|hn
  · right
    intro s hs t ht hst
    have hl := hh hs ht hst
    rw [hn] at hl
    exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by linarith only [hl])
  left
  intro s hs t ht hst
  have hl := hh hs ht hst
  rw [hn] at hl
  exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by linarith only [hl])

theorem quarters (H : Curve f g s t) :
    ∃ P : Finset ℝ, (P.card:ℝ) ≤ 4*(f t-f s)+1 ∧ ∀ {a b}, s ≤ a → a ≤ b → b ≤ t →
      (∀ z ∈ Ioo a b, z ∉ P) → Quarter f a b := by
  obtain ⟨P,hP,he⟩ := extrema H
  exact ⟨P,hP,fun ha hab hb hn => quarter_of_no_turn (H.sub ha hb hab)
    (fun z hz n hl => hn z hz (he z (Ioo_subset_Ioo ha hb hz) n hl))⟩

def Crest (f : ℝ → ℝ) (a b : ℝ) :=
  ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ z ∈ Icc s t,
    min |cosine (f s)| |cosine (f t)| ≤ |cosine (f z)|

theorem Quarter.crest (h : Quarter f a b) : Crest f a b := by
  intro s hs t ht z hz
  have hu := Icc_subset_Icc hs.1 ht.2 hz
  rcases h with h|h
  · exact min_le_of_left_le (h hs hu hz.1)
  exact min_le_of_right_le (h hu ht hz.2)

theorem crest_of_no_zero (H : Curve f g a b) (hf : ∀ z ∈ Ioo a b, cosine (f z) ≠ 0) :
    Crest f a b := by
  let n := ⌊2*f a+0.5⌋
  have ha : (n:ℝ) ≤ 2*f a+0.5 := Int.floor_le _
  have hb : 2*f b ≤ (n:ℝ)+0.5 := by
    by_contra! hn
    have hi : 2*f a+0.5 < (n:ℝ)+1 := Int.lt_floor_add_one _
    have ht : (n:ℝ)/2+0.25 ∈ Ioo (f a) (f b) :=
      ⟨by linarith only [hi],by linarith only [hn]⟩
    rw [← H.starts] at ht
    obtain ⟨z,hz,he⟩ := ht
    apply hf z hz
    have hw := cos_shift (f z) n
    rw [show f z-(n:ℝ)/2=0.25 by linarith only [he],
      show cosine 0.25=0 by rw [cosine,show 2*π*0.25=π/2 by ring,cos_pi_div_two]] at hw
    rcases parity_sign n with hs|hs <;> rw [hs] at hw <;> linarith only [hw]
  have ht (s : ℝ) (hs : s ∈ Icc a b) : |f s-(n:ℝ)/2| ≤ 0.25 := by
    apply abs_le.mpr
    constructor
    · linarith only [ha,H.rise.monotoneOn (left_mem_Icc.mpr H.ab) hs hs.1]
    linarith only [hb,H.rise.monotoneOn hs (right_mem_Icc.mpr H.ab) hs.2]
  have hc (s : ℝ) (hs : s ∈ Icc a b) :
      |cosine (f s)| = cosine (f s-(n:ℝ)/2) := by
    have hw := cos_shift (f s) n
    have h₁ := congrArg abs hw
    have h₂ := cos_close (s:=f s-(n:ℝ)/2) (t:=0.25) (by rw [abs_of_pos (by norm_num : 0 < (0.25:ℝ))]; exact ht s hs) (by norm_num)
    rw [show cosine 0.25=0 by rw [cosine,show 2*π*0.25=π/2 by ring,cos_pi_div_two]] at h₂
    rw [abs_of_nonneg h₂,abs_mul] at h₁
    rcases parity_sign n with hn|hn <;> simpa [hn] using h₁.symm
  intro s hs t ht' z hz
  have hu := Icc_subset_Icc hs.1 ht'.2 hz
  rw [hc _ hs,hc _ ht',hc _ hu]
  rcases le_total (f z) ((n:ℝ)/2) with h|h
  · apply min_le_of_left_le
    apply cos_close _ ((ht s hs).trans (by norm_num))
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [neg_le_abs (f s-(n:ℝ)/2),H.rise.monotoneOn hs hu hz.1]
  apply min_le_of_right_le
  apply cos_close _ ((ht t ht').trans (by norm_num))
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [le_abs_self (f t-(n:ℝ)/2),H.rise.monotoneOn hu ht' hz.2]

end StandardMapModerateThreshold.Swing

/-!
## Bounds on contiguous subintervals and their sums
-/

namespace StandardMapModerateThreshold.Swing

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {y z t a b r L s C D : ℝ}

open Beam Ripple
open Oscillation (len len_add divide)

variable {f : ℝ → ℝ} {S : Set ℝ} {d : ℝ}
variable {P : Polynomial ℝ}

def Tiles (D : ℝ → ℝ → ℝ) (a b : ℝ) :=
  ∀ ⦃s t z : ℝ⦄, a ≤ s → s ≤ z → z ≤ t → t ≤ b → D s t = D s z + D z t

variable {D D' : ℝ → ℝ → ℝ}

theorem Tiles.sub (h : Tiles D a b) (ha : a ≤ s) (hb : t ≤ b) : Tiles D s t :=
  fun _ _ _ hs hz hz' ht => h (ha.trans hs) hz hz' (ht.trans hb)

theorem Tiles.minus (h : Tiles D a b) (h' : Tiles D' a b) :
    Tiles (fun s t => D s t - D' s t) a b := by
  intro s t z hs hz hz' ht
  dsimp only
  rw [h hs hz hz' ht,h' hs hz hz' ht]; abel

theorem Tiles.plus (h : Tiles D a b) (h' : Tiles D' a b) :
    Tiles (fun s t => D s t + D' s t) a b := by
  intro s t z hs hz hz' ht
  dsimp only
  rw [h hs hz hz' ht,h' hs hz hz' ht]; abel

theorem Tiles.scale (h : Tiles D a b) (r : ℝ) :
    Tiles (fun s t => r*D s t) a b := by
  intro s t z hs hz hz' ht
  dsimp only
  rw [h hs hz hz' ht,mul_add]

theorem Tiles.time (a b : ℝ) : Tiles (fun s t => t-s) a b :=
  fun _ _ _ _ _ _ _ => by dsimp only; ring

theorem Tiles.length (hS : MeasurableSet S) : Tiles (len S) a b :=
  fun _ _ _ _ h h' _ => len_add hS h h'

theorem Tiles.integral (h : IntervalIntegrable f volume a b) :
    Tiles (fun s t => ∫ y in Ioo s t, f y) a b := by
  intro s t z hs hz hz' ht
  dsimp only
  rw [oo_eq (hz.trans hz'),oo_eq hz,oo_eq hz']
  apply Eq.symm
  have hab := hs.trans ((hz.trans hz').trans ht)
  apply intervalIntegral.integral_add_adjacent_intervals
  · exact h.mono_set (by rw [uIcc_of_le hz,uIcc_of_le hab]; exact Icc_subset_Icc hs (hz'.trans ht))
  exact h.mono_set (by rw [uIcc_of_le hz',uIcc_of_le hab]; exact Icc_subset_Icc (hs.trans hz) ht)

theorem Tiles.trim (h : Tiles D a b) (hab : a ≤ b) (hc : 0 ≤ C)
    (hS : IsClosed S)
    (hh : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ∈ S → t ∈ S → Icc s t ⊆ S)
    (off : ∀ ⦃s t⦄, a ≤ s → s ≤ t → t ≤ b → (∀ z ∈ Ioo s t, z ∉ S) → D s t ≤ 0)
    (on : ∀ ⦃s t⦄, a ≤ s → s ≤ t → t ≤ b → Icc s t ⊆ S → D s t ≤ C) : D a b ≤ C := by
  rcases (Icc a b ∩ S).eq_empty_or_nonempty with he|he
  · exact (off le_rfl hab le_rfl (fun z hz hu => Set.notMem_empty z (he ▸
      (show z ∈ Icc a b ∩ S from ⟨Ioo_subset_Icc_self hz,hu⟩)))).trans hc
  have hg := isCompact_Icc.inter_right (s:=Icc a b) hS
  obtain ⟨s,hs⟩ := hg.exists_isLeast he
  obtain ⟨t,ht⟩ := hg.exists_isGreatest he
  have hx := hs.1.1
  have hy := ht.1.1
  have hst := hs.2 ht.1
  have hl := off le_rfl hx.1 hx.2 (fun z hz hu =>
    hz.2.not_ge (hs.2 ⟨⟨hz.1.le,hz.2.le.trans hx.2⟩,hu⟩))
  have hr := off hy.1 hy.2 le_rfl (fun z hz hu =>
    hz.1.not_ge (ht.2 ⟨⟨hy.1.trans hz.1.le,hz.2.le⟩,hu⟩))
  rw [h le_rfl hx.1 hx.2 le_rfl,h hx.1 hst hy.2 le_rfl]
  linarith only [hl,hr,on hx.1 hst hy.2 (hh s hx t hy hs.1.2 ht.1.2)]

theorem Tiles.per (h : Tiles D a b) (hab : a ≤ b) (P : Finset ℝ)
    (hc : 0 ≤ C) (hd : (P.card:ℝ)+1 ≤ d)
    (each : ∀ ⦃s t⦄, a ≤ s → s ≤ t → t ≤ b → (∀ z ∈ Ioo s t, z ∉ P) →
      D s t ≤ C + L*(t-s)) : D a b ≤ d*C + L*(b-a) := by
  have hm := h.minus ((time _ _).scale L)
  exact sub_le_iff_le_add.mp ((divide (L:=fun s t => D s t - L*(t-s)) P hab hc (fun hs hx hy ht => hm hs hx hy ht)
    (fun hs hst ht he => sub_le_iff_le_add.mpr (each hs hst ht he))).trans
    (mul_le_mul_of_nonneg_right hd hc))

end StandardMapModerateThreshold.Swing

/-!
## Orienting the next iterate on a cosine lobe
-/

namespace StandardMapModerateThreshold.Swing

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b r s C D B : ℝ}

open Beam Ripple
open Oscillation (Curve cosine)

variable {f : ℝ → ℝ} {S : Set ℝ} {m : ℝ}
variable {u : Arm k B}

structure Span (x a b : ℝ) : Prop where
  center : Centered x
  ab : a ≤ b
  left : a ∈ patch x
  right : b ∈ patch x

namespace Span
variable (J : Span x a b)
include J

theorem sub (ha : a ≤ s) (hst : s ≤ t) (hb : t ≤ b) : Span x s t :=
  ⟨J.center,hst,between J.left J.right ⟨ha,hst.trans hb⟩,
    between J.left J.right ⟨ha.trans hst,hb⟩⟩

theorem part : Icc a b ⊆ patch x := between J.left J.right

theorem bound (ht : t ∈ Icc a b) : |t| ≤ 18.02 := J.center.bound (J.part ht)

theorem curve (u : Arm k B) : Curve u.phase u.rate a b :=
  u.curve J.center J.left J.right J.ab

theorem cost (u : Arm k B) (hm : 0 < m) (hf : ∀ z ∈ Icc a b, m ≤ u.rate z) :
    Variation (fun z => 1/u.rate z) a b (1/m+(0.047*u.ρ^2/m^2)*(b-a)/2) := by
  apply rate_cost (J.curve u) hm (by positivity) hf
  intro s hs t ht hst
  simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using u.rate_step (J.bound hs) (J.bound ht)
end Span

def Live (u : Arm k B) (a b r : ℝ) := ∀ z ∈ Icc a b, r ≤ |u.wave z|

theorem Live.sub (h : Live u a b r) (ha : a ≤ s) (hb : t ≤ b) : Live u s t r :=
  fun _ hz => h _ (Icc_subset_Icc ha hb hz)

theorem wave_cont (u : Arm k B) : Continuous u.wave := by
  have he : Continuous u.phase := continuous_iff_continuousAt.mpr fun t =>
    (u.phase_deriv t).hasDerivAt.continuousAt
  unfold Beam.Arm.wave cosine
  fun_prop

theorem flux_lo (ht : |t| ≤ 18.02) :
    (|u.wave t|-0.00131)*u.rate t ≤ |u.flux t| := by
  have hh := abs_sub_abs_le_abs_sub (u.wave t*u.rate t) (u.flux t)
  rw [abs_sub_comm,abs_mul,abs_of_pos (u.rate_pos ht)] at hh
  linarith only [hh,u.tilt_flux ht]

theorem Live.floor (h : Live u a b r) (J : Span x a b) (hr : 0.00131 ≤ r)
    (hz : z ∈ Icc a b) (hm : m ≤ u.rate z) : (r-0.00131)*m ≤ |u.flux z| :=
  ((mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hr)).trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (h z hz) _) (u.rate_pos (J.bound hz)).le)).trans
    (flux_lo (J.bound hz))

theorem Live.guarded (h : Live u a b r) (J : Span x a b) (hr : 0.012 ≤ r)
    (hz : z ∈ Icc a b) : 0.0021*u.ρ ≤ |u.flux z| := by
  have he := h.floor J (by linarith only [hr]) hz (u.rate_range (J.bound hz)).1
  linarith only [he,mul_le_mul_of_nonneg_right hr u.posρ.le,u.posρ]

def pace (u : Arm k B) (z : ℝ) := K k * |u.flux z|

theorem same_sign (hf : Continuous f) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hn : ∀ z ∈ Icc a b, f z ≠ 0) : 0 < f s * f t := by
  by_contra! he
  rcases (hn s hs).lt_or_gt with hl|hl
  · have hr : 0 ≤ f t := le_of_not_gt fun h => he.not_gt (mul_pos_of_neg_of_neg hl h)
    obtain ⟨z,hz,hz'⟩ := hf.continuousOn.surjOn_Icc hs ht (show (0:ℝ) ∈ _ from ⟨hl.le,hr⟩)
    exact hn z hz hz'
  have hr : f t ≤ 0 := le_of_not_gt fun h => he.not_gt (mul_pos hl h)
  obtain ⟨z,hz,hz'⟩ := hf.continuousOn.surjOn_Icc ht hs (show (0:ℝ) ∈ _ from ⟨hr,hl.le⟩)
  exact hn z hz hz'

theorem orientation (J : Span x a b) (hf : ∀ z ∈ Icc a b, u.flux z ≠ 0) :
    ∃ f : ℝ → ℝ, Curve f (pace u) a b ∧ ∀ t, cosine (f t) = u.Fwave t := by
  have hc : Continuous (pace u) := continuous_const.mul u.flux_cont.abs
  have hp : ∀ z ∈ Icc a b, 0 < pace u z := fun _ hz => mul_pos u.kp (abs_pos.mpr (hf _ hz))
  have ht := left_mem_Icc.mpr J.ab
  have hh (z : ℝ) (hz : z ∈ Icc a b) := same_sign u.flux_cont ht hz hf
  rcases (hf _ ht).lt_or_gt with h|h
  · refine ⟨fun t => -u.F t,⟨J.ab,?_,hc.continuousOn,hp⟩,?_⟩
    · intro z hz
      have he : u.flux z < 0 := lt_of_not_ge fun he =>
        (hh _ hz).not_ge (mul_nonpos_of_nonpos_of_nonneg h.le he)
      rw [pace,abs_of_neg he,mul_neg]
      exact (u.F_deriv z).hasDerivAt.neg
    intro t
    dsimp
    rw [cosine,mul_neg,cos_neg]; rfl
  refine ⟨u.F,⟨J.ab,?_,hc.continuousOn,hp⟩,fun _ => rfl⟩
  intro z hz
  have he : 0 < u.flux z := lt_of_not_ge fun he =>
    (hh _ hz).not_ge (mul_nonpos_of_nonneg_of_nonpos h.le he)
  rw [pace,abs_of_pos he]
  exact (u.F_deriv z).hasDerivAt

theorem Live.ne (h : Live u a b r) (J : Span x a b) (hr : 0.012 ≤ r)
    (z : ℝ) (hz : z ∈ Icc a b) : u.flux z ≠ 0 :=
  abs_pos.mp ((mul_pos (by norm_num) u.posρ).trans_le (h.guarded J hr hz))

theorem Tiles.live {D : ℝ → ℝ → ℝ} (h : Tiles D a b) (J : Span x a b) (hc : 0 ≤ C)
    (hq : Crest u.phase a b)
    (off : ∀ ⦃s t⦄, a ≤ s → s ≤ t → t ≤ b → (∀ z ∈ Ioo s t, |u.wave z| < r) → D s t ≤ 0)
    (on : ∀ ⦃s t⦄, a ≤ s → s ≤ t → t ≤ b → Live u s t r → D s t ≤ C) : D a b ≤ C := by
  apply h.trim (S:={z | r ≤ |u.wave z|}) J.ab hc (isClosed_le continuous_const (wave_cont u).abs)
  · intro s hs t ht h₁ h₂ z hz
    exact (le_min (show r ≤ |u.wave s| from h₁) h₂).trans (hq _ hs _ ht _ hz)
  · exact fun _ _ ha hb ht hn => off ha hb ht (fun z hz => lt_of_not_ge (hn z hz))
  exact fun _ _ ha hb ht hh => on ha hb ht (fun _ hz => hh hz)

end StandardMapModerateThreshold.Swing

/-!
## Transporting the sign from a polynomial cell to the measured hit
-/

namespace StandardMapModerateThreshold.Swing

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z t a b B : ℝ}

open Beam Ripple
open Oscillation (collar zeros zero_mem sign_fixed near_sign)

variable {σ : ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}

theorem nearby_flux (hx : Centered x) (ht : t ∈ patch x) (hy : y ∈ patch x)
    (hd : |t-y| ≤ margin k) (hu : 0.0021*u.ρ ≤ |u.flux t|) :
    0 < u.flux t*u.flux y := by
  have he := abs_le.mp (u.flux_near (hx.bound hy) (hx.bound ht) hd)
  rcases le_total 0 (u.flux t) with hh|hh
  · rw [abs_of_nonneg hh] at hu
    apply mul_pos <;> linarith only [hu,u.posρ,he.2]
  rw [abs_of_nonpos hh] at hu
  apply mul_pos_of_neg_of_neg <;> linarith only [hu,u.posρ,he.1]

theorem head_same (hx : Centered x) (ht : t ∈ patch x) (hy : y ∈ patch x) :
    0 < u.head t*u.head y := by
  rw [patch_eq] at ht hy
  apply same_sign u.head_cont ht hy
  intro z hz
  rw [← patch_eq] at hz
  exact u.head_ne (hx.bound hz)

theorem joint_positive (hx : Centered x) (ht : t ∈ patch x) (hy : y ∈ patch x)
    (hf : 0 < u.flux t*u.flux y) : 0 < u.joint t*u.joint y := by
  rw [Arm.joint,Arm.joint,mul_mul_mul_comm]
  exact mul_pos (head_same hx ht hy) hf

theorem ratio_positive (hx : Centered x) (ht : t ∈ patch x) (hy : y ∈ patch x)
    (hu : 0 < u.flux t*u.flux y) (hv : 0 < v.flux t*v.flux y)
    (hp : 0 < P.eval t * P.eval y) :
    0 < P.eval t / weight u v t * (P.eval y / weight u v y) := by
  rw [div_mul_div_comm,weight,weight,mul_mul_mul_comm]
  exact div_pos hp (mul_pos (joint_positive hx ht hy hu) (joint_positive hx ht hy hv))

theorem signed_cell (J : Span x a b) (hu : ∀ z ∈ Icc a b, u.flux z ≠ 0)
    (hv : ∀ z ∈ Icc a b, v.flux z ≠ 0)
    (hP : ∀ z ∈ Ioo a b, z ∉ zeros P) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ t ∈ Ioo a b, Signed P u v t σ := by
  by_cases hp : P = 0
  · subst P
    exact ⟨1,abs_one,fun _ _ => ⟨abs_one,by simp⟩⟩
  have hn : ∀ z ∈ Ioo a b, P.eval z ≠ 0 := fun z hz he => hP z hz ((zero_mem hp).mpr he)
  by_cases he : a = b
  · subst b
    exact ⟨1,abs_one,fun t ht => (lt_irrefl _ (ht.1.trans ht.2)).elim⟩
  obtain ⟨z,hz⟩ := exists_between (J.ab.lt_of_ne he)
  have hw : z ∈ Ioo a b := hz
  have hh (t : ℝ) (ht : t ∈ Ioo a b) :
      0 < P.eval z / weight u v z * (P.eval t / weight u v t) :=
    ratio_positive J.center (J.part (Ioo_subset_Icc_self hw)) (J.part (Ioo_subset_Icc_self ht))
      (same_sign u.flux_cont (Ioo_subset_Icc_self hw) (Ioo_subset_Icc_self ht) hu)
      (same_sign v.flux_cont (Ioo_subset_Icc_self hw) (Ioo_subset_Icc_self ht) hv)
      (sign_fixed P.continuous.continuousOn hn hw ht)
  rcases le_total 0 (P.eval z/weight u v z) with h|h
  · exact ⟨1,abs_one,fun t ht => ⟨abs_one,by
      rw [one_mul]
      exact le_of_not_gt fun h' =>
        (hh t ht).not_ge (mul_nonpos_of_nonneg_of_nonpos h h'.le)⟩⟩
  exact ⟨-1,by norm_num,fun t ht => ⟨by norm_num,by
    rw [neg_one_mul,neg_nonneg]
    exact le_of_not_gt fun h' => (hh t ht).not_ge (mul_nonpos_of_nonpos_of_nonneg h h'.le)⟩⟩

theorem signed_near (hx : Centered x) (ht : t ∈ patch x) (hy : y ∈ patch x)
    (hd : |t-y| ≤ margin k) (hu : 0.0021*u.ρ ≤ |u.flux t|)
    (hv : 0.0021*v.ρ ≤ |v.flux t|) (h : Signed P u v t σ) (hp : t ∉ collar (zeros P) (margin k)) :
    Signed P u v y σ := by
  by_cases he : P = 0
  · refine ⟨h.1,?_⟩; simp [he]
  have hh := ratio_positive hx ht hy (nearby_flux hx ht hy hd hu) (nearby_flux hx ht hy hd hv)
    (near_sign he hp hd)
  exact ⟨h.1,by
    have hl := mul_nonneg h.2 hh.le
    rw [show σ * (P.eval t / weight u v t) *
        (P.eval t / weight u v t * (P.eval y / weight u v y)) =
        (P.eval t / weight u v t)^2 * (σ*(P.eval y / weight u v y)) by ring] at hl
    exact nonneg_of_mul_nonneg_right hl (sq_pos_of_ne_zero (left_ne_zero_of_mul hh.ne'))⟩

end StandardMapModerateThreshold.Swing
