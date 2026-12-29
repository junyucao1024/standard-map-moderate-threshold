module

public import StandardMapModerateThreshold.Twist.Defect

/-!
# Short intervals with comparable velocities
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Turn

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b s B : ℝ}

open Beam Ripple Swing Twist
open Oscillation (Curve trig_lip)

variable {g f : ℝ → ℝ}
variable {u v : Arm k B}
variable {F : Track u x} {G : Track v x}

structure Window (F : Track u x) (a b : ℝ) : Prop where
  ab : a ≤ b
  onTrack : F.On a b
  range : u.ρ ∈ Icc 0.05 0.5
  wave : Live u a b 0.125

structure Pair (F : Track u x) (G : Track v x) (a b : ℝ) : Prop where
  slow : Window F a b
  fast : Window G a b
  le : ∀ z ∈ Icc a b, F.g z ≤ G.g z

namespace Window
variable (h : Window F a b)
include h

theorem curve : Curve F.f F.g a b := h.onTrack.curve h.ab

theorem sub (ha : a ≤ s) (hst : s ≤ t) (hb : t ≤ b) : Window F s t :=
  ⟨hst,h.onTrack.sub ha hb,h.range,h.wave.sub ha hb⟩

theorem rates (hz : z ∈ Icc a b) : 0.576*u.ρ ≤ u.rate z := by
  have ht := (h.onTrack _ hz).bound
  have he := (abs_le.mp (u.rate_step (by norm_num : |(0:ℝ)| ≤ 18.02) ht)).1
  rw [sub_zero,u.rate_zero] at he
  have hi := mul_le_mul (mul_le_mul_of_nonneg_left h.range.2 u.posρ.le) ht
    (abs_nonneg _) (mul_nonneg u.posρ.le (by norm_num))
  linarith only [he,hi,u.posρ]

theorem flow (hz : z ∈ Icc a b) : 0.12369*u.rate z ≤ |u.flux z| :=
  (mul_le_mul_of_nonneg_right (show 0.12369 ≤ |u.wave z|-0.00131 by linarith only [h.wave z hz])
    (u.rate_pos (h.onTrack _ hz).bound).le).trans (flux_lo (h.onTrack _ hz).bound)

theorem floor (hz : z ∈ Icc a b) : 5.52 ≤ F.g z := by
  have he : 0.003562 ≤ |u.flux z| := by linarith only [h.flow hz,h.rates hz,h.range.1]
  linarith only [mul_le_mul u.hi he (by norm_num) u.kp.le,
    (abs_le.mp (h.onTrack _ hz).g_error).1]

theorem follows (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hw : b-a ≤ 0.1) :
    |u.wave t-u.wave s| ≤ 6.32*u.rate s*|t-s| := by
  have hc : Curve u.phase u.rate a b :=
    u.curve F.center (h.onTrack _ (left_mem_Icc.mpr h.ab)).point
      (h.onTrack _ (right_mem_Icc.mpr h.ab)).point h.ab
  have hi (z : ℝ) (hz : z ∈ Icc a b) : u.rate z ≤ 1.005*u.rate s := by
    have he := (abs_le.mp (u.rate_step (h.onTrack _ hs).bound (h.onTrack _ hz).bound)).2
    have hu : |z-s| ≤ 0.1 := abs_le.mpr
      ⟨by linarith only [hs.2,hz.1,hw],by linarith only [hs.1,hz.2,hw]⟩
    have hl := mul_le_mul (mul_le_mul_of_nonneg_left h.range.2 u.posρ.le) hu
      (abs_nonneg _) (mul_nonneg u.posρ.le (by norm_num))
    linarith only [he,hl,h.rates hs,u.posρ]
  have ht' := (convex_Icc (𝕜 := ℝ) a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hc.der z hz).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs,abs_of_pos (hc.pos z hz)]; exact hi _ hz) hs ht
  simp only [Real.norm_eq_abs] at ht'
  apply (trig_lip _ _).trans
  linarith only [ht',mul_nonneg (hc.pos s hs).le (abs_nonneg (t-s))]

theorem slow_change (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hw : b-a ≤ 0.1) :
    |pace u t-pace u s| ≤ 0.274*pace u s*pace u t*|t-s| := by
  have hs' := h.onTrack s hs
  have ht' := h.onTrack t ht
  have he := h.follows hs ht hw
  have hb : 6.32*u.rate s*u.rate t+0.0472*u.ρ^2 ≤ 0.274 * K k * |u.flux s| * |u.flux t| := by
    have hp := (u.rate_pos hs'.bound).le
    have hq := (u.rate_pos ht'.bound).le
    have h₁ := mul_le_mul (h.rates hs) (h.rates ht) (mul_nonneg (by norm_num) u.posρ.le) hp
    have h₂ := mul_le_mul (h.flow hs) (h.flow ht) (mul_nonneg (by norm_num) hq) (abs_nonneg _)
    have h₃ := mul_le_mul_of_nonneg_right u.hi (mul_nonneg (abs_nonneg (u.flux s))
      (abs_nonneg (u.flux t)))
    linarith only [h₁,h₂,h₃,sq_nonneg u.ρ]
  have hi : |u.flux t-u.flux s| ≤ 0.274*K k*|u.flux s| *|u.flux t| *|t-s| := by
    have hf := mul_le_mul_of_nonneg_right he (u.rate_pos ht'.bound).le
    linarith only [hf,u.flux_step hs'.bound ht'.bound,
      mul_le_mul_of_nonneg_right hb (abs_nonneg (t-s))]
  rw [pace,pace,← mul_sub,abs_mul,abs_of_pos u.kp]
  have hl := mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le_abs_sub _ _).trans hi) u.kp.le
  exact hl.trans_eq (by ring)

end Window

end StandardMapModerateThreshold.Turn

/-!
## Distortion on a half-period of the slower phase
-/

namespace StandardMapModerateThreshold.Turn

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b L s B : ℝ}

open Beam Ripple Swing Twist

variable {g f : ℝ → ℝ} {q : ℝ}
variable {u v : Arm k B}
variable {F : Track u x} {G : Track v x}

namespace Pair

variable (J : Pair F G a b)
include J

theorem ab : a ≤ b := J.slow.ab

theorem sub (ha : a ≤ s) (hst : s ≤ t) (hb : t ≤ b) : Pair F G s t :=
  ⟨J.slow.sub ha hst hb,J.fast.sub ha hst hb,fun z hz => J.le z (Icc_subset_Icc ha hb hz)⟩

theorem ahead : F.f b-F.f a ≤ G.f b-G.f a := by
  rw [← J.slow.curve.length,← J.fast.curve.length]
  exact setIntegral_mono_on J.slow.curve.int J.fast.curve.int measurableSet_Ioo
    fun _ hz => J.le _ (Ioo_subset_Icc_self hz)

theorem offset : MonotoneOn (fun z => G.f z - F.f z) (Icc a b) := by
  intro s hs t ht hst
  dsimp; linarith only [(J.sub hs.1 hst ht.2).ahead]

theorem transfer (hz : z ∈ Icc a b) (hq : F.g z ≤ q*G.g z) (hp : 0 ≤ q) :
    pace u z ≤ 1.000003*q*pace v z := by
  have hs := J.slow.onTrack _ hz
  have ht := J.fast.onTrack _ hz
  linarith only [hs.tempo.2,hq,mul_le_mul_of_nonneg_left ht.tempo.1 hp,
    mul_nonneg hp ht.pace_pos.le]

variable (hd : F.f b-F.f a ≤ 0.5)
include hd

theorem short : b-a ≤ 0.1 := by
  have hu := J.slow.curve.lower (a:=5.52) (fun _ hz => J.slow.floor (Ioo_subset_Icc_self hz))
  linarith only [hu,hd]

theorem time (hz : z ∈ Icc a b) : pace u z * (b-a) ≤ 0.58 := by
  have hi : (Icc a b).Nonempty := nonempty_Icc.mpr J.ab
  obtain ⟨s,hs,h⟩ := isCompact_Icc.exists_isMinOn hi F.cont.continuousOn
  have hm := J.slow.curve.lower (a:=F.g s) fun _ hw => h (Ioo_subset_Icc_self hw)
  have hl := J.slow.onTrack s hs
  have hn : pace u s*(b-a) ≤ 0.500001 := by
    linarith only [hm,hd,mul_le_mul_of_nonneg_right hl.tempo.2 (sub_nonneg.mpr J.ab)]
  have hh : |z-s| ≤ b-a := abs_le.mpr
    ⟨by linarith only [hz.1,hs.2],by linarith only [hz.2,hs.1]⟩
  have hv := (J.slow.onTrack z hz).pace_pos
  have hi : pace u z ≤ pace u s+0.1371*pace u z := by
    have hu := mul_le_mul_of_nonneg_left hh
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.274) hl.pace_pos.le) hv.le)
    linarith only [hu,(abs_le.mp (J.slow.slow_change hs hz (J.short hd))).2,
      mul_le_mul_of_nonneg_right hn hv.le,hv]
  linarith only [hn,mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr J.ab)]

theorem ratio_step (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hr : pace u s ≤ q * pace v s) :
    pace u t / pace v t - pace u s / pace v s ≤ 0.274*(1+q)*pace u t*|t-s| := by
  have hy := (J.slow.onTrack _ ht).pace_pos
  have hu := (J.fast.onTrack _ hs).pace_pos
  have hv := (J.fast.onTrack _ ht).pace_pos
  have hl := (abs_le.mp (J.slow.slow_change hs ht (J.short hd))).2
  have hf := (abs_le.mp (J.fast.slow_change hs ht (J.short hd))).1
  have h₁ : (pace u t-pace u s)/pace v s ≤ 0.274*q*pace u t*|t-s| := by
    rw [div_le_iff₀ hu]
    linarith only [hl,mul_le_mul_of_nonneg_right hr (mul_nonneg hy.le (abs_nonneg (t-s)))]
  have h₂ : pace u t / pace v t - pace u t / pace v s ≤ 0.274*pace u t*|t-s| := by
    rw [div_sub_div _ _ hv.ne' hu.ne',div_le_iff₀ (mul_pos hv hu)]
    linarith only [mul_le_mul_of_nonneg_right hf hy.le]
  rw [sub_div] at h₁
  linarith only [h₁,h₂]

theorem grow (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hr : F.g s ≤ q * G.g s) (hp : 0 ≤ q) :
    F.g t ≤ (q + 0.159*(1+q)) * G.g t := by
  have hi := J.transfer hs hr hp
  have hl := J.ratio_step hd hs ht hi
  have hv := (J.fast.onTrack _ hs).pace_pos
  have hy := (J.slow.onTrack _ ht).pace_pos
  have hh : |t-s| ≤ b-a := abs_le.mpr
    ⟨by linarith only [ht.1,hs.2],by linarith only [ht.2,hs.1]⟩
  have hh' : pace u t * |t-s| ≤ 0.58 :=
    (mul_le_mul_of_nonneg_left hh hy.le).trans (J.time hd ht)
  have hw : pace u t/pace v t ≤ q+0.15895*(1+q) := by
    linarith only [hl,(div_le_iff₀ hv).mpr hi,hh',mul_le_mul_of_nonneg_left hh' hp,hp]
  have h₁ := J.slow.onTrack _ ht
  have h₂ := J.fast.onTrack _ ht
  have he := (div_le_iff₀ h₂.pace_pos).mp hw
  linarith only [h₁.tempo.1,he,h₂.tempo.2,mul_le_mul_of_nonneg_left h₂.tempo.2 hp,
    h₂.pos,mul_nonneg hp h₂.pos.le]

theorem at_most_one (ht : t ∈ Icc a b) (hr : 0.74 * G.g t ≤ F.g t) :
    G.f b-G.f a ≤ 1 := by
  have hh (z : ℝ) (hz : z ∈ Ioo a b) : G.g z ≤ 2*F.g z := by
    by_contra! h
    have ht' := J.grow hd (Ioo_subset_Icc_self hz) ht
      (show F.g z ≤ 0.5*G.g z by linarith only [h]) (by norm_num)
    linarith only [ht',hr,(J.fast.onTrack t ht).pos]
  exact (SpanWeight.right J.fast.curve J.slow.curve hh).trans (by linarith only [hd])

theorem tight (ht : t ∈ Icc a b) (hr : 0.917 * G.g t ≤ F.g t)
    (hz : z ∈ Icc a b) : 0.654 * G.g z ≤ F.g z := by
  by_contra! hl
  have he := J.grow hd hz ht hl.le (by norm_num)
  linarith only [he,hr,(J.fast.onTrack t ht).pos]

theorem drift (hrs : ∀ z ∈ Icc a b, F.g z ≤ 0.74*G.g z) :
    Variation (fun z => pace u z/pace v z) a b 0.88 := by
  have hi (z : ℝ) (hz : z ∈ Icc a b) : pace u z ≤ 0.74001 * pace v z := by
    linarith only [J.transfer hz (hrs z hz) (by norm_num),(J.fast.onTrack z hz).pace_pos]
  have hr := (continuous_const.mul u.flux_cont.abs :
    Continuous (pace u)).continuousOn (s:=Icc a b)
  have hq := (continuous_const.mul v.flux_cont.abs :
    Continuous (pace v)).continuousOn (s:=Icc a b)
  obtain ⟨z,hz,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr J.ab) hr
  let L := 0.274*(1+0.74001)*pace u z
  have hL : 0.74001+L*(b-a)/2 ≤ 0.88 := by
    unfold L; linarith only [J.time hd hz]
  apply Variation.le _ hL
  apply from_sides J.ab (hr.div hq (fun z hz => (J.fast.onTrack _ hz).pace_pos.ne'))
  · intro t ht
    have hn := (J.fast.onTrack _ ht).pace_pos
    exact ⟨(div_pos (J.slow.onTrack _ ht).pace_pos hn).le,(div_le_iff₀ hn).mpr (hi _ ht)⟩
  have hu (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) :
      pace u t / pace v t - pace u s / pace v s ≤ L*|t-s| := by
    apply (J.ratio_step hd hs ht (hi s hs)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h ht) (by norm_num)) (abs_nonneg _)
  intro s hs t ht hst
  have hl := hu s hs t ht
  have hh := hu t ht s hs
  rw [abs_sub_comm] at hh
  rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hl hh
  exact abs_sub_le_iff.mpr ⟨hl,hh⟩

end Pair

end StandardMapModerateThreshold.Turn

/-!
## The inner interval of a selected turn
-/

namespace StandardMapModerateThreshold.Turn

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b s B : ℝ} {i : ℕ}

open Beam Ripple Swing Twist
open Oscillation (cosine)
open Comparable (parity parity_sign cos_shift cos_anti cos_abs)

variable {g f : ℝ → ℝ} {S : Set ℝ} {q : ℝ}
variable {u v : Arm k B}
variable {l : ℤ} {c : ℝ}
variable {F : Track u x} {G : Track v x}

/-- Shifted arguments of the slower and faster phases. -/
def ordinate (F : Track u x) (l : ℤ) (t : ℝ) := F.f t - (l:ℝ)/2

def abscissa (G : Track v x) (l i : ℤ) (t : ℝ) :=
  G.f t - (l:ℝ)/2 + 0.5 - (i:ℝ)

structure Lane (F : Track u x) (G : Track v x) (l : ℤ) (S : Set ℝ) (c a b : ℝ)
    : Prop extends Pair F G a b where
  left : ordinate F l a = -0.246
  right : ordinate F l b = 0.246
  meas : MeasurableSet S
  info : ∀ z ∈ Ioo a b, z ∉ S → ∀ q ∈ Icc (0:ℝ) 1, F.g z ≤ q*G.g z →
    View F G (-parity l) c q z

theorem dir (l : ℤ) : |-parity l| = 1 := by
  rcases parity_sign l with h|h <;> rw [h] <;> norm_num

theorem inside (hs : |s| ≤ 0.246) : 0.025 ≤ cosine s := by
  rw [← Comparable.cos_abs s]
  apply le_trans _ (cos_anti (abs_nonneg _) (by norm_num) hs)
  apply le_trans _ (Comparable.sin_floor (a:=0.0251) (by norm_num)
    (by linarith only [pi_gt_d4]) (by norm_num))
  norm_num

theorem centering (l : ℤ) : -( -parity l * cosine (F.f z)) = cosine (ordinate F l z) := by
  rw [ordinate,cos_shift,neg_mul,neg_neg]

namespace Lane
variable (J : Lane F G l S c a b)
include J

theorem width : F.f b-F.f a = 0.492 := by
  have he := J.left
  have hi := J.right
  rw [ordinate] at he hi
  linarith only [he,hi]

theorem span_le : F.f b-F.f a ≤ 0.5 := by linarith only [J.width]

theorem bound (hz : z ∈ Icc a b) : |ordinate F l z| ≤ 0.246 := by
  have hm := J.slow.curve.rise.monotoneOn
  have ht := left_mem_Icc.mpr J.ab
  have hs := right_mem_Icc.mpr J.ab
  rw [abs_le,← J.left,← J.right]
  exact ⟨sub_le_sub_right (hm ht hz hz.1) _,sub_le_sub_right (hm hz hs hz.2) _⟩

theorem look (hz : z ∈ Ioo a b) (he : z ∉ S) : View F G (-parity l) c 1 z :=
  J.info _ hz he 1 ⟨zero_le_one,le_rfl⟩ (by rw [one_mul]; exact J.le z (Ioo_subset_Icc_self hz))

theorem actual (hz : z ∈ Ioo a b) (he : z ∉ S) :
    -0.0021 ≤ -parity l * v.Fwave z := by
  have hh := (J.look hz he).positive
  rw [G.flip] at hh
  have hx := le_abs_self (-parity l * (cosine (G.phase z)-v.Fwave z))
  rw [abs_mul,dir,one_mul] at hx
  linarith only [hx.trans (G.toFit.close (J.fast.onTrack _ (Ioo_subset_Icc_self hz)).point),hh]
end Lane

end StandardMapModerateThreshold.Turn

/-!
## Mass in the case of a fast second track
-/

namespace StandardMapModerateThreshold.Turn

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z a b B : ℝ}

open Beam Ripple Swing Twist
open Oscillation (Curve cosine)
open Comparable (parity)

variable {g f W : ℝ → ℝ} {S T : Set ℝ} {q σ : ℝ}
variable {u v : Arm k B}
variable {l : ℤ} {c : ℝ}
variable {F : Track u x} {G : Track v x}

theorem arc_toll (hσ : |σ| = 1) : Mass (mask (arc σ 0.0021 0.76)) 0.281 0.203 := by
  have hs : Width 0.76 0.56 := Width.cube (by norm_num) (by norm_num) (by norm_num)
  have hr : Width 0.0021 0.002 := Width.cube (by norm_num) (by norm_num) (by norm_num)
  apply mass_of_mean (mask_pay (arc_meas _ _ _)) (mask_bound _) (arc_period _ _ _).ind
    (a:=0) zero_lt_one
  · rw [zero_add]; exact (arc_size hσ hr hs).trans (by norm_num)
  intro q hq
  linarith only [mul_nonneg (sub_nonneg.mpr hq.2) (show 0 ≤ 0.719-q by linarith only [hq.2])]

theorem Window.auxiliary (h : Window F a b) :
    ∃ f, Curve f (pace u) a b ∧ ∀ z, cosine (f z) = u.Fwave z := by
  have hs := h.onTrack _ (left_mem_Icc.mpr h.ab)
  exact orientation (u:=u)
    ⟨F.center,h.ab,hs.point,(h.onTrack _ (right_mem_Icc.mpr h.ab)).point⟩
    (fun z hz => abs_pos.mp ((mul_pos (by norm_num) u.posρ).trans_le (h.onTrack _ hz).low))

theorem left_over (h : Curve f g a b) (hS : MeasurableSet S) :
    f b-f a ≤ span g S a b + span g Sᶜ a b :=
  (SpanWeight.full h (hS.union hS.compl) (by simp)).trans
    (SpanWeight.union h hS hS.compl)

theorem Lane.wide (J : Lane F G l S c a b)
    (hrs : ∀ z ∈ Icc a b, F.g z ≤ 0.74*G.g z) :
    0.163 ≤ span F.g S a b := by
  obtain ⟨f,hf,_⟩ := J.slow.auxiliary
  obtain ⟨g,hg,he⟩ := J.fast.auxiliary
  let T := arc (-parity l) 0.0021 0.76
  have hm := arc_meas (-parity l) 0.0021 0.76
  have hi := (arc_toll (dir l)).integral (W:=pace u) hg (J.drift J.span_le hrs) hf.cont
  have hx : IntegrableOn (fun z => pace u z * mask T (g z)) (Ioo a b) := by
    have ha : AEMeasurable (fun z => mask T (g z)) (volume.restrict (Ioo a b)) :=
      (mask_pay hm).meas.comp_aemeasurable
        ((hg.continuous.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo)
    apply Integrable.mono' (Integrable.norm hf.int)
      (hf.int.aestronglyMeasurable.mul ha.aestronglyMeasurable)
    filter_upwards with z
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (mask _ _),abs_of_nonneg (mask_nn _ _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (mask_bound _ _)
  have hu : span (pace u) Sᶜ a b ≤ 0.281*(f b-f a) + 0.203*0.88 := by
    rw [hf.length] at hi
    apply le_trans _ hi
    apply setIntegral_mono_on (SpanWeight.int hf J.meas.compl) hx measurableSet_Ioo
    intro z hz
    apply mul_le_mul_of_nonneg_left _ (hf.pos _ (Ioo_subset_Icc_self hz)).le
    by_cases hz' : z ∈ S
    · rw [mask_out (show z ∉ Sᶜ from fun h => h hz')]
      exact mask_nn _ _
    have ht : g z ∈ T := by
      unfold T
      rw [arc,mem_ofPred_eq,he]
      exact ⟨J.actual hz hz',(J.info _ hz hz' _ ⟨by norm_num,by norm_num⟩
        (hrs _ (Ioo_subset_Icc_self hz))).coarse le_rfl⟩
    rw [mask_in ht]; exact mask_bound _ _
  have hh := SpanWeight.right hf J.slow.curve (q:=1.000001) fun _ hz =>
    (J.slow.onTrack _ (Ioo_subset_Icc_self hz)).tempo.2
  have hl := SpanWeight.by_rate J.slow.curve J.meas.compl hf (q:=1.000001) fun _ hz =>
    (J.slow.onTrack _ (Ioo_subset_Icc_self hz)).tempo.1
  linarith only [hh,hl,hu,left_over J.slow.curve J.meas,J.width]

end StandardMapModerateThreshold.Turn

/-!
## The intermediate speed range on a turn
-/

namespace StandardMapModerateThreshold.Turn

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z a b R B : ℝ}

open Beam Ripple Swing Twist
open Oscillation (cosine len len_integral)
open Comparable (parity)

variable {g f : ℝ → ℝ} {S T : Set ℝ} {q H : ℝ}
variable {u v : Arm k B}
variable {l : ℤ} {c : ℝ}
variable {F : Track u x} {G : Track v x}

def faults (u v : Arm k B) := defect u ∪ defect v

theorem faults_meas (u v : Arm k B) : MeasurableSet (faults u v) :=
  (defect_meas _).union (defect_meas _)

theorem Pair.defects (H : Pair F G a b) :
    span F.g (faults u v) a b ≤
      0.01357*((F.f b-F.f a)+(G.f b-G.f a))+0.000658 := by
  have hi := SpanWeight.le H.slow.curve (defect_meas v) H.fast.curve
    (fun _ hz => H.le _ (Ioo_subset_Icc_self hz))
  apply (SpanWeight.union H.slow.curve (defect_meas u) (defect_meas v)).trans
  linarith only [hi,H.slow.onTrack.defect_bound H.ab,H.fast.onTrack.defect_bound H.ab]

theorem Lane.safety (H : Lane F G l S c a b) (hz : z ∈ Icc a b) (hf : z ∉ faults u v)
    (hh : 0.025 ≤ -parity l * cosine (G.f z)) : Safe u v z := by
  have ht : 0.025 ≤ |cosine (F.f z)| := by
    have he := neg_le_abs (-parity l * cosine (F.f z))
    rw [centering,abs_mul,dir,one_mul] at he
    exact (inside (H.bound hz)).trans he
  have he := le_abs_self (-parity l * cosine (G.f z))
  rw [abs_mul,dir,one_mul] at he
  exact ⟨(H.slow.onTrack _ hz).safe (fun h => hf (Or.inl h)) ht,
    (H.fast.onTrack _ hz).safe (fun h => hf (Or.inr h)) (hh.trans he)⟩

theorem Lane.middle (H : Lane F G l S c a b) (ho : G.f b-G.f a ≤ 1)
    (hr : ∀ z ∈ Icc a b, F.g z ≤ 0.917*G.g z) :
    0.163 ≤ span F.g S a b := by
  let R := Sᶜ \ faults u v
  have hm := faults_meas u v
  have hR : MeasurableSet R := H.meas.compl.diff hm
  let T := arc (-parity l) 0.002 0.8643
  have hT : MeasurableSet T := arc_meas _ _ _
  have he : span G.g R a b ≤ len T (G.f a) (G.f b) := by
    apply SpanWeight.pull H.fast.curve hT hR
    intro z hz hn
    have hz' := Ioo_subset_Icc_self hz
    have hv := H.info z hz hn.1 _ ⟨by norm_num,by norm_num⟩ (hr _ hz')
    refine ⟨hv.positive,?_⟩
    rcases le_total (-parity l * cosine (G.f z)) 0.025 with hl|hl
    · exact hl.trans (by norm_num)
    exact (hv.weak (H.safety hz' hn.2 hl)).trans (by norm_num)
  have hi : len T (G.f a) (G.f b) ≤ 0.3355 := by
    have hw : Width 0.8643 0.669 := Width.top (by norm_num) (by norm_num) (by norm_num)
    have hh : Width 0.002 0.002 := Width.cube (by norm_num) (by norm_num) (by norm_num)
    apply (arc_period _ _ _).sub hT (a:=0) _ ho
    rw [zero_add,len_integral hT]
    exact (arc_size (dir l) hh hw).trans (by norm_num)
  have hl := SpanWeight.by_rate H.slow.curve hR H.fast.curve (q:=0.917)
    (fun _ hz => hr _ (Ioo_subset_Icc_self hz))
  have hh := SpanWeight.mono H.slow.curve H.meas.compl (hR.union hm)
    (fun z _ hz => or_iff_not_imp_right.mpr (fun hh => ⟨hz,hh⟩))
  linarith only [left_over H.slow.curve H.meas,H.width,hi,hl,he,hh,
    SpanWeight.union H.slow.curve hR hm,H.defects,ho]

theorem Lane.relative (H : Lane F G l S c a b)
    (hr : ∀ z ∈ Icc a b, F.g z ≤ 0.917*G.g z) :
    0.163 ≤ span F.g S a b := by
  by_cases he : ∀ z ∈ Icc a b, F.g z ≤ 0.74*G.g z
  · exact H.wide he
  push Not at he
  obtain ⟨z,hz,he⟩ := he
  exact H.middle (H.at_most_one H.span_le hz he.le) hr

end StandardMapModerateThreshold.Turn
